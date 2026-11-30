#!/usr/bin/env python3
"""Check the Lean proof and render a human-readable PDF of the theorem statement.

Usage (from the project root):

    python3 checker/make_statement_pdf.py [--out checker/out/statement.pdf] [--skip-build]

Steps:
  1. `lake build` the project (fails if anything does not compile).
  2. Run `checker/ExportStatement.lean`, which loads the compiled proof and reports
       - the main theorem and its pretty-printed type,
       - the axioms it depends on,
       - every project definition the *statement* depends on (proofs are not followed).
  3. Refuse to continue unless the axioms are exactly Lean's standard ones
     (in particular, no `sorryAx`).
  4. Typeset the statement and the definitions it relies on (verbatim from the source,
     located by Lean's own declaration ranges) with LuaLaTeX.

Everything in the PDF is extracted from Lean; nothing is written by hand.
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXPORTER = ROOT / "checker" / "ExportStatement.lean"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SPEC_MODULE = "TreeLowerBound.Spec"


def fail(msg: str) -> None:
    print(f"CHECK FAILED: {msg}", file=sys.stderr)
    sys.exit(1)


def run(cmd: list[str], **kw) -> subprocess.CompletedProcess:
    print("$", " ".join(cmd), file=sys.stderr)
    return subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, **kw)


# --------------------------------------------------------------------------- Lean side

def build() -> None:
    r = run(["lake", "build"])
    if r.returncode != 0:
        print(r.stdout[-4000:], r.stderr[-4000:], file=sys.stderr)
        fail("`lake build` failed")
    if re.search(r"declaration uses 'sorry'|declaration uses `sorry`", r.stdout + r.stderr):
        fail("the build reports a declaration using `sorry`")


def export() -> dict:
    r = run(["lake", "env", "lean", str(EXPORTER)])
    out = r.stdout + r.stderr
    m = re.search(r"=====BEGIN-JSON=====\n(.*)\n=====END-JSON=====", out, re.S)
    if r.returncode != 0 or not m:
        print(out[-4000:], file=sys.stderr)
        fail("statement exporter failed")
    return json.loads(m.group(1))


def module_path(module: str) -> Path:
    return ROOT / (module.replace(".", "/") + ".lean")


def source_slice(decl: dict, cache: dict[str, list[str]]) -> str:
    path = module_path(decl["module"])
    lines = cache.setdefault(decl["module"], path.read_text(encoding="utf-8").splitlines())
    s, e = decl["start"], decl["end"]
    chunk = lines[s["line"] - 1 : e["line"]]
    if not chunk:
        return ""
    chunk[-1] = chunk[-1][: e["column"]] if len(chunk) > 1 or s["line"] != e["line"] else chunk[-1]
    chunk[0] = chunk[0][s["column"] :]
    return "\n".join(chunk).rstrip()


def strip_docstring(code: str) -> str:
    """Remove a leading `/-- ... -/` doc comment (it is rendered separately as prose)."""
    m = re.match(r"\s*/--.*?-/\s*\n", code, re.S)
    return code[m.end():] if m else code


def contained(a: dict, b: dict) -> bool:
    """Is the source range of `a` inside that of `b` (same module)?"""
    if a["module"] != b["module"]:
        return False
    key = lambda p: (p["line"], p["column"])
    return key(b["start"]) <= key(a["start"]) and key(a["end"]) <= key(b["end"])


def top_level(decls: list[dict]) -> list[dict]:
    """Drop auxiliary declarations (constructors, recursors, `casesOn`, ...) whose source range
    lies inside another declaration's range, and merge duplicates. Keeps dependency order,
    placing each surviving declaration at the position of its first occurrence."""
    keep: list[dict] = []
    for d in decls:
        if any(contained(d, o) and not contained(o, d) for o in decls):
            continue
        if any(contained(d, k) and contained(k, d) for k in keep):
            continue
        keep.append(d)
    # Order by module import order, then by position in the file. Lean requires every
    # declaration to come after what it uses, so this is a valid dependency order, and it
    # groups each module's definitions together.
    order = module_import_order()
    return sorted(keep, key=lambda k: (order.get(k["module"], len(order)),
                                       k["start"]["line"], k["start"]["column"]))


def module_import_order() -> dict[str, int]:
    """Project modules in the order the root file imports them."""
    root = (ROOT / "TreeLowerBound.lean").read_text(encoding="utf-8")
    mods = re.findall(r"^import\s+(\S+)", root, re.M)
    return {m: i for i, m in enumerate(mods)}


# --------------------------------------------------------------------------- LaTeX side

TEX_SPECIAL = {
    "\\": r"\textbackslash{}", "{": r"\{", "}": r"\}", "$": r"\$", "&": r"\&",
    "#": r"\#", "_": r"\_", "%": r"\%", "~": r"\textasciitilde{}", "^": r"\textasciicircum{}",
}


def tex_escape(s: str) -> str:
    return "".join(TEX_SPECIAL.get(c, c) for c in s)


def inline_md(s: str) -> str:
    """Docstring prose: `code` spans become monospace, **bold** becomes bold, everything else
    is escaped."""
    parts = s.split("`")
    out = []
    for i, part in enumerate(parts):
        if i % 2:
            out.append(r"\code{" + tex_escape(part) + "}")
        else:
            bold = part.split("**")
            out.append("".join(r"\textbf{" + tex_escape(b) + "}" if j % 2 else tex_escape(b)
                               for j, b in enumerate(bold)))
    return "".join(out)


def doc_to_tex(doc: str | None) -> str:
    if not doc:
        return ""
    lines = [ln.rstrip() for ln in doc.strip().splitlines()]
    out: list[str] = []
    in_list = False
    para: list[str] = []

    def flush_para():
        if para:
            out.append(inline_md(" ".join(para)) + "\n")
            para.clear()

    for ln in lines:
        stripped = ln.strip()
        if stripped.startswith(("* ", "- ")):
            flush_para()
            if not in_list:
                out.append(r"\begin{itemize}")
                in_list = True
            out.append(r"\item " + inline_md(stripped[2:]))
        elif stripped == "":
            flush_para()
            if in_list:
                out.append(r"\end{itemize}")
                in_list = False
        elif in_list and ln.startswith("  "):
            out[-1] += " " + inline_md(stripped)
        else:
            if in_list:
                out.append(r"\end{itemize}")
                in_list = False
            para.append(stripped)
    flush_para()
    if in_list:
        out.append(r"\end{itemize}")
    return "\n".join(out)


def verbatim(code: str) -> str:
    code = code.replace("\t", "  ")
    return "\\begin{leancode}\n" + code + "\n\\end{leancode}\n"


PREAMBLE = r"""
\documentclass[11pt]{article}
\usepackage[a4paper,margin=2.2cm]{geometry}
\usepackage{fontspec}
\directlua{
  luaotfload.add_fallback("leanfallback", {
    "STIX Two Math:mode=harf;",
    "Noto Sans Math:mode=harf;",
    "DejaVu Sans:mode=harf;",
  })
}
\setmainfont{STIX Two Text}[RawFeature={fallback=leanfallback}]
\setmonofont{Noto Sans Mono}[Scale=0.86,RawFeature={fallback=leanfallback}]
\usepackage{fvextra}
\usepackage{xcolor}
\usepackage[most]{tcolorbox}
\usepackage{enumitem}
\usepackage[hidelinks]{hyperref}
\definecolor{codebg}{HTML}{F6F7F9}
\definecolor{okgreen}{HTML}{1A7F37}
\definecolor{rule}{HTML}{D0D7DE}
\newcommand{\code}[1]{\texttt{#1}}
\DefineVerbatimEnvironment{leancode}{Verbatim}{breaklines=true,breakanywhere=true,
  fontsize=\small,frame=leftline,framerule=1.2pt,rulecolor=\color{rule},xleftmargin=0.6em,
  framesep=0.8em}
\setlist{nosep,leftmargin=1.4em}
\setlength{\parindent}{0pt}
\setlength{\parskip}{0.5em}
\begin{document}
"""


def render(data: dict, mathlib_rev: str, source_hash: str) -> str:
    cache: dict[str, list[str]] = {}
    root = data["root"]
    deps = top_level(data["dependencies"])
    axioms = ", ".join(r"\code{" + tex_escape(a) + "}" for a in data["axioms"])
    today = dt.datetime.now().strftime("%Y-%m-%d %H:%M")

    t = [PREAMBLE]
    t.append(r"{\LARGE\bfseries Theorem statement, extracted from the Lean proof}\par")
    t.append(r"\vspace{0.3em}{\large " + inline_md(f"`{root['name']}`") + r"}\par\vspace{0.6em}")

    t.append(r"\begin{tcolorbox}[colback=green!3,colframe=okgreen,boxrule=0.6pt,arc=2pt,"
             r"title={\bfseries Check passed},coltitle=white,colbacktitle=okgreen]")
    t.append(r"\begin{itemize}")
    t.append(r"\item The project builds with \code{lake build}; no declaration uses \code{sorry}.")
    t.append(r"\item The theorem depends only on the standard axioms: " + axioms + ".")
    t.append(r"\item Every project definition the statement uses is in \code{"
             + tex_escape(SPEC_MODULE.replace(".", "/") + ".lean") + "}.")
    t.append(r"\item Lean " + tex_escape(data["leanVersion"]) + r"; Mathlib revision \code{"
             + tex_escape(mathlib_rev) + "}.")
    t.append(r"\item SHA-256 of the project sources: \code{" + source_hash[:16] + r"\ldots}; "
             r"generated " + today + ".")
    t.append(r"\end{itemize}")
    t.append(r"\end{tcolorbox}")

    t.append(r"\section*{The theorem}")
    t.append(doc_to_tex(root.get("doc")))
    t.append(verbatim(strip_docstring(source_slice(root, cache)).split(":=")[0].rstrip()))
    t.append(r"\textbf{The statement as elaborated by Lean} (\code{LowerBoundStatement} unfolded; "
             r"all names resolved):")
    t.append(verbatim(data["statement"]))

    t.append(r"\section*{Definitions the statement depends on}")
    t.append("These are all project definitions reachable from the statement (through types "
             "and definition bodies, not through proofs), in dependency order, verbatim from "
             "the source. Everything else the statement mentions comes from Lean core or "
             "Mathlib. Proofs inside definitions (for example \\code{by omega}) only discharge "
             "side conditions and cannot change the meaning of the statement.\n")
    current_module = None
    for d in deps:
        if d["module"] != current_module:
            current_module = d["module"]
            t.append(r"\subsection*{\code{" + tex_escape(current_module) + "}}")
        t.append(r"\paragraph{" + inline_md(f"`{d['name'].removeprefix('TreeLowerBound.')}`")
                 + r"}\mbox{}\par")
        t.append(doc_to_tex(d.get("doc")))
        t.append(verbatim(strip_docstring(source_slice(d, cache))))
    t.append(r"\end{document}")
    return "\n".join(t)


def mathlib_revision() -> str:
    manifest = ROOT / "lake-manifest.json"
    try:
        pkgs = json.loads(manifest.read_text())["packages"]
        for p in pkgs:
            if p.get("name") == "mathlib":
                return p.get("rev", "?")[:12]
    except Exception:
        pass
    return "unknown"


def sources_hash() -> str:
    h = hashlib.sha256()
    for f in sorted([ROOT / "TreeLowerBound.lean", *(ROOT / "TreeLowerBound").rglob("*.lean")]):
        h.update(f.relative_to(ROOT).as_posix().encode())
        h.update(f.read_bytes())
    return h.hexdigest()


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("--out", default=str(ROOT / "checker" / "out" / "statement.pdf"))
    ap.add_argument("--skip-build", action="store_true", help="assume `lake build` is up to date")
    args = ap.parse_args()

    if not args.skip_build:
        build()
    data = export()

    axioms = set(data["axioms"])
    if "sorryAx" in axioms:
        fail("the theorem depends on `sorryAx` (an unfinished proof)")
    if not axioms <= STANDARD_AXIOMS:
        fail(f"non-standard axioms used: {sorted(axioms - STANDARD_AXIOMS)}")
    print("Axioms OK:", sorted(axioms), file=sys.stderr)
    outside = sorted({d["name"] for d in data["dependencies"] if d["module"] != SPEC_MODULE})
    if outside:
        fail("the statement depends on project definitions outside "
             f"{SPEC_MODULE}: {outside}")
    print(f"All definitions used by the statement are in {SPEC_MODULE}", file=sys.stderr)

    tex = render(data, mathlib_revision(), sources_hash())
    out = Path(args.out).resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    if shutil.which("lualatex") is None:
        fail("lualatex not found")
    with tempfile.TemporaryDirectory() as tmp:
        texfile = Path(tmp) / "statement.tex"
        texfile.write_text(tex, encoding="utf-8")
        for _ in range(2):
            r = subprocess.run(["lualatex", "-interaction=nonstopmode", "-halt-on-error",
                                texfile.name], cwd=tmp, text=True, capture_output=True)
            if r.returncode != 0:
                print(r.stdout[-3000:], file=sys.stderr)
                fail("LaTeX failed")
        shutil.copy(Path(tmp) / "statement.pdf", out)
        shutil.copy(texfile, out.with_suffix(".tex"))
    print(f"Wrote {out}")


if __name__ == "__main__":
    main()
