# Tree learning: an Ω(n^{3/2}) lower bound for deterministic algorithms

**The Ω(n^{3/2}) lower bound for deterministic tree learning is fully proved in Lean.** The
proof has no `sorry` and depends only on Lean's standard axioms.

## The problem

Someone draws a rooted binary tree on n vertices and writes a distinct label on each vertex. We
know the shape of the tree but not where each label sits. A *comparison* of two labels x and y
reveals whether x is a proper ancestor of y, y is a proper ancestor of x, or neither.
How many comparisons does a deterministic algorithm need to find every label's position?

## The theorem

> **Theorem 1.** For every n = m², where m ≥ 64 is a multiple of 32, there is a rooted binary
> tree C on n vertices such that every deterministic algorithm that learns a hidden labelling
> of C makes more than n^{3/2}/2^12 comparisons in the worst case.

In other words, deterministic algorithms need Ω(n^{3/2}) comparisons. The bound holds for every
n of the form (32k)² with k ≥ 2, so it holds for infinitely many n. It is tight up to the
constant, since O(n^{3/2}) comparisons always suffice. The proof is in
[`manuscript.pdf`](manuscript.pdf).

## Where to look

```
.
├── manuscript.pdf                    the manuscript
└── lean/                             the Lean project
    ├── TreeLowerBound/
    │   ├── Spec.lean                 ← problem specification: all definitions + the statement
    │   ├── MainTheorem.lean          theorem lowerBound_proved : LowerBoundStatement
    │   ├── Tree.lean                 proof (§2)
    │   ├── Packing.lean              proof (§3)
    │   └── Adversary.lean            proof (§4)
    └── checker/                      checks the proof, renders the statement as a PDF
```

**To know what has been proved, read only
[`lean/TreeLowerBound/Spec.lean`](lean/TreeLowerBound/Spec.lean).**
It contains every definition the result refers to (the tree C, its ancestor relation,
comparisons, deterministic algorithms, query counts) and the result itself, as the
proposition `LowerBoundStatement`:

```lean
def LowerBoundStatement : Prop :=
  ∀ (p : Params) (Label : Type u) [Fintype Label] [DecidableEq Label],
    Fintype.card Label = p.n →
    ∀ alg : DetAlgorithm p Label, alg.LearnsAll →
      ∃ L : Label → TreeVertex p,
        Function.Bijective L ∧ p.m ^ 3 / 2 ^ 12 < alg.queryCount L
```

Here `DetAlgorithm` is a decision tree of comparisons, `LearnsAll` says it outputs the correct
labelling for every hidden labelling, and `queryCount L` is the number of comparisons it makes
when the hidden labelling is `L`. `Spec.lean` imports only Mathlib, never the proof files.

The proof is `theorem lowerBound_proved : LowerBoundStatement` in
[`lean/TreeLowerBound/MainTheorem.lean`](lean/TreeLowerBound/MainTheorem.lean). It depends
only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The checker
confirms this and also confirms the statement uses no project definitions outside `Spec.lean`.
Its output, [`statement.pdf`](lean/checker/out/statement.pdf), shows the same
content as a readable PDF.

## Proof files

All in [`lean/TreeLowerBound/`](lean/TreeLowerBound/).

| File | Paper section | Contents |
|---|---|---|
| [`Spec.lean`](lean/TreeLowerBound/Spec.lean) | §1–2, §5 | Definitions and the statement (no proofs) |
| [`Tree.lean`](lean/TreeLowerBound/Tree.lean) | §2 | Facts about C: cardinality, comparability, the open part D_s, Facts 4 and 5 |
| [`Packing.lean`](lean/TreeLowerBound/Packing.lean) | §3 | Sauer–Spencer with fixed vertices (Lemma 7), Fact 8, the packing lemma (Lemma 9) |
| [`Adversary.lean`](lean/TreeLowerBound/Adversary.lean) | §4 | Adversary state, invariants, Lemma 10, one adversary step (rules R1–R3) |
| [`MainTheorem.lean`](lean/TreeLowerBound/MainTheorem.lean) | §5 | The adversary game against a decision tree, Theorem 1 |

About 2,000 lines of Lean in total.

## Differences from the paper

The formal proof follows the paper. Where it differs:

- **0-indexed sides.** Indices start at 0: `spine j` is r_{j+1}, and the paper's s
  corresponds to `s + 1`.
- **Charged labels.** The adversary also records which labels were parked when each
  concession happened. This is the bookkeeping behind the paper's inequality Kθ < 2Q.
- **Looser load bound.** After one comparison the load is bounded by θ + 2δ, a little looser
  than the paper's bound but still at most 2θ, which is all Lemma 10 needs.
- **Stopping argument.** To show the algorithm cannot stop early, the proof uses only that the
  two completions are bijections placing different labels at r_{s+1}. The descendant-count
  part of Fact 5 is proved but not needed.

## Building

Requires [elan](https://github.com/leanprover/elan). The Lean and Mathlib versions are pinned
by [`lean/lean-toolchain`](lean/lean-toolchain) and [`lean/lake-manifest.json`](lean/lake-manifest.json).

```sh
cd lean
lake exe cache get   # download prebuilt Mathlib
lake build
```

## Checker

Script: [`lean/checker/make_statement_pdf.py`](lean/checker/make_statement_pdf.py).

```sh
cd lean
python3 checker/make_statement_pdf.py              # writes checker/out/statement.pdf
python3 checker/make_statement_pdf.py --skip-build # reuse an existing build
```

The checker:

1. runs `lake build` and fails if anything does not compile or uses `sorry`;
2. loads the compiled proof ([`lean/checker/ExportStatement.lean`](lean/checker/ExportStatement.lean)) and asks Lean for the axioms
   `lowerBound_proved` depends on, failing unless they are exactly the three standard ones;
3. collects every project definition the *statement* depends on, following definitions but
   not proofs, and fails unless they all live in [`lean/TreeLowerBound/Spec.lean`](lean/TreeLowerBound/Spec.lean);
4. typesets the statement, Lean's elaborated form of it, and those definitions, verbatim from
   the source, with LuaLaTeX.

Needs Python 3 and LuaLaTeX with the STIX Two and Noto Sans Mono fonts.
