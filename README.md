# math_proofs_ai

Machine-checked proofs of mathematical results, written in [Lean 4](https://lean-lang.org/)
with [Mathlib](https://github.com/leanprover-community/mathlib4).

| Folder | Result | Status |
|---|---|---|
| [`tree_learning/`](tree_learning/) | Learning a labelled tree deterministically needs Ω(n^{3/2}) comparisons (more than n^{3/2}/2^12) | Proved; no `sorry` |

---

## `tree_learning`: an Ω(n^{3/2}) lower bound for learning a labelled tree

**The Ω(n^{3/2}) lower bound for deterministic tree learning is fully proved in Lean.** The
proof has no `sorry` and depends only on Lean's standard axioms.

### The problem

Someone draws a rooted binary tree on n vertices and writes a distinct label on each vertex. We
know the shape of the tree but not where each label sits. A *comparison* of two labels x and y
reveals whether x is a proper ancestor of y, y is a proper ancestor of x, or neither.
How many comparisons does a deterministic algorithm need to find every label's position?

### The theorem

> **Theorem 1.** For every n = m², where m ≥ 64 is a multiple of 32, there is a rooted binary
> tree C on n vertices such that every deterministic algorithm that learns a hidden labelling
> of C makes more than n^{3/2}/2^12 comparisons in the worst case.

In other words, deterministic algorithms need Ω(n^{3/2}) comparisons. The bound holds for every
n of the form (32k)² with k ≥ 2, so it holds for infinitely many n. It is tight up to the
constant, since O(n^{3/2}) comparisons always suffice. The informal proof is in
[`tree_learning/manuscript.pdf`](tree_learning/manuscript.pdf). In Lean:

```lean
theorem theorem1_lower_bound
    (p : Params)
    {Label : Type*} [Fintype Label] [DecidableEq Label]
    (hLabel : Fintype.card Label = p.n)
    (alg : DetAlgorithm p Label)
    (h_learns : alg.LearnsAll) :
    ∃ L : Label → TreeVertex p,
      Function.Bijective L ∧ p.m ^ 3 / 2 ^ 12 < alg.queryCount L
```

Here `DetAlgorithm` is a decision tree of comparisons, `LearnsAll` says it outputs the correct
labelling for every hidden labelling, and `queryCount L` is the number of comparisons it makes
when the hidden labelling is `L`. The theorem depends only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

### What you need to trust

To believe the result you only need to read the statement and the handful of definitions it
uses. [`tree_learning/checker/out/statement.pdf`](tree_learning/checker/out/statement.pdf) lists
exactly these, extracted automatically from the compiled proof (see [Checker](#checker)).
The rest of the code is proof, which Lean verifies.

### Layout

| File | Paper section | Contents |
|---|---|---|
| `TreeLowerBound/Tree.lean` | §2 | The tree C (spine plus centipede sides), the open part D_s, Facts 4 and 5 |
| `TreeLowerBound/Packing.lean` | §3 | Sauer–Spencer with fixed vertices (Lemma 7), Fact 8, the packing lemma (Lemma 9) |
| `TreeLowerBound/Adversary.lean` | §4 | Adversary state, invariants, Lemma 10, one adversary step (rules R1–R3) |
| `TreeLowerBound/MainTheorem.lean` | §5 | Decision-tree algorithms, the adversary game, Theorem 1 |
| `checker/` | | Builds, checks axioms, renders the statement as a PDF |

About 1,950 lines of Lean in total.

### Differences from the paper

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

### Building

Requires [elan](https://github.com/leanprover/elan). The Lean and Mathlib versions are pinned
by `lean-toolchain` and `lake-manifest.json`.

```sh
cd tree_learning
lake exe cache get   # download prebuilt Mathlib
lake build
```

### Checker

```sh
cd tree_learning
python3 checker/make_statement_pdf.py              # writes checker/out/statement.pdf
python3 checker/make_statement_pdf.py --skip-build # reuse an existing build
```

The checker:

1. runs `lake build` and fails if anything does not compile or uses `sorry`;
2. loads the compiled proof (`checker/ExportStatement.lean`) and asks Lean for the axioms
   `theorem1_lower_bound` depends on, failing unless they are exactly the three standard ones;
3. collects every project definition the *statement* depends on, following definitions but
   not proofs;
4. typesets the statement, Lean's elaborated form of it, and those definitions, verbatim from
   the source, with LuaLaTeX.

Needs Python 3 and LuaLaTeX with the STIX Two and Noto Sans Mono fonts.
