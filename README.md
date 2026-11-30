# math_proofs_ai

Machine-checked proofs of mathematical results, written in [Lean 4](https://lean-lang.org/)
with [Mathlib](https://github.com/leanprover-community/mathlib4). Each proof lives in its own
folder, with the informal manuscript, the Lean project, and a README.

## Proofs

| Problem | Result | Status |
|---|---|---|
| [Tree learning](tree_learning/README.md) | Learning a labelled tree deterministically needs Ω(n^{3/2}) comparisons (more than n^{3/2}/2^12) | Proved; no `sorry` |
