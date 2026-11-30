import Mathlib.Data.Fintype.Card

/-!
# Problem specification

This file is the **only** file you need to read to know what has been proved. It contains
every definition the main result refers to, and the result itself as the proposition
`LowerBoundStatement`. It imports nothing from the proof files.

The proof is in `TreeLowerBound/MainTheorem.lean`:

    theorem lowerBound_proved : LowerBoundStatement

## The problem

Someone has drawn a rooted binary tree on `n` vertices and written a different label on each
vertex. We know the shape of the tree, but not which label sits where. We may ask comparisons:
given two labels `x` and `y`, we are told whether `x` is a proper ancestor of `y`, `y` is a
proper ancestor of `x`, or neither. How many comparisons does it take to find out where every
label sits?

## The result

For every `n = m²`, where `m ≥ 64` is a multiple of `32`, there is a rooted binary tree `C` on
`n` vertices such that every deterministic algorithm that learns a hidden labelling of `C` makes
more than `n^{3/2} / 2^12 = m³ / 2^12` comparisons in the worst case. In particular,
deterministic algorithms need `Ω(n^{3/2})` comparisons.

## The tree `C`

`C` consists of a path `r_1 → r_2 → ⋯ → r_m` (the *spine*) in which every `r_j` has a second
child: the top of a *centipede* `T_j`. A centipede is a path `b_1 → ⋯ → b_{m/2}` together with
one extra leaf hanging from each of `b_1, …, b_{m/2 - 1}`; it has `m - 1` vertices. In total
`C` has `m + m(m - 1) = m²` vertices.

Indices below are 0-based: `spine j` is `r_{j+1}` and `side j u` is the vertex `u` of
`T_{j+1}`.
-/

namespace TreeLowerBound

/-! ## Parameters -/

/-- Structural parameters for the lower-bound construction: `m ≥ 64` divisible by `32`. -/
structure Params where
  m : ℕ
  hm_ge : 64 ≤ m
  hm_div : 32 ∣ m

/-- The number of vertices of `C`: `n = m²`. -/
def Params.n (p : Params) : ℕ := p.m ^ 2

/-! ## The tree `C` -/

/-- A position inside a centipede `T_j` (which has `m - 1` vertices):
* `internal i` (`i : Fin (m / 2 - 1)`): spine node `b_{i+1}` of the centipede
* `leafSlot i` (`i : Fin (m / 2)`): leaf hanging from `b_{i+1}` (for `i < m/2 - 1`)
  or the bottom spine vertex `b_{m/2}` (for `i = m/2 - 1`). -/
inductive CentipedePos (p : Params) where
  | internal : Fin (p.m / 2 - 1) → CentipedePos p
  | leafSlot : Fin (p.m / 2) → CentipedePos p
  deriving DecidableEq, Repr

/-- A vertex of the tree `C`:
* `spine j`: `r_{j+1}` for `0 ≤ j < m`
* `side j u`: vertex `u` in side `T_{j+1}` for `0 ≤ j < m`. -/
inductive TreeVertex (p : Params) where
  | spine : Fin p.m → TreeVertex p
  | side : Fin p.m → CentipedePos p → TreeVertex p
  deriving DecidableEq, Repr

/-- Proper ancestor relation in a single centipede:
`internal i` is a proper ancestor of `internal k` iff `i < k`,
and of `leafSlot k` iff `i ≤ k`. Leaf slots are proper ancestors of nothing. -/
def CentipedePos.IsProperAncestor {p : Params} : CentipedePos p → CentipedePos p → Prop
  | .internal i, .internal k => i.val < k.val
  | .internal i, .leafSlot k => i.val ≤ k.val
  | .leafSlot _, _ => False

instance {p : Params} : DecidableRel (@CentipedePos.IsProperAncestor p)
  | .internal i, .internal k => inferInstanceAs (Decidable (i.val < k.val))
  | .internal i, .leafSlot k => inferInstanceAs (Decidable (i.val ≤ k.val))
  | .leafSlot _, _ => isFalse id

/-- Proper ancestor relation in the rooted tree `C`: `r_a` is above `r_j` for `a < j` and above
every vertex of `T_j` for `a ≤ j`; inside a side, the centipede's own relation applies;
side vertices are never above spine vertices. -/
def TreeVertex.IsProperAncestor {p : Params} : TreeVertex p → TreeVertex p → Prop
  | .spine a, .spine j => a.val < j.val
  | .spine a, .side j _ => a.val ≤ j.val
  | .side j u, .side j' v => j = j' ∧ u.IsProperAncestor v
  | .side _ _, .spine _ => False

instance {p : Params} : DecidableRel (@TreeVertex.IsProperAncestor p)
  | .spine a, .spine j => inferInstanceAs (Decidable (a.val < j.val))
  | .spine a, .side j _ => inferInstanceAs (Decidable (a.val ≤ j.val))
  | .side j u, .side j' v => inferInstanceAs (Decidable (j = j' ∧ u.IsProperAncestor v))
  | .side _ _, .spine _ => isFalse id

/-! ## Comparisons and deterministic algorithms -/

/-- Query outcome returned on comparing two distinct labels `(x, y)`. -/
inductive QueryAnswer where
  | firstAncestor   -- `x` is a proper ancestor of `y`
  | secondAncestor  -- `y` is a proper ancestor of `x`
  | incomparable    -- `x` and `y` are incomparable
  deriving DecidableEq, Repr

/-- Answer produced by an actual hidden labelling `L : Label → TreeVertex p`
on a comparison query `(x, y)`. -/
def evalQuery {p : Params} {Label : Type*} (L : Label → TreeVertex p) (x y : Label) :
    QueryAnswer :=
  if (L x).IsProperAncestor (L y) then .firstAncestor
  else if (L y).IsProperAncestor (L x) then .secondAncestor
  else .incomparable

/-- A deterministic comparison algorithm (decision tree) over `Label` outputting a candidate
labelling `Label → TreeVertex p`:
* `done guess`: stops and outputs `guess`
* `query x y next`: compares `x` and `y` (`x ≠ y`) and branches on the 3-way answer. -/
inductive DetAlgorithm (p : Params) (Label : Type*) where
  | done (guess : Label → TreeVertex p) : DetAlgorithm p Label
  | query (x y : Label) (hxy : x ≠ y) (next : QueryAnswer → DetAlgorithm p Label) :
      DetAlgorithm p Label

namespace DetAlgorithm

/-- Number of comparisons made by `alg` on hidden labelling `L`. -/
def queryCount {p : Params} {Label : Type*}
    (alg : DetAlgorithm p Label) (L : Label → TreeVertex p) : ℕ :=
  match alg with
  | .done _ => 0
  | .query x y _ next => 1 + queryCount (next (evalQuery L x y)) L

/-- Final output of `alg` on hidden labelling `L`. -/
def run {p : Params} {Label : Type*}
    (alg : DetAlgorithm p Label) (L : Label → TreeVertex p) : Label → TreeVertex p :=
  match alg with
  | .done guess => guess
  | .query x y _ next => run (next (evalQuery L x y)) L

/-- `alg` correctly learns every hidden labelling of `C` (bijection `Label → TreeVertex p`). -/
def LearnsAll {p : Params} {Label : Type*} (alg : DetAlgorithm p Label) : Prop :=
  ∀ L : Label → TreeVertex p, Function.Bijective L → alg.run L = L

end DetAlgorithm

/-! ## The statement -/

universe u

/-- **Theorem 1** (main result): for every `n = m²` (`m ≥ 64`, `32 ∣ m`), every deterministic
algorithm that learns every hidden labelling of `C` makes strictly more than
`m³ / 2^12 = n^{3/2} / 2^12` comparisons on some labelling. -/
def LowerBoundStatement : Prop :=
  ∀ (p : Params) (Label : Type u) [Fintype Label] [DecidableEq Label],
    Fintype.card Label = p.n →
    ∀ alg : DetAlgorithm p Label, alg.LearnsAll →
      ∃ L : Label → TreeVertex p,
        Function.Bijective L ∧ p.m ^ 3 / 2 ^ 12 < alg.queryCount L

end TreeLowerBound
