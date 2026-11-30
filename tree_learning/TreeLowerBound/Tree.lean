import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Embedding
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 2: The Tree `C` and Open Part `D_s`

Formal definitions of the parameters `m`, `n`, `δ`, `θ`, the rooted binary tree `C`
(spine `r_1, ..., r_m` and centipede sides `T_1, ..., T_m`), its ancestor and comparability
relations, the open part `D_s`, and Facts 4 and 5.

Indices are 0-based: `spine j` is `r_{j+1}` and `side j u` is a vertex of `T_{j+1}`.
The paper's `s` (`1 ≤ s ≤ m/2`) corresponds to our `s` with `s + 1` = paper's `s`, i.e.
`0 ≤ s < m / 2`.
-/

namespace TreeLowerBound

open Finset

/-- Structural parameters for the lower-bound construction: `m ≥ 64` divisible by `32`. -/
structure Params where
  m : ℕ
  hm_ge : 64 ≤ m
  hm_div : 32 ∣ m

namespace Params

def n (p : Params) : ℕ := p.m ^ 2
def δ (p : Params) : ℕ := p.m / 32
def θ (p : Params) : ℕ := p.m ^ 2 / 512

lemma half_m_pos (p : Params) : 0 < p.m / 2 := by
  have := p.hm_ge
  omega

lemma two_mul_half_m (p : Params) : 2 * (p.m / 2) = p.m := by
  obtain ⟨k, hk⟩ := p.hm_div
  omega

lemma thirty_two_mul_δ (p : Params) : 32 * p.δ = p.m := by
  obtain ⟨k, hk⟩ := p.hm_div
  simp only [δ]; omega

lemma five_twelve_mul_θ (p : Params) : 512 * p.θ = p.m ^ 2 := by
  obtain ⟨k, hk⟩ := p.hm_div
  simp only [θ, hk]
  ring_nf
  omega

lemma δ_ge (p : Params) : 2 ≤ p.δ := by
  have := p.thirty_two_mul_δ; have := p.hm_ge; omega

/-- `θ = 2 δ²`. -/
lemma θ_eq (p : Params) : p.θ = 2 * p.δ ^ 2 := by
  have h1 := p.thirty_two_mul_δ
  have h2 := p.five_twelve_mul_θ
  rw [← h1] at h2
  nlinarith

end Params

/-- A position inside a centipede `T_j` (which has `m - 1` vertices):
* `internal i` (`i : Fin (m / 2 - 1)`): spine node `b_{i+1}` of the centipede
* `leafSlot i` (`i : Fin (m / 2)`): leaf hanging from `b_{i+1}` (for `i < m/2 - 1`)
  or the bottom spine vertex `b_{m/2}` (for `i = m/2 - 1`). -/
inductive CentipedePos (p : Params) where
  | internal : Fin (p.m / 2 - 1) → CentipedePos p
  | leafSlot : Fin (p.m / 2) → CentipedePos p
  deriving DecidableEq, Repr

/-- `CentipedePos p ≃ Fin (m/2 - 1) ⊕ Fin (m/2)`. -/
def CentipedePos.equivSum (p : Params) : CentipedePos p ≃ Fin (p.m / 2 - 1) ⊕ Fin (p.m / 2) where
  toFun
    | .internal i => .inl i
    | .leafSlot i => .inr i
  invFun
    | .inl i => .internal i
    | .inr i => .leafSlot i
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance (p : Params) : Fintype (CentipedePos p) :=
  Fintype.ofEquiv _ (CentipedePos.equivSum p).symm

lemma CentipedePos.card (p : Params) : Fintype.card (CentipedePos p) = p.m - 1 := by
  rw [Fintype.card_congr (CentipedePos.equivSum p)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  have := p.hm_ge
  have := p.two_mul_half_m
  omega

/-- A vertex of the tree `C`:
* `spine j`: `r_{j+1}` for `0 ≤ j < m`
* `side j u`: vertex `u` in side `T_{j+1}` for `0 ≤ j < m`. -/
inductive TreeVertex (p : Params) where
  | spine : Fin p.m → TreeVertex p
  | side : Fin p.m → CentipedePos p → TreeVertex p
  deriving DecidableEq, Repr

/-- `TreeVertex p ≃ Fin m ⊕ (Fin m × CentipedePos p)`. -/
def TreeVertex.equivSum (p : Params) : TreeVertex p ≃ Fin p.m ⊕ (Fin p.m × CentipedePos p) where
  toFun
    | .spine j => .inl j
    | .side j u => .inr (j, u)
  invFun
    | .inl j => .spine j
    | .inr q => .side q.1 q.2
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ <;> rfl

instance (p : Params) : Fintype (TreeVertex p) :=
  Fintype.ofEquiv _ (TreeVertex.equivSum p).symm

lemma TreeVertex.card (p : Params) : Fintype.card (TreeVertex p) = p.n := by
  rw [Fintype.card_congr (TreeVertex.equivSum p)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, CentipedePos.card, Params.n]
  have := p.hm_ge
  cases h : p.m with
  | zero => omega
  | succ k => simp; ring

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

lemma CentipedePos.not_isProperAncestor_self {p : Params} (u : CentipedePos p) :
    ¬ u.IsProperAncestor u := by
  cases u <;> simp [CentipedePos.IsProperAncestor]

/-- Proper ancestor relation in the rooted tree `C`. -/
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

/-- Two vertices of `C` are comparable iff one is a proper ancestor of the other. -/
def TreeVertex.Comparable {p : Params} (x y : TreeVertex p) : Prop :=
  x.IsProperAncestor y ∨ y.IsProperAncestor x

instance {p : Params} : DecidableRel (@TreeVertex.Comparable p) := fun x y =>
  inferInstanceAs (Decidable (x.IsProperAncestor y ∨ y.IsProperAncestor x))

namespace TreeVertex

variable {p : Params}

@[simp] lemma isProperAncestor_spine_spine (a b : Fin p.m) :
    (spine a).IsProperAncestor (spine b) ↔ a.val < b.val := Iff.rfl

@[simp] lemma isProperAncestor_spine_side (a j : Fin p.m) (u : CentipedePos p) :
    (spine a).IsProperAncestor (side j u) ↔ a.val ≤ j.val := Iff.rfl

@[simp] lemma not_isProperAncestor_side_spine (a j : Fin p.m) (u : CentipedePos p) :
    ¬ (side j u).IsProperAncestor (spine a) := id

@[simp] lemma isProperAncestor_side_side (j j' : Fin p.m) (u v : CentipedePos p) :
    (side j u).IsProperAncestor (side j' v) ↔ j = j' ∧ u.IsProperAncestor v := Iff.rfl

lemma comparable_comm (x y : TreeVertex p) : x.Comparable y ↔ y.Comparable x := Or.comm

lemma comparable_symm {x y : TreeVertex p} (h : x.Comparable y) : y.Comparable x :=
  (comparable_comm x y).1 h

lemma not_isProperAncestor_self (x : TreeVertex p) : ¬ x.IsProperAncestor x := by
  cases x with
  | spine j => simp [IsProperAncestor]
  | side j u => simp [IsProperAncestor, u.not_isProperAncestor_self]

lemma not_comparable_self (x : TreeVertex p) : ¬ x.Comparable x := by
  simp [Comparable, not_isProperAncestor_self]

@[simp] lemma comparable_spine_spine (a b : Fin p.m) :
    (spine a).Comparable (spine b) ↔ a ≠ b := by
  simp only [Comparable, IsProperAncestor, ne_eq, Fin.ext_iff]; omega

@[simp] lemma comparable_spine_side (a j : Fin p.m) (u : CentipedePos p) :
    (spine a).Comparable (side j u) ↔ a.val ≤ j.val := by
  simp [Comparable, IsProperAncestor]

@[simp] lemma comparable_side_spine (a j : Fin p.m) (u : CentipedePos p) :
    (side j u).Comparable (spine a) ↔ a.val ≤ j.val := by
  simp [Comparable, IsProperAncestor]

lemma comparable_side_side (j j' : Fin p.m) (u v : CentipedePos p) :
    (side j u).Comparable (side j' v) ↔
      j = j' ∧ (u.IsProperAncestor v ∨ v.IsProperAncestor u) := by
  simp only [Comparable, IsProperAncestor]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨h, Or.inl h'⟩
    · exact ⟨h.symm, Or.inr h'⟩
  · rintro ⟨rfl, h | h⟩
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨rfl, h⟩

/-- Leaf slots are pairwise incomparable (Fact 4: leaf slots are above nothing). -/
lemma not_comparable_leafSlot (j j' : Fin p.m) (a b : Fin (p.m / 2)) :
    ¬ (side j (.leafSlot a)).Comparable (side j' (.leafSlot b)) := by
  simp [comparable_side_side, CentipedePos.IsProperAncestor]

/-- Vertices in different sides are incomparable. -/
lemma not_comparable_side_of_ne {j j' : Fin p.m} (h : j ≠ j') (u v : CentipedePos p) :
    ¬ (side j u).Comparable (side j' v) := by
  simp [comparable_side_side, h]

end TreeVertex

/-! ### Spine and side sets -/

lemma card_fin_filter_ge (m k : ℕ) :
    ((univ : Finset (Fin m)).filter (fun j => k ≤ j.val)).card = m - k := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : ((univ : Finset (Fin m)).filter (fun j => k ≤ j.val)).map Fin.valEmbedding =
      Finset.Ico k m := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.isLt⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [this, Nat.card_Ico]

/-- Embedding of spine indices. -/
def spineEmb (p : Params) : Fin p.m ↪ TreeVertex p :=
  ⟨TreeVertex.spine, fun _ _ h => by cases h; rfl⟩

@[simp] lemma spineEmb_apply (p : Params) (j : Fin p.m) : spineEmb p j = TreeVertex.spine j := rfl

/-- Embedding of side positions. -/
def sideEmb (p : Params) : Fin p.m × CentipedePos p ↪ TreeVertex p :=
  ⟨fun q => TreeVertex.side q.1 q.2, fun a b h => by
      obtain ⟨h1, h2⟩ := TreeVertex.side.inj h
      exact Prod.ext h1 h2⟩

@[simp] lemma sideEmb_apply (p : Params) (q : Fin p.m × CentipedePos p) :
    sideEmb p q = TreeVertex.side q.1 q.2 := rfl

/-- Embedding of a single side `T_j`. -/
def sideJEmb (p : Params) (j : Fin p.m) : CentipedePos p ↪ TreeVertex p :=
  ⟨TreeVertex.side j, fun _ _ h => by cases h; rfl⟩

@[simp] lemma sideJEmb_apply (p : Params) (j : Fin p.m) (u : CentipedePos p) :
    sideJEmb p j u = TreeVertex.side j u := rfl

/-- Spine vertices `spine j` with `k ≤ j`. -/
def spineSet (p : Params) (k : ℕ) : Finset (TreeVertex p) :=
  ((univ : Finset (Fin p.m)).filter (fun j => k ≤ j.val)).map (spineEmb p)

/-- Side vertices `side j u` with `k ≤ j`. -/
def sideSet (p : Params) (k : ℕ) : Finset (TreeVertex p) :=
  (((univ : Finset (Fin p.m)).filter (fun j => k ≤ j.val)) ×ˢ (univ : Finset (CentipedePos p))).map
    (sideEmb p)

@[simp] lemma spine_mem_spineSet {p : Params} (k : ℕ) (j : Fin p.m) :
    TreeVertex.spine j ∈ spineSet p k ↔ k ≤ j.val := by
  simp [spineSet]

@[simp] lemma side_not_mem_spineSet {p : Params} (k : ℕ) (j : Fin p.m) (u : CentipedePos p) :
    TreeVertex.side j u ∉ spineSet p k := by
  simp [spineSet]

@[simp] lemma side_mem_sideSet {p : Params} (k : ℕ) (j : Fin p.m) (u : CentipedePos p) :
    TreeVertex.side j u ∈ sideSet p k ↔ k ≤ j.val := by
  simp [sideSet]

@[simp] lemma spine_not_mem_sideSet {p : Params} (k : ℕ) (j : Fin p.m) :
    TreeVertex.spine j ∉ sideSet p k := by
  simp [sideSet]

lemma card_spineSet (p : Params) (k : ℕ) : (spineSet p k).card = p.m - k := by
  simp [spineSet, card_fin_filter_ge]

lemma card_sideSet (p : Params) (k : ℕ) : (sideSet p k).card = (p.m - k) * (p.m - 1) := by
  simp [sideSet, card_fin_filter_ge, CentipedePos.card]

lemma disjoint_spineSet_sideSet (p : Params) (k k' : ℕ) :
    Disjoint (spineSet p k) (sideSet p k') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  cases x <;> simp_all

/-- The open part `D_s` (0-indexed `s`): spine vertices `r_j` with `j ≥ s + 1` and sides
`T_j` with `j ≥ s`. -/
def openPart (p : Params) (s : ℕ) : Finset (TreeVertex p) :=
  spineSet p (s + 1) ∪ sideSet p s

/-- Side positions inside `D_s` (all vertices of `T_s, ..., T_{m-1}`). -/
def openSides (p : Params) (s : ℕ) : Finset (TreeVertex p) := sideSet p s

@[simp] lemma spine_mem_openPart {p : Params} (s : ℕ) (j : Fin p.m) :
    TreeVertex.spine j ∈ openPart p s ↔ s + 1 ≤ j.val := by
  simp [openPart]

@[simp] lemma side_mem_openPart {p : Params} (s : ℕ) (j : Fin p.m) (u : CentipedePos p) :
    TreeVertex.side j u ∈ openPart p s ↔ s ≤ j.val := by
  simp [openPart]

@[simp] lemma spine_not_mem_openSides {p : Params} (s : ℕ) (j : Fin p.m) :
    TreeVertex.spine j ∉ openSides p s := by
  simp [openSides]

@[simp] lemma side_mem_openSides {p : Params} (s : ℕ) (j : Fin p.m) (u : CentipedePos p) :
    TreeVertex.side j u ∈ openSides p s ↔ s ≤ j.val := by
  simp [openSides]

lemma card_openSides (p : Params) (s : ℕ) :
    (openSides p s).card = (p.m - s) * (p.m - 1) := card_sideSet p s

/-- Fact 4 (comparability degree inside a single side `T_j` is at most `m - 2`). -/
theorem fact4_side_comparability_bound (p : Params) (j : Fin p.m) (u : CentipedePos p) :
    ((Finset.univ.filter fun v : CentipedePos p =>
      (TreeVertex.side j u).Comparable (TreeVertex.side j v)).card) ≤ p.m - 2 := by
  have hsub : (Finset.univ.filter fun v : CentipedePos p =>
      (TreeVertex.side j u).Comparable (TreeVertex.side j v)) ⊆ Finset.univ.erase u := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    simp only [mem_erase, mem_univ, and_true]
    rintro rfl
    exact TreeVertex.not_comparable_self _ hv
  refine (card_le_card hsub).trans ?_
  rw [card_erase_of_mem (mem_univ _), card_univ, CentipedePos.card]
  omega

/-- Inside `D_s`'s side positions, every position is comparable with at most `m - 2` others. -/
theorem openSides_comparability_bound (p : Params) (s : ℕ)
    (x : {x : TreeVertex p // x ∈ openSides p s}) :
    (Finset.univ.filter (fun y : {x : TreeVertex p // x ∈ openSides p s} =>
      y ≠ x ∧ x.val.Comparable y.val)).card ≤ p.m - 2 := by
  obtain ⟨x, hx⟩ := x
  cases x with
  | spine a => simp at hx
  | side j u =>
    have := fact4_side_comparability_bound p j u
    refine le_trans ?_ this
    refine Finset.card_le_card_of_injOn (fun y => match y.val with
      | .spine _ => u
      | .side _ w => w) ?_ ?_
    · intro y hy
      obtain ⟨y, hy'⟩ := y
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy
      cases y with
      | spine a => simp at hy'
      | side j' w =>
        simp only [TreeVertex.comparable_side_side] at hy
        obtain ⟨_, rfl, h⟩ := hy
        simp [TreeVertex.comparable_side_side, h]
    · intro y hy y' hy' hyy
      obtain ⟨y, hyo⟩ := y
      obtain ⟨y', hyo'⟩ := y'
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy hy'
      cases y with
      | spine a => simp at hyo
      | side j₁ w =>
        cases y' with
        | spine a => simp at hyo'
        | side j₂ w' =>
          simp only [TreeVertex.comparable_side_side] at hy hy'
          obtain ⟨_, rfl, _⟩ := hy
          obtain ⟨_, rfl, _⟩ := hy'
          simp only at hyy
          subst hyy
          rfl

/-- Cardinality of `D_s` is `(m - s) * m - 1 ≥ m^2 / 2` for `s < m / 2`. -/
theorem card_openPart (p : Params) (s : ℕ) (hs : s < p.m / 2) :
    (openPart p s).card = (p.m - s) * p.m - 1 ∧ p.m ^ 2 / 2 ≤ (openPart p s).card := by
  have hcard : (openPart p s).card = (p.m - (s + 1)) + (p.m - s) * (p.m - 1) := by
    rw [openPart, card_union_of_disjoint (disjoint_spineSet_sideSet p _ _), card_spineSet,
      card_sideSet]
  have hm := p.hm_ge
  have h2 := p.two_mul_half_m
  obtain ⟨t, ht⟩ : ∃ t, p.m = s + 1 + t := ⟨p.m - (s + 1), by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, p.m = k + 1 := ⟨p.m - 1, by omega⟩
  have e1 : p.m - (s + 1) = t := by omega
  have e2 : p.m - s = t + 1 := by omega
  have e3 : p.m - 1 = k := by omega
  rw [hcard, e1, e2, e3]
  have hk' : p.m = k + 1 := hk
  constructor
  · rw [hk']
    have : (t + 1) * (k + 1) = t + (t + 1) * k + 1 := by ring
    omega
  · -- m^2/2 ≤ t + (t+1) k, using t + 1 ≥ m/2 + 1 (since s < m/2).
    have htm : p.m / 2 ≤ t := by omega
    have : p.m ^ 2 / 2 = (p.m / 2) * p.m := by
      obtain ⟨h, hh⟩ : ∃ h, p.m = 2 * h := ⟨p.m / 2, h2.symm⟩
      rw [hh, show (2 * h) ^ 2 = 2 * (2 * h * h) by ring, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.mul_div_cancel_left _ (by norm_num)]
      ring
    rw [this]
    calc (p.m / 2) * p.m ≤ t * (k + 1) := by rw [← hk']; exact Nat.mul_le_mul_right _ htm
      _ ≤ t + (t + 1) * k := by nlinarith

/-- Fact 5: In `D_s`, `r_{s+1}` has strictly more descendants than any other vertex,
and the vertices of `D_s` incomparable with `r_{s+1}` are precisely those in `T_s`. -/
theorem fact5_descendants_and_incomparable (p : Params) (s : ℕ) (hs : s < p.m / 2) :
    let r_next : TreeVertex p := .spine ⟨s + 1, by have := p.hm_ge; omega⟩
    (∀ y ∈ openPart p s, y ≠ r_next →
      ((openPart p s).filter fun z => y.IsProperAncestor z).card <
      ((openPart p s).filter fun z => r_next.IsProperAncestor z).card) ∧
    (∀ y ∈ openPart p s, y ≠ r_next →
      (¬ r_next.Comparable y ↔ ∃ u, y = .side ⟨s, by have := p.hm_ge; omega⟩ u)) := by
  intro r_next
  have hm := p.hm_ge
  have h2 := p.two_mul_half_m
  constructor
  · intro y hy hne
    cases y with
    | spine j =>
      simp only [spine_mem_openPart] at hy
      have hj : s + 1 < j.val := by
        rcases Nat.lt_or_ge (s + 1) j.val with h | h
        · exact h
        · exfalso; apply hne; simp only [r_next, TreeVertex.spine.injEq, Fin.ext_iff]; omega
      apply card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨TreeVertex.spine j, ?_, ?_⟩
        · simp only [mem_filter, spine_mem_openPart, r_next,
            TreeVertex.isProperAncestor_spine_spine]
          omega
        · simp [TreeVertex.not_isProperAncestor_self]
      · intro z hz
        simp only [mem_filter] at hz ⊢
        refine ⟨hz.1, ?_⟩
        cases z with
        | spine c => simp only [TreeVertex.isProperAncestor_spine_spine, r_next] at hz ⊢; omega
        | side c u => simp only [TreeVertex.isProperAncestor_spine_side, r_next] at hz ⊢; omega
    | side j u =>
      -- descendants of `side j u` lie in `T_j` minus itself; `r_next` is above all of `T_{s+1}`
      -- and above `r_{s+2}`.
      have hA : ((openPart p s).filter fun z => (TreeVertex.side j u).IsProperAncestor z) ⊆
          ((univ : Finset (CentipedePos p)).erase u).map (sideJEmb p j) := by
        intro z hz
        simp only [mem_filter] at hz
        obtain ⟨_, hz⟩ := hz
        cases z with
        | spine c => simp at hz
        | side c w =>
          simp only [TreeVertex.isProperAncestor_side_side] at hz
          obtain ⟨rfl, h⟩ := hz
          simp only [mem_map, mem_erase, mem_univ, and_true, sideJEmb_apply,
            TreeVertex.side.injEq, true_and, exists_eq_right]
          rintro rfl; exact CentipedePos.not_isProperAncestor_self _ h
      have hB : insert (TreeVertex.spine ⟨s + 2, by omega⟩)
          ((univ : Finset (CentipedePos p)).map (sideJEmb p ⟨s + 1, by omega⟩)) ⊆
          ((openPart p s).filter fun z => r_next.IsProperAncestor z) := by
        intro z hz
        simp only [mem_insert, mem_map, mem_univ, true_and, sideJEmb_apply] at hz
        rcases hz with rfl | ⟨w, rfl⟩
        · simp [r_next]
        · simp only [mem_filter, side_mem_openPart, r_next,
            TreeVertex.isProperAncestor_spine_side]
          omega
      have cA := card_le_card hA
      have cB := card_le_card hB
      rw [card_map, card_erase_of_mem (mem_univ _), card_univ, CentipedePos.card] at cA
      rw [card_insert_of_notMem (by simp), card_map, card_univ, CentipedePos.card] at cB
      omega
  · intro y hy hne
    cases y with
    | spine j =>
      simp only [spine_mem_openPart] at hy
      simp only [r_next, ne_eq, TreeVertex.spine.injEq, Fin.ext_iff] at hne
      simp only [r_next, TreeVertex.comparable_spine_spine, ne_eq, not_not, reduceCtorEq,
        exists_false, iff_false, Fin.ext_iff]
      omega
    | side j u =>
      simp only [side_mem_openPart] at hy
      simp only [r_next, TreeVertex.comparable_spine_side, not_le, TreeVertex.side.injEq]
      constructor
      · intro h; exact ⟨u, Fin.ext (by simp; omega), rfl⟩
      · rintro ⟨w, h, rfl⟩; simp [Fin.ext_iff] at h; omega

end TreeLowerBound
