import Mathlib.Combinatorics.SimpleGraph.Operations
import TreeLowerBound.Packing

/-!
# Section 4: The Adversary and Invariants

Formalizes:
* The adversary state (`s`, committed placement, parked labels `H`, answer graph `G`); the pool
  is the set of labels that are neither committed nor parked.
* Completions of an adversary state.
* Lemma 10: existence of completions (with `v` at `r_{s+1}`).
* One step of the adversary (rules (R1), (R2), (R3)), preserving the invariants.

Compared to the paper we additionally record the set `charged` of labels that were parked at the
moment of a concession; this is the bookkeeping behind the inequality `K θ < 2 Q` of Section 5.
Decidability is handled classically throughout.
-/

namespace TreeLowerBound

open Finset SimpleGraph Classical

noncomputable section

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

lemma evalQuery_of_not_comparable {p : Params} {Label : Type*} (L : Label → TreeVertex p)
    (x y : Label) (h : ¬ (L x).Comparable (L y)) : evalQuery L x y = .incomparable := by
  simp only [TreeVertex.Comparable, not_or] at h
  simp [evalQuery, h.1, h.2]

lemma openPart_succ_subset (p : Params) (s : ℕ) : openPart p (s + 1) ⊆ openPart p s := by
  intro x hx
  cases x with
  | spine j => simp only [spine_mem_openPart] at hx ⊢; omega
  | side j u => simp only [side_mem_openPart] at hx ⊢; omega

/-- The state maintained by the adversary. `s` (0-indexed) is the number of concessions made
so far. -/
structure AdvState (p : Params) (Label : Type*) where
  s : ℕ
  posOf : Label → TreeVertex p
  committed : Finset Label
  parked : Finset Label
  G : SimpleGraph Label
  charged : Finset Label

variable {p : Params} {Label : Type*} [Fintype Label]

namespace AdvState

/-- Load `Φ := ∑_{h ∈ H} deg_G(h)`. -/
def load (st : AdvState p Label) : ℕ := ∑ h ∈ st.parked, st.G.degree h

/-- A completion is a bijection `L : Label → TreeVertex p` agreeing with the committed part,
mapping parked labels into `T_s`, and making every edge of `G` incomparable. -/
def IsCompletion (st : AdvState p Label) (L : Label → TreeVertex p) : Prop :=
  Function.Bijective L ∧
  (∀ x ∈ st.committed, L x = st.posOf x) ∧
  (∀ h ∈ st.parked, ∃ j u, L h = .side j u ∧ j.val = st.s) ∧
  (∀ x y, st.G.Adj x y → ¬ (L x).Comparable (L y))

/-- The invariants (I1)–(I4) of Lemma 10 (with (I1) derived from the others), plus the
accounting invariant used in Section 5. The load bound is kept separately. -/
structure Inv (st : AdvState p Label) : Prop where
  hs : st.s < p.m / 2
  disj : Disjoint st.committed st.parked
  injOn : Set.InjOn st.posOf (st.committed : Set Label)
  image : st.committed.image st.posOf = univ \ openPart p st.s
  light : ∀ u, u ∉ st.committed → u ∉ st.parked → st.G.degree u < p.δ
  heavy : ∀ h ∈ st.parked, p.δ ≤ st.G.degree h
  spine : ∀ x ∈ st.committed, ∀ a, st.posOf x = .spine a →
    ∀ y, y ∉ st.committed → ¬ st.G.Adj x y
  commOK : ∀ x ∈ st.committed, ∀ y ∈ st.committed,
    st.G.Adj x y → ¬ (st.posOf x).Comparable (st.posOf y)
  charged_sub : st.charged ⊆ st.committed
  account : st.s * (p.θ + 1) ≤ ∑ x ∈ st.charged, st.G.degree x

variable {st : AdvState p Label}

lemma Inv.posOf_not_mem (hI : st.Inv) {x : Label} (hx : x ∈ st.committed) :
    st.posOf x ∉ openPart p st.s := by
  have : st.posOf x ∈ st.committed.image st.posOf := mem_image_of_mem _ hx
  rw [hI.image] at this
  exact (mem_sdiff.1 this).2

/-- (I1): the number of uncommitted labels is `|D_s|`. -/
lemma Inv.card_uncommitted (hLabel : Fintype.card Label = p.n) (hI : st.Inv) :
    (univ \ st.committed).card = (openPart p st.s).card := by
  have h1 : st.committed.card = (univ \ openPart p st.s).card := by
    rw [← hI.image, card_image_of_injOn hI.injOn]
  have h2 : (univ \ openPart p st.s).card = p.n - (openPart p st.s).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, TreeVertex.card]
  have h3 : (openPart p st.s).card ≤ p.n := by
    rw [← TreeVertex.card]; exact card_le_univ _
  rw [card_sdiff_of_subset (subset_univ _), card_univ, hLabel, h1, h2]
  omega

lemma IsCompletion.mem_openPart (hI : st.Inv) {L : Label → TreeVertex p} (hL : st.IsCompletion L)
    {y : Label} (hy : y ∉ st.committed) : L y ∈ openPart p st.s := by
  by_contra h
  have : L y ∈ st.committed.image st.posOf := by
    rw [hI.image]; simp [h]
  obtain ⟨z, hz, hzy⟩ := mem_image.1 this
  rw [← hL.2.1 z hz] at hzy
  exact hy (hL.1.1 hzy ▸ hz)

lemma Inv.parked_card (hI : st.Inv) (hload : st.load ≤ 2 * p.θ) :
    st.parked.card ≤ 4 * p.δ := by
  have h1 : st.parked.card * p.δ ≤ st.load := by
    rw [load, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun h hh => hI.heavy h hh)
  have h2 := p.θ_eq
  have h3 := p.δ_ge
  have : st.parked.card * p.δ ≤ 4 * p.δ * p.δ := by
    calc st.parked.card * p.δ ≤ 2 * p.θ := h1.trans hload
      _ = 4 * p.δ * p.δ := by rw [h2]; ring
  exact Nat.le_of_mul_le_mul_right this (by omega)

/-- The pool contains at least two labels. -/
lemma Inv.exists_two_pool (hLabel : Fintype.card Label = p.n) (hI : st.Inv)
    (hload : st.load ≤ 2 * p.θ) :
    ∃ v w, v ≠ w ∧ v ∉ st.committed ∧ v ∉ st.parked ∧ w ∉ st.committed ∧ w ∉ st.parked := by
  have hU := hI.card_uncommitted hLabel
  obtain ⟨_, hD2⟩ := card_openPart p st.s hI.hs
  have hP := hI.parked_card hload
  have hm := p.hm_ge
  have hm32 := p.m_eq
  have hsq : 64 * p.m ≤ p.m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hm
  have hpool : 1 < ((univ \ st.committed) \ st.parked).card := by
    have := le_card_sdiff st.parked (univ \ st.committed)
    omega
  obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.1 hpool
  simp only [mem_sdiff, mem_univ, true_and] at hv hw
  exact ⟨v, w, hvw, hv.1, hv.2, hw.1, hw.2⟩

/-- **Lemma 10** (existence of completions): under the invariants and the relaxed load bound
`Φ ≤ 2θ`, for every pool label `v` there is a completion putting `v` at `r_{s+1}`. -/
theorem lemma10_completion_exists (hLabel : Fintype.card Label = p.n) (hI : st.Inv)
    (hload : st.load ≤ 2 * p.θ) (v : Label) (hv1 : v ∉ st.committed) (hv2 : v ∉ st.parked) :
    ∃ L, st.IsCompletion L ∧ ∃ a : Fin p.m, a.val = st.s + 1 ∧ L v = .spine a := by
  have hs := hI.hs
  have hm := p.hm_ge
  let R : Finset Label := univ \ st.committed
  have hmemR : ∀ x, x ∈ R ↔ x ∉ st.committed := by intro x; simp [R]
  let G' : SimpleGraph {x // x ∈ R} := st.G.comap Subtype.val
  let H : Finset {x // x ∈ R} := st.parked.subtype (· ∈ R)
  have hU : Fintype.card {x // x ∈ R} = (openPart p st.s).card := by
    rw [Fintype.card_coe]; exact hI.card_uncommitted hLabel
  have hHcard : H.card ≤ p.m / 8 := by
    rw [p.m_div_eight]
    show (st.parked.subtype (· ∈ R)).card ≤ _
    rw [card_subtype]
    exact (card_filter_le _ _).trans (hI.parked_card hload)
  have hHdeg : ∑ h ∈ H, G'.degree h ≤ p.m ^ 2 / 256 := by
    rw [p.m_sq_div]
    calc ∑ h ∈ H, G'.degree h ≤ ∑ h ∈ H, st.G.degree h.val :=
          sum_le_sum (fun h _ => degree_comap_subtype_le st.G R h)
      _ = ∑ h ∈ H.map (Function.Embedding.subtype _), st.G.degree h := by rw [sum_map]; rfl
      _ ≤ ∑ h ∈ st.parked, st.G.degree h := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          simp only [H, subtype_map]; exact filter_subset _ _
      _ ≤ 2 * p.θ := hload
      _ = 4 * p.δ ^ 2 := by rw [p.θ_eq]; ring
  have hlight : ∀ u : {x // x ∈ R}, u ∉ H → G'.degree u < p.δ := by
    intro u hu
    have hu' : u.val ∉ st.parked := fun h => hu (mem_subtype.2 h)
    exact lt_of_le_of_lt (degree_comap_subtype_le st.G R u)
      (hI.light _ ((hmemR _).1 u.2) hu')
  let v' : {x // x ∈ R} := ⟨v, (hmemR v).2 hv1⟩
  have hv' : v' ∉ H := fun h => hv2 (mem_subtype.1 h)
  obtain ⟨π, hπ, hπv, hπH⟩ :=
    packing_lemma p st.s hs G' hU H hHcard hHdeg hlight v' hv'
  let L : Label → TreeVertex p := fun x =>
    if hx : x ∈ st.committed then st.posOf x else (π ⟨x, (hmemR x).2 hx⟩).val
  have hLc : ∀ x (hx : x ∈ st.committed), L x = st.posOf x := by
    intro x hx; simp [L, hx]
  have hLu : ∀ x (hx : x ∉ st.committed), L x = (π ⟨x, (hmemR x).2 hx⟩).val := by
    intro x hx; simp [L, hx]
  have hπmem : ∀ u, (π u).val ∈ openPart p st.s := fun u => (π u).2
  -- an edge between a committed label and an uncommitted one is harmless
  have hcross : ∀ x y, x ∈ st.committed → y ∉ st.committed → st.G.Adj x y →
      ¬ (L x).Comparable (L y) := by
    intro x y hx hy hxy
    rw [hLc x hx, hLu y hy]
    have hxo := hI.posOf_not_mem hx
    have hyo := hπmem ⟨y, (hmemR y).2 hy⟩
    generalize (π ⟨y, (hmemR y).2 hy⟩).val = t at hyo ⊢
    cases hpx : st.posOf x with
    | spine a => exact absurd hxy (hI.spine x hx a hpx y hy)
    | side j u =>
      rw [hpx] at hxo
      simp only [side_mem_openPart, not_le] at hxo
      cases t with
      | spine k =>
        simp only [spine_mem_openPart] at hyo
        simp only [TreeVertex.comparable_side_spine, not_le]; omega
      | side k w =>
        simp only [side_mem_openPart] at hyo
        exact TreeVertex.not_comparable_side_of_ne (fun h => by rw [h] at hxo; omega) _ _
  refine ⟨L, ⟨?_, ?_, ?_, ?_⟩, ⟨st.s + 1, by omega⟩, rfl, ?_⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [hLabel, TreeVertex.card]⟩
    intro x y hxy
    by_cases hx : x ∈ st.committed <;> by_cases hy : y ∈ st.committed
    · rw [hLc x hx, hLc y hy] at hxy; exact hI.injOn hx hy hxy
    · rw [hLc x hx, hLu y hy] at hxy
      exact absurd (hxy ▸ hπmem _) (hI.posOf_not_mem hx)
    · rw [hLu x hx, hLc y hy] at hxy
      exact absurd (hxy.symm ▸ hπmem _) (hI.posOf_not_mem hy)
    · rw [hLu x hx, hLu y hy] at hxy
      have := hπ.bijective.1 (Subtype.ext hxy)
      simpa using this
  · exact hLc
  · intro h hh
    have hhc : h ∉ st.committed := fun hc => Finset.disjoint_left.1 hI.disj hc hh
    obtain ⟨idx, hidx⟩ := hπH ⟨h, (hmemR h).2 hhc⟩ (mem_subtype.2 hh)
    exact ⟨⟨st.s, by omega⟩, .leafSlot idx, by rw [hLu h hhc]; exact hidx, rfl⟩
  · intro x y hxy
    by_cases hx : x ∈ st.committed <;> by_cases hy : y ∈ st.committed
    · rw [hLc x hx, hLc y hy]; exact hI.commOK x hx y hy hxy
    · exact hcross x y hx hy hxy
    · intro hc
      exact hcross y x hy hx hxy.symm (TreeVertex.comparable_symm hc)
    · rw [hLu x hx, hLu y hy]
      exact hπ.no_conflict (u := ⟨x, (hmemR x).2 hx⟩) (v := ⟨y, (hmemR y).2 hy⟩) hxy
  · rw [hLu v hv1]; exact hπv

/-! ### One step of the adversary -/

section Step

/-- The answer graph after recording the edge `xy`. (A plain definition, so that only classical
decidability instances are used for it.) -/
def addEdge {V : Type*} (G : SimpleGraph V) (x y : V) : SimpleGraph V := G ⊔ edge x y

lemma addEdge_adj {V : Type*} (G : SimpleGraph V) (x y a b : V) :
    (addEdge G x y).Adj a b ↔ G.Adj a b ∨ ((a = x ∧ b = y ∨ a = y ∧ b = x) ∧ a ≠ b) := by
  simp only [addEdge, sup_adj, edge_adj]

variable (G : SimpleGraph Label) (x y : Label)

lemma degree_sup_edge_le (u : Label) :
    (addEdge G x y).degree u ≤
      G.degree u + (if u = x then 1 else 0) + (if u = y then 1 else 0) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hsub : (addEdge G x y).neighborFinset u ⊆ G.neighborFinset u ∪
      ((if u = x then {y} else ∅) ∪ (if u = y then {x} else ∅)) := by
    intro w hw
    rw [mem_neighborFinset, addEdge_adj] at hw
    rcases hw with hw | ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), -⟩
    · exact mem_union_left _ ((mem_neighborFinset _ _ _).2 hw)
    · subst h1 h2; simp
    · subst h1 h2; simp
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have := card_union_le (if u = x then ({y} : Finset Label) else ∅)
    (if u = y then ({x} : Finset Label) else ∅)
  split_ifs at this ⊢ <;> simp_all

lemma degree_le_sup_edge (u : Label) : G.degree u ≤ (addEdge G x y).degree u := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine card_le_card (fun w hw => ?_)
  rw [mem_neighborFinset] at hw ⊢
  exact (addEdge_adj G x y u w).2 (Or.inl hw)

lemma sum_degree_sup_edge_le (S : Finset Label) :
    ∑ u ∈ S, (addEdge G x y).degree u ≤ ∑ u ∈ S, G.degree u + 2 := by
  calc ∑ u ∈ S, (addEdge G x y).degree u
      ≤ ∑ u ∈ S, (G.degree u + (if u = x then 1 else 0) + (if u = y then 1 else 0)) :=
        sum_le_sum (fun u _ => degree_sup_edge_le G x y u)
    _ = ∑ u ∈ S, G.degree u + ∑ u ∈ S, (if u = x then 1 else 0) +
          ∑ u ∈ S, (if u = y then 1 else 0) := by rw [sum_add_distrib, sum_add_distrib]
    _ ≤ ∑ u ∈ S, G.degree u + 2 := by
        have h1 : ∑ u ∈ S, (if u = x then 1 else 0) ≤ 1 := by
          rw [sum_ite_eq']; split_ifs <;> simp
        have h2 : ∑ u ∈ S, (if u = y then 1 else 0) ≤ 1 := by
          rw [sum_ite_eq']; split_ifs <;> simp
        omega

end Step

/-- The result of one adversary step: a new state, valid invariants, at most one more edge,
and every completion of the new state is a completion of the old one answering `ans`. -/
def StepSpec (st st' : AdvState p Label) (q : ℕ) (x y : Label) (ans : QueryAnswer) : Prop :=
  st'.Inv ∧ st'.load ≤ p.θ ∧ st.s ≤ st'.s ∧ (∑ u, st'.G.degree u ≤ 2 * (q + 1)) ∧
    ∀ L, st'.IsCompletion L → st.IsCompletion L ∧ evalQuery L x y = ans

/-- Rule (R1), both labels committed. -/
lemma step_R1_both (hI : st.Inv) (hload : st.load ≤ p.θ) (q : ℕ)
    (hq : ∑ u, st.G.degree u ≤ 2 * q) (x y : Label)
    (hx : x ∈ st.committed) (hy : y ∈ st.committed) :
    StepSpec st st q x y (evalQuery st.posOf x y) :=
  ⟨hI, hload, le_rfl, by omega, fun L hL => ⟨hL, by simp [evalQuery, hL.2.1 x hx, hL.2.1 y hy]⟩⟩

/-- Rule (R1), `x` a committed spine label: `x` is above every uncommitted label. -/
lemma step_R1_first (hI : st.Inv) (hload : st.load ≤ p.θ) (q : ℕ)
    (hq : ∑ u, st.G.degree u ≤ 2 * q) (x y : Label)
    (hx : x ∈ st.committed) (a : Fin p.m) (ha : st.posOf x = .spine a)
    (hy : y ∉ st.committed) :
    StepSpec st st q x y .firstAncestor := by
  refine ⟨hI, hload, le_rfl, by omega, fun L hL => ⟨hL, ?_⟩⟩
  have hao := hI.posOf_not_mem hx
  rw [ha, spine_mem_openPart, not_le] at hao
  have hyo := hL.mem_openPart hI hy
  have hpa : (L x).IsProperAncestor (L y) := by
    rw [hL.2.1 x hx, ha]
    cases hLy : L y with
    | spine k => rw [hLy, spine_mem_openPart] at hyo; simp; omega
    | side k w => rw [hLy, side_mem_openPart] at hyo; simp; omega
  simp [evalQuery, hpa]

/-- Rule (R1), `y` a committed spine label. -/
lemma step_R1_second (hI : st.Inv) (hload : st.load ≤ p.θ) (q : ℕ)
    (hq : ∑ u, st.G.degree u ≤ 2 * q) (x y : Label)
    (hx : x ∉ st.committed) (hy : y ∈ st.committed) (a : Fin p.m)
    (ha : st.posOf y = .spine a) :
    StepSpec st st q x y .secondAncestor := by
  refine ⟨hI, hload, le_rfl, by omega, fun L hL => ⟨hL, ?_⟩⟩
  have hao := hI.posOf_not_mem hy
  rw [ha, spine_mem_openPart, not_le] at hao
  have hxo := hL.mem_openPart hI hx
  have h1 : ¬ (L x).IsProperAncestor (L y) := by
    rw [hL.2.1 y hy, ha]
    cases hLx : L x with
    | spine k => rw [hLx, spine_mem_openPart] at hxo; simp; omega
    | side k w => simp
  have h2 : (L y).IsProperAncestor (L x) := by
    rw [hL.2.1 y hy, ha]
    cases hLx : L x with
    | spine k => rw [hLx, spine_mem_openPart] at hxo; simp; omega
    | side k w => rw [hLx, side_mem_openPart] at hxo; simp; omega
  simp [evalQuery, h1, h2]

/-- Rules (R2) and (R3): answer "incomparable", record the edge, park heavy pool labels, and
concede a level if the load exceeds `θ`. -/
lemma step_R2 (hLabel : Fintype.card Label = p.n) (hI : st.Inv) (hload : st.load ≤ p.θ)
    (hfin : st.s + 1 < p.m / 2) (q : ℕ)
    (hq : ∑ u, st.G.degree u ≤ 2 * q) (x y : Label) (hxy : x ≠ y)
    (hnb : ¬ (x ∈ st.committed ∧ y ∈ st.committed))
    (hnx : ∀ a, x ∈ st.committed → st.posOf x ≠ .spine a)
    (hny : ∀ a, y ∈ st.committed → st.posOf y ≠ .spine a) :
    ∃ st', StepSpec st st' q x y .incomparable := by
  have hm := p.hm_ge
  have hδ2 := p.δ_ge
  have hθ := p.θ_eq
  let G1 := addEdge st.G x y
  have hG1xy : G1.Adj x y := by
    exact (addEdge_adj st.G x y x y).2 (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩)
  have hG1adj : ∀ a b, G1.Adj a b → st.G.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
    intro a b h
    rcases (addEdge_adj _ _ _ _ _).1 h with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  have hmono : ∀ u, st.G.degree u ≤ G1.degree u := degree_le_sup_edge st.G x y
  let new : Finset Label := ({x, y} : Finset Label).filter
    (fun u => u ∉ st.committed ∧ u ∉ st.parked ∧ p.δ ≤ G1.degree u)
  let st1 : AdvState p Label :=
    { st with G := G1, parked := st.parked ∪ new }
  have hnew_disj : Disjoint st.parked new := by
    rw [Finset.disjoint_left]; intro u hu hn; exact (mem_filter.1 hn).2.2.1 hu
  -- invariants of `st1`
  have hI1 : st1.Inv := by
    refine ⟨hI.hs, ?_, hI.injOn, hI.image, ?_, ?_, ?_, ?_, hI.charged_sub, ?_⟩
    · show Disjoint st.committed (st.parked ∪ new)
      rw [disjoint_union_right]
      refine ⟨hI.disj, ?_⟩
      rw [Finset.disjoint_left]; intro u hu hn; exact (mem_filter.1 hn).2.1 hu
    · intro u hu1 hu2
      show G1.degree u < p.δ
      have hu2' : u ∉ st.parked := fun h => hu2 (mem_union_left _ h)
      by_cases hxy' : u = x ∨ u = y
      · by_contra hcon
        push Not at hcon
        apply hu2
        refine mem_union_right _ (mem_filter.2 ⟨?_, hu1, hu2', hcon⟩)
        rcases hxy' with rfl | rfl <;> simp
      · push Not at hxy'
        have := degree_sup_edge_le st.G x y u
        rw [ite_eq_right_iff.2 (fun h => absurd h hxy'.1), ite_eq_right_iff.2 (fun h => absurd h hxy'.2)] at this
        have := hI.light u hu1 hu2'
        show (addEdge st.G x y).degree u < p.δ
        omega
    · intro h hh
      show p.δ ≤ G1.degree h
      rcases mem_union.1 hh with hh | hh
      · exact (hI.heavy h hh).trans (hmono h)
      · exact (mem_filter.1 hh).2.2.2
    · intro a ha c hc b hb hab
      rcases hG1adj a b hab with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hI.spine a ha c hc b hb h
      · exact hnx c ha hc
      · exact hny c ha hc
    · intro a ha b hb hab
      rcases hG1adj a b hab with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hI.commOK a ha b hb h
      · exact absurd ⟨ha, hb⟩ hnb
      · exact absurd ⟨hb, ha⟩ hnb
    · show st.s * (p.θ + 1) ≤ ∑ x ∈ st.charged, G1.degree x
      exact hI.account.trans (sum_le_sum (fun u _ => hmono u))
  -- the load of `st1` is at most `2θ`
  have hload1 : st1.load ≤ p.θ + 2 * p.δ := by
    show ∑ h ∈ st.parked ∪ new, G1.degree h ≤ _
    have h1 := sum_degree_sup_edge_le st.G x y (st.parked ∪ new)
    rw [sum_union hnew_disj, sum_union hnew_disj] at h1
    have h2 : ∑ u ∈ new, st.G.degree u ≤ 2 * (p.δ - 1) := by
      calc ∑ u ∈ new, st.G.degree u ≤ ∑ u ∈ new, (p.δ - 1) := by
            refine sum_le_sum (fun u hu => ?_)
            have hu := mem_filter.1 hu
            have := hI.light u hu.2.1 hu.2.2.1
            omega
        _ = new.card * (p.δ - 1) := by rw [sum_const, smul_eq_mul]
        _ ≤ 2 * (p.δ - 1) := by
            refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
            exact (card_insert_le _ _).trans (by simp)
    have h3 : ∑ u ∈ st.parked, st.G.degree u ≤ p.θ := hload
    show ∑ h ∈ st.parked ∪ new, (addEdge st.G x y).degree h ≤ _
    rw [sum_union hnew_disj]
    have hδ1 : p.δ - 1 + 1 = p.δ := by omega
    omega
  have hload1' : st1.load ≤ 2 * p.θ := by
    have : 2 * p.δ ≤ p.θ := by rw [hθ]; nlinarith
    omega
  have hq1 : ∑ u, st1.G.degree u ≤ 2 * (q + 1) := by
    have := sum_degree_sup_edge_le st.G x y univ
    show ∑ u, (addEdge st.G x y).degree u ≤ _
    omega
  -- completions of `st1` are completions of `st`, and answer "incomparable"
  have hcomp1 : ∀ L, st1.IsCompletion L → st.IsCompletion L ∧ evalQuery L x y = .incomparable := by
    intro L hL
    refine ⟨⟨hL.1, hL.2.1, fun h hh => hL.2.2.1 h (mem_union_left _ hh),
      fun a b hab => hL.2.2.2 a b (Or.inl hab)⟩, ?_⟩
    exact evalQuery_of_not_comparable L x y (hL.2.2.2 x y hG1xy)
  by_cases hconc : st1.load ≤ p.θ
  · exact ⟨st1, hI1, hconc, le_rfl, hq1, hcomp1⟩
  · -- (R3): concede a level
    push Not at hconc
    obtain ⟨v, -, -, hv1, hv2, -, -⟩ := hI1.exists_two_pool hLabel hload1'
    obtain ⟨L, hL, -⟩ := lemma10_completion_exists hLabel hI1 hload1' v hv1 hv2
    let st2 : AdvState p Label :=
      { s := st.s + 1
        posOf := L
        committed := univ.filter (fun z => L z ∉ openPart p (st.s + 1))
        parked := ∅
        G := G1
        charged := st.charged ∪ (st.parked ∪ new) }
    have hcommsub : ∀ z ∈ st.committed, z ∈ st2.committed := by
      intro z hz
      show z ∈ univ.filter (fun z => L z ∉ openPart p (st.s + 1))
      rw [mem_filter]
      refine ⟨mem_univ _, fun h => ?_⟩
      have := openPart_succ_subset p st.s h
      rw [hL.2.1 z hz] at this
      exact hI.posOf_not_mem hz this
    have hparksub : ∀ z ∈ st.parked ∪ new, z ∈ st2.committed := by
      intro z hz
      show z ∈ univ.filter (fun z => L z ∉ openPart p (st.s + 1))
      rw [mem_filter]
      refine ⟨mem_univ _, fun h => ?_⟩
      obtain ⟨j, u, hju, hj⟩ := hL.2.2.1 z hz
      change j.val = st.s at hj
      rw [hju, side_mem_openPart] at h
      omega
    have hmem2 : ∀ z, z ∈ st2.committed ↔ L z ∉ openPart p (st.s + 1) := by
      intro z; show z ∈ univ.filter _ ↔ _; simp
    refine ⟨st2, ⟨hfin, by simp [st2], hL.1.1.injOn, ?_, ?_, by simp [st2], ?_, ?_, ?_, ?_⟩,
      by simp [load, st2], by simp [st2], hq1, ?_⟩
    · ext t
      simp only [mem_image, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact (hmem2 z).1 hz
      · intro ht
        obtain ⟨z, rfl⟩ := hL.1.2 t
        exact ⟨z, (hmem2 z).2 ht, rfl⟩
    · intro u hu1 _
      show G1.degree u < p.δ
      have hu1' := hu1
      rw [hmem2, not_not] at hu1'
      apply hI1.light u
      · intro h; exact hu1 (hcommsub u h)
      · intro h; exact hu1 (hparksub u h)
    · intro a _ c hc b hb hab'
      have hnc := hL.2.2.2 a b hab'
      have hc' : L a = .spine c := hc
      rw [hmem2, not_not] at hb
      have ha_out : L a ∉ openPart p (st.s + 1) := (hmem2 a).1 ‹_›
      rw [hc', spine_mem_openPart, not_le] at ha_out
      rw [hc'] at hnc
      cases hLb : L b with
      | spine k =>
        rw [hLb, spine_mem_openPart] at hb
        rw [hLb, TreeVertex.comparable_spine_spine] at hnc
        apply hnc; intro h; rw [h] at ha_out; omega
      | side k w =>
        rw [hLb, side_mem_openPart] at hb
        rw [hLb, TreeVertex.comparable_spine_side] at hnc
        omega
    · intro a _ b _ hab
      exact hL.2.2.2 a b hab
    · intro z hz
      rcases mem_union.1 hz with hz | hz
      · exact hcommsub z (hI.charged_sub hz)
      · exact hparksub z hz
    · show (st.s + 1) * (p.θ + 1) ≤ ∑ x ∈ st.charged ∪ (st.parked ∪ new), G1.degree x
      have hdisj : Disjoint st.charged (st.parked ∪ new) := by
        rw [Finset.disjoint_left]
        intro z hz hz'
        exact Finset.disjoint_left.1 hI1.disj (hI.charged_sub hz) hz'
      rw [sum_union hdisj]
      have h1 : st.s * (p.θ + 1) ≤ ∑ x ∈ st.charged, G1.degree x := hI1.account
      have h2 : p.θ < ∑ x ∈ st.parked ∪ new, G1.degree x := hconc
      rw [add_mul, one_mul]
      omega
    · intro L' hL'
      have hL'1 : st1.IsCompletion L' := by
        refine ⟨hL'.1, ?_, ?_, hL'.2.2.2⟩
        · intro z hz
          rw [hL'.2.1 z (hcommsub z hz)]
          exact hL.2.1 z hz
        · intro h hh
          rw [hL'.2.1 h (hparksub h hh)]
          exact hL.2.2.1 h hh
      exact hcomp1 L' hL'1

/-- One full step of the adversary on a comparison `(x, y)` with `x ≠ y`. -/
theorem step (hLabel : Fintype.card Label = p.n) (hI : st.Inv) (hload : st.load ≤ p.θ)
    (hfin : st.s + 1 < p.m / 2) (q : ℕ) (hq : ∑ u, st.G.degree u ≤ 2 * q)
    (x y : Label) (hxy : x ≠ y) :
    ∃ ans st', StepSpec st st' q x y ans := by
  by_cases hb : x ∈ st.committed ∧ y ∈ st.committed
  · exact ⟨_, _, step_R1_both hI hload q hq x y hb.1 hb.2⟩
  by_cases hx : ∃ a, x ∈ st.committed ∧ st.posOf x = .spine a
  · obtain ⟨a, hxc, ha⟩ := hx
    exact ⟨_, _, step_R1_first hI hload q hq x y hxc a ha (fun hy => hb ⟨hxc, hy⟩)⟩
  by_cases hy : ∃ a, y ∈ st.committed ∧ st.posOf y = .spine a
  · obtain ⟨a, hyc, ha⟩ := hy
    exact ⟨_, _, step_R1_second hI hload q hq x y (fun hx' => hb ⟨hx', hyc⟩) hyc a ha⟩
  push Not at hx hy
  obtain ⟨st', h⟩ := step_R2 hLabel hI hload hfin q hq x y hxy hb
    (fun a hxc => hx a hxc) (fun a hyc => hy a hyc)
  exact ⟨_, st', h⟩

end AdvState

end

end TreeLowerBound
