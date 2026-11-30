import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TreeLowerBound.Tree

/-!
# Section 3: Packing Graphs into Trees

Formalizes:
* Definition 6: Packings of a graph `G` into a position set `X` with a comparability relation
* Lemma 7: Sauer–Spencer packing lemma with fixed vertices
* Fact 8: Greedy independent set lower bound
* Lemma 9: Packing lemma into `D_s`
-/

namespace TreeLowerBound

open Finset SimpleGraph

/-- Definition 6: A packing of `G` into a finite position set `X` (with comparability `comp`)
is a bijection `π : V → X` mapping adjacent vertices in `G` to incomparable positions. -/
structure IsPacking {V X : Type*} (G : SimpleGraph V) (comp : X → X → Prop) (π : V → X) : Prop where
  bijective : Function.Bijective π
  no_conflict : ∀ ⦃u v : V⦄, G.Adj u v → ¬ comp (π u) (π v)

/-- Lemma 7 (Sauer–Spencer, with fixed vertices):
Given a position set `X` where each position is comparable with at most `Δ` others,
a graph `G` on `V` (`|V| = |X|`), a subset `F ⊆ V` already mapped injectively and
conflict-free into `X`, and `H' ⊆ F` capturing high-degree fixed vertices, if
`|V \ F| > (2 * Δ + 2) * a + Λ + 1`, then the partial placement extends to a full packing. -/
theorem sauer_spencer_fixed
    {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (comp : X → X → Prop) [DecidableRel comp]
    (h_symm : ∀ x y, comp x y → comp y x)
    (h_card : Fintype.card V = Fintype.card X)
    (Δ a Λ : ℕ)
    (h_comp_deg : ∀ x : X, (Finset.univ.filter (fun y => y ≠ x ∧ comp x y)).card ≤ Δ)
    (F H' : Finset V)
    (hH'_sub : H' ⊆ F)
    (h_deg_out : ∀ v : V, v ∉ H' → G.degree v ≤ a)
    (h_deg_H' : ∑ h ∈ H', G.degree h ≤ Λ)
    (h_unfixed : (2 * Δ + 2) * a + Λ + 1 < (Finset.univ \ F).card)
    (f₀ : V → X)
    (hf₀_inj : Set.InjOn f₀ (F : Set V))
    (hf₀_no_conflict : ∀ u ∈ F, ∀ v ∈ F, G.Adj u v → ¬ comp (f₀ u) (f₀ v)) :
    ∃ π : V → X, IsPacking G comp π ∧ ∀ v ∈ F, π v = f₀ v := by
  classical
  -- An initial bijection extending `f₀`.
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset X))
    (by rw [card_univ]; exact h_card) (s := F) (f := f₀) (subset_univ _) hf₀_inj
  let e : V ≃ X := g.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x))
  have he : ∀ v ∈ F, e v = f₀ v := fun v hv => hg v hv
  -- Candidates and conflicts.
  let Cand : Finset (V → X) :=
    (univ : Finset (V → X)).filter (fun π => Function.Bijective π ∧ ∀ v ∈ F, π v = f₀ v)
  let conf : (V → X) → Finset (V × V) := fun π =>
    (univ : Finset (V × V)).filter (fun q => G.Adj q.1 q.2 ∧ comp (π q.1) (π q.2))
  have heC : (⇑e) ∈ Cand := by
    simp only [Cand, mem_filter, mem_univ, true_and]
    exact ⟨e.bijective, he⟩
  obtain ⟨π, hπC, hmin⟩ := Cand.exists_min_image (fun π => (conf π).card) ⟨_, heC⟩
  simp only [Cand, mem_filter, mem_univ, true_and] at hπC
  obtain ⟨hπbij, hπF⟩ := hπC
  have hπinj := hπbij.1
  -- Key claim: no unfixed vertex is in a conflict.
  have key : ∀ x y, x ∉ F → G.Adj x y → comp (π x) (π y) → False := by
    intro x y hxF hxy hcomp
    have hxH : x ∉ H' := fun h => hxF (hH'_sub h)
    have hdx : G.degree x ≤ a := h_deg_out x hxH
    let A : Finset V := insert x (G.neighborFinset x)
    let B : Finset V := (G.neighborFinset x).biUnion
      (fun w => univ.filter (fun z => z ≠ w ∧ comp (π z) (π w)))
    let W : Finset V := univ.filter (fun w => w ≠ x ∧ comp (π x) (π w))
    let C : Finset V := W.biUnion (fun w => G.neighborFinset w)
    -- cardinality bounds
    have hA : A.card ≤ 1 + a := by
      refine (card_insert_le _ _).trans ?_
      rw [card_neighborFinset_eq_degree]; omega
    have hfilt : ∀ w, (univ.filter (fun z => z ≠ w ∧ comp (π z) (π w))).card ≤ Δ := by
      intro w
      refine le_trans ?_ (h_comp_deg (π w))
      refine card_le_card_of_injOn π ?_ hπinj.injOn
      intro z hz
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
      exact ⟨fun h => hz.1 (hπinj h), h_symm _ _ hz.2⟩
    have hB : B.card ≤ a * Δ := by
      refine (card_biUnion_le).trans ?_
      calc ∑ w ∈ G.neighborFinset x, (univ.filter (fun z => z ≠ w ∧ comp (π z) (π w))).card
          ≤ ∑ w ∈ G.neighborFinset x, Δ := sum_le_sum (fun w _ => hfilt w)
        _ = G.degree x * Δ := by rw [sum_const, card_neighborFinset_eq_degree, smul_eq_mul]
        _ ≤ a * Δ := Nat.mul_le_mul_right _ hdx
    have hW : W.card ≤ Δ := by
      refine le_trans ?_ (h_comp_deg (π x))
      refine card_le_card_of_injOn π ?_ hπinj.injOn
      intro z hz
      simp only [W, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
      exact ⟨fun h => hz.1 (hπinj h), hz.2⟩
    have hC : C.card ≤ Δ * a + Λ := by
      refine (card_biUnion_le).trans ?_
      simp only [card_neighborFinset_eq_degree]
      rw [← sum_filter_add_sum_filter_not W (fun w => w ∈ H')]
      have h1 : ∑ w ∈ W.filter (fun w => w ∈ H'), G.degree w ≤ Λ := by
        refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)) h_deg_H'
        intro w hw; exact (mem_filter.1 hw).2
      have h2 : ∑ w ∈ W.filter (fun w => w ∉ H'), G.degree w ≤ Δ * a := by
        calc ∑ w ∈ W.filter (fun w => w ∉ H'), G.degree w
            ≤ ∑ w ∈ W.filter (fun w => w ∉ H'), a :=
              sum_le_sum (fun w hw => h_deg_out w (mem_filter.1 hw).2)
          _ = (W.filter (fun w => w ∉ H')).card * a := by rw [sum_const, smul_eq_mul]
          _ ≤ Δ * a := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hW)
      omega
    -- find a good `z`
    obtain ⟨z, hzF, hzbad⟩ : ∃ z ∈ (univ \ F), z ∉ A ∪ B ∪ C := by
      by_contra hcon
      simp only [not_exists, not_and, not_not] at hcon
      have hsub : (univ \ F) ⊆ A ∪ B ∪ C := hcon
      have := card_le_card hsub
      have h3 := card_union_le (A ∪ B) C
      have h4 := card_union_le A B
      have : (2 * Δ + 2) * a + Λ + 1 = 1 + a + a * Δ + (Δ * a + Λ) + a := by ring
      omega
    simp only [mem_sdiff, mem_univ, true_and] at hzF
    simp only [mem_union, not_or] at hzbad
    obtain ⟨⟨hzA, hzB⟩, hzC⟩ := hzbad
    have hzx : z ≠ x := fun h => hzA (by simp [A, h])
    have hxz : ¬ G.Adj x z := fun h => hzA (by simp [A, h])
    have hzB' : ∀ w, G.Adj x w → ¬ comp (π z) (π w) := by
      intro w hw hc
      apply hzB
      simp only [B, mem_biUnion, mem_neighborFinset, mem_filter, mem_univ, true_and]
      exact ⟨w, hw, fun h => hxz (h ▸ hw), hc⟩
    have hzC' : ∀ w, G.Adj z w → ¬ comp (π x) (π w) := by
      intro w hw hc
      apply hzC
      simp only [C, W, mem_biUnion, mem_neighborFinset, mem_filter, mem_univ, true_and]
      refine ⟨w, ⟨?_, hc⟩, hw.symm⟩
      rintro rfl; exact hxz hw.symm
    -- the swapped placement
    let π' : V → X := π ∘ Equiv.swap x z
    have hπ'C : π' ∈ Cand := by
      simp only [Cand, mem_filter, mem_univ, true_and]
      refine ⟨hπbij.comp (Equiv.swap x z).bijective, ?_⟩
      intro v hv
      have hvx : v ≠ x := fun h => hxF (h ▸ hv)
      have hvz : v ≠ z := fun h => hzF (h ▸ hv)
      simp only [π', Function.comp, Equiv.swap_apply_of_ne_of_ne hvx hvz]
      exact hπF v hv
    have hend : ∀ u w, G.Adj u w → comp (π' u) (π' w) → u ≠ x ∧ u ≠ z := by
      intro u w huw hc
      constructor
      · rintro rfl
        have hwx : w ≠ u := fun h => G.irrefl (h ▸ huw)
        have hwz : w ≠ z := fun h => hxz (h ▸ huw)
        simp only [π', Function.comp, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hwx hwz] at hc
        exact hzB' w huw hc
      · rintro rfl
        have hwz : w ≠ u := fun h => G.irrefl (h ▸ huw)
        have hwx : w ≠ x := fun h => hxz (h ▸ huw.symm)
        simp only [π', Function.comp, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hwx hwz] at hc
        exact hzC' w huw hc
    have hsub : conf π' ⊂ conf π := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨(x, y), ?_, ?_⟩
        · simp [conf, hxy, hcomp]
        · simp only [conf, mem_filter, mem_univ, true_and, not_and]
          intro h hc
          exact (hend x y h hc).1 rfl
      · rintro ⟨u, w⟩ hq
        simp only [conf, mem_filter, mem_univ, true_and] at hq ⊢
        obtain ⟨huw, hc⟩ := hq
        obtain ⟨hux, huz⟩ := hend u w huw hc
        obtain ⟨hwx, hwz⟩ := hend w u huw.symm (h_symm _ _ hc)
        simp only [π', Function.comp, Equiv.swap_apply_of_ne_of_ne hux huz,
          Equiv.swap_apply_of_ne_of_ne hwx hwz] at hc
        exact ⟨huw, hc⟩
    have := hmin π' hπ'C
    have := card_lt_card hsub
    omega
  refine ⟨π, ⟨hπbij, ?_⟩, hπF⟩
  intro u w huw hc
  by_cases hu : u ∈ F
  · by_cases hw : w ∈ F
    · exact hf₀_no_conflict u hu w hw huw (by rw [← hπF u hu, ← hπF w hw]; exact hc)
    · exact key w u hw huw.symm (h_symm _ _ hc)
  · exact key u w hu huw hc

/-- Fact 8, `Finset` version: inside any `S` whose vertices all have degree `< δ`, there is an
independent set `I ⊆ S` with `|S| ≤ δ |I|`. -/
theorem exists_indepSet_subset
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) (S : Finset V) (hdeg : ∀ v ∈ S, G.degree v < δ) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ S.card ≤ δ * I.card := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, subset_refl _, by simp [SimpleGraph.IsIndepSet], by simp⟩
    · let S' := (S.erase x) \ G.neighborFinset x
      have hS'S : S' ⊆ S.erase x := sdiff_subset
      have hS' : S' ⊂ S := lt_of_le_of_lt hS'S (erase_ssubset hx)
      obtain ⟨I, hIS, hI, hc⟩ :=
        ih S' hS' (fun v hv => hdeg v (mem_of_mem_erase (hS'S hv)))
      have hxI : x ∉ I := fun h => by
        have := hS'S (hIS h); simp at this
      refine ⟨insert x I, insert_subset hx (hIS.trans hS'.subset), ?_, ?_⟩
      · rw [coe_insert, SimpleGraph.IsIndepSet, Set.pairwise_insert]
        refine ⟨hI, fun b hb _ => ?_⟩
        have hb' : b ∉ G.neighborFinset x := (mem_sdiff.1 (hIS hb)).2
        rw [mem_neighborFinset] at hb'
        exact ⟨hb', fun h => hb' h.symm⟩
      · rw [card_insert_of_notMem hxI]
        have h1 : S.erase x ⊆ S' ∪ G.neighborFinset x := by
          intro w hw
          by_cases h : w ∈ G.neighborFinset x
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.2 ⟨hw, h⟩)
        have h2 := card_le_card h1
        have h3 := card_union_le S' (G.neighborFinset x)
        have h4 := card_erase_add_one hx
        have h5 := hdeg x hx
        rw [card_neighborFinset_eq_degree] at h3
        nlinarith

/-- Fact 8: Every graph on `N` vertices with maximum degree `< δ` (`0 < δ`) has an
independent set of size at least `N / δ` (ceiling: `δ * |I| ≥ N`). -/
theorem fact8_independent_set
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) (hδ : 0 < δ)
    (hdeg : ∀ v : V, G.degree v < δ) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ Fintype.card V ≤ δ * I.card := by
  obtain ⟨I, -, hI, hc⟩ := exists_indepSet_subset G δ univ (fun v _ => hdeg v)
  exact ⟨I, hI, by simpa using hc⟩

/-! ### Auxiliary lemmas for the packing lemma -/

/-- If every fibre of `f` on `S` has at most `k` elements, then there is a labelling
`g : α → Fin k` making `x ↦ (f x, g x)` injective on `S`. -/
lemma exists_fiber_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (k : ℕ) (hk0 : 0 < k)
    (hk : ∀ b, (S.filter (fun x => f x = b)).card ≤ k) :
    ∃ g : α → Fin k, ∀ x ∈ S, ∀ y ∈ S, f x = f y → g x = g y → x = y := by
  let G' : (b : β) → {x // x ∈ S.filter (fun x => f x = b)} → Fin k :=
    fun b x => Fin.castLE (hk b) ((S.filter (fun x => f x = b)).equivFin x)
  have hG' : ∀ b, Function.Injective (G' b) := fun b x y h =>
    (Finset.equivFin _).injective (Fin.castLE_injective _ h)
  let g : α → Fin k := fun x =>
    if hx : x ∈ S then G' (f x) ⟨x, by simp [hx]⟩ else ⟨0, hk0⟩
  refine ⟨g, ?_⟩
  intro x hx y hy hxy hg
  have key : ∀ z (hz : z ∈ S) b (hb : f z = b), g z = G' b ⟨z, by simp [hz, hb]⟩ := by
    intro z hz b hb; subst hb; simp [g, hz]
  rw [key x hx (f x) rfl, key y hy (f x) hxy.symm] at hg
  have := hG' _ hg
  simpa using this

lemma degree_comap_subtype_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (u : {x // x ∈ R}) :
    (G.comap (Subtype.val : {x // x ∈ R} → V)).degree u ≤ G.degree u.val := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro w hw
  simp only [coe_neighborFinset, mem_neighborSet, comap_adj] at hw ⊢
  exact hw

lemma arith_R_card (m s t : ℕ) (ht : m = s + t) (ht1 : 1 ≤ t) :
    t * m - 1 - (m - (s + 1)) = t * (m - 1) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e1 : m - (s + 1) = t' := by omega
  rw [e1, hk, Nat.add_sub_cancel]
  have : (t' + 1) * (k + 1) = (t' + 1) * k + t' + 1 := by ring
  omega

lemma arith_unfixed (δ t f : ℕ) (hδ : 2 ≤ δ) (ht : 16 * δ + 1 ≤ t)
    (hf : f ≤ 4 * δ + δ + 32 * δ * δ) :
    (2 * (32 * δ - 2) + 2) * (δ - 1) + 4 * δ ^ 2 + 1 < t * (32 * δ - 1) - f := by
  obtain ⟨d, rfl⟩ : ∃ d, δ = d + 2 := ⟨δ - 2, by omega⟩
  have e1 : 2 * (32 * (d + 2) - 2) + 2 = 64 * d + 126 := by omega
  have e2 : (d + 2) - 1 = d + 1 := by omega
  have e3 : 32 * (d + 2) - 1 = 32 * d + 63 := by omega
  rw [e1, e2, e3]
  have h1 : (16 * (d + 2) + 1) * (32 * d + 63) ≤ t * (32 * d + 63) := Nat.mul_le_mul_right _ ht
  have h3 : (16 * (d + 2) + 1) * (32 * d + 63) =
      (4 * (d + 2) + (d + 2) + 32 * (d + 2) * (d + 2)) + (480 * d ^ 2 + 1931 * d + 1941) := by
    ring
  have h4 : (64 * d + 126) * (d + 1) + 4 * (d + 2) ^ 2 + 1 = 68 * d ^ 2 + 206 * d + 143 := by ring
  rw [h4]
  have h5 : 68 * d ^ 2 + 206 * d + 143 < 480 * d ^ 2 + 1931 * d + 1941 := by nlinarith
  omega

namespace Params

lemma m_eq (p : Params) : p.m = 32 * p.δ := p.thirty_two_mul_δ.symm

lemma m_div_two (p : Params) : p.m / 2 = 16 * p.δ := by rw [m_eq]; omega

lemma m_div_eight (p : Params) : p.m / 8 = 4 * p.δ := by rw [m_eq]; omega

lemma m_sq_div (p : Params) : p.m ^ 2 / 256 = 4 * p.δ ^ 2 := by
  rw [m_eq]
  rw [show (32 * p.δ) ^ 2 = 4 * p.δ ^ 2 * 256 by ring]
  exact Nat.mul_div_cancel _ (by norm_num)

end Params

set_option maxHeartbeats 4000000 in
/-- Lemma 9 (Packing lemma into `D_s`):
For `0 ≤ s < m / 2`, any graph `G` on `V` (`|V| = |D_s|`) with high-degree set `H`
(`|H| ≤ m / 8`, `∑_{h ∈ H} deg(h) ≤ m^2 / 256`) and remaining degrees `< δ` packs into `D_s`
such that any chosen `v ∉ H` maps to `r_{s+1}` and `H` maps into leaf slots of `T_s`. -/
theorem packing_lemma
    (p : Params) (s : ℕ) (hs : s < p.m / 2)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h_card : Fintype.card V = (openPart p s).card)
    (H : Finset V)
    (hH_card : H.card ≤ p.m / 8)
    (hH_deg : ∑ h ∈ H, G.degree h ≤ p.m ^ 2 / 256)
    (h_light : ∀ u : V, u ∉ H → G.degree u < p.δ)
    (v : V) (hv : v ∉ H) :
    ∃ π : V → {x : TreeVertex p // x ∈ openPart p s},
      IsPacking G (fun x y => x.val.Comparable y.val) π ∧
      (π v).val = .spine ⟨s + 1, by have := p.hm_ge; omega⟩ ∧
      ∀ h ∈ H, ∃ idx : Fin (p.m / 2),
        (π h).val = .side ⟨s, by have := p.hm_ge; omega⟩ (.leafSlot idx) := by
  classical
  -- Numerical setup.
  have hm := p.hm_ge
  have hm32 := p.m_eq
  have hδ2 := p.δ_ge
  have hm2 := p.m_div_two
  have hm8 := p.m_div_eight
  have hmsq := p.m_sq_div
  rw [hm8] at hH_card
  rw [hmsq] at hH_deg
  have hs' : s < 16 * p.δ := by omega
  obtain ⟨hD, hD2⟩ := card_openPart p s hs
  -- `t = m - s` is the number of sides in `D_s`.
  obtain ⟨t, ht⟩ : ∃ t, p.m = s + t := ⟨p.m - s, by omega⟩
  have ht16 : 16 * p.δ + 1 ≤ t := by omega
  have hcardV : Fintype.card V = t * p.m - 1 := by
    rw [h_card, hD]; congr 1; congr 1; omega
  /- Step 1: the spine. -/
  let Y : Finset V := G.neighborFinset v
  have hY : Y.card < p.δ := by
    rw [card_neighborFinset_eq_degree]; exact h_light v hv
  have hvY : v ∉ Y := by simp [Y]
  let P' : Finset V := univ \ insert v (H ∪ Y)
  have hP'card : Fintype.card V ≤ P'.card + (1 + H.card + Y.card) := by
    have h1 : P'.card = Fintype.card V - (insert v (H ∪ Y)).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have h2 : (insert v (H ∪ Y)).card ≤ 1 + H.card + Y.card := by
      refine (card_insert_le _ _).trans ?_
      have := card_union_le H Y
      omega
    have h3 : (insert v (H ∪ Y)).card ≤ Fintype.card V := card_le_univ _
    omega
  obtain ⟨I, hIP', hI, hIcard⟩ := exists_indepSet_subset G p.δ P' (fun u hu => by
    apply h_light
    intro h
    simp only [P', mem_sdiff, mem_univ, mem_insert, mem_union, true_and, not_or] at hu
    exact hu.2.1 h)
  -- the spine indices other than `s + 1`
  let J : Finset (Fin p.m) := univ.filter (fun j => s + 2 ≤ j.val)
  have hJcard : J.card = p.m - (s + 2) := card_fin_filter_ge _ _
  have hIbig : J.card ≤ I.card := by
    rw [hJcard]
    by_contra hcon
    push Not at hcon
    have h1 : p.δ * I.card ≤ p.δ * (p.m - (s + 2)) := Nat.mul_le_mul_left _ hcon.le
    have h2 : p.δ * (p.m - (s + 2)) ≤ p.δ * (32 * p.δ) := Nat.mul_le_mul_left _ (by omega)
    have h3 : 16 * p.δ * p.m ≤ t * p.m := Nat.mul_le_mul_right _ (by omega)
    have h4 : (t * p.m - 1) ≤ P'.card + (1 + 4 * p.δ + p.δ) := by omega
    rw [hm32] at h3 h4
    have hQ : t * (32 * p.δ) ≤ p.δ * I.card + 2 + 5 * p.δ := by omega
    have h3' : 512 * (p.δ * p.δ) ≤ t * (32 * p.δ) := by nlinarith
    have h12 : p.δ * I.card ≤ 32 * (p.δ * p.δ) := by nlinarith
    nlinarith
  obtain ⟨I₀, hI₀I, hI₀card⟩ := exists_subset_card_eq hIbig
  have eJ : {x // x ∈ J} ≃ {x // x ∈ I₀} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hI₀card])
  have hI₀P' : ∀ u ∈ I₀, u ∈ P' := fun u hu => hIP' (hI₀I hu)
  have hI₀v : v ∉ I₀ := fun h => by have := hI₀P' v h; simp [P'] at this
  have hI₀H : ∀ u ∈ I₀, u ∉ H := fun u hu h => by have := hI₀P' u hu; simp [P', h] at this
  have hI₀Y : ∀ u ∈ I₀, u ∉ Y := fun u hu h => by have := hI₀P' u hu; simp [P', h] at this
  have hI₀ind : ∀ u ∈ I₀, ∀ w ∈ I₀, ¬ G.Adj u w := by
    intro u hu w hw huw
    have hne : u ≠ w := fun h => G.irrefl (h ▸ huw)
    exact hI (hI₀I hu) (hI₀I hw) hne huw
  -- spine index of a label
  let idx : V → ℕ := fun u => if hu : u ∈ I₀ then ((eJ.symm ⟨u, hu⟩ : {x // x ∈ J}) : Fin p.m).val
    else s + 1
  have hidx_I₀ : ∀ u ∈ I₀, s + 2 ≤ idx u := by
    intro u hu
    simp only [idx, hu, dite_true]
    exact (mem_filter.1 (eJ.symm ⟨u, hu⟩).2).2
  have hidx_v : idx v = s + 1 := by simp [idx, hI₀v]
  have hidx_lt : ∀ u, idx u < p.m := by
    intro u
    by_cases hu : u ∈ I₀
    · simp only [idx, hu, dite_true]; exact Fin.isLt _
    · simp only [idx, hu, dite_false]; omega
  have hidx_inj : ∀ u ∈ I₀, ∀ w ∈ I₀, idx u = idx w → u = w := by
    intro u hu w hw h
    simp only [idx, hu, hw, dite_true] at h
    have := eJ.symm.injective (Subtype.ext (Fin.ext h))
    simpa using this
  -- the set of spine labels
  let S : Finset V := insert v I₀
  have hS_card : S.card = p.m - (s + 1) := by
    rw [card_insert_of_notMem hI₀v, hI₀card, hJcard]; omega
  let R : Finset V := univ \ S
  have hR_card : R.card = t * (p.m - 1) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hcardV, hS_card]
    exact arith_R_card p.m s t ht (by omega)
  have hmemR : ∀ u, u ∈ R ↔ u ≠ v ∧ u ∉ I₀ := by
    intro u; simp [R, S]
  have hHR : ∀ u ∈ H, u ∈ R := by
    intro u hu; rw [hmemR]
    exact ⟨fun h => hv (h ▸ hu), fun h => hI₀H u h hu⟩
  have hYR : ∀ u ∈ Y, u ∈ R := by
    intro u hu; rw [hmemR]
    exact ⟨fun h => hvY (h ▸ hu), fun h => hI₀Y u h hu⟩
  /- Step 2: pinning. -/
  let Z : Finset V := (R \ (H ∪ Y)).filter (fun u => ∃ w ∈ I₀, G.Adj u w)
  let aMin : V → ℕ := fun u =>
    if h : (I₀.filter (G.Adj u)).Nonempty then (I₀.filter (G.Adj u)).inf' h idx else s + 2
  have haMin_ge : ∀ u, s + 2 ≤ aMin u := by
    intro u
    by_cases h : (I₀.filter (G.Adj u)).Nonempty
    · simp only [aMin, h, dite_true]
      rw [Finset.le_inf'_iff]
      intro w hw; exact hidx_I₀ w (mem_filter.1 hw).1
    · simp [aMin, h]
  have haMin_le : ∀ u, ∀ w ∈ I₀, G.Adj u w → aMin u ≤ idx w := by
    intro u w hw huw
    have h : (I₀.filter (G.Adj u)).Nonempty := ⟨w, mem_filter.2 ⟨hw, huw⟩⟩
    simp only [aMin, h, dite_true]
    exact Finset.inf'_le _ (mem_filter.2 ⟨hw, huw⟩)
  have haMin_eq : ∀ u ∈ Z, ∃ w ∈ I₀, G.Adj u w ∧ idx w = aMin u := by
    intro u hu
    simp only [Z, mem_filter] at hu
    obtain ⟨w₀, hw₀, huw₀⟩ := hu.2
    have h : (I₀.filter (G.Adj u)).Nonempty := ⟨w₀, mem_filter.2 ⟨hw₀, huw₀⟩⟩
    obtain ⟨w, hw, hweq⟩ := Finset.exists_mem_eq_inf' h idx
    refine ⟨w, (mem_filter.1 hw).1, (mem_filter.1 hw).2, ?_⟩
    simp only [aMin, h, dite_true]; exact hweq.symm
  have haMin_lt : ∀ u ∈ Z, aMin u < p.m := by
    intro u hu
    obtain ⟨w, -, -, hw⟩ := haMin_eq u hu
    rw [← hw]; exact hidx_lt w
  -- target side of a pinned label
  let tgt : V → ℕ := fun u => if u ∈ Z then aMin u - 1 else s
  have htgt_ge : ∀ u, s ≤ tgt u := by
    intro u; by_cases h : u ∈ Z
    · simp only [tgt, h, ite_true]; have := haMin_ge u; omega
    · simp [tgt, h]
  have htgt_lt : ∀ u, tgt u < p.m := by
    intro u; by_cases h : u ∈ Z
    · simp only [tgt, h, ite_true]; have := haMin_lt u h; omega
    · simp only [tgt, h, ite_false]; omega
  have htgt_Z : ∀ u ∈ Z, s + 1 ≤ tgt u := by
    intro u h; simp only [tgt, h, ite_true]; have := haMin_ge u; omega
  have htgt_nZ : ∀ u, u ∉ Z → tgt u = s := by
    intro u h; simp [tgt, h]
  -- the pinned labels
  let F₀ : Finset V := H ∪ Y ∪ Z
  have hF₀R : ∀ u ∈ F₀, u ∈ R := by
    intro u hu
    simp only [F₀, mem_union] at hu
    rcases hu with (hu | hu) | hu
    · exact hHR u hu
    · exact hYR u hu
    · simp only [Z, mem_filter, mem_sdiff] at hu; exact hu.1.1
  have hZ_card : Z.card ≤ p.m * p.δ := by
    have hsub : Z ⊆ I₀.biUnion (fun w => G.neighborFinset w) := by
      intro u hu
      simp only [Z, mem_filter] at hu
      obtain ⟨w, hw, huw⟩ := hu.2
      exact mem_biUnion.2 ⟨w, hw, (mem_neighborFinset _ _ _).2 huw.symm⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ w ∈ I₀, (G.neighborFinset w).card ≤ ∑ w ∈ I₀, p.δ := by
          refine sum_le_sum (fun w hw => ?_)
          rw [card_neighborFinset_eq_degree]; exact (h_light w (hI₀H w hw)).le
      _ = I₀.card * p.δ := by rw [sum_const, smul_eq_mul]
      _ ≤ p.m * p.δ := Nat.mul_le_mul_right _ (by rw [hI₀card, hJcard]; omega)
  have hF₀_card : F₀.card ≤ 4 * p.δ + p.δ + p.m * p.δ := by
    show (H ∪ Y ∪ Z).card ≤ _
    have h1 := card_union_le (H ∪ Y) Z
    have h2 := card_union_le H Y
    omega
  -- fibres of `tgt` on `F₀` are small
  have hfib : ∀ b, (F₀.filter (fun x => tgt x = b)).card ≤ p.m / 2 := by
    intro b
    by_cases hb : b = s
    · subst hb
      have hsub : F₀.filter (fun x => tgt x = b) ⊆ H ∪ Y := by
        intro u hu
        simp only [mem_filter, F₀, mem_union] at hu
        obtain ⟨(hu | hu) | hu, htu⟩ := hu
        · exact mem_union_left _ hu
        · exact mem_union_right _ hu
        · have := htgt_Z u hu; omega
      have := card_le_card hsub
      have := card_union_le H Y
      omega
    · have hsub : F₀.filter (fun x => tgt x = b) ⊆
          (I₀.filter (fun w => idx w = b + 1)).biUnion (fun w => G.neighborFinset w) := by
        intro u hu
        simp only [mem_filter] at hu
        obtain ⟨hu, htu⟩ := hu
        have huZ : u ∈ Z := by
          by_contra h; exact hb (htu ▸ htgt_nZ u h)
        obtain ⟨w, hw, huw, hidw⟩ := haMin_eq u huZ
        have : aMin u = b + 1 := by
          have := haMin_ge u
          simp only [tgt, huZ, ite_true] at htu; omega
        exact mem_biUnion.2 ⟨w, mem_filter.2 ⟨hw, by omega⟩,
          (mem_neighborFinset _ _ _).2 huw.symm⟩
      have hle1 : (I₀.filter (fun w => idx w = b + 1)).card ≤ 1 := by
        rw [card_le_one]
        intro w₁ h₁ w₂ h₂
        simp only [mem_filter] at h₁ h₂
        exact hidx_inj w₁ h₁.1 w₂ h₂.1 (h₁.2.trans h₂.2.symm)
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      calc ∑ w ∈ I₀.filter (fun w => idx w = b + 1), (G.neighborFinset w).card
          ≤ ∑ w ∈ I₀.filter (fun w => idx w = b + 1), p.δ := by
            refine sum_le_sum (fun w hw => ?_)
            rw [card_neighborFinset_eq_degree]
            exact (h_light w (hI₀H w (mem_filter.1 hw).1)).le
        _ = (I₀.filter (fun w => idx w = b + 1)).card * p.δ := by rw [sum_const, smul_eq_mul]
        _ ≤ 1 * p.δ := Nat.mul_le_mul_right _ hle1
        _ ≤ p.m / 2 := by omega
  obtain ⟨g, hg⟩ := exists_fiber_injective F₀ tgt (p.m / 2) (by omega) hfib
  let pinPos : V → TreeVertex p := fun u =>
    .side ⟨tgt u, htgt_lt u⟩ (.leafSlot (g u))
  have hpin_mem : ∀ u, pinPos u ∈ openSides p s := fun u => by
    simp only [pinPos, side_mem_openSides]; exact htgt_ge u
  /- Step 3: the sides, via Lemma 7. -/
  let G' : SimpleGraph {x // x ∈ R} := G.comap Subtype.val
  let F' : Finset {x // x ∈ R} := F₀.subtype (· ∈ R)
  let H' : Finset {x // x ∈ R} := H.subtype (· ∈ R)
  let f₀ : {x // x ∈ R} → {x : TreeVertex p // x ∈ openSides p s} := fun u => ⟨pinPos u.val, hpin_mem u.val⟩
  have hcardRX : Fintype.card {x // x ∈ R} = Fintype.card {x : TreeVertex p // x ∈ openSides p s} := by
    simp only [Fintype.card_coe, hR_card, card_openSides, ht]
    congr 1; omega
  have hF'card : F'.card ≤ F₀.card := by
    show (F₀.subtype (· ∈ R)).card ≤ _
    rw [card_subtype]; exact card_filter_le _ _
  have hunfixed : (2 * (p.m - 2) + 2) * (p.δ - 1) + 4 * p.δ ^ 2 + 1 <
      (univ \ F').card := by
    have hRcard : Fintype.card {x // x ∈ R} = t * (p.m - 1) := by
      simp only [Fintype.card_coe, hR_card]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hRcard]
    have hf : F'.card ≤ 4 * p.δ + p.δ + 32 * p.δ * p.δ := by
      refine (hF'card.trans hF₀_card).trans (le_of_eq ?_)
      rw [hm32]
    rw [hm32]
    exact arith_unfixed p.δ t F'.card hδ2 ht16 hf
  obtain ⟨σ, hσ, hσF⟩ := sauer_spencer_fixed  G'
    (fun x y => x.val.Comparable y.val)
    (fun x y h => TreeVertex.comparable_symm h)
    hcardRX (p.m - 2) (p.δ - 1) (4 * p.δ ^ 2)
    (fun x => openSides_comparability_bound p s x)
    F' H'
    (by intro u hu; simp only [H', F', mem_subtype, F₀, mem_union] at hu ⊢; exact Or.inl (Or.inl hu))
    (by
      intro u hu
      have hu' : u.val ∉ H := by simpa [H'] using hu
      exact Nat.le_sub_one_of_lt
        (lt_of_le_of_lt (degree_comap_subtype_le G R u) (h_light _ hu')))
    (by
      calc ∑ h ∈ H', G'.degree h ≤ ∑ h ∈ H', G.degree h.val :=
            sum_le_sum (fun h _ => degree_comap_subtype_le G R h)
        _ = ∑ h ∈ H'.map (Function.Embedding.subtype _), G.degree h := by rw [sum_map]; rfl
        _ ≤ ∑ h ∈ H, G.degree h := by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
            simp only [H', subtype_map]; exact filter_subset _ _
        _ ≤ 4 * p.δ ^ 2 := hH_deg)
    (by simpa using hunfixed)
    f₀
    (by
      intro x hx y hy hxy
      simp only [F', mem_coe, mem_subtype] at hx hy
      simp only [f₀, pinPos, Subtype.mk.injEq, TreeVertex.side.injEq, Fin.mk.injEq,
        CentipedePos.leafSlot.injEq] at hxy
      exact Subtype.ext (hg _ hx _ hy hxy.1 hxy.2))
    (by
      intro u _ w _ _
      exact TreeVertex.not_comparable_leafSlot _ _ _ _)
  /- Assemble the packing. -/
  let spinePos : V → TreeVertex p := fun u => .spine ⟨idx u, hidx_lt u⟩
  have hspine_mem : ∀ u, spinePos u ∈ openPart p s := by
    intro u
    simp only [spinePos, spine_mem_openPart]
    by_cases hu : u ∈ I₀
    · have := hidx_I₀ u hu; omega
    · simp [idx, hu]
  let π : V → {x : TreeVertex p // x ∈ openPart p s} := fun u =>
    if hu : u ∈ R then ⟨(σ ⟨u, hu⟩).val, by
        have := (σ ⟨u, hu⟩).2
        simp only [openPart, openSides] at this ⊢
        exact mem_union_right _ this⟩
    else ⟨spinePos u, hspine_mem u⟩
  have hπR : ∀ u (hu : u ∈ R), (π u).val = (σ ⟨u, hu⟩).val := by
    intro u hu; simp [π, hu]
  have hπS : ∀ u, u ∉ R → (π u).val = spinePos u := by
    intro u hu; simp [π, hu]
  have hσside : ∀ u, ∃ j c, (σ u).val = .side j c := by
    intro u
    obtain ⟨x, hx⟩ := σ u
    cases x with
    | spine a => simp at hx
    | side j c => exact ⟨j, c, rfl⟩
  have hσpin : ∀ u (hu : u ∈ R), u ∈ F₀ → (σ ⟨u, hu⟩).val = pinPos u := by
    intro u hu huF
    exact congrArg Subtype.val (hσF ⟨u, hu⟩ (mem_subtype.2 huF))
  have hnotR : ∀ u, u ∉ R ↔ u = v ∨ u ∈ I₀ := by
    intro u; rw [hmemR, not_and_or, Ne, not_not, not_not]
  refine ⟨π, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- bijectivity
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [Fintype.card_coe, h_card]⟩
    intro u w huw
    have huw' := congrArg Subtype.val huw
    by_cases hu : u ∈ R <;> by_cases hw : w ∈ R
    · rw [hπR u hu, hπR w hw] at huw'
      have := hσ.bijective.1 (Subtype.ext huw')
      simpa using this
    · rw [hπR u hu, hπS w hw] at huw'
      obtain ⟨j, c, hjc⟩ := hσside ⟨u, hu⟩
      rw [hjc] at huw'; simp [spinePos] at huw'
    · rw [hπS u hu, hπR w hw] at huw'
      obtain ⟨j, c, hjc⟩ := hσside ⟨w, hw⟩
      rw [hjc] at huw'; simp [spinePos] at huw'
    · rw [hπS u hu, hπS w hw] at huw'
      simp only [spinePos, TreeVertex.spine.injEq, Fin.mk.injEq] at huw'
      rw [hnotR] at hu hw
      rcases hu with rfl | hu <;> rcases hw with rfl | hw
      · rfl
      · have := hidx_I₀ w hw; omega
      · have := hidx_I₀ u hu; omega
      · exact hidx_inj u hu w hw huw'
  · -- no conflicts
    -- edges from a spine label to a side label
    have hcross : ∀ u w, u ∉ R → w ∈ R → G.Adj u w →
        ¬ (π u).val.Comparable (π w).val := by
      intro u w hu hw huw
      rw [hπS u hu, hπR w hw]
      have hwF : w ∈ F₀ ∧ tgt w < idx u := by
        rw [hnotR] at hu
        rcases hu with huv | hu
        · have hwY : w ∈ Y := (mem_neighborFinset _ _ _).2 (huv ▸ huw)
          refine ⟨mem_union_left _ (mem_union_right _ hwY), ?_⟩
          have hwZ : w ∉ Z := fun h => (mem_sdiff.1 (mem_filter.1 h).1).2 (mem_union_right _ hwY)
          rw [htgt_nZ w hwZ, huv, hidx_v]; omega
        · by_cases hwHY : w ∈ H ∪ Y
          · refine ⟨mem_union_left _ hwHY, ?_⟩
            have hwZ : w ∉ Z := fun h => (mem_sdiff.1 (mem_filter.1 h).1).2 hwHY
            rw [htgt_nZ w hwZ]; have := hidx_I₀ u hu; omega
          · have hwZ : w ∈ Z := by
              simp only [Z, mem_filter, mem_sdiff]
              exact ⟨⟨hw, hwHY⟩, u, hu, huw.symm⟩
            refine ⟨mem_union_right _ hwZ, ?_⟩
            simp only [tgt, hwZ, ite_true]
            have := haMin_le w u hu huw.symm
            have := haMin_ge w
            omega
      rw [hσpin w hw hwF.1]
      simp only [spinePos, pinPos, TreeVertex.comparable_spine_side, not_le]
      exact hwF.2
    intro u w huw
    by_cases hu : u ∈ R <;> by_cases hw : w ∈ R
    · rw [hπR u hu, hπR w hw]
      exact hσ.no_conflict (u := ⟨u, hu⟩) (v := ⟨w, hw⟩) huw
    · intro hc
      exact hcross w u hw hu huw.symm (TreeVertex.comparable_symm hc)
    · exact hcross u w hu hw huw
    · exfalso
      rw [hnotR] at hu hw
      rcases hu with huv | hu <;> rcases hw with hwv | hw
      · exact G.irrefl (huv ▸ hwv ▸ huw)
      · exact hI₀Y w hw ((mem_neighborFinset _ _ _).2 (huv ▸ huw))
      · exact hI₀Y u hu ((mem_neighborFinset _ _ _).2 (hwv ▸ huw.symm))
      · exact hI₀ind u hu w hw huw
  · -- `v` sits at `r_{s+1}`
    have hvR : v ∉ R := by rw [hmemR]; exact fun h => h.1 rfl
    rw [hπS v hvR]
    simp [spinePos, hidx_v]
  · -- parked labels sit on leaf slots of `T_s`
    intro h hh
    have hhR := hHR h hh
    have hhF : h ∈ F₀ := mem_union_left _ (mem_union_left _ hh)
    have hhZ : h ∉ Z := fun h' => (mem_sdiff.1 (mem_filter.1 h').1).2 (mem_union_left _ hh)
    refine ⟨g h, ?_⟩
    rw [hπR h hhR, hσpin h hhR hhF]
    simp only [pinPos, TreeVertex.side.injEq, Fin.mk.injEq, and_true]
    exact htgt_nZ h hhZ

end TreeLowerBound
