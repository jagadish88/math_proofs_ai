import TreeLowerBound.Adversary

/-!
# Section 5: Deterministic Comparison Algorithms and Theorem 1

Formalizes:
* Deterministic comparison decision trees on `Label`
* Theorem 1: Every deterministic algorithm that uniquely identifies every hidden labelling
  of `C` makes strictly more than `n^{3/2} / 2^{12}` comparisons in the worst case.
-/

namespace TreeLowerBound

open Finset SimpleGraph Classical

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
noncomputable def run {p : Params} {Label : Type*}
    (alg : DetAlgorithm p Label) (L : Label → TreeVertex p) : Label → TreeVertex p :=
  match alg with
  | .done guess => guess
  | .query x y _ next => run (next (evalQuery L x y)) L

/-- `alg` correctly learns every hidden labelling of `C` (bijection `Label → TreeVertex p`). -/
def LearnsAll {p : Params} {Label : Type*} (alg : DetAlgorithm p Label) : Prop :=
  ∀ L : Label → TreeVertex p, Function.Bijective L → alg.run L = L

end DetAlgorithm

/-- Arithmetic bound from Section 5:
If `K = m / 2 - 1` and `K * θ < 2 * Q`, then `m ^ 3 / 2 ^ 12 < Q`
(equivalently `n ^ (3 / 2) / 2 ^ 12 < Q`, since `n = m ^ 2`). -/
theorem query_lower_bound_arith (p : Params) (Q : ℕ)
    (hQ : (p.m / 2 - 1) * p.θ < 2 * Q) :
    p.m ^ 3 / 2 ^ 12 < Q := by
  have hm32 := p.m_eq
  have hθ := p.θ_eq
  have hδ := p.δ_ge
  have e1 : p.m ^ 3 / 2 ^ 12 = 8 * p.δ ^ 3 := by
    rw [hm32, show (32 * p.δ) ^ 3 = 8 * p.δ ^ 3 * 2 ^ 12 by ring]
    exact Nat.mul_div_cancel _ (by norm_num)
  have e2 : p.m / 2 - 1 = 16 * p.δ - 1 := by rw [hm32]; omega
  rw [e1]
  rw [e2, hθ] at hQ
  obtain ⟨d, hd⟩ : ∃ d, p.δ = d + 2 := ⟨p.δ - 2, by omega⟩
  rw [hd] at hQ ⊢
  have e3 : 16 * (d + 2) - 1 = 16 * d + 31 := by omega
  rw [e3] at hQ
  nlinarith

namespace AdvState

variable {p : Params} {Label : Type*} [Fintype Label]

/-- Once `m/2 - 1` concessions have been made, at least `m^3 / 2^12` comparisons were asked. -/
lemma finished_bound {st : AdvState p Label} (hI : st.Inv) (q : ℕ)
    (hq : ∑ u, st.G.degree u ≤ 2 * q) (hfin : ¬ st.s + 1 < p.m / 2) :
    p.m ^ 3 / 2 ^ 12 < q := by
  have hs := hI.hs
  have hm := p.hm_ge
  have hK : st.s = p.m / 2 - 1 := by omega
  have h1 : ∑ x ∈ st.charged, st.G.degree x ≤ ∑ u, st.G.degree u :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have h2 := hI.account
  rw [hK] at h2
  apply query_lower_bound_arith p q
  have h3 : 1 ≤ p.m / 2 - 1 := by omega
  rw [mul_add, mul_one] at h2
  omega

/-- The game lemma: against the adversary, starting from any valid state, an algorithm that is
correct on all completions must make enough comparisons on some completion. -/
theorem game (hLabel : Fintype.card Label = p.n) :
    ∀ (alg : DetAlgorithm p Label) (st : AdvState p Label) (q : ℕ),
      st.Inv → st.load ≤ p.θ → (∑ u, st.G.degree u ≤ 2 * q) →
      (∀ L, st.IsCompletion L → alg.run L = L) →
      ∃ L, st.IsCompletion L ∧ p.m ^ 3 / 2 ^ 12 < q + alg.queryCount L := by
  have hθ2 : p.θ ≤ 2 * p.θ := by omega
  intro alg
  induction alg with
  | done guess =>
    intro st q hI hload hq hrun
    obtain ⟨v, w, hvw, hv1, hv2, hw1, hw2⟩ := hI.exists_two_pool hLabel (hload.trans hθ2)
    by_cases hfin : st.s + 1 < p.m / 2
    · exfalso
      obtain ⟨Lv, hLv, a, ha, hva⟩ :=
        lemma10_completion_exists hLabel hI (hload.trans hθ2) v hv1 hv2
      obtain ⟨Lw, hLw, b, hb, hwb⟩ :=
        lemma10_completion_exists hLabel hI (hload.trans hθ2) w hw1 hw2
      have e1 := hrun Lv hLv
      have e2 := hrun Lw hLw
      simp only [DetAlgorithm.run] at e1 e2
      have hab : a = b := Fin.ext (ha.trans hb.symm)
      have hLL : Lv = Lw := e1.symm.trans e2
      have : Lv v = Lv w := by rw [hva, hLL, hwb, hab]
      exact hvw (hLv.1.1 this)
    · obtain ⟨L, hL, -⟩ := lemma10_completion_exists hLabel hI (hload.trans hθ2) v hv1 hv2
      exact ⟨L, hL, by have := finished_bound hI q hq hfin; omega⟩
  | query x y hxy next ih =>
    intro st q hI hload hq hrun
    by_cases hfin : st.s + 1 < p.m / 2
    · obtain ⟨ans, st', hI', hload', -, hq', hcomp⟩ := step hLabel hI hload hfin q hq x y hxy
      obtain ⟨L, hL, hbound⟩ := ih ans st' (q + 1) hI' hload' hq' (fun L hL => by
        obtain ⟨hL0, hans⟩ := hcomp L hL
        have := hrun L hL0
        simpa [DetAlgorithm.run, hans] using this)
      obtain ⟨hL0, hans⟩ := hcomp L hL
      refine ⟨L, hL0, ?_⟩
      simp only [DetAlgorithm.queryCount, hans]
      omega
    · obtain ⟨v, -, -, hv1, hv2, -, -⟩ := hI.exists_two_pool hLabel (hload.trans hθ2)
      obtain ⟨L, hL, -⟩ := lemma10_completion_exists hLabel hI (hload.trans hθ2) v hv1 hv2
      exact ⟨L, hL, by have := finished_bound hI q hq hfin; omega⟩

end AdvState

/-- **Theorem 1**:
For every `n = m^2` (`m ≥ 64`, `32 ∣ m`), every deterministic algorithm that learns an
arbitrary hidden labelling of `C` makes strictly more than `m^3 / 2^12` (`= n^{3/2} / 2^{12}`)
comparisons on some labelling. -/
theorem theorem1_lower_bound
    (p : Params)
    {Label : Type*} [Fintype Label] [DecidableEq Label]
    (hLabel : Fintype.card Label = p.n)
    (alg : DetAlgorithm p Label)
    (h_learns : alg.LearnsAll) :
    ∃ L : Label → TreeVertex p,
      Function.Bijective L ∧ p.m ^ 3 / 2 ^ 12 < alg.queryCount L := by
  have hm := p.hm_ge
  obtain ⟨ℓ₀⟩ : Nonempty Label := by
    rw [← Fintype.card_pos_iff, hLabel, Params.n]; positivity
  let r0 : TreeVertex p := .spine ⟨0, by omega⟩
  let st0 : AdvState p Label :=
    { s := 0
      posOf := fun _ => r0
      committed := {ℓ₀}
      parked := ∅
      G := ⊥
      charged := ∅ }
  have hdeg : ∀ u, st0.G.degree u = 0 := by
    intro u
    rw [← card_neighborFinset_eq_degree, card_eq_zero]
    ext w; simp [st0]
  have hI : st0.Inv := by
    refine ⟨by simp [st0]; omega, by simp [st0], by simp [st0], ?_, ?_, by simp [st0], ?_, ?_,
      by simp [st0], by simp [st0]⟩
    · ext t
      simp only [st0, image_singleton, mem_singleton, mem_sdiff, mem_univ, true_and]
      cases t with
      | spine j =>
        simp only [r0, spine_mem_openPart, TreeVertex.spine.injEq, Fin.ext_iff, not_le]
        omega
      | side j u => simp [r0]
    · intro u _ _
      have := p.δ_ge
      refine lt_of_eq_of_lt ?_ (show 0 < p.δ by omega)
      convert hdeg u
    · intro x _ a _ y _ h; exact h
    · intro x _ y _ h; exact absurd h (by simp [st0])
  obtain ⟨L, hL, hbound⟩ := AdvState.game hLabel alg st0 0 hI
    (by simp [AdvState.load, st0])
    (by
      refine le_of_eq ?_
      rw [Nat.mul_zero]
      apply Finset.sum_eq_zero
      intro i _
      convert hdeg i)
    (fun L hL => h_learns L hL.1)
  exact ⟨L, hL.1, by omega⟩

end TreeLowerBound
