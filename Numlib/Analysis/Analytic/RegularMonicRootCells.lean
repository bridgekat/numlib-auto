/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.LocallyConstant.Basic
import Numlib.Analysis.Analytic.RegularAnalyticGraphCells

/-!
# Regular analytic equations for ordered monic root cells
-/

open Filter Polynomial Set SignType Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem rootMultiplicity_profile_constant {S : Set E}
    (hS : IsPreconnected S) (d : ℕ) {a : ℕ → E → ℝ} (ha : ∀ j < d, ContinuousOn (a j) S)
    {m k : ℕ} {b : E → Fin m → ℝ} (hb : ContinuousOn b S)
    (hroots : ∀ x ∈ S, StrictMono (b x) ∧
      range (b x) = ((monicWithLowerCoefficients d (a · x)).roots.toFinset : Set ℝ) ∧
      (monicWithLowerCoefficients d (a · x)).roots.card = k) :
    ∃ N : Fin m → ℕ, ∀ x ∈ S, ∀ i,
      (monicWithLowerCoefficients d (a · x)).rootMultiplicity (b x i) = N i := by
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let μ (x : S) (i : Fin m) := (monicWithLowerCoefficients d (a · (x : E))).rootMultiplicity (b x i)
  have hloc : IsLocallyConstant μ := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have hnear : ∀ᶠ y in 𝓝[(S : Set E)] (x : E), y ∈ S := self_mem_nhdsWithin
    have hm := eventually_eq_rootMultiplicity_profile_of_tendsto d
      (fun j hj => (ha j hj x x.property).tendsto) (hb x x.property).tendsto
      (hnear.mono fun y hy => hroots y hy) (hroots x x.property)
    have hval : Tendsto (Subtype.val : S → E) (𝓝 x) (𝓝[S] (x : E)) :=
      (map_nhds_subtype_val x).le
    exact (hval.eventually hm).mono fun y hy => funext hy
  obtain ⟨N, hN⟩ := hloc.exists_eq_const
  exact ⟨N, fun x hx i => congrArg (fun f : S → Fin m → ℕ => f ⟨x, hx⟩ i) hN⟩

/-- An ordered monic root of fixed multiplicity contributes one regular equation
to the equations of its base. The equation extends analytically across the
closure of the graph even where its vertical derivative can vanish. -/
theorem HasRegularAnalyticEquations.monic_root_graph
    {S T : Set E} (hS : HasRegularAnalyticEquations S) (hT : IsClosed T) (hST : S ⊆ T)
    (d : ℕ) {a : ℕ → E → ℝ} (ha : ∀ j < d, AnalyticOnNhd ℝ (a j) T)
    {r : E → ℝ} (hr : ContinuousOn r S) (n : ℕ)
    (hμ : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).rootMultiplicity (r x) = n + 1) :
    HasRegularAnalyticEquations (S.graphOn r) := by
  obtain ⟨k, G, hG⟩ := hS
  let p (x : E) := monicWithLowerCoefficients d (a · x)
  let q (z : E × ℝ) := (derivative^[n] (p z.1)).eval z.2
  have hp (x : E) : (p x).natDegree ≤ d := (natDegree_monicWithLowerCoefficients _ _).le
  have hsub : S.graphOn r ⊆ Prod.fst ⁻¹' T := fun _ hz => hST (mem_graphOn.mp hz).1
  have hq : AnalyticOnNhd ℝ q (closure (S.graphOn r)) := by
    intro z hz
    have hzT := closure_minimal hsub (hT.preimage continuous_fst) hz
    apply analyticAt_eval_iterate_derivative_family hp n
    intro j
    simp only [p, coeff_monicWithLowerCoefficients]
    by_cases hj : j < d
    · simpa only [ite_eq_left hj] using ha j hj z.1 hzT
    · simp only [ite_eq_right hj]
      exact analyticAt_const
  have hzero (x : E) (hx : x ∈ S) : q (x, r x) = 0 := by
    have hm : (p x).rootMultiplicity (r x) = n + 1 := hμ x hx
    exact isRoot_iterate_derivative_of_lt_rootMultiplicity (hm ▸ Nat.lt_succ_self n)
  have hregular (x : E) (hx : x ∈ S) : fderiv ℝ q (x, r x) (0, 1) ≠ 0 := by
    have hline : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) (r x) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    have hg := hq (x, r x) (subset_closure (mem_graphOn.mpr ⟨hx, rfl⟩))
    have hD : deriv (fun y => q (x, y)) (r x) = fderiv ℝ q (x, r x) (0, 1) :=
      (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (r x) hline rfl).deriv
    rw [← hD]
    change deriv (fun y => (derivative^[n] (p x)).eval y) (r x) ≠ 0
    rw [((derivative^[n] (p x)).hasDerivAt (r x)).deriv,
      ← Function.iterate_succ_apply' (f := fun p : ℝ[X] => derivative p) n (p x)]
    have hm : (p x).rootMultiplicity (r x) = n + 1 := hμ x hx
    rw [Nat.succ_eq_add_one, ← hm]
    exact eval_iterate_derivative_rootMultiplicity_ne_zero
      (monic_monicWithLowerCoefficients _ _).ne_zero _
  let e : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  exact ⟨k + 1, _, (hG.graphOn hr hq hzero hregular).comp_left e⟩

/-- For a family whose real root counts are constant, each ordered real root
contributes a regular equation over a preconnected base. -/
theorem HasRegularAnalyticEquations.ordered_monic_root_graph
    {S T : Set E} (hS : HasRegularAnalyticEquations S) (hc : IsPreconnected S)
    (hT : IsClosed T) (hST : S ⊆ T) (d : ℕ) {a : ℕ → E → ℝ}
    (ha : ∀ j < d, AnalyticOnNhd ℝ (a j) T)
    {m k : ℕ} {b : E → Fin m → ℝ} (hb : ContinuousOn b S)
    (hroots : ∀ x ∈ S, StrictMono (b x) ∧
      range (b x) = ((monicWithLowerCoefficients d (a · x)).roots.toFinset : Set ℝ) ∧
      (monicWithLowerCoefficients d (a · x)).roots.card = k)
    (i : Fin m) :
    HasRegularAnalyticEquations (S.graphOn (fun x => b x i)) := by
  by_cases hne : S.Nonempty
  · obtain ⟨N, hN⟩ := rootMultiplicity_profile_constant hc d
      (fun j hj => ((ha j hj).mono hST).continuousOn) hb hroots
    obtain ⟨x, hx⟩ := hne
    have hmem : b x i ∈ (monicWithLowerCoefficients d (a · x)).roots := by
      rw [← Multiset.mem_toFinset, ← Finset.mem_coe, ← (hroots x hx).2.1]
      exact mem_range_self i
    have hNpos : 0 < N i := by
      rw [← hN x hx i, ← count_roots]
      exact Multiset.count_pos.mpr hmem
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
    exact hS.monic_root_graph hT hST d ha ((continuous_apply i).comp_continuousOn hb) n
      (fun y hy => (hN y hy i).trans hn)
  · have hE : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hE, graphOn_empty]
    exact isOpen_empty.hasRegularAnalyticEquations

/-- Over a preconnected base of fixed real root counts, ordered-root comparison
cells have regular equations analytic across their closures. -/
theorem HasRegularAnalyticEquations.vertical_monic_root_comparison_cell
    {S T : Set E} (hS : HasRegularAnalyticEquations S) (hc : IsPreconnected S)
    (hT : IsClosed T) (hST : S ⊆ T) (d : ℕ) {a : ℕ → E → ℝ}
    (ha : ∀ j < d, AnalyticOnNhd ℝ (a j) T)
    {m k : ℕ} {b : E → Fin m → ℝ} (hb : ContinuousOn b S)
    (hroots : ∀ x ∈ S, StrictMono (b x) ∧
      range (b x) = ((monicWithLowerCoefficients d (a · x)).roots.toFinset : Set ℝ) ∧
      (monicWithLowerCoefficients d (a · x)).roots.card = k)
    (σ : Fin m → SignType) :
    HasRegularAnalyticEquations {z : E × ℝ | z.1 ∈ S ∧
      ∀ i, sign (z.2 - b z.1 i) = σ i} := by
  let C : Set (E × ℝ) := {z | z.1 ∈ S ∧ ∀ i, sign (z.2 - b z.1 i) = σ i}
  change HasRegularAnalyticEquations C
  by_cases hne : C.Nonempty
  · by_cases hz : ∃ i, σ i = 0
    · obtain ⟨i, hi⟩ := hz
      obtain ⟨z, hz⟩ := hne
      have he : C = S.graphOn (fun x => b x i) :=
        vertical_comparison_cell_eq_graphOn_of_zero (fun x hx => (hroots x hx).1) hi hz
      rw [he]
      exact hS.ordered_monic_root_graph hc hT hST d ha hb hroots i
    · obtain ⟨l, G, hG⟩ := hS
      refine ⟨l, G ∘ Prod.fst, hG.prod_univ.of_eventually_eq_of_subset
        (fun _ hp => ⟨hp.1, mem_univ _⟩) ?_⟩
      exact fun _ hp => vertical_comparison_cell_eventually_eq_prod_univ_of_ne_zero hb
        (fun i hi => hz ⟨i, hi⟩) hp
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isOpen_empty.hasRegularAnalyticEquations

end RealAnalyticGeometry
