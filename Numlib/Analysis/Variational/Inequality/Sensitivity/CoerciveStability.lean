/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Coercivity
import Numlib.Analysis.Variational.Inequality.Sensitivity.ExistenceStability
import Numlib.Analysis.Variational.Inequality.Sensitivity.Perturbation
import Numlib.Analysis.Variational.Inequality.Sensitivity.SolutionBoundedness

/-!
# Perturbation existence under a bounded radial sublevel
-/

open Bornology Filter Metric Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {F : E → E} {u : E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem exists_pos_le_of_isCompact_of_continuousOn_of_pos {D : Set E} {g : E → ℝ}
    (hD : IsCompact D) (hg : ContinuousOn g D) (hpos : ∀ x ∈ D, 0 < g x) :
    ∃ ε > (0 : ℝ), ∀ x ∈ D, ε ≤ g x := by
  by_cases hne : D.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hD.exists_isMinOn hne hg
    exact ⟨g x, hpos x hx, fun y hy => hmin hy⟩
  · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩

/-- A bounded weak radial sublevel gives localized VI solutions for small
weighted field perturbations. A cutoff supported in the test neighborhood
reduces the proof to a compact radial truncation. -/
theorem hasVariationalInequalityPerturbationExistence_of_isBounded_radial_nonpos
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K) (hu : u ∈ K)
    (hB : IsBounded {x ∈ K | inner ℝ (F x) (x - u) ≤ 0}) :
    HasVariationalInequalityPerturbationExistence K F (fun x => 1 + ‖x‖) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let g (x : E) := inner ℝ (F x) (x - u)
  let S := {x | IsVariationalInequalitySolution F 0 0 K x}
  let N := variationalInequalityNaturalMap K F
  have hsc : IsCompact S :=
    (compact_nonempty_setOf_isVariationalInequalitySolution_of_isBounded_radial_nonpos
      hcl hK hF hu hB).2
  refine HasVariationalInequalityPerturbationExistence.weighted_of_uniform_of_isBounded ?_
    hsc.isBounded
  intro U hU hSU
  obtain ⟨W, hW, hSW, hWU⟩ := normal_exists_closure_subset hsc.isClosed hU hSU
  obtain ⟨χ, hχ₀, hχ₁, hχI⟩ := exists_continuous_zero_one_of_isClosed
    hU.isClosed_compl isClosed_closure
    (disjoint_left.mpr fun x hx h => hx (hWU h))
  obtain ⟨R, hR, hBball⟩ := hB.subset_ball_lt 0 u
  let D := K ∩ closedBall u R
  let A := K ∩ sphere u R
  have hDc : IsCompact D := (isCompact_closedBall _ _).inter_left hcl
  have hAc : IsCompact A := (isCompact_sphere _ _).inter_left hcl
  have hg : ContinuousOn g K := hF.inner (continuousOn_id.sub continuousOn_const)
  obtain ⟨δ, hδ, hδg⟩ := exists_pos_le_of_isCompact_of_continuousOn_of_pos hAc
    (hg.mono inter_subset_left) (fun x hx => by
      by_contra! hn
      have hxr := mem_ball.mp (hBball ⟨hx.1, hn⟩)
      rw [mem_sphere.mp hx.2] at hxr
      exact (lt_irrefl _) hxr)
  have hne : K.Nonempty := ⟨u, hu⟩
  have hN : ContinuousOn N K := continuousOn_variationalInequalityNaturalMap hne hcl hK hF
  obtain ⟨η, hη, hηN⟩ := exists_pos_le_of_isCompact_of_continuousOn_of_pos
    (hDc.inter_right hW.isClosed_compl)
    (hN.norm.mono fun _ hx => hx.1.1) (fun x hx => by
      apply norm_pos_iff.mpr
      intro hzero
      have hsol := (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mpr hzero
      exact hx.2 (hSW hsol))
  let ε := min η (δ / R)
  have hε : 0 < ε := lt_min hη (div_pos hδ hR)
  refine ⟨ε, hε, fun G hG hnear => ?_⟩
  let H (x : E) := F x + χ x • (G x - F x)
  have hH : ContinuousOn H K := hF.add (χ.continuous.continuousOn.smul (hG.continuousOn.sub hF))
  have hclose (x : E) (hx : x ∈ K) : ‖H x - F x‖ < ε := by
    by_cases hxU : x ∈ U
    · have he : H x - F x = χ x • (G x - F x) := add_sub_cancel_left _ _
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχI x).1]
      have hxnear := hnear x ⟨hx, subset_closure hxU⟩
      rw [Pi.one_apply, mul_one] at hxnear
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχI x).2).trans_lt hxnear
    · have hχx : χ x = 0 := hχ₀ hxU
      have he : H x = F x := by simp only [H, hχx, zero_smul, add_zero]
      rwa [he, sub_self, norm_zero]
  have hRad (x : E) (hxK : x ∈ K) (hx : x ∈ frontier (ball u R)) :
      0 ≤ inner ℝ (H x) (x - u) := by
    have hxA : x ∈ A := ⟨hxK, frontier_ball_subset_sphere hx⟩
    have hr : ‖x - u‖ = R := by rw [← dist_eq_norm]; exact mem_sphere.mp hxA.2
    have hinner : inner ℝ (F x - H x) (x - u) ≤ ‖H x - F x‖ * R := by
      rw [norm_sub_rev (H x), ← hr]
      exact real_inner_le_norm _ _
    have hxclose := (hclose x hxK).trans_le (min_le_right η (δ / R))
    have hlt := (lt_div_iff₀ hR).mp hxclose
    have hL : g x - inner ℝ (H x) (x - u) < δ := by
      rw [← inner_sub_left]
      exact hinner.trans_lt hlt
    linarith only [hδg x hxA, hL]
  obtain ⟨x, hxcl, hxs⟩ := exists_isVariationalInequalitySolution_of_frontier
    hcl hK hH isOpen_ball isBounded_ball hu (mem_ball_self hR) hRad
  have hxK := (isVariationalInequalitySolution_zero_zero_iff.mp hxs).1
  have hxD : x ∈ D := ⟨hxK, closure_ball_subset_closedBall hxcl⟩
  have hxW : x ∈ W := by
    by_contra hout
    have hzH := (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mp hxs
    have hNN := dist_variationalInequalityNaturalMap_le_dist (F := F) (G := H) hne hcl hK x
    rw [hzH, dist_zero_right, dist_eq_norm, norm_sub_rev] at hNN
    exact ((hNN.trans_lt (hclose x hxK)).trans_le (min_le_left _ _)).not_ge (hηN x ⟨hxD, hout⟩)
  have hχx : χ x = 1 := hχ₁ (subset_closure hxW)
  have he : H x = G x := by
    rw [show H x = F x + χ x • (G x - F x) from rfl, hχx, one_smul]
    abel
  refine ⟨x, hWU (subset_closure hxW), ?_⟩
  rw [isVariationalInequalitySolution_zero_zero_iff] at hxs ⊢
  rwa [he] at hxs

/-- An eventual positive linear lower bound on the radial pairing and
semiregularity at every solution imply stability of the VI. -/
theorem isVariationalInequalityStable_of_eventually_radial_gt_of_pointwiseSemiregular
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : Continuous F) (hu : u ∈ K)
    {c : ℝ} (hc : 0 < c)
    (hRad : ∀ᶠ x in cocompact E ⊓ 𝓟 K, c * ‖x‖ < inner ℝ (F x) (x - u))
    (hs : ∀ a, IsVariationalInequalitySolution F 0 0 K a → IsVISemiregularSolution K F a) :
    IsVariationalInequalityStable K F := by
  let g (x : E) := inner ℝ (F x) (x - u)
  have hRad' : ∀ᶠ x in cobounded E, x ∈ K → c * ‖x‖ < g x := by
    rw [Metric.cobounded_eq_cocompact]
    exact eventually_inf_principal.mp hRad
  obtain ⟨R, _, hR⟩ := (Filter.hasBasis_cobounded_norm (E := E)).mem_iff.mp hRad'
  let B := max R ‖u‖
  have hRB : R ≤ B := le_max_left _ _
  have huB : ‖u‖ ≤ B := le_max_right _ _
  have hB : IsBounded {x ∈ K | g x ≤ 0} := by
    refine isBounded_iff_forall_norm_le.mpr ⟨B, fun x hx => ?_⟩
    by_contra! hlt
    exact (hR (hRB.trans hlt.le) hx.1).not_ge
      (hx.2.trans (mul_nonneg hc.le (norm_nonneg _)))
  have hne := (compact_nonempty_setOf_isVariationalInequalitySolution_of_isBounded_radial_nonpos
    hcl hK hF.continuousOn hu hB).1
  let ε := c / 2
  have hε : 0 < ε := half_pos hc
  have hb : IsBounded (variationalInequalityShiftedSolutionUnion K F ε) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨B, ?_⟩
    rintro x ⟨q, hq, hsol⟩
    by_contra! hlt
    have hx := isVariationalInequalitySolution_zero_zero_iff.mp hsol
    have hr : c * ‖x‖ < g x := hR (hRB.trans hlt.le) hx.1
    have hi := hx.2 u hu
    rw [show u - x = -(x - u) by abel, inner_neg_right, inner_add_left, neg_nonneg] at hi
    have hqrad : g x ≤ inner ℝ (-q) (x - u) := by
      rw [inner_neg_left]
      change inner ℝ (F x) (x - u) ≤ _
      linarith only [hi]
    have hn : ‖x - u‖ ≤ 2 * ‖x‖ := by
      have hnorm : ‖u‖ ≤ ‖x‖ := huB.trans hlt.le
      linarith only [norm_sub_le x u, hnorm]
    have hbound : g x ≤ c * ‖x‖ := calc
      g x ≤ inner ℝ (-q) (x - u) := hqrad
      _ ≤ ‖q‖ * ‖x - u‖ := by simpa only [norm_neg] using real_inner_le_norm (-q) (x - u)
      _ ≤ ε * (2 * ‖x‖) := mul_le_mul hq.le hn (norm_nonneg _) hε.le
      _ = c * ‖x‖ := by dsimp only [ε]; ring
    exact hr.not_ge hbound
  refine ⟨(finite_solutions_and_isVariationalInequalitySemistable_of_isBounded_shiftedSolutionUnion
    hcl hK hF hne hε hb hs).2, ?_⟩
  have h := (hasVariationalInequalityPerturbationExistence_of_isBounded_radial_nonpos
    hcl hK hF.continuousOn hu hB).uniform_of_weighted
  simpa only [HasVariationalInequalityPerturbationExistence, Pi.one_apply, mul_one] using h
