/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.VariableSteps
import Numlib.Analysis.Variational.Inequality.Sensitivity.Perturbation

/-!
# Extragradient iteration
-/

open Filter Metric Set
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E} {F : E → E}

/-- The solution-based pseudomonotonicity condition means the solution set
is nonempty and each solution satisfies Minty's inequalities. -/
def IsPseudoMonotoneOnSolutions (F : E → E) (K : Set E) : Prop :=
  {a | IsVariationalInequalitySolution F 0 0 K a}.Nonempty ∧
    ∀ a, IsVariationalInequalitySolution F 0 0 K a → ∀ x ∈ K, 0 ≤ inner ℝ (F x) (x - a)

/-- A pseudomonotone field with a solution satisfies the solution-based
pseudomonotonicity condition. -/
theorem IsPseudoMonotoneOn.isPseudoMonotoneOnSolutions (hF : IsPseudoMonotoneOn F K)
    (hne : {a | IsVariationalInequalitySolution F 0 0 K a}.Nonempty) :
    IsPseudoMonotoneOnSolutions F K := by
  refine ⟨hne, fun a ha x hx => ?_⟩
  obtain ⟨haK, ha⟩ := isVariationalInequalitySolution_zero_zero_iff.mp ha
  exact hF hx haK (ha x hx)

/-- The extragradient trajectory uses a projected predictor, followed by
a second projected step from the original point. A terminated trajectory
can be continued constantly. -/
def IsExtragradientIteration (K : Set E) (F : E → E) (τ : ℝ) (x y : ℕ → E) : Prop :=
  x 0 ∈ K ∧ 0 < τ ∧ ∀ k,
    y k = bestApprox K (x k - τ • F (x k)) ∧
      x (k + 1) = bestApprox K (x k - τ • F (y k))

/-- An extragradient step decreases the squared distance to each solution
by a multiple of the squared predictor displacement. -/
theorem norm_sub_sq_extragradient_le [CompleteSpace E]
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : IsPseudoMonotoneOnSolutions F K)
    {L : ℝ≥0} (hlip : LipschitzOnWith L F K) {τ : ℝ} (hτ : 0 ≤ τ)
    {a x : E} (ha : IsVariationalInequalitySolution F 0 0 K a) (hx : x ∈ K) :
    let y := bestApprox K (x - τ • F x)
    let z := bestApprox K (x - τ • F y)
    ‖z - a‖ ^ 2 ≤ ‖x - a‖ ^ 2 - (1 - (τ * (L : ℝ)) ^ 2) * ‖x - y‖ ^ 2 := by
  dsimp only
  let y := bestApprox K (x - τ • F x)
  let z := bestApprox K (x - τ • F y)
  change ‖z - a‖ ^ 2 ≤ ‖x - a‖ ^ 2 - (1 - (τ * (L : ℝ)) ^ 2) * ‖x - y‖ ^ 2
  have hne : K.Nonempty := ⟨x, hx⟩
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  have hyK : y ∈ K := bestApprox_mem hne hcl hK _
  have hzK : z ∈ K := bestApprox_mem hne hcl hK _
  have hpy := inner_sub_bestApprox_le_zero hne hcl hK (x - τ • F x) z hzK
  have hpz := inner_sub_bestApprox_le_zero hne hcl hK (x - τ • F y) a haK
  change inner ℝ (x - τ • F x - y) (z - y) ≤ 0 at hpy
  change inner ℝ (x - τ • F y - z) (a - z) ≤ 0 at hpz
  rw [show x - τ • F x - y = (x - y) - τ • F x by abel,
    inner_sub_left, real_inner_smul_left] at hpy
  rw [show x - τ • F y - z = (x - z) - τ • F y by abel,
    show a - z = -(z - a) by abel, inner_neg_right, inner_sub_left, real_inner_smul_left] at hpz
  have hsum : ‖x - a‖ ^ 2 =
      ‖z - a‖ ^ 2 + 2 * inner ℝ (x - z) (z - a) + ‖x - z‖ ^ 2 := by
    rw [show x - a = (z - a) + (x - z) by abel, norm_add_sq_real, real_inner_comm (x - z) (z - a)]
  have hsplit : ‖x - z‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * inner ℝ (x - y) (z - y) + ‖z - y‖ ^ 2 := by
    rw [show x - z = (x - y) - (z - y) by abel, norm_sub_sq_real]
  have hMinty := hF.2 a ha y hyK
  have hFsplit : inner ℝ (F y) (z - a) = inner ℝ (F y) (z - y) + inner ℝ (F y) (y - a) := by
    rw [← inner_add_right]
    congr 1
    abel
  have hEst : ‖z - a‖ ^ 2 ≤ ‖x - a‖ ^ 2 - ‖x - y‖ ^ 2 - ‖z - y‖ ^ 2 +
      2 * τ * inner ℝ (F x - F y) (z - y) := by
    rw [inner_sub_left]
    have hsplit' := congrArg (fun t => τ * t) hFsplit
    linarith only [hsum, hsplit, hpy, hpz, hsplit', mul_nonneg hτ hMinty]
  have hL : ‖F x - F y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hlip.dist_le_mul x hx y hyK
  have hib : inner ℝ (F x - F y) (z - y) ≤ (L : ℝ) * ‖x - y‖ * ‖z - y‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hCS := mul_le_mul_of_nonneg_left hib (mul_nonneg zero_le_two hτ)
  nlinarith only [hEst, hCS, sq_nonneg (‖z - y‖ - τ * (L : ℝ) * ‖x - y‖)]

/-- With a positive step below the reciprocal Lipschitz constant, the
extragradient sequence converges to a solution of the VI. -/
theorem IsExtragradientIteration.exists_tendsto_solution [FiniteDimensional ℝ E]
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : IsPseudoMonotoneOnSolutions F K)
    {L : ℝ≥0} (hlip : LipschitzOnWith L F K) {τ : ℝ} {x y : ℕ → E}
    (hxy : IsExtragradientIteration K F τ x y) (hτL : τ * (L : ℝ) < 1) :
    ∃ a, IsVariationalInequalitySolution F 0 0 K a ∧ Tendsto x atTop (𝓝 a) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hne : K.Nonempty := ⟨x 0, hxy.1⟩
  have hx (k : ℕ) : x k ∈ K := by
    cases k with
    | zero => exact hxy.1
    | succ j =>
      rw [(hxy.2.2 j).2]
      exact bestApprox_mem hne hcl hK _
  let S := {a | IsVariationalInequalitySolution F 0 0 K a}
  let b := 1 - (τ * (L : ℝ)) ^ 2
  have hb : 0 < b := by
    have hn : 0 ≤ τ * (L : ℝ) := mul_nonneg hxy.2.1.le L.2
    dsimp only [b]
    nlinarith only [hτL, mul_nonneg hn (sub_nonneg.mpr hτL.le)]
  have hdesc (a : E) (ha : a ∈ S) (k : ℕ) :
      ‖x (k + 1) - a‖ ^ 2 ≤ ‖x k - a‖ ^ 2 - b * ‖x k - y k‖ ^ 2 := by
    rw [(hxy.2.2 k).2, (hxy.2.2 k).1]
    exact norm_sub_sq_extragradient_le hcl hK hF hlip hxy.2.1.le ha (hx k)
  have hFejer (a : E) (ha : a ∈ S) : Antitone (fun k => dist (x k) a) := by
    apply antitone_nat_of_succ_le
    intro k
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((hdesc a ha k).trans (sub_le_self _ (mul_nonneg hb.le (sq_nonneg _))))
  obtain ⟨a, ha⟩ := hF.1
  let D (k : ℕ) := ‖x k - a‖ ^ 2
  have hDb : BddBelow (range D) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact sq_nonneg _
  have hres := tendsto_zero_of_le_sub_sq hb hDb
    (fun k => norm_nonneg (x k - y k)) (hdesc a ha)
  refine tendsto_mem_of_dist_antitone_of_subseq_mem ⟨a, ha⟩ hFejer ?_
  intro p φ hφ hp
  let N := variationalInequalityNaturalMap K (fun v => τ • F v)
  have hpK : p ∈ K := hcl.mem_of_tendsto hp (Eventually.of_forall fun k => hx (φ k))
  have hn : ContinuousOn N K := continuousOn_variationalInequalityNaturalMap hne hcl hK
    (continuousOn_const.smul hlip.continuousOn)
  have hnp : Tendsto (fun k => ‖N (x (φ k))‖) atTop (𝓝 ‖N p‖) :=
    (hn.norm p hpK).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp
      (Eventually.of_forall fun k => hx (φ k)))
  have hN (k : ℕ) : N (x k) = x k - y k := by
    rw [(hxy.2.2 k).1]
    rfl
  have hn0 : Tendsto (fun k => ‖N (x (φ k))‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hN] using hres.comp hφ.tendsto_atTop
  exact (isVariationalInequalitySolution_iff_scaledNaturalMap_eq_zero hne hcl hK hxy.2.1).mpr
    (norm_eq_zero.mp (tendsto_nhds_unique hnp hn0))
