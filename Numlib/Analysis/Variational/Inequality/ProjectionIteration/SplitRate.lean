/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.DouglasRachford
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.ResidualScaling
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.SplitResidual
import Numlib.Nonlinear.FixedPoint.ResidualRate

/-!
# Linear rates for split variational inequalities
-/

open ConvexAnalysis Metric Set
open scoped InnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace ConvexAnalysis

/-- The exact forward–backward step decreases the squared distance to each
zero by a positive multiple of the squared displacement. -/
theorem forwardBackward_descent_displacement
    {A : SetRel E E} {B : E → E} {D : Set E} {σ c : ℝ} {x w a : E}
    (hA : IsMonotoneRel (innerₗ E) A) (hB : IsCocoerciveOnWith B D σ)
    (hc : 0 < c) (hcσ : c < 2 * σ) (hx : x ∈ D) (ha : a ∈ D)
    (hzero : (a, 0) ∈ addOperatorRel A B)
    (hw : (x - c • B x, w) ∈ resolventRel A c) :
    ‖w - a‖ ^ 2 ≤ ‖x - a‖ ^ 2 -
      (min 1 ((2 * σ - c) / c) / 2) * ‖x - w‖ ^ 2 := by
  let u := c • (B x - B a)
  let v := (x - w) - u
  let η := min 1 ((2 * σ - c) / c)
  have hη : 0 < η := lt_min one_pos (div_pos (sub_pos.mpr hcσ) hc)
  have hdes := forwardBackward_descent hA hB hc hx ha hzero hw
  change ‖w - a‖ ^ 2 + ‖v‖ ^ 2 + c * (2 * σ - c) * ‖B x - B a‖ ^ 2 ≤
    ‖x - a‖ ^ 2 at hdes
  have hu : ‖u‖ = c * ‖B x - B a‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
  have hηc : η * c ≤ 2 * σ - c := (le_div_iff₀ hc).mp (min_le_right _ _)
  have hηu : η * ‖u‖ ^ 2 ≤ c * (2 * σ - c) * ‖B x - B a‖ ^ 2 := by
    rw [hu]
    have hh := mul_le_mul_of_nonneg_right hηc (mul_nonneg hc.le (sq_nonneg ‖B x - B a‖))
    nlinarith only [hh]
  have hηv : η * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)
  have ht : ‖x - w‖ ≤ ‖u‖ + ‖v‖ := by
    rw [show x - w = u + v by dsimp only [v]; abel]
    exact norm_add_le _ _
  have hsq := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ht
  have hbound : ‖x - w‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    nlinarith only [hsq, sq_nonneg (‖u‖ - ‖v‖)]
  change ‖w - a‖ ^ 2 ≤ ‖x - a‖ ^ 2 - (η / 2) * ‖x - w‖ ^ 2
  nlinarith only [hdes, hηu, hηv, mul_le_mul_of_nonneg_left hbound (half_pos hη).le]

end ConvexAnalysis

variable {K : Set E} {G H : E → E} {c σ : ℝ} {L : ℝ≥0}

/-- A local error bound by the natural residual over feasible points. -/
def HasFeasibleNaturalResidualErrorBound (K : Set E) (F : E → E) : Prop :=
  ∃ M > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ x ∈ K,
    ‖variationalInequalityNaturalMap K F x‖ ≤ ε →
      infDist x {a | IsVariationalInequalitySolution F 0 0 K a} ≤
        M * ‖variationalInequalityNaturalMap K F x‖

set_option maxHeartbeats 800000 in
-- This argument tracks the chosen resolvent and squared distances simultaneously.
/-- With a local bound by the exact split-step residual, the forward–backward
iterates of a split variational inequality converge R-linearly. -/
theorem exists_rLinear_solution_splitStep_of_local_bound [FiniteDimensional ℝ E]
    (hcl : IsClosed K) (hK : Convex ℝ K) (hG : IsMonotoneOperatorOn G K)
    (hGc : ContinuousOn G K) (hH : IsCocoerciveOnWith H K σ)
    (hc : 0 < c) (hcσ : c < 2 * σ)
    (hne : {a | IsVariationalInequalitySolution (fun z ↦ G z + H z) 0 0 K a}.Nonempty)
    {u : ℕ → E} (hu : u 0 ∈ K)
    (hrun : ∀ k, (u k - c • H (u k), u (k + 1)) ∈ resolventRel (normalFieldRel K G) c)
    (herror : ∃ A > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ K, ∀ w,
      (x - c • H x, w) ∈ resolventRel (normalFieldRel K G) c → dist x w ≤ δ →
        infDist x {a | IsVariationalInequalitySolution (fun z ↦ G z + H z) 0 0 K a} ≤
          A * dist x w) :
    ∃ a, IsVariationalInequalitySolution (fun z ↦ G z + H z) 0 0 K a ∧
      IsRLinearConvergence u a := by
  let _ := FiniteDimensional.proper ℝ E
  let S := {a | IsVariationalInequalitySolution (fun z ↦ G z + H z) 0 0 K a}
  let ψ (z : E) := infDist z S ^ 2
  let A := normalFieldRel K G
  have hA : IsMaximalMonotoneRel (innerₗ E) A :=
    isMaximalMonotoneRel_normalFieldRel ⟨u 0, hu⟩ hcl hK hGc hG
  let Φ (z : E) := hA.resolvent hc (z - c • H z)
  have hΦgraph (z : E) : (z - c • H z, Φ z) ∈ resolventRel A c :=
    (hA.mem_resolventRel_iff hc _ _).mpr rfl
  have hstep (k : ℕ) : u (k + 1) = Φ (u k) :=
    ((hA.mem_resolventRel_iff hc _ _).mp (hrun k)).symm
  have huK (k : ℕ) : u k ∈ K := by
    cases k with
    | zero => exact hu
    | succ j =>
      obtain ⟨_, h, -⟩ := hrun j
      exact h.1
  have hσ : 0 < σ := by linarith only [hc, hcσ]
  have hHc : ContinuousOn H K := by
    let ell : ℝ≥0 := ⟨σ⁻¹, inv_nonneg.mpr hσ.le⟩
    have hlip : LipschitzOnWith ell H K := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      change dist (H x) (H y) ≤ σ⁻¹ * dist x y
      simpa only [dist_eq_norm, div_eq_mul_inv, mul_comm (‖x - y‖) σ⁻¹] using
        norm_sub_of_cocoercive_le_div hH hσ hx hy
    exact hlip.continuousOn
  have hΦ : ContinuousOn Φ K := (hA.lipschitzWith_resolvent hc).continuous.comp_continuousOn
    (continuousOn_id.sub (continuousOn_const.smul hHc))
  have hS : IsClosed S := isClosed_setOf_isVariationalInequalitySolution_zero_zero hcl
    (hGc.add hHc)
  have hzVI (z : E) : (z, 0) ∈ addOperatorRel A H ↔ z ∈ S := by
    change (z, 0) ∈ addOperatorRel (normalFieldRel K G) H ↔ _
    rw [addOperatorRel_normalFieldRel]
    exact zero_mem_normalFieldRel_iff
  let η := min 1 ((2 * σ - c) / c) / 2
  have hη : 0 < η := half_pos (lt_min one_pos (div_pos (sub_pos.mpr hcσ) hc))
  have hdesc (z : E) (hz : z ∈ K) : ψ (Φ z) ≤ ψ z - η * dist z (Φ z) ^ 2 := by
    obtain ⟨a, ha, he⟩ := hS.exists_infDist_eq_dist hne z
    have ha' : IsVariationalInequalitySolution (fun y ↦ G y + H y) 0 0 K a := ha
    have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha').1
    have hh := forwardBackward_descent_displacement hA.1 hH hc hcσ hz haK
      ((hzVI a).mpr ha) (hΦgraph z)
    have hφ := (sq_le_sq₀ infDist_nonneg dist_nonneg).mpr
      (infDist_le_dist_of_mem (x := Φ z) ha)
    change infDist (Φ z) S ^ 2 ≤ infDist z S ^ 2 - η * dist z (Φ z) ^ 2
    rw [he, dist_eq_norm, dist_eq_norm]
    rw [dist_eq_norm] at hφ
    exact hφ.trans hh
  obtain ⟨M, hM, δ, hδ, hbound⟩ := herror
  have hlocal (z : E) (hz : z ∈ K) (hsmall : dist z (Φ z) ≤ δ) :
      min (ψ z) (ψ (Φ z)) ≤ M ^ 2 * dist z (Φ z) ^ 2 := by
    have hs := (sq_le_sq₀ infDist_nonneg (mul_nonneg hM.le dist_nonneg)).mpr
      (hbound z hz (Φ z) (hΦgraph z) hsmall)
    rw [mul_pow] at hs
    exact (min_le_left _ _).trans hs
  obtain ⟨-, a, -, hafix, hrate⟩ := rLinear_of_residual_decrease
    (ψ := ψ) hcl hΦ (fun _ _ ↦ sq_nonneg _) huK hstep hη (sq_pos_of_pos hM) hδ hdesc hlocal
  refine ⟨a, (hzVI a).mp ?_, hrate⟩
  have ha := hΦgraph a
  rw [hafix] at ha
  apply mem_addOperatorRel_zero_iff.mpr
  obtain ⟨b, hb, he⟩ := ha
  have hb' : b = -H a := by
    apply (smul_right_injective E hc.ne')
    change c • b = c • (-H a)
    change a - c • H a = a + c • b at he
    rw [smul_neg]
    exact add_left_cancel (by simpa only [sub_eq_add_neg] using he.symm)
  simpa only [hb'] using hb

/-- A local bound by the natural VI residual suffices for R-linear convergence
of the exact split iteration with a step below the inverse Lipschitz constant. -/
theorem exists_rLinear_solution_splitStep [FiniteDimensional ℝ E]
    (hcl : IsClosed K) (hK : Convex ℝ K) (hG : IsMonotoneOperatorOn G K)
    (hlip : LipschitzOnWith L G K) (hH : IsCocoerciveOnWith H K σ)
    (hc : 0 < c) (hcσ : c < 2 * σ) (hcL : c * (L : ℝ) < 1)
    (hne : {a | IsVariationalInequalitySolution (fun z ↦ G z + H z) 0 0 K a}.Nonempty)
    {u : ℕ → E} (hu : u 0 ∈ K)
    (hrun : ∀ k, (u k - c • H (u k), u (k + 1)) ∈ resolventRel (normalFieldRel K G) c)
    (herror : HasFeasibleNaturalResidualErrorBound K (fun z ↦ G z + H z)) :
    ∃ a, IsVariationalInequalitySolution (fun z ↦ G z + H z) 0 0 K a ∧
      IsRLinearConvergence u a := by
  let _ := FiniteDimensional.completeSpace ℝ E
  apply exists_rLinear_solution_splitStep_of_local_bound hcl hK hG hlip.continuousOn hH
    hc hcσ hne hu hrun
  let θ := 1 - c * (L : ℝ)
  have hθ : 0 < θ := sub_pos.mpr hcL
  let R := max 1 c⁻¹ / θ
  have hR : 0 < R := div_pos (zero_lt_one.trans_le (le_max_left _ _)) hθ
  obtain ⟨M, hM, ε, hε, herror⟩ := herror
  refine ⟨M * R, mul_pos hM hR, ε / R, div_pos hε hR, fun x hx w hw hsmall ↦ ?_⟩
  let F (z : E) := G z + H z
  have hs := (splitStep_residual_bounds hcl hK hG hlip hc hx hw).1
  have hs' : ‖variationalInequalityNaturalMap K (fun z ↦ c • F z) x‖ ≤ dist x w / θ := by
    apply (le_div_iff₀ hθ).mpr
    rw [mul_comm]
    exact hs
  have hr : ‖variationalInequalityNaturalMap K F x‖ ≤ R * dist x w :=
    (norm_naturalMap_le_max_inv_mul_scaled hcl hK hx F hc).trans
      ((mul_le_mul_of_nonneg_left hs' (zero_le_one.trans (le_max_left _ _))).trans_eq
        (by dsimp only [R]; ring))
  have hsmall' : R * dist x w ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hR).mp hsmall
  exact (herror x hx (hr.trans hsmall')).trans
    ((mul_le_mul_of_nonneg_left hr hM.le).trans_eq (by ring))
