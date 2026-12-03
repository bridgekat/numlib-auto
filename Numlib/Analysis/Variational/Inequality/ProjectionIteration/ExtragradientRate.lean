/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.Extragradient
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.ResidualScaling
import Numlib.Nonlinear.FixedPoint.ResidualRate

/-!
# Linear rates for the extragradient iteration

The two projections give a residual equivalent to the scaled natural residual.
A local error bound then turns sufficient decrease into R-linear convergence.
-/

open Metric Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {F : E → E} {x : E} {τ : ℝ} {L : ℝ≥0}

/-- The second projection of an extragradient step, evaluated at the field
value at the projected predictor. -/
noncomputable def extragradientStep (K : Set E) (F : E → E) (τ : ℝ) (x : E) : E :=
  bestApprox K (x - τ • F (bestApprox K (x - τ • F x)))

/-- Nonexpansiveness of the projection bounds the difference between the
predictor and the extragradient step. -/
theorem norm_extragradientStep_sub_predictor_le [CompleteSpace E]
    (hcl : IsClosed K) (hK : Convex ℝ K) (hlip : LipschitzOnWith L F K)
    (hτ : 0 ≤ τ) (hx : x ∈ K) :
    ‖extragradientStep K F τ x - bestApprox K (x - τ • F x)‖ ≤
      (τ * (L : ℝ)) * ‖variationalInequalityNaturalMap K (fun z ↦ τ • F z) x‖ := by
  let y := bestApprox K (x - τ • F x)
  have hne : K.Nonempty := ⟨x, hx⟩
  have hy : y ∈ K := bestApprox_mem hne hcl hK _
  have hp := norm_bestApprox_sub_bestApprox_le hne hcl hK
    (x - τ • F y) (x - τ • F x)
  change ‖extragradientStep K F τ x - y‖ ≤ _
  rw [show x - τ • F y - (x - τ • F x) = τ • (F x - F y) by
    rw [smul_sub]
    abel, norm_smul, Real.norm_of_nonneg hτ] at hp
  have hL : ‖F x - F y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hlip.dist_le_mul x hx y hy
  exact hp.trans ((mul_le_mul_of_nonneg_left hL hτ).trans_eq (by
    rw [mul_assoc]
    rfl))

/-- The extragradient residual is bounded above and below by multiples of
the scaled natural residual. -/
theorem extragradientStep_residual_bounds [CompleteSpace E]
    (hcl : IsClosed K) (hK : Convex ℝ K) (hlip : LipschitzOnWith L F K)
    (hτ : 0 ≤ τ) (hx : x ∈ K) :
    let r := ‖variationalInequalityNaturalMap K (fun z ↦ τ • F z) x‖
    (1 - τ * (L : ℝ)) * r ≤ dist x (extragradientStep K F τ x) ∧
      dist x (extragradientStep K F τ x) ≤ (1 + τ * (L : ℝ)) * r := by
  let y := bestApprox K (x - τ • F x)
  let z := extragradientStep K F τ x
  have hh := norm_extragradientStep_sub_predictor_le hcl hK hlip hτ hx
  change ‖z - y‖ ≤ (τ * (L : ℝ)) * ‖x - y‖ at hh
  change (1 - τ * (L : ℝ)) * ‖x - y‖ ≤ dist x z ∧
    dist x z ≤ (1 + τ * (L : ℝ)) * ‖x - y‖
  rw [dist_eq_norm]
  constructor
  · linarith only [hh, norm_sub_le_norm_sub_add_norm_sub x z y]
  · have ht := norm_sub_le_norm_sub_add_norm_sub x y z
    rw [norm_sub_rev y z] at ht
    linarith only [hh, ht]

/-- The extragradient step decreases the squared distance to the solution set
by a positive multiple of the squared displacement. -/
theorem infDist_sq_extragradientStep_decrease [CompleteSpace E] [ProperSpace E]
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : IsPseudoMonotoneOnSolutions F K)
    (hlip : LipschitzOnWith L F K) (hτ : 0 ≤ τ) (hτL : τ * (L : ℝ) < 1) (hx : x ∈ K) :
    let S := {a | IsVariationalInequalitySolution F 0 0 K a}
    infDist (extragradientStep K F τ x) S ^ 2 ≤
      infDist x S ^ 2 - ((1 - τ * (L : ℝ)) / 2) * dist x (extragradientStep K F τ x) ^ 2 := by
  let S := {a | IsVariationalInequalitySolution F 0 0 K a}
  let r := ‖variationalInequalityNaturalMap K (fun z ↦ τ • F z) x‖
  let t := τ * (L : ℝ)
  let z := extragradientStep K F τ x
  have ht : 0 ≤ t := mul_nonneg hτ L.2
  have hS : IsClosed S := isClosed_setOf_isVariationalInequalitySolution_zero_zero
    hcl hlip.continuousOn
  obtain ⟨a, ha, hdist⟩ := hS.exists_infDist_eq_dist hF.1 x
  have hdesc := norm_sub_sq_extragradient_le hcl hK hF hlip hτ ha hx
  change ‖z - a‖ ^ 2 ≤ ‖x - a‖ ^ 2 - (1 - t ^ 2) * r ^ 2 at hdesc
  have hupper : dist x z ≤ (1 + t) * r :=
    (extragradientStep_residual_bounds hcl hK hlip hτ hx).2
  have hsq := (sq_le_sq₀ dist_nonneg
    (mul_nonneg (by linarith only [ht]) (norm_nonneg _))).mpr hupper
  have hcoeff : ((1 - t) / 2) * (1 + t) ^ 2 ≤ 1 - t ^ 2 := by
    nlinarith only [mul_nonneg (sq_nonneg (1 - t)) (show 0 ≤ 1 + t by linarith only [ht])]
  have hs : ((1 - t) / 2) * dist x z ^ 2 ≤ (1 - t ^ 2) * r ^ 2 := by
    calc
      _ ≤ ((1 - t) / 2) * (((1 + t) * r) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (half_pos (sub_pos.mpr hτL)).le
      _ = (((1 - t) / 2) * (1 + t) ^ 2) * r ^ 2 := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hδ := (sq_le_sq₀ infDist_nonneg dist_nonneg).mpr
    (infDist_le_dist_of_mem (x := z) ha)
  rw [dist_eq_norm] at hδ hdist
  change infDist z S ^ 2 ≤ infDist x S ^ 2 - ((1 - t) / 2) * dist x z ^ 2
  rw [hdist]
  linarith only [hδ, hdesc, hs]

set_option maxHeartbeats 800000 in
-- The proof combines the step map with the three residual comparisons.
/-- A local natural-residual error bound gives R-linear convergence of the
extragradient iterates to a solution. -/
theorem IsExtragradientIteration.exists_rLinear_solution [CompleteSpace E] [ProperSpace E]
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : IsPseudoMonotoneOnSolutions F K)
    (hlip : LipschitzOnWith L F K) (hτL : τ * (L : ℝ) < 1)
    {u v : ℕ → E} (hiter : IsExtragradientIteration K F τ u v)
    (herror : ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ y ∈ K,
      ‖variationalInequalityNaturalMap K F y‖ ≤ ε →
        infDist y {a | IsVariationalInequalitySolution F 0 0 K a} ≤
          C * ‖variationalInequalityNaturalMap K F y‖) :
    ∃ a, IsVariationalInequalitySolution F 0 0 K a ∧ IsRLinearConvergence u a := by
  let Φ := extragradientStep K F τ
  let S := {a | IsVariationalInequalitySolution F 0 0 K a}
  let ψ (z : E) := infDist z S ^ 2
  have hτ := hiter.2.1
  have hne : K.Nonempty := ⟨u 0, hiter.1⟩
  have hP := (lipschitzWith_bestApprox hne hcl hK).continuous
  let p (z : E) := bestApprox K (z - τ • F z)
  have hpK : MapsTo p K K := fun _ _ ↦ bestApprox_mem hne hcl hK _
  have hp : ContinuousOn p K :=
    hP.comp_continuousOn (continuousOn_id.sub (continuousOn_const.smul hlip.continuousOn))
  have hΦ : ContinuousOn Φ K :=
    hP.comp_continuousOn
      (continuousOn_id.sub (continuousOn_const.smul (hlip.continuousOn.comp hp hpK)))
  have hstep (k : ℕ) : u (k + 1) = Φ (u k) := by
    rw [(hiter.2.2 k).2, (hiter.2.2 k).1]
    rfl
  have hu (k : ℕ) : u k ∈ K := by
    cases k with
    | zero => exact hiter.1
    | succ j =>
      rw [hstep j]
      exact bestApprox_mem hne hcl hK _
  let θ := 1 - τ * (L : ℝ)
  have hθ : 0 < θ := sub_pos.mpr hτL
  let A := max 1 τ⁻¹ / θ
  have hA : 0 < A := div_pos (zero_lt_one.trans_le (le_max_left _ _)) hθ
  have hres (z : E) (hz : z ∈ K) :
      ‖variationalInequalityNaturalMap K F z‖ ≤ A * dist z (Φ z) := by
    have hs := (extragradientStep_residual_bounds hcl hK hlip hτ.le hz).1
    have hl : ‖variationalInequalityNaturalMap K (fun z ↦ τ • F z) z‖ ≤ dist z (Φ z) / θ := by
      apply (le_div_iff₀ hθ).mpr
      rwa [mul_comm]
    exact (norm_naturalMap_le_max_inv_mul_scaled hcl hK hz F hτ).trans
      ((mul_le_mul_of_nonneg_left hl (zero_lt_one.trans_le (le_max_left _ _)).le).trans_eq
        (by dsimp only [A]; ring))
  obtain ⟨C, hC, ε, hε, herror⟩ := herror
  have hlocal (z : E) (hz : z ∈ K) (hsmall : dist z (Φ z) ≤ ε / A) :
      min (ψ z) (ψ (Φ z)) ≤ (C * A) ^ 2 * dist z (Φ z) ^ 2 := by
    have hsmall' : A * dist z (Φ z) ≤ ε := by
      rw [mul_comm]
      exact (le_div_iff₀ hA).mp hsmall
    have hzε := (hres z hz).trans hsmall'
    have hh := (herror z hz hzε).trans (mul_le_mul_of_nonneg_left (hres z hz) hC.le)
    have hs : infDist z S ^ 2 ≤ ((C * A) * dist z (Φ z)) ^ 2 :=
      (sq_le_sq₀ infDist_nonneg (mul_nonneg (mul_nonneg hC.le hA.le) dist_nonneg)).mpr
        (hh.trans_eq (by ring))
    exact (min_le_left _ _).trans (hs.trans_eq (by rw [mul_pow]))
  obtain ⟨-, a, ha, hafix, hrate⟩ := rLinear_of_residual_decrease (ψ := ψ) hcl hΦ
    (fun _ _ ↦ sq_nonneg _) hu hstep (half_pos hθ) (sq_pos_of_pos (mul_pos hC hA))
    (div_pos hε hA) (fun _ hz ↦ infDist_sq_extragradientStep_decrease hcl hK hF hlip
      hτ.le hτL hz) hlocal
  refine ⟨a, (isVariationalInequalitySolution_iff_scaledNaturalMap_eq_zero hne hcl hK hτ).mpr
    (norm_eq_zero.mp ?_), hrate⟩
  have hh := (extragradientStep_residual_bounds hcl hK hlip hτ.le ha).1
  change θ * ‖variationalInequalityNaturalMap K (fun z ↦ τ • F z) a‖ ≤ dist a (Φ a) at hh
  rw [hafix, dist_self] at hh
  exact le_antisymm (nonpos_of_mul_nonpos_right hh hθ) (norm_nonneg _)
