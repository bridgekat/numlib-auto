/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecificLimits.Normed
import Numlib.Analysis.Analytic.Division.CoefficientTail

/-!
# Analytic evaluation of absolutely summable bivariate coefficients
-/

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace lp

private abbrev PlaneCoeffs := lp (fun _ : ℕ × ℕ ↦ ℝ) 1
private abbrev LineCoeffs := lp (fun _ : ℕ ↦ ℝ) 1

/-- Evaluate the absolute coefficient series against the two powers of its argument. -/
noncomputable def evaluatePlaneCoefficients (f : PlaneCoeffs) (z : ℝ × ℝ) : ℝ :=
  ∑' ij : ℕ × ℕ, (z.1 ^ ij.1 * z.2 ^ ij.2) * f ij

/-- A bivariate series with absolutely summable coefficients converges absolutely on the
closed unit bidisc. -/
theorem summable_planeCoefficients_eval (f : PlaneCoeffs) {z : ℝ × ℝ}
    (hx : ‖z.1‖ ≤ 1) (hy : ‖z.2‖ ≤ 1) :
    Summable fun ij : ℕ × ℕ ↦ ‖(z.1 ^ ij.1 * z.2 ^ ij.2) * f ij‖ := by
  have hf : Summable fun ij ↦ ‖f ij‖ := by
    simpa using (lp.memℓp f).summable (by simp : 0 < (1 : ENNReal).toReal)
  refine hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ij ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  calc
    _ ≤ (1 : ℝ) * 1 := mul_le_mul (pow_le_one₀ (norm_nonneg _) hx)
      (pow_le_one₀ (norm_nonneg _) hy) (pow_nonneg (norm_nonneg _) _) zero_le_one
    _ = 1 := one_mul _

private theorem analyticAt_bounded_power_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : ℕ → E) {C : ℝ} (hC : ∀ n, ‖c n‖ ≤ C) :
    AnalyticAt ℝ (fun x : ℝ ↦ ∑' n, x ^ n • c n) 0 := by
  let p : FormalMultilinearSeries ℝ ℝ E := fun n ↦
    ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n)
  have hp : 1 ≤ p.radius := by
    have hb (n : ℕ) : ‖p n‖ * (((1 : ℝ≥0) : ℝ) ^ n) ≤ C := by
      simpa [p] using hC n
    simpa using p.le_radius_of_bound C hb
  refine ((p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hp)).analyticAt).congr ?_
  exact Eventually.of_forall fun x ↦ tsum_congr fun n ↦ by
    simp [p, ContinuousMultilinearMap.mkPiRing_apply]

private theorem summable_bounded_power_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : ℕ → E) {C : ℝ} (hC : ∀ n, ‖c n‖ ≤ C)
    {x : ℝ} (hx : ‖x‖ < 1) :
    Summable fun n ↦ x ^ n • c n := by
  apply Summable.of_norm
  refine ((summable_geometric_of_lt_one (norm_nonneg _) hx).mul_right C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_left (hC n) (pow_nonneg (norm_nonneg _) _)

private noncomputable def planeRow (f : PlaneCoeffs) (i : ℕ) : LineCoeffs :=
  restrictByInjection (𝕜 := ℝ) (fun j ↦ (i, j)) (fun _ _ h ↦ (Prod.mk.inj h).2) f

private theorem norm_planeRow_le (f : PlaneCoeffs) (i : ℕ) : ‖planeRow f i‖ ≤ ‖f‖ := by
  let P : PlaneCoeffs →L[ℝ] LineCoeffs :=
    restrictByInjection (fun j ↦ (i, j)) (fun _ _ h ↦ (Prod.mk.inj h).2)
  change ‖P f‖ ≤ ‖f‖
  exact (P.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _)
    (norm_restrictByInjection_le_one _ _))

private noncomputable def lineCoefficient (j : ℕ) : LineCoeffs →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 j

private theorem norm_lineCoefficient_le (j : ℕ) : ‖lineCoefficient j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  exact lp.norm_apply_le_norm one_ne_zero f j

/-- The sum of an absolutely summable bivariate power series is analytic at the origin. -/
theorem analyticAt_evaluatePlaneCoefficients (f : PlaneCoeffs) :
    AnalyticAt ℝ (evaluatePlaneCoefficients f) (0, 0) := by
  let R (x : ℝ) : LineCoeffs := ∑' i, x ^ i • planeRow f i
  let L (y : ℝ) : LineCoeffs →L[ℝ] ℝ := ∑' j, y ^ j • lineCoefficient j
  have hR : AnalyticAt ℝ R 0 := analyticAt_bounded_power_sum _ (norm_planeRow_le f)
  have hL : AnalyticAt ℝ L 0 := analyticAt_bounded_power_sum _ norm_lineCoefficient_le
  let applyOp := ContinuousLinearMap.apply ℝ ℝ (E' := LineCoeffs)
  have hE : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ L z.2 (R z.1)) (0, 0) :=
    (applyOp.analyticAt_bilinear (R 0, L 0)).fun_comp_of_eq
      ((hR.fun_comp_of_eq analyticAt_fst rfl).prod (hL.fun_comp_of_eq analyticAt_snd rfl)) rfl
  apply hE.congr
  have hnear : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), ‖z‖ < 1 :=
    (show ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), z ∈ ball 0 1 from ball_mem_nhds _ zero_lt_one).mono
      fun _ hz ↦ mem_ball_zero_iff.mp hz
  filter_upwards [hnear] with z hz
  have hx : ‖z.1‖ < 1 := (norm_fst_le z).trans_lt hz
  have hy : ‖z.2‖ < 1 := (norm_snd_le z).trans_lt hz
  have hSX := summable_bounded_power_sum _ (norm_planeRow_le f) hx
  have hSY := summable_bounded_power_sum _ norm_lineCoefficient_le hy
  have hprod := (summable_planeCoefficients_eval f hx.le hy.le).of_norm
  have hinner (j : ℕ) : (R z.1) j = ∑' i, z.1 ^ i * f (i, j) := by
    have he := (lineCoefficient j).map_tsum hSX
    change (R z.1) j = _ at he
    rw [he]
    apply tsum_congr
    intro i
    rfl
  have hout := (ContinuousLinearMap.apply ℝ ℝ (R z.1)).map_tsum hSY
  change L z.2 (R z.1) = ∑' j, (z.2 ^ j • lineCoefficient j) (R z.1) at hout
  rw [hout]
  unfold evaluatePlaneCoefficients
  have hflip : (∑' ij : ℕ × ℕ, (z.1 ^ ij.1 * z.2 ^ ij.2) * f ij) =
      ∑' j, ∑' i, (z.1 ^ i * z.2 ^ j) * f (i, j) := by
    refine ((Equiv.prodComm ℕ ℕ).tsum_eq
      (fun ij ↦ (z.1 ^ ij.1 * z.2 ^ ij.2) * f ij)).symm.trans ?_
    exact hprod.prod_symm.tsum_prod
  rw [hflip]
  apply tsum_congr
  intro j
  change z.2 ^ j * (R z.1) j = _
  rw [hinner, ← tsum_mul_left]
  apply tsum_congr
  intro i
  ring

/-- Reading one vertical coefficient gives an analytic power series in the horizontal
variable. -/
theorem analyticAt_planeColumn (f : PlaneCoeffs) (j : ℕ) :
    AnalyticAt ℝ (fun x : ℝ ↦ ∑' i, x ^ i * f (i, j)) 0 :=
  analyticAt_bounded_power_sum (fun i ↦ f (i, j))
    (fun i ↦ lp.norm_apply_le_norm one_ne_zero f (i, j))

end lp
