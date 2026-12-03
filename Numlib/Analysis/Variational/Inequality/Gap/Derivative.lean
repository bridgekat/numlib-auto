/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.Regularized
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Derivatives of the quadratic-regularized gap
-/

open Set Filter
open scoped Topology

namespace RegularizedGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K U : Set E} {A : E →ₗ[ℝ] E} {F : E → E}
  (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
  (hA : A.IsCoercive) (hS : A.IsSymmetric)

private noncomputable def loadedValue (s : E) : ℝ :=
  let y := AffineVI.coerciveProjection hne hcl hcv hA s
  inner ℝ s y - (1 / 2 : ℝ) * inner ℝ (A y) y

include hne hcl hcv hA hS

private theorem loadedValue_ge (s h : E) :
    loadedValue hne hcl hcv hA s +
      inner ℝ h (AffineVI.coerciveProjection hne hcl hcv hA s) ≤
        loadedValue hne hcl hcv hA (s + h) := by
  have hm := isMinOn_iff.mp (AffineVI.coerciveProjection_isMinOn hne hcl hcv hA hS (s + h))
    _ (AffineVI.coerciveProjection_spec hne hcl hcv hA s).1
  dsimp only [loadedValue]
  rw [inner_add_left]
  simp only [inner_add_left] at hm
  linarith only [hm]

private theorem hasFDerivAt_loadedValue (s : E) :
    HasFDerivAt (loadedValue hne hcl hcv hA)
      (innerSL ℝ (AffineVI.coerciveProjection hne hcl hcv hA s)) s := by
  let P := AffineVI.coerciveProjection hne hcl hcv hA
  let g := loadedValue hne hcl hcv hA
  obtain ⟨L, hL⟩ := AffineVI.exists_lipschitzWith_coerciveProjection hne hcl hcv hA
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hpos : 0 < (L : ℝ) + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hε hpos)] with h hh
  change ‖g (s + h) - g s - inner ℝ (P s) h‖ ≤ ε * ‖h‖
  have hl := loadedValue_ge hne hcl hcv hA hS s h
  change g s + inner ℝ h (P s) ≤ g (s + h) at hl
  rw [real_inner_comm (P s) h] at hl
  have hu := loadedValue_ge hne hcl hcv hA hS (s + h) (-h)
  rw [add_neg_cancel_right, inner_neg_left, real_inner_comm (P (s + h)) h] at hu
  change g (s + h) - inner ℝ (P (s + h)) h ≤ g s at hu
  have hr : 0 ≤ g (s + h) - g s - inner ℝ (P s) h := by linarith only [hl]
  rw [Real.norm_eq_abs, abs_of_nonneg hr]
  calc
    _ ≤ inner ℝ (P (s + h) - P s) h := by rw [inner_sub_left]; linarith only [hu]
    _ ≤ ‖P (s + h) - P s‖ * ‖h‖ := real_inner_le_norm _ _
    _ ≤ ((L : ℝ) * ‖h‖) * ‖h‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [add_sub_cancel_left] using hL.norm_sub_le (s + h) s
    _ ≤ ε * ‖h‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hb : ‖h‖ < ε / ((L : ℝ) + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hh
      have hε' := (lt_div_iff₀ hpos).mp hb
      nlinarith only [hε', norm_nonneg h]

private theorem contDiff_loadedValue : ContDiff ℝ 1 (loadedValue hne hcl hcv hA) := by
  have hd := hasFDerivAt_loadedValue hne hcl hcv hA hS
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun s => (hd s).differentiableAt, ?_⟩
  have he : fderiv ℝ (loadedValue hne hcl hcv hA) =
      fun s => innerSL ℝ (AffineVI.coerciveProjection hne hcl hcv hA s) :=
    funext fun s => (hd s).fderiv
  rw [he]
  obtain ⟨_, hL⟩ := AffineVI.exists_lipschitzWith_coerciveProjection hne hcl hcv hA
  exact (innerSL ℝ).continuous.comp hL.continuous

private theorem value_eq_loadedValue (x : E) :
    value K A F x = (inner ℝ (F x) x - (1 / 2 : ℝ) * inner ℝ (A x) x) +
      loadedValue hne hcl hcv hA (A x - F x) := by
  rw [value_eq_objective_maximizer hne hcl hcv hA hS, objective_decomp hS]
  rfl

/-- If the field is continuously differentiable on a domain, the regularized gap is as well. -/
theorem contDiffOn_value (hF : ContDiffOn ℝ 1 F U) : ContDiffOn ℝ 1 (value K A F) U := by
  have hA' : ContDiffOn ℝ 1 (fun x => A x) U := A.toContinuousLinearMap.contDiff.contDiffOn
  apply ((hF.inner ℝ contDiffOn_id).sub
    (contDiffOn_const.mul (hA'.inner ℝ contDiffOn_id)) |>.add
      ((contDiff_loadedValue hne hcl hcv hA hS).comp_contDiffOn (hA'.sub hF))).congr
  exact fun x _ => value_eq_loadedValue hne hcl hcv hA hS x

/-- At a differentiability point of the field, the gap gradient is the partial gradient of
the objective evaluated at its unique maximizing point. -/
theorem hasGradientAt_value {x : E} {D : E →L[ℝ] E} (hF : HasFDerivAt F D x) :
    HasGradientAt (value K A F)
      (F x + D.adjoint (x - maximizer hne hcl hcv hA F x) -
        A (x - maximizer hne hcl hcv hA F x)) x := by
  let y := maximizer hne hcl hcv hA F x
  let B := A.toContinuousLinearMap
  have hB : HasFDerivAt (fun z => A z) B x := B.hasFDerivAt
  have hid : HasFDerivAt id (ContinuousLinearMap.id ℝ E) x := hasFDerivAt_id x
  have hbase := (hF.inner (𝕜 := ℝ) hid).sub ((hB.inner (𝕜 := ℝ) hid).const_mul (1 / 2 : ℝ))
  have hg := (hasFDerivAt_loadedValue hne hcl hcv hA hS (A x - F x)).comp x (hB.sub hF)
  have hd := hbase.add hg
  rw [hasGradientAt_iff_hasFDerivAt]
  have he : value K A F =
      (fun z => (inner ℝ (F z) z - (1 / 2 : ℝ) * inner ℝ (A z) z) +
        loadedValue hne hcl hcv hA (A z - F z)) :=
    funext (value_eq_loadedValue hne hcl hcv hA hS)
  rw [he]
  convert hd using 1
  · rfl
  ext d
  change inner ℝ (F x + D.adjoint (x - y) - A (x - y)) d =
    (inner ℝ (F x) d + inner ℝ (D d) x) -
      (1 / 2 : ℝ) * (inner ℝ (A x) d + inner ℝ (A d) x) + inner ℝ y (A d - D d)
  rw [inner_sub_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    inner_sub_left, map_sub, inner_sub_left, inner_sub_right]
  have hDx := real_inner_comm x (D d)
  have hDy := real_inner_comm y (D d)
  have hAx := (hS x d).trans (real_inner_comm (A d) x)
  have hAy := hS y d
  linarith only [hDx, hDy, hAx, hAy]

end RegularizedGap
