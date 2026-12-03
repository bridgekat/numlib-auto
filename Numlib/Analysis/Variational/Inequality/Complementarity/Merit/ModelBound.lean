/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.RayJacobian

/-!
# Fischer–Burmeister model and gradient norms
-/

open InnerProductSpace Numlib.Optimization

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-- The first and second diagonal entries can be selected from different
admissible coefficient pairs at a degenerate coordinate. -/
def IsFischerBurmeisterDiagonalModel (F : E → E) (x : E) (H : E →L[ℝ] E) : Prop :=
  ∃ a b : ι → ℝ × ℝ, (∀ i, IsFischerBurmeisterWeights (x i, F x i) (a i)) ∧
    (∀ i, IsFischerBurmeisterWeights (x i, F x i) (b i)) ∧
    ∀ i v, H v i = (a i).1 * v i + (b i).2 * fderiv ℝ F x v i

omit [Fintype ι] in
/-- Joint coefficient selections are also separate diagonal selections. -/
theorem IsFischerBurmeisterLinearModel.isFischerBurmeisterDiagonalModel
    {F : E → E} {x : E} {H : E →L[ℝ] E}
    (h : IsFischerBurmeisterLinearModel F x H) : IsFischerBurmeisterDiagonalModel F x H := by
  obtain ⟨c, hc, hH⟩ := h
  exact ⟨c, c, hc, hc, hH⟩

private theorem norm_mul_coords_le (a : ι → ℝ) (ha : ∀ i, |a i| ≤ 2) (v : E) :
    ‖WithLp.toLp 2 (fun i ↦ a i * v i)‖ ≤ 2 * ‖v‖ := by
  calc
    _ ≤ ‖(2 : ℝ) • v‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      apply Finset.sum_le_sum
      intro i _
      change (a i * v i) ^ 2 ≤ ((2 : ℝ) * v i) ^ 2
      apply sq_le_sq.mpr
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)
    _ = _ := by simp [norm_smul]

/-- A diagonal FB model has operator norm at most twice one plus the norm
of the field derivative, in Euclidean norms. -/
theorem IsFischerBurmeisterDiagonalModel.norm_le
    {F : E → E} {x : E} {H : E →L[ℝ] E} (h : IsFischerBurmeisterDiagonalModel F x H) :
    ‖H‖ ≤ 2 * (1 + ‖fderiv ℝ F x‖) := by
  obtain ⟨a, b, ha, hb, hH⟩ := h
  have ha' (i : ι) : |(a i).1| ≤ 2 :=
    (le_max_left _ _).trans (ha i).bounds.2.2.1
  have hb' (i : ι) : |(b i).2| ≤ 2 :=
    (le_max_right _ _).trans (hb i).bounds.2.2.1
  apply H.opNorm_le_bound (by positivity)
  intro v
  let a' : E := WithLp.toLp 2 (fun i ↦ (a i).1 * v i)
  let b' : E := WithLp.toLp 2 (fun i ↦ (b i).2 * fderiv ℝ F x v i)
  have heq : H v = a' + b' := by
    ext i
    exact hH i v
  rw [heq]
  calc
    _ ≤ ‖a'‖ + ‖b'‖ := norm_add_le _ _
    _ ≤ 2 * ‖v‖ + 2 * ‖fderiv ℝ F x v‖ :=
      add_le_add (norm_mul_coords_le _ ha' v) (norm_mul_coords_le _ hb' _)
    _ ≤ 2 * ‖v‖ + 2 * (‖fderiv ℝ F x‖ * ‖v‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left ((fderiv ℝ F x).le_opNorm v) (by norm_num))
    _ = _ := by ring

/-- The smooth FB merit gradient is bounded by the residual norm times
a linear function of the norm of the field derivative. -/
theorem norm_gradient_fischerBurmeisterMerit_le {F : E → E} {x : E}
    (hF : DifferentiableAt ℝ F x) :
    ‖gradient (fischerBurmeisterMerit F) x‖ ≤
      2 * (1 + ‖fderiv ℝ F x‖) * ‖fischerBurmeisterResidual F x‖ := by
  let H := fischerBurmeisterRayJacobian F x 0
  have hH : IsFischerBurmeisterLinearModel F x H := by
    refine ⟨fun i ↦ fischerBurmeisterWeights (x i, F x i),
      fun i ↦ isFischerBurmeisterWeights_weights _, fun i v ↦ ?_⟩
    change fischerBurmeisterRayJacobian F x 0 v i = _
    rw [fischerBurmeisterRayJacobian_apply]
    by_cases hi : (x i, F x i) = (0 : ℝ × ℝ)
    · simp [hi]
      rfl
    · simp [hi]
  rw [← (toDual ℝ E).norm_map, toDual_gradient]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [fischerBurmeisterMerit_fderiv_eq_inner_of_model hF hH v]
  calc
    _ ≤ ‖fischerBurmeisterResidual F x‖ * ‖H v‖ := norm_inner_le_norm _ _
    _ ≤ ‖fischerBurmeisterResidual F x‖ * (‖H‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (H.le_opNorm v) (norm_nonneg _)
    _ ≤ ‖fischerBurmeisterResidual F x‖ * (2 * (1 + ‖fderiv ℝ F x‖) * ‖v‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        hH.isFischerBurmeisterDiagonalModel.norm_le (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

/-- A zero FB residual gives a zero gradient of the merit. -/
theorem gradient_fischerBurmeisterMerit_eq_zero_of_residual_eq_zero {F : E → E} {x : E}
    (hF : DifferentiableAt ℝ F x) (hx : fischerBurmeisterResidual F x = 0) :
    gradient (fischerBurmeisterMerit F) x = 0 := by
  have h := norm_gradient_fischerBurmeisterMerit_le hF
  rw [hx, norm_zero, mul_zero, norm_le_zero_iff] at h
  exact h

end Complementarity
