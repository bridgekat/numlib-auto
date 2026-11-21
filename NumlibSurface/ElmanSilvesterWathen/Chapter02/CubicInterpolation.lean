/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BrickInterpolation
import NumlibSurface.ElmanSilvesterWathen.Chapter02.BrickConformingSpace

/-! # First-order interpolation on physical cubes -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Approximation Polynomial

noncomputable section

local notation "V" => FlowSpace 3
local notation "Corner" => (Fin 2 × Fin 2 × Fin 2)

/-- The local interpolant through the eight physical corner values. -/
def poissonBrickQ1Interpolate (c : V) (h : ℝ) (u : V → ℝ) : V → ℝ :=
  nodalInterp (poissonBrickQ1Vertex c h) (poissonBrickQ1Shape c h) u

private def brickCubeScale (h : ℝ) (hh : 0 < h) : V ≃L[ℝ] V :=
  (LinearEquiv.smulOfNeZero ℝ V (h / 2) (by positivity)).toContinuousLinearEquiv

private theorem brickCubeScale_apply (h : ℝ) (hh : 0 < h) (x : V) :
    brickCubeScale h hh x = (h / 2) • x := rfl

private theorem brickCubeScale_symm_apply (h : ℝ) (hh : 0 < h) (x : V) :
    (brickCubeScale h hh).symm x = (h / 2)⁻¹ • x := rfl

private theorem brickCubeScale_image (c : V) {h : ℝ} (hh : 0 < h) :
    (fun x => brickCubeScale h hh x + c) '' (poissonReferenceBrick : Set V) =
      poissonBrickQ1Interior c h := by
  let T := brickCubeScale h hh
  have hh₂ : 0 < h / 2 := by positivity
  have hxy (x : V) : T x + c ∈ poissonBrickQ1Interior c h ↔ x ∈ poissonReferenceBrick := by
    simp only [poissonBrickQ1Interior, poissonReferenceBrick, EuclideanSpace.mem_axisBox, T,
      brickCubeScale_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor
    · intro hx i
      have hi := hx i
      have hlo : (h / 2) * (-1) < (h / 2) * x i := by linarith only [hi.1]
      have hhi : (h / 2) * x i < (h / 2) * 1 := by linarith only [hi.2]
      exact ⟨lt_of_mul_lt_mul_left hlo hh₂.le, lt_of_mul_lt_mul_left hhi hh₂.le⟩
    · intro hx i
      constructor
      · have ht := mul_lt_mul_of_pos_left (hx i).1 hh₂
        linarith only [ht]
      · have ht := mul_lt_mul_of_pos_left (hx i).2 hh₂
        linarith only [ht]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hxy y).2 hy
  · intro hx
    let y := T.symm (x - c)
    have he : T y + c = x := by simp [y]
    exact ⟨y, (hxy y).1 (he ▸ hx), he⟩

private theorem brickInterior_ball (c : V) {h : ℝ} (hh : 0 < h) :
    Metric.closedBall c ((h / 2) / 2) ⊆ poissonBrickQ1Interior c h := by
  intro x hx
  apply EuclideanSpace.mem_axisBox.2
  intro i
  have he : ‖x - c‖ ≤ h / 2 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hi := (PiLp.norm_apply_le (p := 2) (x - c) i).trans he
  simp only [PiLp.sub_apply, Real.norm_eq_abs] at hi
  exact ⟨by linarith only [(abs_le.mp hi).1, hh], by linarith only [(abs_le.mp hi).2, hh]⟩

private theorem brickInterior_diam_le (c : V) {h : ℝ} (hh : 0 < h) :
    Metric.diam (poissonBrickQ1Interior c h : Set V) ≤ 3 * h := by
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  have hcoord (i : Fin 3) : ‖(x - y) i‖ ≤ h := by
    have hx' := EuclideanSpace.mem_axisBox.1 hx i
    have hy' := EuclideanSpace.mem_axisBox.1 hy i
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith only [hx'.1, hy'.2], by linarith only [hx'.2, hy'.1]⟩
  rw [dist_eq_norm]
  exact (PiLp.norm_le_sum_norm (x - y)).trans (by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] using
      (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => hcoord i))

private def brickCornerCoords : Corner ≃ (Fin 3 → Fin 2) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun i := (i 0, i 1, i 2)
  left_inv := by rintro ⟨p, q, r⟩; rfl
  right_inv := by intro i; funext j; fin_cases j <;> rfl

private theorem q1Axis_lagrange_eval (p : Fin 2) (t : ℝ) :
    (Lagrange.basis Finset.univ q1Axis p).eval t = (1 + q1Axis p * t) / 2 := by
  have hU : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [hU]
  fin_cases p
  · change (Lagrange.basis {0, 1} q1Axis 0).eval t = (1 + q1Axis 0 * t) / 2
    rw [Lagrange.basis, Finset.erase_insert (by decide), Finset.prod_singleton]
    norm_num [Lagrange.basisDivisor, q1Axis]
    ring
  · change (Lagrange.basis {0, 1} q1Axis 1).eval t = (1 + q1Axis 1 * t) / 2
    rw [Finset.pair_comm, Lagrange.basis, Finset.erase_insert (by decide), Finset.prod_singleton]
    norm_num [Lagrange.basisDivisor, q1Axis]
    ring

private theorem q1AxisHat_affine_match (p : Fin 2) (c x : ℝ) {h : ℝ} (hh : 0 < h) :
    (Lagrange.basis Finset.univ q1Axis p).eval ((h / 2)⁻¹ * (x - c)) =
      rectangleAxisHat p c h x := by
  rw [q1Axis_lagrange_eval, rectangleAxisHat, poissonUnitIntervalHat_affine]
  fin_cases p <;> norm_num [q1Axis, rectangleAxisSlope] <;> field_simp [hh.ne'] <;> ring

private theorem brickQ1Interpolate_eq_affine (c : V) {h : ℝ} (hh : 0 < h) (u : V → ℝ) :
    poissonBrickQ1Interpolate c h u =
      poissonBrickTensorInterpolate (brickCubeScale h hh) c q1Axis u := by
  let T := brickCubeScale h hh
  have haxis (j : Fin 2) (z : ℝ) :
      h / 2 * q1Axis j + z = z - h / 2 + (j : ℕ) * h := by
    fin_cases j <;> norm_num [q1Axis] <;> ring
  have hv (p : Corner) : T (poissonReferenceBrickTensorNode q1Axis (brickCornerCoords p)) + c =
      poissonBrickQ1Vertex c h p := by
    ext a
    dsimp only [T]
    rw [PiLp.add_apply, brickCubeScale_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases a
    · exact haxis p.1 (c 0)
    · exact haxis p.2.1 (c 1)
    · exact haxis p.2.2 (c 2)
  have hs (p : Corner) (x : V) : TensorLagrange.shape q1Axis (brickCornerCoords p)
      (fun j => T.symm (x - c) j) = poissonBrickQ1Shape c h p x := by
    simp only [TensorLagrange.shape, Fin.prod_univ_three, T, brickCubeScale_symm_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    change (Lagrange.basis Finset.univ q1Axis p.1).eval ((h / 2)⁻¹ * (x 0 - c 0)) *
      (Lagrange.basis Finset.univ q1Axis p.2.1).eval ((h / 2)⁻¹ * (x 1 - c 1)) *
      (Lagrange.basis Finset.univ q1Axis p.2.2).eval ((h / 2)⁻¹ * (x 2 - c 2)) = _
    simp only [q1AxisHat_affine_match _ _ _ hh, poissonBrickQ1Shape, mul_assoc]
  funext x
  have he := Equiv.sum_comp brickCornerCoords (fun i =>
    TensorLagrange.shape q1Axis i (fun j => T.symm (x - c) j) *
      u (T (poissonReferenceBrickTensorNode q1Axis i) + c))
  simpa only [poissonBrickQ1Interpolate, poissonBrickTensorInterpolate, nodalInterp_apply,
    smul_eq_mul, Function.comp_apply, hv, hs, T] using he

/-- First-order gradient approximation by the trilinear interpolant
on each physical cube, with a constant independent of its width and center. -/
theorem poissonBrickQ1Interpolate_gradient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : V) (h : ℝ), 0 < h → ∀ u : V → ℝ,
      MemSobolev u 2 2 (poissonBrickQ1Interior c h) volume →
      ContinuousOn u (closure (poissonBrickQ1Interior c h : Set V)) →
      sobolevSeminorm (u - poissonBrickQ1Interpolate c h u) 1 2 (poissonBrickQ1Interior c h) volume
        ≤ ENNReal.ofReal (C * h) * sobolevSeminorm u 2 2 (poissonBrickQ1Interior c h) volume := by
  have haxis : Function.Injective q1Axis := q1Axis_injective
  have ha (i : Fin 2) : q1Axis i ∈ Icc (-1 : ℝ) 1 := by fin_cases i <;> norm_num [q1Axis]
  obtain ⟨C, hC, hbound⟩ := poissonBrickTensorInterpolate_affine_bound (k := 1) (m := 1)
    (by norm_num) (by norm_num) q1Axis haxis ha
  refine ⟨18 * C, by positivity, fun c h hh u hu hc => ?_⟩
  let K := poissonBrickQ1Interior c h
  let T := brickCubeScale h hh
  have he := hbound T c K (brickCubeScale_image c hh) (by positivity : 0 < h / 2)
    (brickInterior_ball c hh) u hu hc
  rw [← brickQ1Interpolate_eq_affine c hh u] at he
  refine he.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  rw [pow_one]
  apply (div_le_iff₀ (by positivity : 0 < h / 2)).2
  have hd := pow_le_pow_left₀ Metric.diam_nonneg (brickInterior_diam_le c hh) 2
  nlinarith only [mul_le_mul_of_nonneg_left hd hC]

end
end ElmanSilvesterWathen.Chapter02
