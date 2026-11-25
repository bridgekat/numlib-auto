/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.Condition2x2
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ParallelogramError

/-! # Shape regularity of affine parallelogram charts

The two columns of the chart derivative are half the incident edge vectors.
The adjugate preserves the Frobenius norm in two dimensions, and the
determinant is one quarter of the product of the edge lengths and the sine
of their included angle.
-/

open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace ElmanSilvesterWathen.Chapter01

open EuclideanSpace Matrix

noncomputable section

local notation "V" => FlowSpace 2

private theorem abs_cross_eq_sin_mul_norms (x y : V) :
    |x 0 * y 1 - x 1 * y 0| =
      Real.sin (InnerProductGeometry.angle x y) * (‖x‖ * ‖y‖) := by
  rw [InnerProductGeometry.sin_angle_mul_norm_mul_norm]
  have h : ⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ - ⟪x, y⟫_ℝ * ⟪x, y⟫_ℝ =
      (x 0 * y 1 - x 1 * y 0) ^ 2 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    ring
  rw [h, Real.sqrt_sq_eq_abs]

/-- The absolute determinant of the parallelogram chart is one quarter of the
product of the incident edge lengths and the sine of the included angle. -/
theorem abs_det_quadrilateralJacobian_parallelogram_eq_sin {v : Fin 4 → V}
    (hp : v 0 + v 2 = v 1 + v 3) :
    |(quadrilateralJacobian v 0).det| =
      Real.sin (EuclideanGeometry.angle (v 1) (v 0) (v 3)) *
        (dist (v 1) (v 0) * dist (v 3) (v 0)) / 4 := by
  rw [← quadrilateralJacobian_of_parallelogram v hp (quadrilateralReferenceVertex 0),
    quadrilateralJacobian_det_at_vertex, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  simp only [zero_add]
  rw [triangleJacobian_det, EuclideanGeometry.angle]
  simpa only [dist_eq_norm, vsub_eq_sub, PiLp.sub_apply] using
    congrArg (fun t : ℝ => t / 4) (abs_cross_eq_sin_mul_norms (v 1 - v 0) (v 3 - v 0))

private theorem frobenius_sq_parallelogram {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (hp : v 0 + v 2 = v 1 + v 3) :
    ‖(quadrilateralJacobian v 0)ᵀ‖ ^ 2 = (dist (v 1) (v 0) ^ 2 + dist (v 3) (v 0) ^ 2) / 4 := by
  have hcol (j : Fin 2) :
      (WithLp.toLp 2 (fun i => (quadrilateralJacobian v 0)ᵀ i j) : V) =
        parallelogramLinearPart hv (EuclideanSpace.single j 1) := by
    change _ = WithLp.toLp 2 ((quadrilateralJacobian v 0)ᵀ *ᵥ Pi.single j 1)
    rw [Matrix.mulVec_single_one]
    rfl
  rw [Matrix.frobenius_norm_sq_eq_sum_norm_sq_col]
  simp_rw [hcol, parallelogramLinearPart_single hv hp, norm_smul]
  simp [Fin.sum_univ_two, dist_eq_norm, mul_pow]
  ring

private theorem sum_sq_le_of_edge_ratio {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hρ : max a b / min a b ≤ ρ) :
    a ^ 2 + b ^ 2 ≤ 2 * ρ * (a * b) := by
  have hm : 0 < min a b := lt_min ha hb
  have hr := (div_le_iff₀ hm).mp hρ
  have ht : 0 ≤ max a b := ha.le.trans (le_max_left _ _)
  calc
    a ^ 2 + b ^ 2 ≤ (max a b) ^ 2 + (max a b) ^ 2 :=
      add_le_add (pow_le_pow_left₀ ha.le (le_max_left _ _) 2)
        (pow_le_pow_left₀ hb.le (le_max_right _ _) 2)
    _ = (2 * max a b) * max a b := by ring
    _ ≤ (2 * max a b) * (ρ * min a b) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 2 * ρ * (a * b) := by
      rw [← max_mul_min a b]
      ring

/-- **Remark 1.20** of [elman2014finite]. If the longer-to-shorter incident
edge ratio is at most $\rho$ and the sine of the included angle is at least
$s>0$, then the affine chart has Euclidean condition number at most $2\rho/s$. -/
theorem parallelogramLinearPart_condition_le_of_edgeRatio_sin {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (hp : v 0 + v 2 = v 1 + v 3)
    {ρ s : ℝ} (hs : 0 < s)
    (hρ : max (dist (v 1) (v 0)) (dist (v 3) (v 0)) /
      min (dist (v 1) (v 0)) (dist (v 3) (v 0)) ≤ ρ)
    (hθ : s ≤ Real.sin (EuclideanGeometry.angle (v 1) (v 0) (v 3))) :
    ‖((parallelogramLinearPart hv).symm : V →L[ℝ] V)‖ *
      ‖(parallelogramLinearPart hv : V →L[ℝ] V)‖ ≤ 2 * ρ / s := by
  let a := dist (v 1) (v 0)
  let b := dist (v 3) (v 0)
  let t := Real.sin (EuclideanGeometry.angle (v 1) (v 0) (v 3))
  let A := (quadrilateralJacobian v 0)ᵀ
  have hdet : |A.det| = t * (a * b) / 4 := by
    rw [show A.det = (quadrilateralJacobian v 0).det from Matrix.det_transpose _]
    exact abs_det_quadrilateralJacobian_parallelogram_eq_sin hp
  have hdetpos : 0 < |A.det| := by
    have hn := quadrilateralJacobian_det_ne_zero_of_convex_vertices hv 0 (fun _ => by norm_num)
    exact abs_pos.mpr (by simpa [A, Matrix.det_transpose] using hn)
  have ht : 0 < t := hs.trans_le hθ
  have hab : 0 < a * b := by
    rw [hdet, div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)] at hdetpos
    exact pos_of_mul_pos_right hdetpos ht.le
  have ha : 0 < a := pos_of_mul_pos_left hab dist_nonneg
  have hb : 0 < b := pos_of_mul_pos_right hab dist_nonneg
  have hcond : (parallelogramLinearPart hv).condNumber = Matrix.condNumberLp 2 A := by
    unfold parallelogramLinearPart
    exact Matrix.condNumber_lpEquiv 2 _
  have hnum : a ^ 2 + b ^ 2 ≤ 2 * ρ * (a * b) := sum_sq_le_of_edge_ratio ha hb hρ
  have hden : s * (a * b) ≤ t * (a * b) :=
    mul_le_mul_of_nonneg_right hθ (by positivity)
  calc
    _ = Matrix.condNumberLp 2 A := by
      rw [← hcond, ContinuousLinearEquiv.condNumber, mul_comm]
    _ ≤ ‖A‖ ^ 2 / |A.det| := Matrix.condNumberLp_two_le_frobenius_sq_div_abs_det _
    _ = (a ^ 2 + b ^ 2) / (t * (a * b)) := by
      rw [hdet, show ‖A‖ ^ 2 = (a ^ 2 + b ^ 2) / 4 from frobenius_sq_parallelogram hv hp]
      ring
    _ ≤ (a ^ 2 + b ^ 2) / (s * (a * b)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ ≤ (2 * ρ * (a * b)) / (s * (a * b)) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = 2 * ρ / s := by field_simp [ha.ne', hb.ne', hs.ne']

/-- Lower bounds on the two adjacent angles also bound the sine of either angle
away from zero, since the angles are supplementary. -/
theorem parallelogram_sin_angle_lower_bound (v : Fin 4 → V) (hp : v 0 + v 2 = v 1 + v 3) {α : ℝ}
    (hα : 0 < α) (h₀ : α ≤ EuclideanGeometry.angle (v 1) (v 0) (v 3))
    (h₁ : α ≤ EuclideanGeometry.angle (v 0) (v 1) (v 2)) :
    0 < Real.sin α ∧ Real.sin α ≤ Real.sin (EuclideanGeometry.angle (v 1) (v 0) (v 3)) := by
  let t := EuclideanGeometry.angle (v 1) (v 0) (v 3)
  have hv : v 2 - v 1 = v 3 - v 0 := by
    have he := congrArg (fun z : V => z - v 0 - v 1) hp
    convert he using 1 <;> abel
  have hnext : EuclideanGeometry.angle (v 0) (v 1) (v 2) = Real.pi - t := by
    simp only [EuclideanGeometry.angle, vsub_eq_sub, t]
    rw [hv, ← neg_sub (v 1) (v 0), InnerProductGeometry.angle_neg_left]
  change α ≤ t at h₀
  rw [hnext] at h₁
  have hπ := Real.pi_pos
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hα (by linarith), ?_⟩
  change _ ≤ Real.sin t
  by_cases ht : t ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) ht h₀
  · rw [← Real.sin_pi_sub t]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h₁

/-- Uniform physical shape bounds supply exactly the affine chart hypothesis of the
homogeneous parallelogram Galerkin estimate. -/
theorem PoissonConvexQuadrilateralMesh.parallelogramBounds_of_edgeRatio_sin
    {Ω : TopologicalSpace.Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)
    {ρ s h : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < s) (hh : 0 ≤ h)
    (hp : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (hl : ∀ i, max (dist (M.vertex i 1) (M.vertex i 0)) (dist (M.vertex i 3) (M.vertex i 0)) ≤ h)
    (hr : ∀ i, max (dist (M.vertex i 1) (M.vertex i 0)) (dist (M.vertex i 3) (M.vertex i 0)) /
      min (dist (M.vertex i 1) (M.vertex i 0)) (dist (M.vertex i 3) (M.vertex i 0)) ≤ ρ)
    (hθ : ∀ i, s ≤
      Real.sin (EuclideanGeometry.angle (M.vertex i 1) (M.vertex i 0) (M.vertex i 3))) :
    M.ParallelogramBounds (2 * ρ / s) h where
  parallelogram := hp
  beta_nonneg := by positivity
  h_nonneg := hh
  edge_le i := by simpa only [dist_eq_norm] using hl i
  condition_le i :=
    parallelogramLinearPart_condition_le_of_edgeRatio_sin (M.strictConvex i) (hp i) hs (hr i) (hθ i)

/-- Uniform edge ratios and a positive minimum angle provide the chart bound
in Remark 1.20. The two adjacent angles suffice on each parallelogram. -/
theorem PoissonConvexQuadrilateralMesh.parallelogramBounds_of_edgeRatio_minAngle
    {Ω : TopologicalSpace.Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)
    {ρ α h : ℝ} (hρ : 0 ≤ ρ) (hα : 0 < α) (hαπ : α < Real.pi) (hh : 0 ≤ h)
    (hp : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (hl : ∀ i, max (dist (M.vertex i 1) (M.vertex i 0)) (dist (M.vertex i 3) (M.vertex i 0)) ≤ h)
    (hr : ∀ i, max (dist (M.vertex i 1) (M.vertex i 0)) (dist (M.vertex i 3) (M.vertex i 0)) /
      min (dist (M.vertex i 1) (M.vertex i 0)) (dist (M.vertex i 3) (M.vertex i 0)) ≤ ρ)
    (h₀ : ∀ i, α ≤ EuclideanGeometry.angle (M.vertex i 1) (M.vertex i 0) (M.vertex i 3))
    (h₁ : ∀ i, α ≤ EuclideanGeometry.angle (M.vertex i 0) (M.vertex i 1) (M.vertex i 2)) :
    M.ParallelogramBounds (2 * ρ / Real.sin α) h :=
  M.parallelogramBounds_of_edgeRatio_sin hρ (Real.sin_pos_of_pos_of_lt_pi hα hαπ) hh hp hl hr
    (fun i => (parallelogram_sin_angle_lower_bound (M.vertex i) (hp i) hα (h₀ i) (h₁ i)).2)

end

end ElmanSilvesterWathen.Chapter01
