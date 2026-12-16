/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.CondNumber
import Numlib.LinearAlgebra.Matrix.Decomposition.QR
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearGalerkinError

/-!
# Elman, Silvester and Wathen, Chapter 1: Geometric scaling of bilinear quadrilateral charts

The longest physical side controls the chart derivatives and the upper determinant bound. A lower
bound on the four corner determinants propagates to the closed reference square and controls the
inverse Jacobian. This material accompanies Chapter 1 of [elman2014finite].
-/

open scoped Matrix.Norms.Frobenius InnerProductSpace

noncomputable section

namespace ElmanSilvesterWathen.Chapter01

open EuclideanSpace Matrix Set

local notation "V" => FlowSpace 2

/-- The maximum of the four consecutive physical vertex distances. -/
def quadrilateralLongestSide (v : Fin 4 → V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 => dist (v i) (v (i + 1)))

/-- Each cyclic side is bounded by the longest-side scale. -/
theorem dist_vertex_succ_le_quadrilateralLongestSide (v : Fin 4 → V) (i : Fin 4) :
    dist (v i) (v (i + 1)) ≤ quadrilateralLongestSide v :=
  Finset.le_sup' (fun j : Fin 4 => dist (v j) (v (j + 1))) (Finset.mem_univ i)

/-- A bound on the longest side bounds every cyclic side, and conversely. -/
theorem quadrilateralLongestSide_le_iff (v : Fin 4 → V) (h : ℝ) :
    quadrilateralLongestSide v ≤ h ↔ ∀ i, dist (v i) (v (i + 1)) ≤ h := by
  simp [quadrilateralLongestSide, Finset.sup'_le_iff]

/-- Some cyclic physical side realizes the length scale. -/
theorem exists_eq_quadrilateralLongestSide (v : Fin 4 → V) :
    ∃ i, quadrilateralLongestSide v = dist (v i) (v (i + 1)) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin 4 => dist (v j) (v (j + 1)))
  exact ⟨i, hi⟩

/-- The longest-side scale is nonnegative for any four vertices. -/
theorem quadrilateralLongestSide_nonneg (v : Fin 4 → V) : 0 ≤ quadrilateralLongestSide v :=
  dist_nonneg.trans (dist_vertex_succ_le_quadrilateralLongestSide v 0)

/-- Strict convexity gives a positive physical side length scale. -/
theorem quadrilateralLongestSide_pos {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v) :
    0 < quadrilateralLongestSide v := by
  have hdet : (triangleJacobian (v 0) (v 1) (v 3)).det ≠ 0 := by
    rcases hv with h | h
    · exact (h 0 3 (by decide) (by decide)).ne'
    · exact (h 0 3 (by decide) (by decide)).ne
  have hne : v 0 ≠ v 1 := by
    intro he
    apply hdet
    rw [triangleJacobian_det, he]
    ring
  exact (dist_pos.mpr hne).trans_le (dist_vertex_succ_le_quadrilateralLongestSide v 0)

private theorem reference_weights (x : V) (hx : x ∈ quadrilateralReferenceCell) :
    (∀ i, 0 ≤ quadrilateralShape i x.ofLp) ∧
      ∑ i, quadrilateralShape i x.ofLp = 1 := by
  have he : x.ofLp = ![x 0, x 1] := by
    funext j
    fin_cases j <;> rfl
  have hx₀ : x 0 ∈ Icc (-1 : ℝ) 1 := hx 0
  have hx₁ : x 1 ∈ Icc (-1 : ℝ) 1 := hx 1
  have h00 := sub_nonpos.mpr hx₀.2
  have h10 := sub_nonpos.mpr hx₁.2
  have h01 : 0 ≤ x 0 + 1 := by linarith [hx₀.1]
  have h11 : 0 ≤ x 1 + 1 := by linarith [hx₁.1]
  rw [he]
  constructor
  · intro i
    rw [equation_1_26]
    fin_cases i
    · exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos h00 h10) (by norm_num)
    · exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h01) h10) (by norm_num)
    · exact div_nonneg (mul_nonneg h01 h11) (by norm_num)
    · exact div_nonneg (mul_nonneg (neg_nonneg.mpr h00) h11) (by norm_num)
  · simp [Fin.sum_univ_four, equation_1_26]
    ring

/-- The cyclic reference vertices belong to the closed square. -/
theorem quadrilateralReferenceVertex_mem_cell (i : Fin 4) :
    quadrilateralReferenceVertex i ∈ quadrilateralReferenceCell := by
  have hi := quadrilateralReferenceEdgePoint_mem i (t := -1) (by norm_num)
  simpa [affineEdgePoint] using hi

/-- A cyclic strictly convex cell has a common determinant sign. A lower absolute
determinant bound at its four corners therefore holds throughout the square. -/
theorem quadrilateralJacobian_abs_det_lower_of_corners {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) {a : ℝ}
    (hc : ∀ i, a ≤ |(quadrilateralJacobian v (quadrilateralReferenceVertex i)).det|)
    {x : V} (hx : x ∈ quadrilateralReferenceCell) : a ≤ |(quadrilateralJacobian v x).det| := by
  obtain ⟨hn, hs⟩ := reference_weights x hx
  have hl : a ≤ ∑ i, quadrilateralShape i x.ofLp *
      |(quadrilateralJacobian v (quadrilateralReferenceVertex i)).det| := calc
    a = ∑ i, quadrilateralShape i x.ofLp * a := by rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hn i)
  rcases quadrilateralJacobian_sign_of_convex_vertices hv with hpos | hneg
  · have hcorner (i : Fin 4) := abs_of_pos (hpos _ (quadrilateralReferenceVertex_mem_cell i))
    simp_rw [hcorner] at hl
    rw [abs_of_pos (hpos x hx), quadrilateralJacobian_det_interpolate]
    exact hl
  · have hcorner (i : Fin 4) := abs_of_neg (hneg _ (quadrilateralReferenceVertex_mem_cell i))
    simp_rw [hcorner, mul_neg, Finset.sum_neg_distrib] at hl
    rw [abs_of_neg (hneg x hx), quadrilateralJacobian_det_interpolate]
    exact hl

private def jacobianRow (v : Fin 4 → V) (x : V) (i : Fin 2) : V :=
  WithLp.toLp 2 (fun j => quadrilateralJacobian v x i j)

private theorem jacobianRow_zero (v : Fin 4 → V) (x : V) :
    jacobianRow v x 0 =
      ((1 - x 1) / 4) • (v 1 - v 0) + ((1 + x 1) / 4) • (v 2 - v 3) := by
  ext j
  change (1 / 4 : ℝ) * (-v 0 j + v 1 j + v 2 j - v 3 j) +
    x 1 * ((1 / 4 : ℝ) * (v 0 j - v 1 j + v 2 j - v 3 j)) =
      ((1 - x 1) / 4) * (v 1 j - v 0 j) + ((1 + x 1) / 4) * (v 2 j - v 3 j)
  ring

private theorem jacobianRow_one (v : Fin 4 → V) (x : V) :
    jacobianRow v x 1 =
      ((1 - x 0) / 4) • (v 3 - v 0) + ((1 + x 0) / 4) • (v 2 - v 1) := by
  ext j
  change (1 / 4 : ℝ) * (-v 0 j - v 1 j + v 2 j + v 3 j) +
    x 0 * ((1 / 4 : ℝ) * (v 0 j - v 1 j + v 2 j - v 3 j)) =
      ((1 - x 0) / 4) * (v 3 j - v 0 j) + ((1 + x 0) / 4) * (v 2 j - v 1 j)
  ring

private theorem norm_blend_edges_le {a b : V} {t h : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (ha : ‖a‖ ≤ h) (hb : ‖b‖ ≤ h) :
    ‖((1 - t) / 4) • a + ((1 + t) / 4) • b‖ ≤ h / 2 := by
  have hl : 0 ≤ (1 - t) / 4 := by linarith [ht.2]
  have hr : 0 ≤ (1 + t) / 4 := by linarith [ht.1]
  calc
    _ ≤ ‖((1 - t) / 4) • a‖ + ‖((1 + t) / 4) • b‖ := norm_add_le _ _
    _ = ((1 - t) / 4) * ‖a‖ + ((1 + t) / 4) * ‖b‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hl, Real.norm_of_nonneg hr]
    _ ≤ ((1 - t) / 4) * h + ((1 + t) / 4) * h :=
      add_le_add (mul_le_mul_of_nonneg_left ha hl) (mul_le_mul_of_nonneg_left hb hr)
    _ = h / 2 := by ring

private theorem norm_edge_diff_le (v : Fin 4 → V) (i : Fin 4) :
    ‖v (i + 1) - v i‖ ≤ quadrilateralLongestSide v := by
  rw [← dist_eq_norm, dist_comm]
  exact dist_vertex_succ_le_quadrilateralLongestSide v i

private theorem norm_edge_diff_rev_le (v : Fin 4 → V) (i : Fin 4) :
    ‖v i - v (i + 1)‖ ≤ quadrilateralLongestSide v := by
  rw [← dist_eq_norm]
  exact dist_vertex_succ_le_quadrilateralLongestSide v i

private theorem jacobianRow_norm_le (v : Fin 4 → V) {x : V}
    (hx : x ∈ quadrilateralReferenceCell) (i : Fin 2) :
    ‖jacobianRow v x i‖ ≤ quadrilateralLongestSide v / 2 := by
  fin_cases i
  · change ‖jacobianRow v x 0‖ ≤ _
    rw [jacobianRow_zero]
    exact norm_blend_edges_le (hx 1) (norm_edge_diff_le v 0) (norm_edge_diff_rev_le v 2)
  · change ‖jacobianRow v x 1‖ ≤ _
    rw [jacobianRow_one]
    exact norm_blend_edges_le (hx 0) (norm_edge_diff_rev_le v 3) (norm_edge_diff_le v 1)

private theorem jacobian_frobenius_norm_le (v : Fin 4 → V) {x : V}
    (hx : x ∈ quadrilateralReferenceCell) :
    ‖quadrilateralJacobian v x‖ ≤ quadrilateralLongestSide v := by
  apply le_of_sq_le_sq _ (quadrilateralLongestSide_nonneg v)
  rw [frobenius_norm_sq_eq_sum_norm_sq_row, Fin.sum_univ_two]
  change ‖jacobianRow v x 0‖ ^ 2 + ‖jacobianRow v x 1‖ ^ 2 ≤ quadrilateralLongestSide v ^ 2
  have h₀ := pow_le_pow_left₀ (norm_nonneg _) (jacobianRow_norm_le v hx 0) 2
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (jacobianRow_norm_le v hx 1) 2
  nlinarith [sq_nonneg (quadrilateralLongestSide v)]

private theorem lpCLM_two_eq_euclidean (J : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.lpCLM 2 J = J.toEuclideanLin.toContinuousLinearMap := by
  ext y j
  simp [Matrix.lpCLM_apply, Matrix.toEuclideanLin_apply]

/-- The first derivative of the bilinear chart on the closed square has norm
bounded by the longest physical side. -/
theorem quadrilateralElement_fderiv_norm_le_longestSide (v : Fin 4 → V) {x : V}
    (hx : x ∈ quadrilateralReferenceCell) :
    ‖fderiv ℝ (quadrilateralElementMap v) x‖ ≤ quadrilateralLongestSide v := by
  rw [(quadrilateralElementJacobian v x).fderiv, ← lpCLM_two_eq_euclidean]
  exact (lpOpNorm_two_le_frobenius_norm _).trans
    (by rw [frobenius_norm_transpose]; exact jacobian_frobenius_norm_le v hx)

/-- The absolute determinant is bounded by one quarter of the squared longest
physical side. -/
theorem quadrilateralJacobian_abs_det_le_longestSide (v : Fin 4 → V) {x : V}
    (hx : x ∈ quadrilateralReferenceCell) :
    |(quadrilateralJacobian v x).det| ≤ (1 / 4 : ℝ) * quadrilateralLongestSide v ^ 2 := by
  have h := norm_det_le_prod_sqrt_sum_norm_sq (quadrilateralJacobian v x)ᵀ
  rw [det_transpose, Real.norm_eq_abs, Fin.prod_univ_two] at h
  have he (i : Fin 2) :
      Real.sqrt (∑ j, ‖(quadrilateralJacobian v x)ᵀ j i‖ ^ 2) =
        ‖jacobianRow v x i‖ := by
    rw [EuclideanSpace.norm_eq]
    rfl
  rw [he 0, he 1] at h
  refine h.trans ((mul_le_mul (jacobianRow_norm_le v hx 0) (jacobianRow_norm_le v hx 1)
    (norm_nonneg _) (div_nonneg (quadrilateralLongestSide_nonneg v) (by norm_num))).trans_eq ?_)
  ring

private theorem norm_mixedCoefficient_le (v : Fin 4 → V) :
    ‖quadrilateralMixedCoefficient v‖ ≤ quadrilateralLongestSide v / 2 := by
  have he : quadrilateralBilinearTwist v = (v 2 - v 3) - (v 1 - v 0) := by
    unfold quadrilateralBilinearTwist
    abel
  rw [quadrilateralMixedCoefficient, he, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have h := (norm_sub_le (v 2 - v 3) (v 1 - v 0)).trans
    (add_le_add (norm_edge_diff_rev_le v 2) (norm_edge_diff_le v 0))
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)

private theorem fderiv_quad_apply (v : Fin 4 → V) (x z : V) :
    fderiv ℝ (quadrilateralElementMap v) x z =
      z 0 • jacobianRow v x 0 + z 1 • jacobianRow v x 1 := by
  rw [(quadrilateralElementJacobian v x).fderiv, ← lpCLM_two_eq_euclidean, Matrix.lpCLM_apply]
  ext j
  change ((quadrilateralJacobian v x)ᵀ *ᵥ z.ofLp) j =
    (z 0 • jacobianRow v x 0 + z 1 • jacobianRow v x 1) j
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, transpose_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, jacobianRow]
  ring

private theorem fderiv_quad_apply_expand (v : Fin 4 → V) (x z : V) :
    fderiv ℝ (quadrilateralElementMap v) x z =
      z 0 • jacobianRow v 0 0 + z 1 • jacobianRow v 0 1 +
        (x 1 * z 0 + x 0 * z 1) • quadrilateralMixedCoefficient v := by
  rw [fderiv_quad_apply, jacobianRow_zero v x, jacobianRow_one v x, jacobianRow_zero v 0,
    jacobianRow_one v 0]
  ext j
  simp only [quadrilateralMixedCoefficient, quadrilateralBilinearTwist, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    smul_eq_mul]
  ring

private theorem quadrilateralElement_iteratedFDeriv_two_apply (v : Fin 4 → V) (x : V)
    (z : Fin 2 → V) :
    iteratedFDeriv ℝ 2 (quadrilateralElementMap v) x z =
      (z 0 0 * z 1 1 + z 0 1 * z 1 0) • quadrilateralMixedCoefficient v := by
  let F := quadrilateralElementMap v
  have hD : ContDiff ℝ 1 (fderiv ℝ F) :=
    (quadrilateralElementMap_contDiff_order v 2).fderiv_right (by decide)
  let L : V →L[ℝ] ℝ := (z 1 0) • EuclideanSpace.proj 1 + (z 1 1) • EuclideanSpace.proj 0
  let c := z 1 0 • jacobianRow v 0 0 + z 1 1 • jacobianRow v 0 1
  have hL (y : V) : L y = z 1 0 * y 1 + z 1 1 * y 0 := by
    simp only [L, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  have he : (fun y => fderiv ℝ F y (z 1)) = fun y => c + L y • quadrilateralMixedCoefficient v := by
    funext y
    rw [fderiv_quad_apply_expand, hL]
    congr 2
    ring
  have hEval := (ContinuousLinearMap.apply ℝ V (z 1)).hasFDerivAt.comp x
    (hD.differentiable one_ne_zero x).hasFDerivAt
  have hEval' : fderiv ℝ (fun y => fderiv ℝ F y (z 1)) x (z 0) =
      fderiv ℝ (fderiv ℝ F) x (z 0) (z 1) := by
    exact congrArg (fun T : V →L[ℝ] V => T (z 0)) hEval.fderiv
  have hLin :=
    (hasFDerivAt_const c x).add (L.hasFDerivAt.smul_const (quadrilateralMixedCoefficient v))
  have hLin' : fderiv ℝ (fun y => c + L y • quadrilateralMixedCoefficient v) x =
      L.smulRight (quadrilateralMixedCoefficient v) := by
    change fderiv ℝ ((fun _ : V => c) + (fun y => L y • quadrilateralMixedCoefficient v)) x = _
    rw [hLin.fderiv, zero_add]
  rw [iteratedFDeriv_two_apply, ← hEval', he, hLin', ContinuousLinearMap.smulRight_apply, hL]
  congr 1
  ring

private theorem norm_mixed_pair_le (x y : V) :
    ‖x 0 * y 1 + x 1 * y 0‖ ≤ ‖x‖ * ‖y‖ := by
  let y' : V := WithLp.toLp 2 ![y 1, y 0]
  have hnorm : ‖y'‖ = ‖y‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [y', Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [add_comm]
  have hinner : ⟪x, y'⟫_ℝ = x 0 * y 1 + x 1 * y 0 := by
    simp only [EuclideanSpace.real_inner_eq_sum, Fin.sum_univ_two, y',
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← hinner, Real.norm_eq_abs, ← hnorm]
  exact abs_real_inner_le_norm x y'

/-- The constant reference Hessian of the bilinear chart is bounded by half the
longest physical side. -/
theorem quadrilateralElement_iteratedFDeriv_two_norm_le_longestSide (v : Fin 4 → V) (x : V) :
    ‖iteratedFDeriv ℝ 2 (quadrilateralElementMap v) x‖ ≤ quadrilateralLongestSide v / 2 := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity [quadrilateralLongestSide_nonneg v])
  intro z
  rw [quadrilateralElement_iteratedFDeriv_two_apply, norm_smul, Fin.prod_univ_two]
  calc
    _ ≤ (‖z 0‖ * ‖z 1‖) * (quadrilateralLongestSide v / 2) :=
      mul_le_mul (norm_mixed_pair_le _ _) (norm_mixedCoefficient_le v) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := mul_comm _ _

/-- A positive scaled determinant lower bound and the longest physical side
control the inverse of the source Jacobian. -/
theorem quadrilateralJacobian_inv_norm_le_of_abs_det_lower (v : Fin 4 → V)
    {α : ℝ} (hα : 0 < α) (hh : 0 < quadrilateralLongestSide v) {x : V}
    (hx : x ∈ quadrilateralReferenceCell)
    (hdet : α * quadrilateralLongestSide v ^ 2 ≤ |(quadrilateralJacobian v x).det|) :
    ‖(quadrilateralJacobian v x)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤
      (1 / α) / quadrilateralLongestSide v := by
  rw [← lpCLM_two_eq_euclidean]
  refine (lpOpNorm_two_le_frobenius_norm _).trans ?_
  rw [Matrix.frobenius_norm_inv_fin_two]
  have hp : 0 < α * quadrilateralLongestSide v ^ 2 := by positivity
  calc
    _ ≤ quadrilateralLongestSide v / |(quadrilateralJacobian v x).det| :=
      div_le_div_of_nonneg_right (jacobian_frobenius_norm_le v hx) (abs_nonneg _)
    _ ≤ quadrilateralLongestSide v / (α * quadrilateralLongestSide v ^ 2) :=
      div_le_div_of_nonneg_left hh.le hp hdet
    _ = _ := by field_simp [hα.ne', hh.ne']

/-- **Remark 1.20** of [elman2014finite]. At the scale of the longest cyclic
side, a uniform lower bound on the corner determinants gives all the
bilinear chart scaling bounds. -/
theorem BilinearCellScaling.of_corner_det_lower {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) {α : ℝ} (hα : 0 < α)
    (hc : ∀ i, α * quadrilateralLongestSide v ^ 2 ≤
      |(quadrilateralJacobian v (quadrilateralReferenceVertex i)).det|) :
    BilinearCellScaling v (quadrilateralLongestSide v) α (1 / 4) (1 / α) 1 (1 / 2) where
  det_lower x hx := quadrilateralJacobian_abs_det_lower_of_corners hv hc hx
  det_upper _ hx := quadrilateralJacobian_abs_det_le_longestSide v hx
  inv_le _ hx := quadrilateralJacobian_inv_norm_le_of_abs_det_lower v hα
    (quadrilateralLongestSide_pos hv) hx (quadrilateralJacobian_abs_det_lower_of_corners hv hc hx)
  deriv_le _ hx := by
    simpa only [one_mul] using quadrilateralElement_fderiv_norm_le_longestSide v hx
  second_le x _ := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using
      quadrilateralElement_iteratedFDeriv_two_norm_le_longestSide v x

/-- At the geometric scale, the chosen cell bounds are equivalent to the
relative lower determinant bound at the four corners. -/
theorem bilinearCellScaling_iff_corner_det_lower {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) {α : ℝ} (hα : 0 < α) :
    BilinearCellScaling v (quadrilateralLongestSide v) α (1 / 4) (1 / α) 1 (1 / 2) ↔
      ∀ i, α * quadrilateralLongestSide v ^ 2 ≤
        |(quadrilateralJacobian v (quadrilateralReferenceVertex i)).det| :=
  ⟨fun hs i => hs.det_lower _ (quadrilateralReferenceVertex_mem_cell i),
    BilinearCellScaling.of_corner_det_lower hv hα⟩

/-- On a fitted mesh, uniform corner determinant bounds provide the same
scaling constants on every cell at its own longest-side length. -/
theorem PoissonConvexQuadrilateralMesh.bilinearCellScaling_of_corner_det_lower
    {Ω : TopologicalSpace.Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)
    {α : ℝ} (hα : 0 < α) (hc : ∀ i j, α * quadrilateralLongestSide (M.vertex i) ^ 2 ≤
      |(quadrilateralJacobian (M.vertex i) (quadrilateralReferenceVertex j)).det|) (i : I) :
    0 < quadrilateralLongestSide (M.vertex i) ∧
      BilinearCellScaling (M.vertex i) (quadrilateralLongestSide (M.vertex i))
        α (1 / 4) (1 / α) 1 (1 / 2) :=
  ⟨quadrilateralLongestSide_pos (M.strictConvex i),
    BilinearCellScaling.of_corner_det_lower (M.strictConvex i) hα (hc i)⟩

/-- A uniform relative determinant bound at the corners and a global upper bound
on the physical edge lengths give the scaling bounds for the global estimate.
Each cell uses its own longest edge as its scale. -/
theorem PoissonConvexQuadrilateralMesh.BilinearBounds.of_corner_det_lower
    {Ω : TopologicalSpace.Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)
    {h α : ℝ} (hh : 0 ≤ h) (hα : 0 < α)
    (he : ∀ i j, dist (M.vertex i j) (M.vertex i (j + 1)) ≤ h)
    (hc : ∀ i j, α * quadrilateralLongestSide (M.vertex i) ^ 2 ≤
      |(quadrilateralJacobian (M.vertex i) (quadrilateralReferenceVertex j)).det|) :
    M.BilinearBounds h α (1 / 4) (1 / α) 1 (1 / 2) where
  size_nonneg := hh
  cellBounds i := by
    obtain ⟨hpos, hscale⟩ := M.bilinearCellScaling_of_corner_det_lower hα hc i
    exact ⟨quadrilateralLongestSide (M.vertex i), hpos,
      (quadrilateralLongestSide_le_iff (M.vertex i) h).mpr (he i), hscale⟩

end ElmanSilvesterWathen.Chapter01
