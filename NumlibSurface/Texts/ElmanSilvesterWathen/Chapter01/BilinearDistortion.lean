/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.BilinearGeometricScaling

/-!
# Elman, Silvester and Wathen, Chapter 1: Small bilinear distortion of quadrilateral elements

The displacement of the opposite vertex from the parallelogram with the same two base edges controls
the change in the four corner determinants. Comparing this displacement and the base oriented area
at the longest-side scale gives a sufficient condition for the isoparametric estimate in Remark
1.20. This material accompanies Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open EuclideanSpace Matrix TopologicalSpace

local notation "V" => FlowSpace 2

/-- Four times each reference corner determinant is the oriented base area
determinant plus the twist contribution from each edge opposite the base vertex. -/
theorem quadrilateralJacobian_det_at_vertex_eq_base_add_twist (v : Fin 4 → V) (i : Fin 4) :
    4 * (quadrilateralJacobian v (quadrilateralReferenceVertex i)).det =
      (triangleJacobian (v 0) (v 1) (v 3)).det +
      (if i = 1 ∨ i = 2 then
        (triangleJacobian 0 (v 1 - v 0) (quadrilateralBilinearTwist v)).det else 0) +
      (if i = 2 ∨ i = 3 then
        (triangleJacobian 0 (quadrilateralBilinearTwist v) (v 3 - v 0)).det else 0) := by
  rw [quadrilateralJacobian_det_at_vertex]
  fin_cases i <;>
    norm_num [triangleJacobian_det, quadrilateralBilinearTwist, PiLp.add_apply, PiLp.sub_apply] <;>
    ring

private theorem abs_triangleJacobian_det_zero_le (a b : V) :
    |(triangleJacobian 0 a b).det| ≤ ‖a‖ * ‖b‖ := by
  have h := Matrix.norm_det_le_prod_sqrt_sum_norm_sq (triangleJacobian 0 a b)ᵀ
  rw [Matrix.det_transpose, Real.norm_eq_abs, Fin.prod_univ_two] at h
  simpa [triangleJacobian, EuclideanSpace.norm_eq] using h

/-- The difference from the base determinant is bounded by the twist length
times the sum of the two incident base edge lengths. -/
theorem quadrilateralJacobian_det_at_vertex_sub_base_le (v : Fin 4 → V) (i : Fin 4) :
    |4 * (quadrilateralJacobian v (quadrilateralReferenceVertex i)).det -
      (triangleJacobian (v 0) (v 1) (v 3)).det| ≤
      (‖v 1 - v 0‖ + ‖v 3 - v 0‖) * ‖quadrilateralBilinearTwist v‖ := by
  rw [quadrilateralJacobian_det_at_vertex_eq_base_add_twist, add_assoc, add_sub_cancel_left]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · split_ifs
    · exact abs_triangleJacobian_det_zero_le _ _
    · rw [abs_zero]
      positivity
  · split_ifs
    · exact (abs_triangleJacobian_det_zero_le _ _).trans_eq (mul_comm _ _)
    · rw [abs_zero]
      positivity

private theorem triangleJacobian_det_rotate (a b c : V) :
    (triangleJacobian a b c).det = (triangleJacobian b c a).det := by
  simp only [triangleJacobian_det]
  ring

private theorem signed_triangle_det_pos_of_corner_det_pos {v : Fin 4 → V} {s : ℝ}
    (h : ∀ i, 0 < s * (quadrilateralJacobian v (quadrilateralReferenceVertex i)).det)
    (i j : Fin 4) (hji : j ≠ i) (hjnext : j ≠ i + 1) :
    0 < s * (triangleJacobian (v i) (v (i + 1)) (v j)).det := by
  have hinc (k : Fin 4) :
      0 < s * (triangleJacobian (v k) (v (k + 1)) (v (k + 3))).det := by
    have hk := h k
    rw [quadrilateralJacobian_det_at_vertex, ← mul_div_assoc] at hk
    exact (div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mp hk
  have hother : ∀ k l : Fin 4, l ≠ k → l ≠ k + 1 → l = k + 2 ∨ l = k + 3 := by
    intro k l
    fin_cases k <;> fin_cases l <;> decide
  rcases hother i j hji hjnext with rfl | rfl
  · have hwrap : i + 1 + 3 = i := by
      fin_cases i <;> decide
    have hnext : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
    have hk := hinc (i + 1)
    rw [hnext, hwrap] at hk
    rw [triangleJacobian_det_rotate]
    exact hk
  · exact hinc i

/-- The four signed corner determinants detect strict convexity in the given cyclic order. -/
theorem isCyclicStrictConvexQuadrilateral_iff_corner_det_sign (v : Fin 4 → V) :
    IsCyclicStrictConvexQuadrilateral v ↔
      (∀ i, 0 < (quadrilateralJacobian v (quadrilateralReferenceVertex i)).det) ∨
      (∀ i, (quadrilateralJacobian v (quadrilateralReferenceVertex i)).det < 0) := by
  constructor
  · intro hv
    rcases quadrilateralJacobian_sign_of_convex_vertices hv with h | h
    · exact Or.inl fun i => h _ (quadrilateralReferenceVertex_mem_cell i)
    · exact Or.inr fun i => h _ (quadrilateralReferenceVertex_mem_cell i)
  · rintro (h | h)
    · left
      intro i j hi hj
      simpa only [one_mul] using
        signed_triangle_det_pos_of_corner_det_pos (s := 1) (by simpa only [one_mul]) i j hi hj
    · right
      intro i j hi hj
      simpa only [neg_one_mul, neg_pos] using
        signed_triangle_det_pos_of_corner_det_pos (s := -1)
          (by simpa only [neg_one_mul, neg_pos]) i j hi hj

/-- A relative base determinant bound and a small relative twist ensure a
strictly convex cyclic cell and give a uniform lower bound at all four corners.
The normalization uses the longest cyclic physical side for both bounds. -/
theorem quadrilateral_corner_det_lower_of_small_twist {v : Fin 4 → V} {κ ε : ℝ}
    (hh : 0 < quadrilateralLongestSide v) (hgap : 2 * ε < κ)
    (hbase : κ * quadrilateralLongestSide v ^ 2 ≤ |(triangleJacobian (v 0) (v 1) (v 3)).det|)
    (htwist : ‖quadrilateralBilinearTwist v‖ ≤ ε * quadrilateralLongestSide v) :
    IsCyclicStrictConvexQuadrilateral v ∧
      ∀ i, ((κ - 2 * ε) / 4) * quadrilateralLongestSide v ^ 2 ≤
        |(quadrilateralJacobian v (quadrilateralReferenceVertex i)).det| := by
  let h := quadrilateralLongestSide v
  let d := (triangleJacobian (v 0) (v 1) (v 3)).det
  let J (i : Fin 4) := (quadrilateralJacobian v (quadrilateralReferenceVertex i)).det
  have ha : ‖v 1 - v 0‖ ≤ h := by
    rw [← dist_eq_norm, dist_comm]
    exact dist_vertex_succ_le_quadrilateralLongestSide v 0
  have hb : ‖v 3 - v 0‖ ≤ h := by
    rw [← dist_eq_norm]
    exact dist_vertex_succ_le_quadrilateralLongestSide v 3
  have herr (i : Fin 4) : |4 * J i - d| ≤ (2 * ε) * h ^ 2 := calc
    _ ≤ (‖v 1 - v 0‖ + ‖v 3 - v 0‖) * ‖quadrilateralBilinearTwist v‖ :=
      quadrilateralJacobian_det_at_vertex_sub_base_le v i
    _ ≤ (h + h) * (ε * h) :=
      mul_le_mul (add_le_add ha hb) htwist (norm_nonneg _) (by positivity)
    _ = _ := by ring
  have hmargin : (2 * ε) * h ^ 2 < |d| :=
    (mul_lt_mul_of_pos_right hgap (pow_pos hh 2)).trans_le hbase
  have hd : d ≠ 0 := by
    have hnonneg := (abs_nonneg _).trans (herr 0)
    exact abs_pos.mp (hnonneg.trans_lt hmargin)
  refine ⟨(isCyclicStrictConvexQuadrilateral_iff_corner_det_sign v).mpr ?_, fun i => ?_⟩
  · rcases lt_or_gt_of_ne hd with hdneg | hdpos
    · right
      intro i
      have hi := (abs_lt.mp ((herr i).trans_lt hmargin)).2
      rw [abs_of_neg hdneg] at hi
      change J i < 0
      linarith
    · left
      intro i
      have hi := (abs_lt.mp ((herr i).trans_lt hmargin)).1
      rw [abs_of_pos hdpos] at hi
      change 0 < J i
      linarith
  · have hi : |d| ≤ |4 * J i - d| + 4 * |J i| := by
      simpa only [sub_add_cancel, abs_sub_comm d (4 * J i), abs_mul (4 : ℝ),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] using abs_add_le (d - 4 * J i) (4 * J i)
    change ((κ - 2 * ε) / 4) * h ^ 2 ≤ |J i|
    change κ * h ^ 2 ≤ |d| at hbase
    nlinarith [herr i]

/-- The physical near-parallelogram criterion gives all bilinear chart
scaling bounds at the cell's longest physical side length. -/
theorem BilinearCellScaling.of_small_twist {v : Fin 4 → V} {κ ε : ℝ}
    (hh : 0 < quadrilateralLongestSide v) (hgap : 2 * ε < κ)
    (hbase : κ * quadrilateralLongestSide v ^ 2 ≤ |(triangleJacobian (v 0) (v 1) (v 3)).det|)
    (htwist : ‖quadrilateralBilinearTwist v‖ ≤ ε * quadrilateralLongestSide v) :
    BilinearCellScaling v (quadrilateralLongestSide v) ((κ - 2 * ε) / 4)
      (1 / 4) (1 / ((κ - 2 * ε) / 4)) 1 (1 / 2) := by
  obtain ⟨hv, hc⟩ := quadrilateral_corner_det_lower_of_small_twist hh hgap hbase htwist
  exact BilinearCellScaling.of_corner_det_lower hv (by linarith) hc

/-- Uniform physical near-parallelogram bounds provide the family of chart
bounds used by the mapped Q₁ Galerkin estimate in Remark 1.20. -/
theorem PoissonConvexQuadrilateralMesh.BilinearBounds.of_small_twist
    {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)
    {h κ ε : ℝ} (hh : 0 ≤ h) (hgap : 2 * ε < κ)
    (he : ∀ i j, dist (M.vertex i j) (M.vertex i (j + 1)) ≤ h)
    (hbase : ∀ i, κ * quadrilateralLongestSide (M.vertex i) ^ 2 ≤
      |(triangleJacobian (M.vertex i 0) (M.vertex i 1) (M.vertex i 3)).det|)
    (htwist : ∀ i, ‖quadrilateralBilinearTwist (M.vertex i)‖ ≤
      ε * quadrilateralLongestSide (M.vertex i)) :
    M.BilinearBounds h ((κ - 2 * ε) / 4) (1 / 4) (1 / ((κ - 2 * ε) / 4)) 1 (1 / 2) :=
  PoissonConvexQuadrilateralMesh.BilinearBounds.of_corner_det_lower M hh (by linarith) he fun i =>
    (quadrilateral_corner_det_lower_of_small_twist (quadrilateralLongestSide_pos (M.strictConvex i))
      hgap (hbase i) (htwist i)).2

end ElmanSilvesterWathen.Chapter01
