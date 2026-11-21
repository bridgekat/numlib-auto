/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.UniformSquarePartition

/-! # Geometric refinement and interpolation on dyadic square meshes -/

open EuclideanSpace MeasureTheory Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Multigrid

noncomputable section

local notation "V" => FlowSpace 2

/-- Assign a half-width cell to its coarse parent by halving the cell indices and rounding down. -/
def poissonDyadicSquareCellParent (n : ℕ)
    (e : Fin (2 * n + 1 + 1) × Fin (2 * n + 1 + 1)) : Fin (n + 1) × Fin (n + 1) :=
  (⟨(e.1 : ℕ) / 2, by have := e.1.isLt; omega⟩,
   ⟨(e.2 : ℕ) / 2, by have := e.2.isLt; omega⟩)

/-- Halving the width and doubling the cell count preserves the physical square. -/
theorem poissonUniformSquareDomain_dyadic (n : ℕ) (h : ℝ) :
    poissonUniformSquareDomain (2 * n + 1) (h / 2) = poissonUniformSquareDomain n h := by
  unfold poissonUniformSquareDomain
  rw [show (((2 * n + 1 : ℕ) : ℝ) + 1) * (h / 2) = ((n : ℝ) + 1) * h by
    push_cast
    ring]

private theorem halfGridInterval_subset {h : ℝ} (hh : 0 < h) (i : ℕ) :
    Ioo ((i : ℝ) * (h / 2)) (((i : ℝ) + 1) * (h / 2)) ⊆
      Ioo (((i / 2 : ℕ) : ℝ) * h) ((((i / 2 : ℕ) : ℝ) + 1) * h) := by
  have hi₀ : 2 * (i / 2) ≤ i := by omega
  have hi₁ : i + 1 ≤ 2 * (i / 2 + 1) := by omega
  suffices he₀ : (((i / 2 : ℕ) : ℝ) * h) ≤ (i : ℝ) * (h / 2) from
    suffices he₁ : ((i : ℝ) + 1) * (h / 2) ≤ (((i / 2 : ℕ) : ℝ) + 1) * h from
      Ioo_subset_Ioo he₀ he₁
    calc
      _ ≤ (2 * (((i / 2 : ℕ) : ℝ) + 1)) * (h / 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi₁) (by positivity)
      _ = _ := by ring
  calc
    _ = (2 * ((i / 2 : ℕ) : ℝ)) * (h / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi₀) (by positivity)

/-- Each fine physical square is contained in the corresponding coarse cell. -/
theorem poissonUniformSquareCell_dyadic_subset {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Fin (2 * n + 1 + 1) × Fin (2 * n + 1 + 1)) :
    ((poissonUniformSquareCell (half_pos hh) e).cell : Set V) ⊆
      (poissonUniformSquareCell hh (poissonDyadicSquareCellParent n e)).cell := by
  intro x hx
  obtain ⟨hx₀, hx₁⟩ := (mem_poissonUniformSquareCell (half_pos hh) e x).1 hx
  exact (mem_poissonUniformSquareCell hh (poissonDyadicSquareCellParent n e) x).2
    ⟨halfGridInterval_subset hh (e.1 : ℕ) hx₀, halfGridInterval_subset hh (e.2 : ℕ) hx₁⟩

private theorem poissonRectangle_vertex_x (R : PoissonRectangle) (i : Fin 4) :
    R.vertex i 0 = R.center 0 +
      (R.width / 2) * (if (poissonSquareCorner i).1 = 0 then -1 else 1) := by
  change (R.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex i)) +
    R.center) 0 = _
  rw [PiLp.add_apply, PoissonRectangle.linearPart_apply]
  fin_cases i <;> norm_num [poissonReferenceTensorNode, Approximation.TensorLagrange.node,
    poissonSquareCorner, quadrilateralVertexIndex, q1Axis] <;> ring

private theorem poissonRectangle_vertex_y (R : PoissonRectangle) (i : Fin 4) :
    R.vertex i 1 = R.center 1 +
      (R.height / 2) * (if (poissonSquareCorner i).2 = 0 then -1 else 1) := by
  change (R.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex i)) +
    R.center) 1 = _
  rw [PiLp.add_apply, PoissonRectangle.linearPart_apply]
  fin_cases i <;> norm_num [poissonReferenceTensorNode, Approximation.TensorLagrange.node,
    poissonSquareCorner, quadrilateralVertexIndex, q1Axis] <;> ring

set_option maxHeartbeats 900000 in
-- Verify reproduction of each mapped tensor basis after changing rectangular coordinates.
private theorem rectangleShape_reproduced (R S : PoissonRectangle) (j : Fin 4) (x : V) :
    (∑ i : Fin 4, rectangleQ1Shape R i x * rectangleQ1Shape S j (R.vertex i)) =
      rectangleQ1Shape S j x := by
  simp only [rectangleQ1Shape_eq_product, poissonRectangle_vertex_x, poissonRectangle_vertex_y]
  fin_cases j <;> norm_num [Fin.sum_univ_four, rectangleAxisHat, poissonUnitIntervalHat_affine,
    rectangleAxisSlope, poissonSquareCorner, quadrilateralVertexIndex] <;>
    field_simp [R.width_pos.ne', R.height_pos.ne', S.width_pos.ne', S.height_pos.ne'] <;> ring

/-- A physical rectangular Q₁ polynomial is reproduced on any axis-aligned
rectangle, in particular on a dyadic child of the original cell. -/
theorem poissonRectangle_interpolate_interpolate (R S : PoissonRectangle) (g : V → ℝ) :
    R.interpolate (S.interpolate g) = S.interpolate g := by
  funext x
  rw [rectangle_interp_sum R]
  simp_rw [rectangle_interp_sum S, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, rectangleShape_reproduced]

/-- Interpolating a coarse glued bilinear function on the dyadic fine mesh
preserves it on the closure of the square. -/
theorem poissonDyadicSquare_glued_eqOn {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh)
    (M' : PoissonUniformSquareMesh (2 * n + 1) (half_pos hh)) (g : V → ℝ) :
    EqOn (M'.mesh.glued (M.mesh.glued g)) (M.mesh.glued g)
      (closure (poissonUniformSquareDomain (2 * n + 1) (h / 2) : Set V)) := by
  intro x hx
  rw [M'.mesh.triangulation.closure_eq_iUnion_closedK] at hx
  obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hx
  let e := M'.mesh.owner t
  let p := poissonDyadicSquareCellParent n e
  let R := M'.mesh.cells e
  let S := M.mesh.cells p
  have hs : (R.cell : Set V) ⊆ (S.cell : Set V) := by
    simpa only [R, S, p, M.cells_eq, M'.cells_eq] using poissonUniformSquareCell_dyadic_subset hh e
  have hxR : x ∈ closure (R.cell : Set V) := M'.mesh.triangle_in_cell t ht
  have hxS : x ∈ closure (S.cell : Set V) := closure_mono hs hxR
  rw [M'.mesh.glued_on_cell (M.mesh.glued g) e hxR, M.mesh.glued_on_cell g p hxS]
  change R.interpolate (M.mesh.glued g) x = S.interpolate g x
  calc
    _ = R.interpolate (S.interpolate g) x := by
      simp only [rectangle_interp_sum R]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := M.mesh.glued_on_cell g p (closure_mono hs (R.vertex_mem_closure_cell j))
      exact congrArg (fun y => rectangleQ1Shape R j x * y) hj
    _ = _ := congrFun (poissonRectangle_interpolate_interpolate R S g) x

/-- The two physical Sobolev interpolants agree after identifying their
common square domain. -/
theorem poissonDyadicSquare_q1Interp {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh)
    (M' : PoissonUniformSquareMesh (2 * n + 1) (half_pos hh)) (g : V → ℝ) :
    (poissonUniformSquareDomain_dyadic n h ▸ M'.mesh.q1Interp (M.mesh.glued g) :
      SobolevEuclidean 2 1 2 (poissonUniformSquareDomain n h)) = M.mesh.q1Interp g := by
  let D := poissonUniformSquareDomain n h
  let D' := poissonUniformSquareDomain (2 * n + 1) (h / 2)
  let d : D' = D := poissonUniformSquareDomain_dyadic n h
  have hfn (Ω : Opens V) (he : D' = Ω) :
      SobolevMultiIndex.fn (he ▸ M'.mesh.q1Interp (M.mesh.glued g) :
        SobolevEuclidean 2 1 2 Ω) =ᵐ[volume.restrict (Ω : Set V)]
        M'.mesh.glued (M.mesh.glued g) := by
    subst Ω
    exact M'.mesh.fn_q1Interp (M.mesh.glued g)
  apply SobolevMultiIndex.ext_of_fn_ae_eq
  have hglued : M'.mesh.glued (M.mesh.glued g) =ᵐ[volume.restrict (D : Set V)]
      M.mesh.glued g := by
    have he := poissonDyadicSquare_glued_eqOn M M' g
    change EqOn _ _ (closure (D' : Set V)) at he
    rw [d] at he
    exact (ae_restrict_mem D.isOpen.measurableSet).mono fun _ hx => he (subset_closure hx)
  exact (hfn D d).trans (hglued.trans (M.mesh.fn_q1Interp g).symm)

/-- The algebraic interval prolongation entry is the sum of the parent
hat values corresponding to the identified coarse free node. -/
theorem poissonDyadicAxisInterpolation_eq {n : ℕ} {h : ℝ} (hh : 0 < h)
    (i : Fin (2 * n + 1)) (j : Fin n) :
    let c := (i : ℕ) / 2
    let t := (((i : ℕ) : ℝ) + 1) * (h / 2)
    linearInterpolation n i j =
      ∑ p : Fin 2, (if c + (p : ℕ) = (j : ℕ) + 1 then (1 : ℝ) else 0) *
        rectangleAxisHat p (((c : ℝ) + 1 / 2) * h) h t := by
  intro c t
  have hc : (i : ℕ) = 2 * c + (i : ℕ) % 2 := by dsimp [c]; omega
  have hcR : ((i : ℕ) : ℝ) = 2 * (c : ℝ) + (((i : ℕ) % 2 : ℕ) : ℝ) := by exact_mod_cast hc
  have ht : (t - (((c : ℝ) + 1 / 2) * h - h / 2)) / h =
      ((((i : ℕ) % 2 : ℕ) : ℝ) + 1) / 2 := by
    dsimp only [t]
    rw [hcR]
    field_simp [hh.ne']
    ring
  simp only [linearInterpolation_apply, rectangleAxisHat, ht, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, poissonUnitIntervalHat_affine]
  have hp : (i : ℕ) % 2 = 0 ∨ (i : ℕ) % 2 = 1 := by omega
  rcases hp with h0 | h1
  · rw [h0] at hc ⊢
    norm_num [rectangleAxisSlope]
    split_ifs <;> first | omega | norm_num
  · rw [h1] at hc ⊢
    norm_num [rectangleAxisSlope]
    split_ifs <;> first | omega | norm_num

end
end ElmanSilvesterWathen.Chapter02
