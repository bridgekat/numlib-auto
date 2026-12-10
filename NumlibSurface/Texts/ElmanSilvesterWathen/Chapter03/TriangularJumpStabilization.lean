/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodMacroPressure
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.TriangularCellFlux

/-!
# Elman, Silvester and Wathen, Chapter 3: Jump stabilization on four-cell triangular macroelements

The internal-edge term of (3.84) acts on physical trianglewise constants. For a partition with four
equal-area cells and the center–outer adjacency of a red subdivision, its quadratic form is bounded
above and below by the squared fluctuation from the volume orthogonal macroelement projection. This
material accompanies Chapter 3 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 ContinuousLinearMap MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V} (T : Triangulation D)

/-- The area of an open physical triangle is strictly positive. -/
theorem stokesTriangleCellArea_pos (i : T.elems) : 0 < volume.real (T.K i) := by
  have h := stokesTriangleTwiceArea_pos T i
  rw [stokesTriangleTwiceArea_eq_measure] at h
  linarith only [h]

private theorem integral_macroExpansion_cell {A : Type*} (own : T.elems → A)
    (c : A → ℝ) (i : T.elems) :
    (∫ x in T.K i, stokesTriangleMacroExpansion T own c x) =
      c (own i) * volume.real (T.K i) := by
  rw [integral_congr_ae (stokesTriangleMacroExpansion_ae T own c i),
    integral_const, smul_eq_mul, measureReal_restrict_apply_univ, mul_comm]

/-- The continuous linear functional giving the volume mean on a physical
triangle. The numerator pairs against its cell indicator. -/
def stokesTrianglePressureCellMean (i : T.elems) : StokesPressure D →L[ℝ] ℝ :=
  (volume.real (T.K i))⁻¹ • innerSL ℝ
    (stokesTriangleMacroExpansion T id (fun j => if j = i then 1 else 0))

/-- The pressure cell mean is the physical cell integral divided by its area. -/
theorem stokesTrianglePressureCellMean_apply (i : T.elems) (p : StokesPressure D) :
    stokesTrianglePressureCellMean T i p =
      (∫ x in T.K i, p x) / volume.real (T.K i) := by
  rw [stokesTrianglePressureCellMean, smul_apply, smul_eq_mul, innerSL_apply_apply,
    stokesTriangleMacroExpansion_inner, div_eq_inv_mul]
  congr 1
  simp [ite_mul]

/-- The physical cell mean recovers the assigned value on each triangle. -/
theorem stokesTrianglePressureCellMean_expansion {A : Type*} (own : T.elems → A)
    (c : A → ℝ) (i : T.elems) :
    stokesTrianglePressureCellMean T i (stokesTriangleMacroExpansion T own c) = c (own i) := by
  rw [stokesTrianglePressureCellMean_apply, integral_macroExpansion_cell,
    mul_div_cancel_right₀ _ (stokesTriangleCellArea_pos T i).ne']

/-- A partition into four equal-area triangles per macroelement. Index zero
is the center child. The three listed edges join it to the outer children
and enumerate the internal edges up to reversal. -/
structure StokesTriangleFourCellMacroelementPartition (M : Type*) where
  cells : M × Fin 4 ≃ T.elems
  equalArea : ∀ m k, volume.real (T.K (cells (m, k))) = volume.real (T.K (cells (m, 0)))
  internal : M → Fin 3 → StokesTriangleInteriorIncidence T
  center_cell : ∀ m j, (internal m j).val.1 = cells (m, 0)
  outer_cell : ∀ m j, (internal m j).partner.val.1 = cells (m, j.succ)
  internal_complete : ∀ m (s : StokesTriangleInteriorIncidence T),
    (cells.symm s.val.1).1 = m → (cells.symm s.partner.val.1).1 = m →
    ∃ j, s = internal m j ∨ s = (internal m j).partner

namespace StokesTriangleFourCellMacroelementPartition

variable {T} {M : Type*} (G : StokesTriangleFourCellMacroelementPartition T M)

/-- The macroelement which owns a given fine triangle. -/
def owner (i : T.elems) : M := (G.cells.symm i).1

/-- Each of the four cells in a macroelement is assigned to that macroelement as its owner. -/
@[simp]
theorem owner_cell (m : M) (i : Fin 4) : G.owner (G.cells (m, i)) = m := by
  simp [owner]

/-- The mean area of the four triangles in a macroelement. -/
def meanArea (m : M) : ℝ :=
  (∑ i : Fin 4, volume.real (T.K (G.cells (m, i)))) / 4

/-- Each child has the mean area of its macroelement. -/
theorem meanArea_eq (m : M) : G.meanArea m = volume.real (T.K (G.cells (m, 0))) := by
  simp [meanArea, G.equalArea]

/-- The coefficient average of the four cells in a macroelement. -/
def mean (c : T.elems → ℝ) (m : M) : ℝ :=
  (∑ i : Fin 4, c (G.cells (m, i))) / 4

/-- The jump of the two physical cell means, in the chosen edge orientation. -/
def jump (m : M) (j : Fin 3) : StokesPressure D →L[ℝ] ℝ :=
  stokesTrianglePressureCellMean T (G.internal m j).val.1 -
    stokesTrianglePressureCellMean T (G.internal m j).partner.val.1

/-- On piecewise constants the jump is the value on the center cell minus
the value on the corresponding outer cell. -/
theorem jump_expansion (c : T.elems → ℝ) (m : M) (j : Fin 3) :
    G.jump m j (stokesTriangleMacroExpansion T id c) =
      c (G.cells (m, 0)) - c (G.cells (m, j.succ)) := by
  simp [jump, stokesTrianglePressureCellMean_expansion, G.center_cell, G.outer_cell]

variable [Fintype M]

/-- The physical jump form of (3.84) on triangular macroelements. The
coefficient is one quarter in the source, with a parameter allowed here. -/
def jumpForm (β : ℝ) : StokesPressure D →L[ℝ] StokesPressure D →L[ℝ] ℝ :=
  ∑ m, (β * G.meanArea m) • ∑ j, (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    (G.jump m j) (G.jump m j)

/-- The bilinear jump form sums the products of cell-mean jumps. -/
theorem jumpForm_apply (β : ℝ) (p q : StokesPressure D) :
    G.jumpForm β p q = ∑ m, (β * G.meanArea m) * ∑ j, G.jump m j p * G.jump m j q := by
  simp only [jumpForm, sum_apply, smul_apply, bilinearComp_apply, mul_apply', smul_eq_mul]

/-- Each term is the length-normalized integral of the two jumps against
physical edge length measure, with the mean triangle area as weight. -/
theorem jumpForm_eq_integrals (β : ℝ) (p q : StokesPressure D) :
    G.jumpForm β p q = ∑ m, stokesJumpStabilization β (G.meanArea m)
      (fun j => poissonTriangleIncidenceMeasure T (G.internal m j).val.1 (G.internal m j).val.2)
      (fun j _ => G.jump m j p) (fun j _ => G.jump m j q) := by
  rw [G.jumpForm_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold stokesJumpStabilization
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const, smul_eq_mul, ← Measure.real, poissonTriangleIncidenceMeasure_real_univ]
  exact (mul_div_cancel_left₀ _ (poissonTriangleIncidenceLength_pos T _ _).ne').symm

/-- The form vanishes against a macroelement-constant pressure. -/
theorem jumpForm_macroExpansion_right (β : ℝ) (p : StokesPressure D) (c : M → ℝ) :
    G.jumpForm β p (stokesTriangleMacroExpansion T G.owner c) = 0 := by
  simp [G.jumpForm_apply, jump, stokesTrianglePressureCellMean_expansion,
    G.center_cell, G.outer_cell]

private theorem sum_cells (f : T.elems → ℝ) :
    (∑ i, f i) = ∑ m, ∑ j : Fin 4, f (G.cells (m, j)) := by
  rw [← Equiv.sum_comp G.cells f, Fintype.sum_prod_type]

omit [Fintype M] in
/-- On fine cell constants the orthogonal macroelement projection replaces
the four coefficients by their common arithmetic mean. -/
theorem starProjection_expansion [Finite M] (c : T.elems → ℝ) :
    (stokesTriangleMacroPressure T G.owner).starProjection (stokesTriangleMacroExpansion T id c) =
      stokesTriangleMacroExpansion T G.owner (G.mean c) := by
  let := Fintype.ofFinite M
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨_, rfl⟩ ?_
  rintro _ ⟨b, rfl⟩
  rw [real_inner_comm, inner_sub_right, stokesTriangleMacroExpansion_inner,
    stokesTriangleMacroExpansion_inner]
  simp_rw [integral_macroExpansion_cell]
  apply sub_eq_zero.mpr
  rw [G.sum_cells, G.sum_cells]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [owner_cell, id_eq, G.equalArea]
  have h (k : Fin 4) : b m * (c (G.cells (m, k)) * volume.real (T.K (G.cells (m, 0)))) =
      (b m * volume.real (T.K (G.cells (m, 0)))) * c (G.cells (m, k)) := by ring
  simp_rw [h]
  rw [← Finset.mul_sum]
  simp [mean]
  ring

omit [Fintype M] in
/-- A macroelement constant pressure also has a fine trianglewise constant expansion. -/
theorem macroExpansion_eq_cellExpansion (c : M → ℝ) :
    stokesTriangleMacroExpansion T G.owner c = stokesTriangleMacroExpansion T id (c ∘ G.owner) := by
  simp only [stokesTriangleMacroExpansion, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, Function.comp_apply, id_eq]

private theorem fluctuation_norm_sq_expansion (c : T.elems → ℝ) :
    ‖stokesTriangleMacroExpansion T id c -
      (stokesTriangleMacroPressure T G.owner).starProjection
        (stokesTriangleMacroExpansion T id c)‖ ^ 2 =
      ∑ m, G.meanArea m * ∑ i : Fin 4, (c (G.cells (m, i)) - G.mean c m) ^ 2 := by
  rw [G.starProjection_expansion, G.macroExpansion_eq_cellExpansion, ← map_sub,
    ← real_inner_self_eq_norm_sq, stokesTriangleMacroExpansion_inner]
  simp_rw [integral_macroExpansion_cell, id_eq, Pi.sub_apply, Function.comp_apply]
  rw [G.sum_cells]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [owner_cell, G.equalArea, G.meanArea_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem star_jump_bounds (p : Fin 4 → ℝ) :
    let mean := (∑ i, p i) / 4
    (∑ j : Fin 4, (p j - mean) ^ 2) ≤ (∑ j : Fin 3, (p 0 - p j.succ) ^ 2) ∧
      (∑ j : Fin 3, (p 0 - p j.succ) ^ 2) ≤ 4 * ∑ j : Fin 4, (p j - mean) ^ 2 := by
  let a := p 0
  let b := p 1
  let c := p 2
  let d := p 3
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.succ_zero_eq_one]
  change let mean := (a + b + c + d) / 4
    (a - mean) ^ 2 + (b - mean) ^ 2 + (c - mean) ^ 2 + (d - mean) ^ 2 ≤
      (a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 ∧
    (a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 ≤
      4 * ((a - mean) ^ 2 + (b - mean) ^ 2 + (c - mean) ^ 2 + (d - mean) ^ 2)
  dsimp only
  constructor
  · nlinarith only [sq_nonneg (3 * a - b - c - d)]
  · nlinarith only [sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

/-- The physical jump energy controls precisely the volume fluctuation
from the macroelement constants. The bounds are independent of cell size
and angles. At the source parameter $1/4$ the bounds are $1/4$ and $1$. -/
theorem jumpForm_bounds {β : ℝ} (hβ : 0 ≤ β) (p : stokesTriangleMacroPressure T id) :
    let r := p.val - (stokesTriangleMacroPressure T G.owner).starProjection p.val
    β * ‖r‖ ^ 2 ≤ G.jumpForm β p.val p.val ∧
      G.jumpForm β p.val p.val ≤ (4 * β) * ‖r‖ ^ 2 := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨c, rfl⟩ := hp
  dsimp only
  rw [G.fluctuation_norm_sq_expansion, G.jumpForm_apply]
  simp_rw [G.jump_expansion, ← pow_two]
  have hw (m : M) : 0 ≤ β * G.meanArea m := by
    rw [G.meanArea_eq]
    exact mul_nonneg hβ (stokesTriangleCellArea_pos T _).le
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [← mul_assoc β]
    exact mul_le_mul_of_nonneg_left (star_jump_bounds (fun j => c (G.cells (m, j)))).1 (hw m)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    calc
      _ ≤ (β * G.meanArea m) * (4 * ∑ i : Fin 4, (c (G.cells (m, i)) - G.mean c m) ^ 2) :=
        mul_le_mul_of_nonneg_left (star_jump_bounds (fun j => c (G.cells (m, j)))).2 (hw m)
      _ = _ := by ring

end StokesTriangleFourCellMacroelementPartition

end
end ElmanSilvesterWathen.Chapter03
