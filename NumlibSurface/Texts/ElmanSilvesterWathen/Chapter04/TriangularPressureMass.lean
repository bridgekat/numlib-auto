/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Eigenspace.Pencil
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section06

/-!
# Elman, Silvester and Wathen, Chapter 4: Triangular pressure mass and its diagonal

The conforming planar $P_1$ pressure mass in Lemma 4.3 uses the physical barycentric shapes. The
element matrices and their diagonals scatter to the assembled mass and its diagonal. The resulting
form constants are $1/2$ and $2$, independent of the geometry and sizes of the nondegenerate
triangles. This material accompanies Chapter 4 of [elman2014finite].

## Deviations from the source

* In (4.25), the common factor is area divided by twelve. The corresponding off-diagonal barycentric
  integral is area divided by twelve and the diagonal one is area divided by six.
* The assembled comparison uses local quadratic forms, including zero local coefficient vectors. The
  Rayleigh quotient in (4.24) is for nonzero global coefficient vectors.

## Not formalized

The other element families compared in Remark 4.4 and the iterative pressure mass solves in Remark
4.5 remain open.
-/

namespace ElmanSilvesterWathen.Chapter04

open Matrix MeasureTheory Polynomial TopologicalSpace Chapter01
open scoped Matrix

section Element

local notation "V" => FlowSpace 2

/-- **Equation (4.25)** of [elman2014finite], with the area factor corrected.
These are the exact physical barycentric integrals. -/
theorem triangleP1PressureMass_eq_area (A B C : V)
    (h : LinearIndependent ℝ ![B - A, C - A]) :
    triangleP1Mass A B C h = (volume.real (EuclideanSpace.closedTriangle A B C) / 12) •
      !![2, 1, 1; 1, 2, 1; 1, 1, 2] := by
  rw [triangleP1Mass_eq, triangleJacobian_area A B C h]
  congr 1
  ring

/-- **Equation (4.27)** of [elman2014finite]. Every nondegenerate planar
$P_1$ element has the same diagonally scaled pressure mass matrix. -/
noncomputable def triangleP1PressureMassScaled : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1 / 2, 1 / 2; 1 / 2, 1, 1 / 2; 1 / 2, 1 / 2, 1]

/-- The characteristic polynomial records both occurrences of the small root. -/
theorem triangleP1PressureMassScaled_charpoly :
    triangleP1PressureMassScaled.charpoly = (X - C (1 / 2 : ℝ)) ^ 2 * (X - C 2) := by
  apply Polynomial.funext
  intro x
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  norm_num [triangleP1PressureMassScaled, Matrix.scalar_apply, Matrix.diagonal_apply]
  ring

/-- The normalized element eigenvalues are $1/2$, $1/2$, and $2$,
counted with algebraic multiplicity. -/
theorem triangleP1PressureMassScaled_roots :
    triangleP1PressureMassScaled.charpoly.roots = ([1 / 2, 1 / 2, 2] : List ℝ) := by
  rw [triangleP1PressureMassScaled_charpoly,
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)),
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

end Element

section Scatter

variable {I E : Type*} [DecidableEq I] [Fintype E]
variable {J : E → Type*} [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]

/-- The diagonal of a global mass matrix can be assembled from the cell
diagonals. Injectivity on each cell keeps off-diagonal entries out of the
global diagonal even when different cells share nodes. -/
theorem stokesPressureMassDiagonal_assembly (ip : ∀ e, J e → I)
    (hinj : ∀ e, Function.Injective (ip e)) (Q : ∀ e, Matrix (J e) (J e) ℝ) :
    diagonal (diag (∑ e, connectivity (ip e) * Q e * (connectivity (ip e))ᵀ)) =
      ∑ e, connectivity (ip e) * diagonal (Q e).diag * (connectivity (ip e))ᵀ := by
  rw [diag_sum]
  calc
    _ = ∑ e, diagonal (diag (connectivity (ip e) * Q e * (connectivity (ip e))ᵀ)) :=
      map_sum (diagonalAddMonoidHom I ℝ) _ _
    _ = _ := Finset.sum_congr rfl fun e _ => diagonal_scatter (hinj e) (Q e)

end Scatter

section Mesh

variable {Ω : Opens (FlowSpace 2)} (𝒯 : Triangulation Ω)
local notation "Node" =>
  TriangleGlobalNode 𝒯 (ConformingTriangleElement.node (conformingTriangleP1 𝒯))
local notation "ip" =>
  triangleGlobalNode 𝒯 (ConformingTriangleElement.node (conformingTriangleP1 𝒯))
private noncomputable abbrev pressureCellMass (e : 𝒯.elems) :=
  triangleP1Mass (e.1 0) (e.1 1) (e.1 2) (𝒯.li e)
local notation "Qₑ" => pressureCellMass 𝒯

/-- The pressure mass uses the conforming global nodal $P_1$ basis as
actual volume functions. -/
noncomputable def triangularP1PressureMass : Matrix Node Node ℝ :=
  poissonMassMatrix (globalNodalBasis (conformingTriangleP1 𝒯))

/-- Read as $L^2$ pressures, the nodal shapes give the Chapter 3 pressure Gram matrix. -/
theorem triangularP1PressureMass_eq_stokesPressureMass :
    triangularP1PressureMass 𝒯 = Chapter03.stokesPressureMass
      (fun i => poissonVolumeValue
        (globalNodalBasis (conformingTriangleP1 𝒯) i : SobolevEuclidean 2 1 2 Ω)) := by
  ext i j
  exact real_inner_comm
    (poissonVolumeValue (globalNodalBasis (conformingTriangleP1 𝒯) i : SobolevEuclidean 2 1 2 Ω))
    (poissonVolumeValue (globalNodalBasis (conformingTriangleP1 𝒯) j : SobolevEuclidean 2 1 2 Ω))

/-- On any mesh cell the area scaling makes each local diagonal entry area
divided by six. -/
theorem triangularP1PressureMass_cell_diag (e : 𝒯.elems) (i : Fin 3) :
    (Qₑ e).diag i = poissonTriangleArea (poissonTriangleSimplex 𝒯 e) / 6 := by
  change triangleP1Mass (e.1 0) (e.1 1) (e.1 2) (𝒯.li e) i i = _
  rw [triangleP1Mass_apply, ite_eq_left rfl, triangleJacobian_area _ _ _ (𝒯.li e)]
  change 2 * poissonTriangleArea (poissonTriangleSimplex 𝒯 e) / 24 * 2 =
    poissonTriangleArea (poissonTriangleSimplex 𝒯 e) / 6
  ring

/-- The actual local mass divided by its diagonal gives (4.27). -/
theorem triangularP1PressureMass_cell_scaled (e : 𝒯.elems) :
    (diagonal (Qₑ e).diag)⁻¹ * Qₑ e = triangleP1PressureMassScaled := by
  let D := diagonal (Qₑ e).diag
  have hD : D.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    rw [triangularP1PressureMass_cell_diag]
    exact div_pos (poissonTriangleArea_pos (poissonTriangleSimplex 𝒯 e)) (by norm_num)
  have he : D * triangleP1PressureMassScaled = Qₑ e := by
    ext i j
    change (diagonal (Qₑ e).diag * triangleP1PressureMassScaled) i j = _
    rw [diagonal_mul, triangularP1PressureMass_cell_diag]
    dsimp only [pressureCellMass]
    rw [triangleP1Mass_apply, triangleJacobian_area _ _ _ (𝒯.li e)]
    change poissonTriangleArea (poissonTriangleSimplex 𝒯 e) / 6 *
      triangleP1PressureMassScaled i j =
      2 * poissonTriangleArea (poissonTriangleSimplex 𝒯 e) / 24 * (if i = j then 2 else 1)
    fin_cases i <;> fin_cases j <;> norm_num [triangleP1PressureMassScaled] <;> ring
  change D⁻¹ * Qₑ e = _
  rw [← he, ← mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hD.isUnit), one_mul]

/-- The actual diagonally scaled element mass has precisely the three roots
in (4.27), counted with multiplicity. -/
theorem triangularP1PressureMass_cell_roots (e : 𝒯.elems) :
    ((diagonal (Qₑ e).diag)⁻¹ * Qₑ e).charpoly.roots = ([1 / 2, 1 / 2, 2] : List ℝ) := by
  rw [triangularP1PressureMass_cell_scaled, triangleP1PressureMassScaled_roots]

open scoped Classical in
/-- The global pressure mass is the scatter sum of the physical element Gram
matrices. -/
theorem triangularP1PressureMass_assembly :
    triangularP1PressureMass 𝒯 =
      ∑ e : 𝒯.elems, connectivity (ip e) * Qₑ e * (connectivity (ip e))ᵀ :=
  poissonP1Mass_assembly 𝒯

open scoped Classical in
/-- The global pressure mass diagonal is the scatter sum of the physical
element mass diagonals. -/
theorem triangularP1PressureMass_diagonal_assembly :
    diagonal (triangularP1PressureMass 𝒯).diag =
      ∑ e : 𝒯.elems, connectivity (ip e) * diagonal (Qₑ e).diag * (connectivity (ip e))ᵀ := by
  rw [triangularP1PressureMass_assembly]
  exact stokesPressureMassDiagonal_assembly ip
    (triangleGlobalNode_injective (conformingTriangleP1 𝒯)) Qₑ

open scoped Classical in
/-- Each assembled diagonal entry adds area divided by six for every
incident triangle. The injective cell maps count each incident triangle once. -/
theorem triangularP1PressureMass_diagonal_entry (i : Node) :
    (triangularP1PressureMass 𝒯).diag i =
      ∑ e : 𝒯.elems, ∑ j : Fin 3,
        if i = ip e j then poissonTriangleArea (poissonTriangleSimplex 𝒯 e) / 6 else 0 := by
  calc
    _ = diagonal (triangularP1PressureMass 𝒯).diag i i := by rw [diagonal_apply_eq]
    _ = _ := by
      rw [triangularP1PressureMass_diagonal_assembly, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [diagonal_mul, transpose_apply, connectivity_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [triangularP1PressureMass_cell_diag]
      by_cases h : i = ip e j <;> simp [h]

open scoped Classical in
/-- The actual global diagonal is positive definite because the conforming
nodal shapes form a basis. -/
theorem triangularP1PressureMass_diagonal_posDef :
    (diagonal (triangularP1PressureMass 𝒯).diag).PosDef := by
  rw [Matrix.posDef_diagonal_iff]
  exact fun _ => (poissonMassMatrix_posDef (globalNodalBasis (conformingTriangleP1 𝒯))).diag_pos

open scoped Classical in
/-- The assembled planar $P_1$ mass lies between one half and twice its
diagonal in quadratic form. The comparison includes all coefficient vectors. -/
theorem lemma_4_3_order :
    MassDiagonalBounds (1 / 2) 2 (triangularP1PressureMass 𝒯) := by
  rw [triangularP1PressureMass_assembly]
  exact assembledMass_diagonalBounds ip
    (triangleGlobalNode_injective (conformingTriangleP1 𝒯)) Qₑ
    (fun e => triangleP1Mass_diagonalBounds (e.1 0) (e.1 1) (e.1 2) (𝒯.li e))

open scoped Classical in
/-- The lower and upper bounds are positive semidefinite matrix differences,
where $D$ is the diagonal of the pressure mass. -/
theorem lemma_4_3_matrixOrder :
    let Q := triangularP1PressureMass 𝒯
    let D := diagonal Q.diag
    (Q - (1 / 2 : ℝ) • D).PosSemidef ∧ ((2 : ℝ) • D - Q).PosSemidef := by
  intro Q D
  have hQ : Q.IsHermitian :=
    (poissonMassMatrix_posDef (globalNodalBasis (conformingTriangleP1 𝒯))).1
  have hD : D.IsHermitian := (triangularP1PressureMass_diagonal_posDef 𝒯).1
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg (hQ.sub (hD.smul (by simp))) ?_,
    PosSemidef.of_dotProduct_mulVec_nonneg ((hD.smul (by simp)).sub hQ) ?_⟩
  · intro x
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact sub_nonneg.mpr (lemma_4_3_order 𝒯 x).1
  · intro x
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact sub_nonneg.mpr (lemma_4_3_order 𝒯 x).2

open scoped Classical in
/-- **Lemma 4.3** of [elman2014finite]. For nonzero coefficients, the
mass Rayleigh quotient with its assembled diagonal has the square-root
constants in (4.24). -/
theorem lemma_4_3 (q : Node → ℝ) (hq : q ≠ 0) :
    let Q := triangularP1PressureMass 𝒯
    let T := diagonal Q.diag
    (1 / Real.sqrt 2) ^ 2 ≤ (q ⬝ᵥ (Q *ᵥ q)) / (q ⬝ᵥ (T *ᵥ q)) ∧
      (q ⬝ᵥ (Q *ᵥ q)) / (q ⬝ᵥ (T *ᵥ q)) ≤ (Real.sqrt 2) ^ 2 := by
  intro Q T
  have hT : 0 < q ⬝ᵥ (T *ᵥ q) := by
    simpa only [star_trivial] using
      (triangularP1PressureMass_diagonal_posDef 𝒯).dotProduct_mulVec_pos hq
  have h := lemma_4_3_order 𝒯 q
  rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
  exact ⟨(le_div_iff₀ hT).2 h.1, (div_le_iff₀ hT).2 h.2⟩

open scoped Classical in
/-- The assembled generalized pressure mass eigenvalues are in $[1/2,2]$. -/
theorem triangularP1PressureMass_pencilSpectrum :
    pencilSpectrum (triangularP1PressureMass 𝒯) (diagonal (triangularP1PressureMass 𝒯).diag) ⊆
      Set.Icc (1 / 2 : ℝ) 2 := by
  intro μ hμ
  obtain ⟨q, hq, he⟩ := (mem_pencilSpectrum_iff_exists _ _ _).mp hμ
  have hT : 0 < q ⬝ᵥ (diagonal (triangularP1PressureMass 𝒯).diag *ᵥ q) := by
    simpa only [star_trivial] using
      (triangularP1PressureMass_diagonal_posDef 𝒯).dotProduct_mulVec_pos hq
  obtain ⟨hl, hu⟩ := lemma_4_3_order 𝒯 q
  rw [he, dotProduct_smul, smul_eq_mul] at hl hu
  exact ⟨le_of_mul_le_mul_right hl hT, le_of_mul_le_mul_right hu hT⟩

private theorem triangularP1PressureMass_cell_mulVec_one (e : 𝒯.elems) :
    Qₑ e *ᵥ (1 : Fin 3 → ℝ) = (2 : ℝ) • (diagonal (Qₑ e).diag *ᵥ (1 : Fin 3 → ℝ)) := by
  ext i
  simp only [Matrix.mulVec_diagonal, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [triangularP1PressureMass_cell_diag]
  change (triangleP1Mass (e.1 0) (e.1 1) (e.1 2) (𝒯.li e) *ᵥ (1 : Fin 3 → ℝ)) i = _
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, triangleP1Mass_apply,
    triangleJacobian_area _ _ _ (𝒯.li e), Fin.sum_univ_three]
  fin_cases i <;> norm_num [poissonTriangleArea, poissonTriangleSimplex] <;> ring

open scoped Classical in
/-- The assembled pencil attains its upper bound on the constant nodal
mode whenever the coefficient space has a node. -/
theorem triangularP1PressureMass_two_mem_pencilSpectrum [Nonempty Node] :
    (2 : ℝ) ∈ pencilSpectrum
      (triangularP1PressureMass 𝒯) (diagonal (triangularP1PressureMass 𝒯).diag) := by
  apply (mem_pencilSpectrum_iff_exists _ _ _).2
  refine ⟨(1 : Node → ℝ), one_ne_zero, ?_⟩
  rw [triangularP1PressureMass_diagonal_assembly, triangularP1PressureMass_assembly]
  simp only [Matrix.sum_mulVec]
  simp_rw [← mulVec_mulVec, transpose_connectivity_mulVec]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  change connectivity (ip e) *ᵥ (Qₑ e *ᵥ (1 : Fin 3 → ℝ)) =
    (2 : ℝ) • (connectivity (ip e) *ᵥ (diagonal (Qₑ e).diag *ᵥ (1 : Fin 3 → ℝ)))
  rw [triangularP1PressureMass_cell_mulVec_one, mulVec_smul]

end Mesh

end ElmanSilvesterWathen.Chapter04
