/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.SquareP1Nodal
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.SquareCellAssembly
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.TriangularTransportAssembly
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.StreamlineError

/-!
# Elman, Silvester and Wathen, Chapter 7: Constant-wind Galerkin assembly on the square triangles

This module accompanies Chapter 7 of [elman2014finite]. The unstabilized constant-wind
convection–diffusion matrix on the fitted triangular grid, restricted to independent Dirichlet
coefficients.
-/

open Matrix MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Kronecker Matrix

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 Chapter06 EuclideanSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "T[" n "," hh "]" => poissonUniformSquareTriangulation n hh

private def p1ReferenceGradient (i : Fin 3) : V :=
  (![WithLp.toLp 2 ![-1, -1], EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] :
    Fin 3 → V) i

private def squareP1TriangleBlock (h ε : ℝ) (w : V) (upper : Bool) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (ε / 2) * ⟪p1ReferenceGradient j, p1ReferenceGradient i⟫_ℝ +
    (h / 6) * (if upper then -1 else 1) * ⟪w, p1ReferenceGradient j⟫_ℝ

private def squareP1CellBlock (h ε : ℝ) (w : V) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  let G (b : Bool) : Matrix (Fin 4) (Fin 3) ℝ := connectivity (poissonSquareTriangleSlot b)
  (∑ b : Bool, G b * squareP1TriangleBlock h ε w b * (G b)ᵀ).submatrix
    poissonSquareCorner.symm poissonSquareCorner.symm

private theorem squareP1TriangleBlock_physical {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Fin (n + 1) × Fin (n + 1)) (b : Bool) (ε : ℝ) (w : V) :
    let T := T[n,hh]
    let t := poissonUniformSquareTriangulationIndex n hh (e, b)
    streamlineNodalCellBlock (T.Kopens t) (triangleP1Shape T t) ε 0 (fun _ => w) =
      squareP1TriangleBlock h ε w b := by
  intro T t
  let ℓ : ℝ := if b then -h else h
  have hℓ : ℓ ≠ 0 := by cases b <;> simp [ℓ, hh.ne']
  have hA (a : Fin 2) : T.linearPart t (EuclideanSpace.single a 1) =
      ℓ • EuclideanSpace.single a 1 :=
    poissonUniformSquareTriangulation_linearPart hh e b _
  have hx : t.val 1 - t.val 0 = ℓ • EuclideanSpace.single 0 1 := by
    simpa only [Triangulation.linearPart, triangleEquiv_apply, PiLp.single_apply,
      Fin.zero_ne_one, one_ne_zero, ite_true, ite_false, one_smul, zero_smul, add_zero] using hA 0
  have hy : t.val 2 - t.val 0 = ℓ • EuclideanSpace.single 1 1 := by
    simpa only [Triangulation.linearPart, triangleEquiv_apply, PiLp.single_apply,
      Fin.zero_ne_one, one_ne_zero, ite_true, ite_false, one_smul, zero_smul, zero_add] using hA 1
  obtain ⟨hvol, hg⟩ := triangleP1_area_gradient_axisLegs T t hℓ hx hy
  ext i j
  rw [triangleP1StreamlineBlock_eq, hvol, hg i, hg j]
  simp only [squareP1TriangleBlock, Matrix.of_apply, real_inner_smul_left, inner_smul_right,
    p1ReferenceGradient]
  cases b <;> simp only [ℓ, Bool.false_eq_true, ite_false, ite_true] <;>
    field_simp [hh.ne'] <;> ring

/-- The unstabilized constant-wind convection–diffusion matrix on the fitted
triangular grid, restricted to independent Dirichlet coefficients. -/
def squareP1TransportMatrix {n : ℕ} {h : ℝ} (hh : 0 < h) (ε : ℝ) (w : V) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  let T := T[n,hh]
  let φ := globalNodalBasis (conformingTriangleP1 T)
  let I := squareP1InteriorEmbedding (n := n) hh
  convectionDiffusionMatrix ε (constantTransportWind (poissonUniformSquareDomain n h) w)
    (fun i => (φ (I i)).val)

/-- The physical triangular matrix pairs the reconstructed trial and test functions. -/
theorem squareP1TransportMatrix_bilinear {n : ℕ} {h : ℝ} (hh : 0 < h)
    (ε : ℝ) (w : V) (x y : Fin n × Fin n → ℝ) :
    y ⬝ᵥ (squareP1TransportMatrix hh ε w *ᵥ x) =
      convectionDiffusionForm (poissonUniformSquareDomain n h) ε
        (constantTransportWind (poissonUniformSquareDomain n h) w)
        (squareP1NodalMap hh x) (squareP1NodalMap hh y) := by
  rw [squareP1NodalMap_eq_sum, squareP1NodalMap_eq_sum, squareP1TransportMatrix,
    convectionDiffusionMatrix]
  exact (convectionDiffusionForm _ _ _).dotProduct_gramMatrix_mulVec_real _ x y

/-- For zero wind and unit diffusivity the triangular matrix measures the
squared gradient of the reconstructed function. -/
theorem squareP1TransportMatrix_energy {n : ℕ} {h : ℝ} (hh : 0 < h)
    (x : Fin n × Fin n → ℝ) :
    x ⬝ᵥ (squareP1TransportMatrix hh 1 0 *ᵥ x) =
      SobolevMultiIndex.gradNorm (squareP1NodalMap hh x) ^ 2 := by
  rw [squareP1TransportMatrix_bilinear, convectionDiffusionForm_apply, one_mul,
    Elliptic.dirichletForm_self_eq_gradNorm_sq, add_eq_left, convectionForm_apply]
  rw [← integral_zero (α := V) (G := ℝ) (μ := volume.restrict
    (poissonUniformSquareDomain n h : Set V))]
  have hw := MemLp.coeFn_toLp (memLp_top_const (0 : V)
    (μ := volume.restrict (poissonUniformSquareDomain n h : Set V)))
  apply integral_congr_ae
  filter_upwards [hw] with p hp
  change (constantTransportWind (poissonUniformSquareDomain n h) (0 : V) : V → V) p = 0 at hp
  simp only [hp, inner_zero_left, zero_mul]

open scoped Classical in
/-- The actual conforming matrix is assembled from the signed unit-reference
gradient blocks, indexed by the physical elements. -/
theorem squareP1TransportMatrix_eq_triangleAssembly {n : ℕ} {h : ℝ} (hh : 0 < h)
    (ε : ℝ) (w : V) :
    let T := T[n,hh]
    let I := squareP1InteriorEmbedding (n := n) hh
    let E := poissonUniformSquareTriangulationIndex n hh
    let m := triangleGlobalNode T (conformingTriangleP1 T).node
    squareP1TransportMatrix hh ε w =
      (∑ t : T.elems, connectivity (m t) * squareP1TriangleBlock h ε w (E.symm t).2 *
        (connectivity (m t))ᵀ).submatrix I I := by
  classical
  intro T I E m
  let W := constantTransportWind (poissonUniformSquareDomain n h) w
  let A (t : T.elems) := streamlineNodalCellBlock (T.Kopens t) (triangleP1Shape T t) ε 0 W
  have hw : (W : V → V) =ᵐ[volume.restrict (poissonUniformSquareDomain n h : Set V)]
      fun _ => w := MemLp.coeFn_toLp (memLp_top_const w)
  have ha (t : T.elems) : A t =
      streamlineNodalCellBlock (T.Kopens t) (triangleP1Shape T t) ε 0 (fun _ => w) := by
    ext u v
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono (T.Kopens_le t) le_rfl) hw] with x hx
    simp only [hx]
  have hasm := triangularP1_streamlineDiffusion_free_assembly T I ε W (fun _ => 0)
  have he : squareP1TransportMatrix hh ε w =
      (∑ t, connectivity (m t) * A t * (connectivity (m t))ᵀ).submatrix I I := by
    simpa only [streamlineDiffusionMatrix, streamlineDiffusionStabilization, zero_smul,
      Finset.sum_const_zero, add_zero, squareP1TransportMatrix, A, W, I, T, m] using hasm
  rw [he]
  refine congrArg (fun M => Matrix.submatrix M I I) (Finset.sum_congr rfl fun t _ => ?_)
  have hloc : A t = squareP1TriangleBlock h ε w (E.symm t).2 := by
    obtain ⟨⟨e, b⟩, rfl⟩ := E.surjective t
    rw [Equiv.symm_apply_apply]
    exact (ha _).trans (squareP1TriangleBlock_physical hh e b ε w)
  rw [hloc]

private theorem squareP1TriangleBlock_energy (h : ℝ) (b : Bool) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (squareP1TriangleBlock h 1 0 b *ᵥ v) =
      ((v 0 - v 1) ^ 2 + (v 0 - v 2) ^ 2) / 2 := by
  norm_num [squareP1TriangleBlock, p1ReferenceGradient, Matrix.of_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
    star_trivial, PiLp.single_apply, Fin.sum_univ_two]
  ring

/-- The actual weak Galerkin matrix is the assembly of the two physical
triangle blocks in each tensor-indexed square. -/
theorem squareP1TransportMatrix_eq_assemble {n : ℕ} {h : ℝ} (hh : 0 < h) (ε : ℝ) (w : V) :
    squareP1TransportMatrix (n := n) hh ε w =
      ∑ e : Fin (n + 1) × Fin (n + 1),
        let S := poissonInteriorAxisScatter n e.1 ⊗ₖ poissonInteriorAxisScatter n e.2
        S * squareP1CellBlock h ε w * Sᵀ := by
  let M := poissonUniformSquareMesh n hh
  rw [squareP1TransportMatrix_eq_triangleAssembly, squareP1Scatter_to_cells hh]
  simp only [Equiv.symm_apply_apply]
  have hB : (squareP1CellBlock h ε w).submatrix poissonSquareCorner poissonSquareCorner =
      ∑ b : Bool, connectivity (poissonSquareTriangleSlot b) * squareP1TriangleBlock h ε w b *
        (connectivity (poissonSquareTriangleSlot b))ᵀ := by
    rw [squareP1CellBlock, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
  rw [← hB, M.submatrix_scatter_eq]

set_option maxHeartbeats 1800000 in
-- Evaluate the two local affine blocks on the four corners and nine offsets.
/-- **Figure 6.15** of [elman2014finite]. The actual fitted P₁ weak matrix has
the uniform triangular molecule with out-of-domain columns deleted. -/
theorem squareP1TransportMatrix_eq_molecule {n : ℕ} {h : ℝ} (hh : 0 < h)
    (ε : ℝ) (w : V) :
    squareP1TransportMatrix (n := n) hh ε w =
      ∑ d : Fin 3 × Fin 3,
        p1ConvectionDiffusionMolecule h ε (w 0) (w 1) 0 d.1 d.2 •
          squareQ1OffsetShift n d.1 d.2 := by
  rw [squareP1TransportMatrix_eq_assemble, squareCellAssemble_offsets]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  obtain ⟨x, y⟩ := d
  have h00 : poissonSquareCorner.symm (0, 0) = 0 :=
    poissonSquareCorner.injective (poissonSquareCorner.apply_symm_apply _)
  have h10 : poissonSquareCorner.symm (1, 0) = 1 :=
    poissonSquareCorner.injective (poissonSquareCorner.apply_symm_apply _)
  have h11 : poissonSquareCorner.symm (1, 1) = 2 :=
    poissonSquareCorner.injective (poissonSquareCorner.apply_symm_apply _)
  have h01 : poissonSquareCorner.symm (0, 1) = 3 :=
    poissonSquareCorner.injective (poissonSquareCorner.apply_symm_apply _)
  change squareCellOffsetCoefficient (squareP1CellBlock h ε w) (x, y) = _
  rw [p1ConvectionDiffusionMolecule_eq]
  fin_cases x <;> fin_cases y <;>
    norm_num [squareCellOffsetCoefficient, Fintype.sum_prod_type, Fin.sum_univ_two,
      squareCellOffset, squareAxisCellOffset, squareP1CellBlock, squareP1TriangleBlock,
      p1ReferenceGradient, Matrix.submatrix_apply, Matrix.of_apply, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.transpose_apply, connectivity_apply, Fintype.sum_bool,
      poissonSquareTriangleSlot, Fin.sum_univ_three,
      h00, h10, h11, h01, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      PiLp.single_apply] <;> ring

/-- The P₁ stiffness stencil is the tensor sum of the two interval Dirichlet stencils. -/
def squareP1StiffnessStencil (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  let K := symmTridiagonalToeplitz n (-1 : ℝ) 2
  K ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) + (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ K

set_option maxHeartbeats 1000000 in
-- Evaluate the two right-triangle stiffness blocks on all pairs of square corners.
private theorem squareP1CellBlock_stiffness (h : ℝ) :
    let K := symmTridiagonalToeplitz 2 (-1 : ℝ) 1
    let I : Matrix (Fin 2) (Fin 2) ℝ := 1
    squareP1CellBlock h 1 0 = (1 / 2 : ℝ) • (K ⊗ₖ I + I ⊗ₖ K) := by
  intro K I
  apply (Matrix.reindex poissonSquareCorner.symm poissonSquareCorner.symm).injective
  ext i j
  simp only [Matrix.reindex_apply, squareP1CellBlock, Matrix.submatrix_submatrix,
    Equiv.symm_symm, Equiv.symm_comp_self, Matrix.submatrix_id_id]
  fin_cases i <;> fin_cases j <;>
    norm_num [squareP1TriangleBlock, p1ReferenceGradient, Matrix.submatrix_apply,
      poissonSquareCorner, quadrilateralVertexIndex, Matrix.of_apply, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.transpose_apply, connectivity_apply, Fintype.sum_bool,
      poissonSquareTriangleSlot, Fin.sum_univ_three, PiLp.inner_apply, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, PiLp.single_apply, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, Matrix.one_apply, symmTridiagonalToeplitz_apply', K, I]

/-- The fitted triangular gradient form is exactly the five-point Poisson stencil. -/
theorem squareP1TransportMatrix_stiffness {n : ℕ} {h : ℝ} (hh : 0 < h) :
    squareP1TransportMatrix (n := n) hh 1 0 = squareP1StiffnessStencil n := by
  let K := symmTridiagonalToeplitz 2 (-1 : ℝ) 1
  let I : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hI :
      (∑ c : Fin (n + 1), poissonInteriorAxisScatter n c * I *
        (poissonInteriorAxisScatter n c)ᵀ) = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    rw [poissonAxisScatter_entry]
    by_cases hij : i = j <;> norm_num [I, hij]
  have hK :
      (∑ c : Fin (n + 1), poissonInteriorAxisScatter n c * K *
        (poissonInteriorAxisScatter n c)ᵀ) = symmTridiagonalToeplitz n (-1 : ℝ) 2 := by
    ext i j
    rw [poissonAxisScatter_entry]
    simp only [K, symmTridiagonalToeplitz_apply', Fin.ext_iff]
    norm_num
    split_ifs <;> first | omega | ring
  rw [squareP1TransportMatrix_eq_assemble, squareP1CellBlock_stiffness]
  change (∑ c : Fin (n + 1) × Fin (n + 1),
    let S := poissonInteriorAxisScatter n c.1 ⊗ₖ poissonInteriorAxisScatter n c.2
    S * ((1 / 2 : ℝ) • (K ⊗ₖ I + I ⊗ₖ K)) * Sᵀ) = _
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, Matrix.mul_add, Matrix.add_mul,
    Finset.sum_add_distrib, poissonSquareQ1Assemble_tensor, hK, hI, Matrix.kronecker_smul,
    Matrix.smul_kronecker, squareP1StiffnessStencil]
  module

/-- The triangular energy bounds the bilinear square energy for the same
array of vertex coefficients. -/
theorem squareP1Stiffness_sub_Q1_posSemidef (n : ℕ) :
    (squareP1StiffnessStencil n - poissonSquareQ1Stencil n).PosSemidef := by
  let K := symmTridiagonalToeplitz n (-1 : ℝ) 2
  let M := symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)
  have hM : (1 : Matrix (Fin n) (Fin n) ℝ) = M + (1 / 6 : ℝ) • K := by
    ext i j
    simp only [M, K, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      symmTridiagonalToeplitz_apply', Fin.ext_iff]
    split_ifs <;> norm_num
  have he : squareP1StiffnessStencil n - poissonSquareQ1Stencil n =
      (1 / 3 : ℝ) • (K ⊗ₖ K) := by
    change (K ⊗ₖ 1 + 1 ⊗ₖ K) - (K ⊗ₖ M + M ⊗ₖ K) = _
    rw [hM]
    simp only [add_kronecker, kronecker_add, smul_kronecker, kronecker_smul]
    module
  rw [he]
  exact (((posDef_symmTridiagonalToeplitz_neg_one_two n).kronecker
    (posDef_symmTridiagonalToeplitz_neg_one_two n)).posSemidef).smul (by norm_num)


set_option maxHeartbeats 1600000 in
-- Compare the local edge differences of the two mass matrices with the affine cell energy.
/-- The lumped mass exceeds the consistent mass, and the difference is
bounded in energy by a constant times the squared mesh width. -/
theorem squareP1MassDefect_quadratic {n : ℕ} {h : ℝ} (hh : 0 < h)
    (x : Fin n × Fin n → ℝ) :
    let D := squareP1LumpedMass hh - squareP1Mass hh
    0 ≤ x ⬝ᵥ (D *ᵥ x) ∧ x ⬝ᵥ (D *ᵥ x) ≤
      (h ^ 2 / 4) * SobolevMultiIndex.gradNorm (squareP1NodalMap hh x) ^ 2 := by
  classical
  intro D
  let T := T[n,hh]
  let I := squareP1InteriorEmbedding (n := n) hh
  let E := poissonUniformSquareTriangulationIndex n hh
  let P : Matrix _ (Fin n × Fin n) ℝ := connectivity I
  let v (t : T.elems) := (P *ᵥ x) ∘ triangleGlobalNode T (conformingTriangleP1 T).node t
  let L (t : T.elems) := triangleP1LumpedMass (t.val 0) (t.val 1) (t.val 2) (T.li t)
  let M (t : T.elems) := triangleP1Mass (t.val 0) (t.val 1) (t.val 2) (T.li t)
  let K (t : T.elems) := squareP1TriangleBlock h 1 0 (E.symm t).2
  have hL : x ⬝ᵥ (squareP1LumpedMass hh *ᵥ x) = ∑ t, v t ⬝ᵥ (L t *ᵥ v t) :=
    squareP1Scatter_bilinear hh L x x
  have hM : x ⬝ᵥ (squareP1Mass hh *ᵥ x) = ∑ t, v t ⬝ᵥ (M t *ᵥ v t) := by
    rw [squareP1Mass, poissonFreeNodalMass_eq_submatrix, poissonP1Mass_assembly]
    exact squareP1Scatter_bilinear hh M x x
  have hK : SobolevMultiIndex.gradNorm (squareP1NodalMap hh x) ^ 2 =
      ∑ t, v t ⬝ᵥ (K t *ᵥ v t) := by
    rw [← squareP1TransportMatrix_energy, squareP1TransportMatrix_eq_triangleAssembly]
    exact squareP1Scatter_bilinear hh K x x
  have hD : x ⬝ᵥ (D *ᵥ x) = ∑ t, (v t) ⬝ᵥ ((L t - M t) *ᵥ (v t)) := by
    simp only [D, sub_mulVec, dotProduct_sub, hL, hM, Finset.sum_sub_distrib]
  have hdet (t : T.elems) :
      |(triangleJacobian (t.val 0) (t.val 1) (t.val 2)).det| = h ^ 2 := by
    obtain ⟨⟨e, b⟩, rfl⟩ := E.surjective t
    rw [poissonUniformSquareTriangulation_jacobian_det hh e b, abs_of_nonneg (sq_nonneg h)]
  have hloc (t : T.elems) :
      let u := v t
      u ⬝ᵥ ((L t - M t) *ᵥ u) = (h ^ 2 / 24) *
        ((u 0 - u 1) ^ 2 + (u 1 - u 2) ^ 2 + (u 2 - u 0) ^ 2) := by
    intro u
    rw [dotProduct_comm]
    dsimp only [L, M]
    rw [triangleP1LumpedMass_defect, hdet]
    ring
  rw [hD, hK, Finset.mul_sum]
  constructor
  · exact Finset.sum_nonneg fun t _ => by rw [hloc]; positivity
  · refine Finset.sum_le_sum fun t _ => ?_
    rw [hloc]
    dsimp only [K]
    rw [squareP1TriangleBlock_energy]
    have hs := sq_nonneg ((v t 0 - v t 1) + (v t 0 - v t 2))
    have hsq : (v t 1 - v t 2) ^ 2 ≤ 2 * ((v t 0 - v t 1) ^ 2 + (v t 0 - v t 2) ^ 2) := by
      nlinarith only [hs]
    linarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ h ^ 2 / 24 by positivity)]

/-- The mass-lumping error is uniformly quadratic in the square side length
and is bounded by the product of the two physical gradient norms. -/
theorem squareP1MassDefect_bilinear {n : ℕ} {h : ℝ} (hh : 0 < h)
    (x y : Fin n × Fin n → ℝ) :
    |y ⬝ᵥ ((squareP1LumpedMass hh - squareP1Mass hh) *ᵥ x)| ≤
      (h ^ 2 / 4) * SobolevMultiIndex.gradNorm (squareP1NodalMap hh x) *
        SobolevMultiIndex.gradNorm (squareP1NodalMap hh y) := by
  let D := squareP1LumpedMass (n := n) hh - squareP1Mass hh
  have hM : (squareP1Mass (n := n) hh).IsHermitian := (poissonMassMatrix_posDef _).isHermitian
  have hH : D.IsHermitian := by
    dsimp only [D]
    rw [squareP1LumpedMass_eq]
    exact ((Matrix.PosSemidef.one.smul (sq_nonneg h)).isHermitian).sub hM
  have hD : D.PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hH, fun a => by simpa only [star_trivial] using (squareP1MassDefect_quadratic hh a).1⟩
  have hs := hD.sq_dotProduct_mulVec_le y x
  have hx := squareP1MassDefect_quadratic hh x
  have hy := squareP1MassDefect_quadratic hh y
  have hbound := hs.trans (mul_le_mul hy.2 hx.2 hx.1 (by positivity))
  have hn : 0 ≤ (h ^ 2 / 4) * SobolevMultiIndex.gradNorm (squareP1NodalMap hh x) *
      SobolevMultiIndex.gradNorm (squareP1NodalMap hh y) :=
    mul_nonneg (mul_nonneg (by positivity) (SobolevMultiIndex.gradNorm_nonneg _))
      (SobolevMultiIndex.gradNorm_nonneg _)
  apply (sq_le_sq₀ (abs_nonneg _) hn).mp
  rw [sq_abs]
  convert hbound using 1
  ring

end
end ElmanSilvesterWathen.Chapter07
