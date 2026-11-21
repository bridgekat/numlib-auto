/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareP1Nodal
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareCellAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter06.TriangularTransportAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter06.StreamlineError

/-! # Constant-wind Galerkin assembly on the physical square triangles -/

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

/-- The actual weak Galerkin matrix is the assembly of the two physical
triangle blocks in each tensor-indexed square. -/
theorem squareP1TransportMatrix_eq_assemble {n : ℕ} {h : ℝ} (hh : 0 < h) (ε : ℝ) (w : V) :
    squareP1TransportMatrix (n := n) hh ε w =
      ∑ e : Fin (n + 1) × Fin (n + 1),
        let S := poissonInteriorAxisScatter n e.1 ⊗ₖ poissonInteriorAxisScatter n e.2
        S * squareP1CellBlock h ε w * Sᵀ := by
  classical
  let T := T[n,hh]
  let M := poissonUniformSquareMesh n hh
  let W := constantTransportWind (poissonUniformSquareDomain n h) w
  let I := squareP1InteriorEmbedding (n := n) hh
  let A (t : T.elems) := streamlineNodalCellBlock (T.Kopens t) (triangleP1Shape T t) ε 0 W
  have hW : (W : V → V) =ᵐ[volume.restrict (poissonUniformSquareDomain n h : Set V)]
      fun _ => w :=
    MemLp.coeFn_toLp (memLp_top_const w)
  have hA (t : T.elems) : A t =
      streamlineNodalCellBlock (T.Kopens t) (triangleP1Shape T t) ε 0 (fun _ => w) := by
    ext u v
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono (T.Kopens_le t) le_rfl) hW] with x hx
    simp only [hx]
  have hasm := triangularP1_streamlineDiffusion_free_assembly T I ε W (fun _ => 0)
  have he : squareP1TransportMatrix hh ε w =
        (∑ t, connectivity (triangleGlobalNode T (conformingTriangleP1 T).node t) * A t *
          (connectivity (triangleGlobalNode T (conformingTriangleP1 T).node t))ᵀ).submatrix
          I I := by
    simpa only [streamlineDiffusionMatrix, streamlineDiffusionStabilization, zero_smul,
      Finset.sum_const_zero, add_zero, squareP1TransportMatrix, A, W, I, T] using hasm
  rw [he, squareP1Scatter_to_cells hh A]
  have hloc (e : Fin (n + 1) × Fin (n + 1)) (b : Bool) :
      A (poissonUniformSquareTriangulationIndex n hh (e, b)) = squareP1TriangleBlock h ε w b :=
    (hA _).trans (squareP1TriangleBlock_physical hh e b ε w)
  simp only [hloc]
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

end
end ElmanSilvesterWathen.Chapter07
