/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter06.RectangularTransportAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter07.FittedQ1InverseApproximation

/-! # Fitted rectangular streamline rediscretization and transfer

The level matrices use the cellwise stabilization from (6.44) and the
physical rectangular assembly from (6.71). The level sequence may include
active stabilization. Prolongation remains the natural inclusion at every
level and uses the same free nodal coordinates as the assembled matrices.
-/

open Matrix MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 Chapter06

noncomputable section

local notation "V" => FlowSpace 2
local notation "H₁[" Ω "]" => SobolevEuclidean 2 1 2 Ω

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

variable {Ω : Opens V} {E : Type*} [Fintype E]

/-- The weight (6.44) computed from the centroid wind and the physical
streamline length of the rectangular cell. -/
def fittedQ1StreamlineWeight (D : PoissonQ1MeshData Ω E) (ε : ℝ) (W : V → V) (e : E) : ℝ :=
  let R := D.mesh.cells e
  let w := W R.center
  streamlineDiffusionParameter ‖w‖ (rectangleStreamlineLength R.width R.height w) ε

omit [Fintype E] in
/-- The physical clipped streamline weight is nonnegative on every cell. -/
theorem fittedQ1StreamlineWeight_nonneg (D : PoissonQ1MeshData Ω E)
    (ε : ℝ) (W : V → V) (e : E) : 0 ≤ fittedQ1StreamlineWeight D ε W e := by
  apply streamlineDiffusionParameter_nonneg
  let R := D.mesh.cells e
  let w := W R.center
  change 0 ≤ rectangleStreamlineLength R.width R.height w
  by_cases hw : w = 0
  · simp [hw, rectangleStreamlineLength]
  · apply (le_rectangleStreamlineLength_iff R.width_pos.le R.height_pos.le hw).2
    rw [zero_mul, zero_mul]
    exact ⟨mul_nonneg R.width_pos.le (norm_nonneg _),
      mul_nonneg R.height_pos.le (norm_nonneg _)⟩

/-- The streamline diffusion matrix, independently rediscretized on this
physical rectangular level with the given stabilization weights. -/
def fittedQ1StreamlineMatrix (D : PoissonQ1MeshData Ω E) (ε : ℝ)
    (w : Lp V ⊤ (volume.restrict (Ω : Set V))) (δ : E → ℝ) :
    Matrix (fittedQ1FreeNode D) (fittedQ1FreeNode D) ℝ :=
  streamlineDiffusionMatrix ε w δ (rectangularQ1CellWindDerivative D.mesh w)
    (fun i => (fittedQ1FreeBasis D i).val)

/-- The independently assembled streamline matrix is the actual free
block of the sum of rectangular diffusion and transport cell matrices. -/
theorem fittedQ1StreamlineMatrix_assembly (D : PoissonQ1MeshData Ω E) (ε : ℝ)
    (w : Lp V ⊤ (volume.restrict (Ω : Set V))) (δ : E → ℝ) :
    fittedQ1StreamlineMatrix D ε w δ =
      (∑ e, connectivity (poissonQ1MassNode D.mesh e) *
        (ε • rectangleQ1Stiffness (D.mesh.cells e) +
          rectangularQ1Transport (D.mesh.cells e) w (δ e)) *
        (connectivity (poissonQ1MassNode D.mesh e))ᵀ).submatrix
          (fittedQ1FreeEmbedding D) (fittedQ1FreeEmbedding D) := by
  unfold fittedQ1StreamlineMatrix
  simp_rw [fittedQ1FreeBasis_val]
  exact rectangularQ1_streamlineDiffusion_free_assembly D.mesh (fittedQ1FreeEmbedding D) ε w δ

private theorem fittedQ1StreamlineMatrix_eq_fittedQ1Matrix (D : PoissonQ1MeshData Ω E) (ε : ℝ)
    (w : Lp V ⊤ (volume.restrict (Ω : Set V))) (δ : E → ℝ) :
    let A := convectionDiffusionForm Ω ε w
    let B e := rectangularQ1CellWindDerivative D.mesh w e
    let q (e : E) : SesqForm ℝ H₁[Ω] :=
      ((innerSL ℝ).comp (B e)).flip.comp (B e) |>.flip
    fittedQ1StreamlineMatrix D ε w δ =
      fittedQ1Matrix D (ContinuousLinearMap.toLinearMap₁₂ (A + ∑ e, δ e • q e)) := by
  intro A B q
  ext i j
  simp only [fittedQ1StreamlineMatrix, streamlineDiffusionMatrix, Matrix.add_apply,
    convectionDiffusionMatrix, SesqForm.gramMatrix_apply, streamlineDiffusionStabilization,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, fittedQ1Matrix, A, q,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, add_apply, sum_apply, smul_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, B]

/-- The physical streamline matrix has a strictly positive quadratic form
under conforming gradient coercivity and nonnegative cell weights. -/
theorem fittedQ1StreamlineMatrix_dotProduct_pos (D : PoissonQ1MeshData Ω E) {ε L : ℝ} (hε : 0 < ε)
    (w : Lp V ⊤ (volume.restrict (Ω : Set V))) (δ : E → ℝ) (hδ : ∀ e, 0 ≤ δ e)
    (hPoincare : ∀ v ∈ D.free, ‖poissonVolumeValue v‖ ≤ L * gradNorm v)
    (hcoer : ∀ v ∈ D.free, ε * gradNorm v ^ 2 ≤ convectionDiffusionForm Ω ε w v v)
    (x : fittedQ1FreeNode D → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (fittedQ1StreamlineMatrix D ε w δ *ᵥ x) := by
  rw [fittedQ1StreamlineMatrix_eq_fittedQ1Matrix]
  refine fittedQ1Matrix_dotProduct_pos D _ hε (fun v hv => (hcoer v hv).trans ?_) hPoincare x hx
  change _ ≤ _ + (∑ e, δ e • _ : SesqForm ℝ H₁[Ω]) v v
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => mul_nonneg (hδ e) (sq_nonneg _))

/-- The physical streamline level matrix is invertible whenever the
conforming form is gradient-coercive and the cell weights are nonnegative. -/
theorem fittedQ1StreamlineMatrix_isUnit (D : PoissonQ1MeshData Ω E) {ε L : ℝ} (hε : 0 < ε)
    (w : Lp V ⊤ (volume.restrict (Ω : Set V))) (δ : E → ℝ) (hδ : ∀ e, 0 ≤ δ e)
    (hPoincare : ∀ v ∈ D.free, ‖poissonVolumeValue v‖ ≤ L * gradNorm v)
    (hcoer : ∀ v ∈ D.free, ε * gradNorm v ^ 2 ≤ convectionDiffusionForm Ω ε w v v) :
    IsUnit (fittedQ1StreamlineMatrix D ε w δ) :=
  isUnit_of_forall_dotProduct_mulVec_pos
    (fittedQ1StreamlineMatrix_dotProduct_pos D hε w δ hδ hPoincare hcoer)

/-- Stabilization vanishes, cell by cell, at and below the local Péclet-one
threshold. The physical matrix is then the conforming Galerkin matrix. -/
theorem fittedQ1StreamlineMatrix_eq_galerkin_of_peclet_le_one (D : PoissonQ1MeshData Ω E)
    (ε : ℝ) (w : Lp V ⊤ (volume.restrict (Ω : Set V))) (W : V → V)
    (hPe : ∀ e, let R := D.mesh.cells e
      meshPecletNumber ‖W R.center‖
        (rectangleStreamlineLength R.width R.height (W R.center)) ε ≤ 1) :
    fittedQ1StreamlineMatrix D ε w (fittedQ1StreamlineWeight D ε W) =
      fittedQ1Matrix D (ContinuousLinearMap.toLinearMap₁₂ (convectionDiffusionForm Ω ε w)) := by
  have hz : fittedQ1StreamlineWeight D ε W = 0 := by
    funext e
    simp only [fittedQ1StreamlineWeight, streamlineDiffusionParameter,
      ite_eq_right (not_lt_of_ge (hPe e)), Pi.zero_apply]
  rw [hz]
  ext i j
  simp only [fittedQ1StreamlineMatrix, streamlineDiffusionMatrix, Matrix.add_apply,
    streamlineDiffusionStabilization, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    Matrix.zero_apply, add_zero]
  rfl

variable {Cell : ℕ → Type*} [∀ l, Fintype (Cell l)]

/-- The fitted rectangular streamline V-cycle from §7.3.1. Each level uses
its own physical stabilization weights. The only iteration inputs are the
pre- and postsmoothers and their step counts. -/
def fittedQ1StreamlineVCycle (D : ∀ l, PoissonQ1MeshData Ω (Cell l))
    (h : ∀ l, FittedQ1Refines (D (l + 1)) (D l)) (ε : ℝ)
    (B : BoundaryData Ω) {W : V → V} (hW : ContinuousOn W (closure (Ω : Set V)))
    (pre post : ∀ l, Module.End ℝ (EuclideanSpace ℝ (fittedQ1FreeNode (D l))))
    (preSteps postSteps : ℕ → ℕ) (l : ℕ) :
    Module.End ℝ (EuclideanSpace ℝ (fittedQ1FreeNode (D l))) :=
  let w := closureWindLp B hW
  let F k := fittedQ1StreamlineMatrix (D k) ε w (fittedQ1StreamlineWeight (D k) ε W)
  convectionDiffusionMultigridHierarchy (fun k => (F k).toEuclideanLin) pre post
    (fun k => convectionDiffusionGridTransfer (fittedQ1Prolongation (h k)))
    preSteps postSteps (F 0)⁻¹.toEuclideanLin l

/-- Every physical rediscretized level, including the exact coarsest solve,
is nonsingular under the common coercivity and Poincaré bounds. This allows
active (§6.3) streamline stabilization on coarse levels. -/
theorem fittedQ1StreamlineVCycle_level_isUnit (D : ∀ l, PoissonQ1MeshData Ω (Cell l))
    {ε L : ℝ} (hε : 0 < ε)
    {B : BoundaryData Ω} {W : V → V} (hW : ContinuousOn W (closure (Ω : Set V)))
    (hPoincare : ∀ l, ∀ v ∈ (D l).free, ‖poissonVolumeValue v‖ ≤ L * gradNorm v)
    (hcoer : ∀ l, ∀ v ∈ (D l).free,
      ε * gradNorm v ^ 2 ≤ convectionDiffusionForm Ω ε (closureWindLp B hW) v v)
    (l : ℕ) :
    IsUnit (fittedQ1StreamlineMatrix (D l) ε (closureWindLp B hW)
      (fittedQ1StreamlineWeight (D l) ε W)) :=
  fittedQ1StreamlineMatrix_isUnit (D l) hε (closureWindLp B hW) _
    (fittedQ1StreamlineWeight_nonneg (D l) ε W) (hPoincare l) (hcoer l)

/-- The base response solves the physical coarsest streamline system for
every residual under the coarsest coercivity and Poincaré hypotheses. -/
theorem fittedQ1StreamlineVCycle_base_solves (D : ∀ l, PoissonQ1MeshData Ω (Cell l))
    (h : ∀ l, FittedQ1Refines (D (l + 1)) (D l)) {ε L : ℝ} (hε : 0 < ε)
    {B : BoundaryData Ω} {W : V → V} (hW : ContinuousOn W (closure (Ω : Set V)))
    (pre post : ∀ l, Module.End ℝ (EuclideanSpace ℝ (fittedQ1FreeNode (D l))))
    (preSteps postSteps : ℕ → ℕ)
    (hPoincare : ∀ v ∈ (D 0).free, ‖poissonVolumeValue v‖ ≤ L * gradNorm v)
    (hcoer : ∀ v ∈ (D 0).free,
      ε * gradNorm v ^ 2 ≤ convectionDiffusionForm Ω ε (closureWindLp B hW) v v)
    (b : EuclideanSpace ℝ (fittedQ1FreeNode (D 0))) :
    let F₀ := fittedQ1StreamlineMatrix (D 0) ε (closureWindLp B hW)
      (fittedQ1StreamlineWeight (D 0) ε W)
    F₀.toEuclideanLin
      (fittedQ1StreamlineVCycle D h ε B hW pre post preSteps postSteps 0 b) = b := by
  intro F₀
  change F₀.toEuclideanLin (F₀⁻¹.toEuclideanLin b) = b
  have hunit : IsUnit F₀ :=
    fittedQ1StreamlineMatrix_isUnit (D 0) hε (closureWindLp B hW) _
      (fittedQ1StreamlineWeight_nonneg (D 0) ε W) hPoincare hcoer
  exact toEuclideanLin_mul_nonsing_inv_apply hunit b

end

end ElmanSilvesterWathen.Chapter07
