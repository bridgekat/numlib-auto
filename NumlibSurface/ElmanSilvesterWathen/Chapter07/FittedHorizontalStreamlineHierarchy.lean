/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.FittedQ1StreamlineHierarchy
import NumlibSurface.ElmanSilvesterWathen.Chapter07.FlowLineSmoothing
import NumlibSurface.ElmanSilvesterWathen.Chapter07.OutflowHessianRegularity

/-! # Horizontal line relaxation on the fitted rectangular outflow hierarchy -/

open Filter Matrix MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped Topology

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 Chapter03 Chapter06 Chapter11

noncomputable section

universe u
local notation "V" => FlowSpace 2
local notation "H₁[" Ω "]" => SobolevEuclidean 2 1 2 Ω

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

variable {Ω : Opens V} {E I : Type*}

/-- The line labels are the physical heights of the free nodes. They inherit
the increasing physical order, including on meshes with unequal row spacing. -/
def fittedQ1HorizontalLine (D : PoissonQ1MeshData Ω E) :=
  Set.range fun i : fittedQ1FreeNode D => i.val.val 1

instance (D : PoissonQ1MeshData Ω E) : LinearOrder (fittedQ1HorizontalLine D) :=
  inferInstanceAs (LinearOrder (Set.range _))

instance (priority := 1100) (D : PoissonQ1MeshData Ω E) :
    DecidableEq (fittedQ1HorizontalLine D) :=
  (inferInstance : LinearOrder (fittedQ1HorizontalLine D)).toDecidableEq

/-- The horizontal streamline containing a physical free node. -/
def fittedQ1HorizontalLabel (D : PoissonQ1MeshData Ω E) (i : fittedQ1FreeNode D) :
    fittedQ1HorizontalLine D := ⟨i.val.val 1, ⟨i, rfl⟩⟩

instance [Fintype E] (D : PoissonQ1MeshData Ω E) : Fintype (fittedQ1HorizontalLine D) :=
  Fintype.ofSurjective (fittedQ1HorizontalLabel D) (fun ⟨_, i, he⟩ => ⟨i, Subtype.ext he⟩)

/-- The actual independently assembled streamline operator with positive
horizontal wind, zero essential data on the inflow and walls, and a
natural outlet when the mesh trace kernel is the outflow space. -/
def rectangularOutflowStreamlineMatrix {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    [Fintype E] (D : PoissonQ1MeshData (rectangularCavity L H) E) (ε speed : ℝ) :
    Matrix (fittedQ1FreeNode D) (fittedQ1FreeNode D) ℝ :=
  fittedQ1StreamlineMatrix D ε (rectangularOutflowWind hL hH speed)
    (fittedQ1StreamlineWeight D ε fun _ => planeVector speed 0)

/-- The fitted horizontal outflow operator has a positive quadratic
form for all nonzero coefficient vectors, with the physical cell weights. -/
theorem rectangularOutflowStreamlineMatrix_dotProduct_pos {L H : ℝ}
    (hL : 0 < L) (hH : 0 < H) [Fintype E] (D : PoissonQ1MeshData (rectangularCavity L H) E)
    (hD : D.traceD.ker = rectangularOutflowSpace hL hH) {ε speed : ℝ}
    (hε : 0 < ε) (hs : 0 ≤ speed) (x : fittedQ1FreeNode D → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (rectangularOutflowStreamlineMatrix hL hH D ε speed *ᵥ x) := by
  obtain ⟨C, _, hP⟩ := rectangularOutflow_poincare hL hH
  have hincl : D.free ≤ rectangularOutflowSpace hL hH := by
    rw [← hD]
    exact inf_le_right
  exact fittedQ1StreamlineMatrix_dotProduct_pos D hε _ _ (fittedQ1StreamlineWeight_nonneg D ε _)
    (fun v hv => (norm_fnL_apply_le v).trans (hP v (hincl hv)))
    (fun v hv => rectangularOutflow_coercive hL hH hs ε v (hincl hv)) x hx

/-- Each fitted level has an exact inverse under the physical outflow
boundary and wind hypotheses. -/
theorem rectangularOutflowStreamlineMatrix_isUnit {L H : ℝ}
    (hL : 0 < L) (hH : 0 < H) [Fintype E] (D : PoissonQ1MeshData (rectangularCavity L H) E)
    (hD : D.traceD.ker = rectangularOutflowSpace hL hH) {ε speed : ℝ}
    (hε : 0 < ε) (hs : 0 ≤ speed) :
    IsUnit (rectangularOutflowStreamlineMatrix hL hH D ε speed) :=
  isUnit_of_forall_dotProduct_mulVec_pos
    (rectangularOutflowStreamlineMatrix_dotProduct_pos hL hH D hD hε hs)

/-- Every physical line block is invertible under nonnegative outflow
speed and positive diffusivity, including when stabilization is active. -/
theorem rectangularOutflowStreamlineMatrix_line_isUnit {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    [Fintype E] (D : PoissonQ1MeshData (rectangularCavity L H) E)
    (hD : D.traceD.ker = rectangularOutflowSpace hL hH) {ε speed : ℝ}
    (hε : 0 < ε) (hs : 0 ≤ speed) :
    IsUnit (blockDiagPart (fittedQ1HorizontalLabel D)
      (rectangularOutflowStreamlineMatrix hL hH D ε speed)) :=
  blockDiagPart_isUnit_of_positive_quadratic _ _
    (rectangularOutflowStreamlineMatrix_dotProduct_pos hL hH D hD hε hs)

/-- A forward sweep is exactly the consecutive line solves from the
lowest to the highest physical height. -/
theorem rectangularOutflowStreamline_exact_sweep {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    [Fintype E] (D : PoissonQ1MeshData (rectangularCavity L H) E)
    (hD : D.traceD.ker = rectangularOutflowSpace hL hH) {ε speed : ℝ}
    (hε : 0 < ε) (hs : 0 ≤ speed) (b x : EuclideanSpace ℝ (fittedQ1FreeNode D)) :
    let A := rectangularOutflowStreamlineMatrix hL hH D ε speed
    let p := fittedQ1HorizontalLabel D
    ∃ hd : IsUnit (blockDiagPart p A),
      Projection.multiplicativeStep A.toEuclideanLin b (EuclideanSpace.blockSubspace ℝ p)
        (EuclideanSpace.blockSubspace ℝ p) (isNondegeneratePair_blockSubspace hd)
        (Finset.sort (Finset.univ : Finset (fittedQ1HorizontalLine D))) x =
      Multigrid.residualCorrection A.toEuclideanLin (flowLineResponse p A) b x := by
  intro A p
  have hd := rectangularOutflowStreamlineMatrix_line_isUnit hL hH D hD hε hs
  exact ⟨hd, flowLineResponse_sweep p A hd b x⟩

variable {Cell : ℕ → Type*} [∀ l, Fintype (Cell l)]

/-- The fitted physical outflow V-cycle with the horizontal line sweep at
each level and with natural bilinear prolongation and transpose restriction. -/
def rectangularOutflowStreamlineMeshHierarchy {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (D : ∀ l, PoissonQ1MeshData (rectangularCavity L H) (Cell l))
    (h : ∀ l, FittedQ1Refines (D (l + 1)) (D l)) (ε speed : ℝ)
    (preSteps postSteps : ℕ → ℕ) (l : ℕ) :
    Module.End ℝ (EuclideanSpace ℝ (fittedQ1FreeNode (D l))) :=
  let line k := flowLineResponse (fittedQ1HorizontalLabel (D k))
    (rectangularOutflowStreamlineMatrix hL hH (D k) ε speed)
  fittedQ1StreamlineVCycle D h ε (rectangularCavityBoundaryData hL hH)
    (W := fun _ => planeVector speed 0) continuousOn_const line line preSteps postSteps l

/-- The coarsest response solves the fitted physical outflow equation
with its own clipped streamline coefficients. -/
theorem rectangularOutflowStreamlineMeshHierarchy_base_solves {L H : ℝ}
    (hL : 0 < L) (hH : 0 < H) (D : ∀ l, PoissonQ1MeshData (rectangularCavity L H) (Cell l))
    (h : ∀ l, FittedQ1Refines (D (l + 1)) (D l))
    (hD : (D 0).traceD.ker = rectangularOutflowSpace hL hH) {ε speed : ℝ}
    (hε : 0 < ε) (hs : 0 ≤ speed) (preSteps postSteps : ℕ → ℕ)
    (b : EuclideanSpace ℝ (fittedQ1FreeNode (D 0))) :
    (rectangularOutflowStreamlineMatrix hL hH (D 0) ε speed).toEuclideanLin
      (rectangularOutflowStreamlineMeshHierarchy hL hH D h ε speed preSteps postSteps 0 b) = b := by
  obtain ⟨C, _, hP⟩ := rectangularOutflow_poincare hL hH
  have hincl : (D 0).free ≤ rectangularOutflowSpace hL hH := by
    rw [← hD]
    exact inf_le_right
  exact fittedQ1StreamlineVCycle_base_solves D h hε (W := fun _ => planeVector speed 0)
    (B := rectangularCavityBoundaryData hL hH) continuousOn_const _ _ preSteps postSteps
    (L := C) (fun v hv => (norm_fnL_apply_le v).trans (hP v (hincl hv)))
    (fun v hv => rectangularOutflow_coercive hL hH hs ε v (hincl hv)) b

/-- For a fixed fitted outflow pair with a Z-matrix fine stencil,
enough forward line presweeps give any positive Euclidean reduction factor. -/
theorem rectangularOutflowStreamline_twoGrid_eventually_contraction {L H : ℝ}
    (hL : 0 < L) (hH : 0 < H) [Fintype E] [Fintype I]
    {F : PoissonQ1MeshData (rectangularCavity L H) E}
    {C : PoissonQ1MeshData (rectangularCavity L H) I} (hr : FittedQ1Refines F C)
    (hf : F.traceD.ker = rectangularOutflowSpace hL hH) {ε speed q : ℝ}
    (hε : 0 < ε) (hs : 0 ≤ speed) (hq : 0 < q)
    (hZ : (rectangularOutflowStreamlineMatrix hL hH F ε speed).IsZMatrix) :
    let fine := rectangularOutflowStreamlineMatrix hL hH F ε speed
    let coarse := rectangularOutflowStreamlineMatrix hL hH C ε speed
    let P := fittedQ1Prolongation hr
    ∀ᶠ k : ℕ in atTop, ∀ b u x : EuclideanSpace ℝ (fittedQ1FreeNode F),
      fine.toEuclideanLin u = b →
      ‖multigridIterationError u
        (Multigrid.twoGridStep fine.toEuclideanLin (convectionDiffusionGridTransfer P)
          coarse⁻¹.toEuclideanLin 1
          (flowLineResponse (fittedQ1HorizontalLabel F) fine) 0 k 0 b x)‖ ≤
        q * ‖multigridIterationError u x‖ := by
  intro fine coarse P
  have hM := isMMatrix_of_forall_dotProduct_mulVec_pos
    (rectangularOutflowStreamlineMatrix_dotProduct_pos hL hH F hf hε hs) hZ
  exact flowLineTwoGrid_eventually_contraction (fittedQ1HorizontalLabel F) fine coarse P
    (rectangularOutflowStreamlineMatrix_line_isUnit hL hH F hf hε hs) hM hq

/-- The local resolution test for the clipped weights on a horizontal
outflow mesh. -/
def rectangularOutflowStreamlineResolved {L H : ℝ}
    (D : PoissonQ1MeshData (rectangularCavity L H) E) (ε speed : ℝ) : Prop :=
  ∀ e, let R := D.mesh.cells e
    let w := planeVector speed 0
    meshPecletNumber ‖w‖ (rectangleStreamlineLength R.width R.height w) ε ≤ 1

/-- For a resolved outflow level the physical matrix is the unstabilized
Galerkin matrix of the actual outflow bilinear form. -/
theorem rectangularOutflowStreamlineMatrix_eq_galerkin {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    [Fintype E] (D : PoissonQ1MeshData (rectangularCavity L H) E) {ε speed : ℝ}
    (hPe : rectangularOutflowStreamlineResolved D ε speed) :
    rectangularOutflowStreamlineMatrix hL hH D ε speed =
      fittedQ1Matrix D (ContinuousLinearMap.toLinearMap₁₂
        (convectionDiffusionForm _ ε (rectangularOutflowWind hL hH speed))) :=
  fittedQ1StreamlineMatrix_eq_galerkin_of_peclet_le_one D ε _ _ hPe

/-- Natural transfer gives Galerkin compatibility for two fitted resolved
outflow levels. -/
theorem rectangularOutflowStreamlineMatrix_coarse_galerkin {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    [Fintype E] [Fintype I] {F : PoissonQ1MeshData (rectangularCavity L H) E}
    {C : PoissonQ1MeshData (rectangularCavity L H) I} (hr : FittedQ1Refines F C) {ε speed : ℝ}
    (hf : rectangularOutflowStreamlineResolved F ε speed)
    (hc : rectangularOutflowStreamlineResolved C ε speed) :
    let P := fittedQ1Prolongation hr
    rectangularOutflowStreamlineMatrix hL hH C ε speed =
      Pᵀ * rectangularOutflowStreamlineMatrix hL hH F ε speed * P := by
  rw [rectangularOutflowStreamlineMatrix_eq_galerkin hL hH C hc,
    rectangularOutflowStreamlineMatrix_eq_galerkin hL hH F hf]
  exact fittedQ1Matrix_galerkin hr _

private theorem outflow_half_width_pos : (0 : ℝ) < 1 / 2 := by norm_num

local notation "D₀" => rectangularCavity (1 / 2) 1
local notation "K₀" => rectangularOutflowSpace outflow_half_width_pos zero_lt_one
local notation "outflowMatrix" =>
  rectangularOutflowStreamlineMatrix outflow_half_width_pos zero_lt_one

set_option maxHeartbeats 1000000 in
-- Assemble the uniform inverse bound using both continuous regularity estimates.
/-- The resolved half-square outflow hierarchy has a common physical
coarse inverse approximation constant for the indicated mesh class.
Both primal and adjoint regularity are supplied by the half-square theorem. -/
theorem rectangularOutflowStreamline_uniform_inverseApproximation
    {ε speed β ρ : ℝ} (hε : 0 < ε) (hs : 0 ≤ speed) (hβ : 0 < β) (hρ : 0 < ρ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {E I : Type u} [Fintype E] [Fintype I] [Nonempty E] [Nonempty I]
        {F : PoissonQ1MeshData D₀ E} {C : PoissonQ1MeshData D₀ I}
        (hr : FittedQ1Refines F C), F.traceD.ker = K₀ →
        rectangularOutflowStreamlineResolved F ε speed →
        rectangularOutflowStreamlineResolved C ε speed →
        (∀ e, ρ * F.mesh.meshSize ≤ (F.mesh.cells e).size) →
        (∀ e, (F.mesh.cells e).aspect ≤ β) →
        (∀ i, (C.mesh.cells i).aspect ≤ β) →
        C.mesh.meshSize ≤ 2 * F.mesh.meshSize →
        let fine := outflowMatrix F ε speed
        let coarse := outflowMatrix C ε speed
        let P := fittedQ1Prolongation hr
        IsUnit fine ∧ IsUnit coarse ∧
        HasNonsymmetricApproximationProperty fine⁻¹.toEuclideanLin
          (P * coarse⁻¹ * Pᵀ).toEuclideanLin A := by
  obtain ⟨Cp, Ca, hCp, hCa, hR⟩ := convectionDiffusionOutflowHessianRegularity hε hs
  obtain ⟨L, hL, hP⟩ := rectangularOutflow_poincare outflow_half_width_pos zero_lt_one
  obtain ⟨A, hA, hApprox⟩ :=
    coarseFineInverseDifference_meshInstantiation
      (rectangularCavity_isSobolevExtensionDomainAll outflow_half_width_pos zero_lt_one)
      K₀ hε hL.le hCp hCa hβ hρ
      (rectangularOutflowWind outflow_half_width_pos zero_lt_one speed)
      (fun v hv => (norm_fnL_apply_le v).trans (hP v hv))
      (rectangularOutflow_coercive outflow_half_width_pos zero_lt_one hs ε) hR
  refine ⟨A, hA, fun hr hk hf hc hsize hshapeF hshapeC hcompare => ?_⟩
  dsimp only
  rw [rectangularOutflowStreamlineMatrix_eq_galerkin outflow_half_width_pos zero_lt_one _ hf,
    rectangularOutflowStreamlineMatrix_eq_galerkin outflow_half_width_pos zero_lt_one _ hc]
  exact hApprox hr hk hsize hshapeF hshapeC hcompare

/-- On a resolved fitted half-square hierarchy, (7.39) has a common
physical approximation factor and a line smoothing factor tending to
zero on each level with a Z-matrix stencil. -/
theorem rectangularOutflowStreamlineMeshHierarchy_twoGrid_bound
    {Cells : ℕ → Type u} [∀ l, Fintype (Cells l)] [∀ l, Nonempty (Cells l)]
    (D : ∀ l, PoissonQ1MeshData D₀ (Cells l))
    (hr : ∀ l, FittedQ1Refines (D (l + 1)) (D l))
    {ε speed β ρ : ℝ} (hε : 0 < ε) (hs : 0 ≤ speed) (hβ : 0 < β) (hρ : 0 < ρ)
    (htrace : ∀ l, (D l).traceD.ker = K₀)
    (hshape : ∀ l e, ((D l).mesh.cells e).aspect ≤ β)
    (hsize : ∀ l e, ρ * (D l).mesh.meshSize ≤ ((D l).mesh.cells e).size)
    (hscale : ∀ l, (D l).mesh.meshSize ≤ 2 * (D (l + 1)).mesh.meshSize) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ l,
      rectangularOutflowStreamlineResolved (D (l + 1)) ε speed →
      rectangularOutflowStreamlineResolved (D l) ε speed →
      let fine := outflowMatrix (D (l + 1)) ε speed
      let coarse := outflowMatrix (D l) ε speed
      let T := convectionDiffusionGridTransfer (fittedQ1Prolongation (hr l))
      let line := flowLineResponse (fittedQ1HorizontalLabel (D (l + 1))) fine
      fine.IsZMatrix → ∃ η : ℕ → ℝ,
        HasNonsymmetricSmoothingProperty fine.toEuclideanLin line η ∧
        ∀ k b u x, fine.toEuclideanLin u = b →
          ‖multigridIterationError u
            (Multigrid.twoGridStep fine.toEuclideanLin T coarse⁻¹.toEuclideanLin
              1 line 0 k 0 b x)‖ ≤
            (A * η k) * ‖multigridIterationError u x‖ := by
  obtain ⟨A, hA, hApprox⟩ := rectangularOutflowStreamline_uniform_inverseApproximation hε hs hβ hρ
  refine ⟨A, hA, fun l hpf hpc => ?_⟩
  intro fine coarse T line hZ
  let p := fittedQ1HorizontalLabel (D (l + 1))
  obtain ⟨hunit, _, ha⟩ :=
    hApprox (hr l) (htrace (l + 1)) hpf hpc (hsize (l + 1)) (hshape (l + 1)) (hshape l) (hscale l)
  have hcoer := rectangularOutflowStreamlineMatrix_dotProduct_pos outflow_half_width_pos
    zero_lt_one (D (l + 1)) (htrace (l + 1)) hε hs
  have hD := blockDiagPart_isUnit_of_positive_quadratic p fine hcoer
  have hM := isMMatrix_of_forall_dotProduct_mulVec_pos hcoer hZ
  obtain ⟨η, hη⟩ := flowLineSmoothing_of_isMMatrix p fine hD hM
  have htransfer : HasNonsymmetricApproximationProperty fine⁻¹.toEuclideanLin
      (T.coarseResponse coarse⁻¹.toEuclideanLin 1) A := by
    intro y
    simpa only [LinearMap.sub_apply, T, convectionDiffusionGridTransfer_coarseResponse] using ha y
  exact ⟨η, hη, fun k _ _ x hu =>
    flowLineTwoGrid_contraction_of_approximation p fine hunit T _
      η hA hη htransfer k hu x⟩

end

end ElmanSilvesterWathen.Chapter07
