/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.SquareStokesVanka
import NumlibSurface.ElmanSilvesterWathen.Chapter09.VankaPatchSchur
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularQ2Q1AssembledTests

/-! # Mesh-scale bounds for the physical square Vanka pressure pivots -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter02 Chapter03 Chapter04 Chapter11 Matrix MeasureTheory Module Set
  SobolevMultiIndex TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "h" => (zero_lt_one : (0 : ℝ) < 1)
local notation "M[" m "," l "]" => poissonSquareQ2VelocityMesh m l
local notation "N[" m "," l "]" => poissonSquareLevelSize m l
local notation "I₂[" m "," l "]" => (Fin (2 * N[m,l] + 1) × Fin (2 * N[m,l] + 1))
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
  PoissonRectangleQ1Mesh.tensorNodeFintype

local instance poissonSquareVankaPivotFiniteMeasure :
    IsFiniteMeasure (volume.restrict (G : Set V)) :=
  isFiniteMeasure_restrict.mpr (rectangularCavityBoundaryData h h).isBounded.measure_lt_top.ne

private theorem tensorNode_center (T : PoissonRectangle) :
    T.tensorNode G₂ (poissonBubbleTensorIndex none) = T.center := by
  have hz : poissonReferenceTensorNode (G₂).axis (poissonBubbleTensorIndex none) = 0 := by
    ext d
    change (G₂).axis (poissonBubbleTensorIndex none d) = 0
    rw [PoissonRectangleNodalGrid.evenlySpaced_two_axis]
    fin_cases d <;> norm_num [q2Axis, poissonBubbleTensorIndex]
  simp [PoissonRectangle.tensorNode, hz]

/-- The free velocity node at the physical center of a fitted square. -/
def poissonSquareVankaCenterNode (m l : ℕ) (e : Fin (N[m,l] + 1) × Fin (N[m,l] + 1)) :
    CavityQ2FreeNode (M[m,l]) := by
  let M := M[m,l]
  let T := M.cells e
  refine ⟨stokesRectangleQ2Node M e (poissonBubbleTensorIndex none), ?_⟩
  change T.tensorNode G₂ (poissonBubbleTensorIndex none) ∉ frontier (G : Set V)
  rw [tensorNode_center]
  have hmem : T.center ∈ (T.cell : Set V) := by
    rw [T.mem_cell_iff_coords]
    intro a
    have hw := T.width_pos
    have hh := T.height_pos
    fin_cases a <;> simp [PoissonRectangle.coordLower, PoissonRectangle.coordUpper] <;> linarith
  exact fun hf => ((G).isOpen.frontier_eq ▸ hf).2 (M.cell_le e hmem)

private theorem centerBasis_eq (m l : ℕ) (e : Fin (N[m,l] + 1) × Fin (N[m,l] + 1))
    (a : Fin 2) :
    let i := (poissonSquareQ2FreeNodeEquiv m l).symm (poissonSquareVankaCenterNode m l e)
    (poissonSquareQ2NodalVelocityBasis m l (i, a) : StokesVelocity G) =
      stokesRectQ2Q1CenterTest (M[m,l]) e a := by
  classical
  intro i
  let M := M[m,l]
  let j := (poissonSquareVankaCenterNode m l e).val
  rw [poissonSquareQ2NodalVelocityBasis_apply]
  have hi : (poissonSquareQ2FreeNodeEquiv m l) i = poissonSquareVankaCenterNode m l e :=
    (poissonSquareQ2FreeNodeEquiv m l).apply_symm_apply _
  rw [hi]
  refine congrArg (fun w : SobolevEuclidean 2 1 2 G =>
    (PiLp.single 2 a w : StokesVelocity G)) ?_
  rw [PoissonRectangleQ1Mesh.tensorNodalBasis, Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  change M.tensorInterp G₂ (M.tensorNodalData G₂ (Pi.single j 1)) =
    M.tensorInterp G₂ (stokesRectCenterNodalData (M.cells e))
  apply M.tensorInterp_congr_nodes G₂
  intro x hx
  have hj : j.val = (M.cells e).center := tensorNode_center _
  rw [M.tensorNodalData_apply G₂ (Pi.single j 1) ⟨x, hx⟩]
  simp [Pi.single_apply, stokesRectCenterNodalData, ← hj, Subtype.ext_iff]

private theorem pressureHat_eq (m l : ℕ) (q : (M[m,l]).Vertex)
    (f : V → ℝ) (hf : ∀ x, f x = if x = q.val then 1 else 0) :
    stokesRectangleQ1NodalPressure (M[m,l]) q =
      stokesRectQ1PressureOfData (M[m,l]) f := by
  classical
  let M := M[m,l]
  change fnL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 G volume
      (poissonQ1MassBasis M q : SobolevEuclidean 2 1 2 G) = _
  rw [poissonQ1MassBasis, Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  change fnL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 G volume
    (M.q1NodalInterpolation (Pi.single q 1)).val = _
  unfold stokesRectQ1PressureOfData
  refine congrArg (fun w : SobolevEuclidean 2 1 2 G =>
    fnL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 G volume w) ?_
  change M.q1Interp _ = M.q1Interp f
  apply M.q1Interp_congr_vertices
  intro x hx
  let data : M.Vertex → ℝ := Pi.single q 1
  change (if hs : x ∈ M.vertexSet then data ⟨x, hs⟩ else 0) = f x
  rw [hf, dite_eq_left hx]
  simp [data, Pi.single_apply, Subtype.ext_iff]

set_option maxHeartbeats 4500000 in
-- Evaluate the physical center test against the local Q₁ corner row and its Q₂ energy.
private theorem center_entry (m l : ℕ) (anchor : (M[m,l]).Vertex)
    (q : {v : (M[m,l]).Vertex // v ≠ anchor})
    (e : Fin (N[m,l] + 1) × Fin (N[m,l] + 1)) (j : Fin 4)
    (hj : ((M[m,l]).cells e).vertex j = q.val.val) :
    let F := poissonSquareVankaStokesForms m l anchor
    let i := ((poissonSquareQ2FreeNodeEquiv m l).symm (poissonSquareVankaCenterNode m l e),
      (0 : Fin 2))
    |F.divergence q i| = 2 * poissonSquareLevelWidth m l 1 / 9 ∧
      F.velocity i i ≤ 256 / 45 := by
  classical
  intro F i
  let M := M[m,l]
  let φ := poissonSquareQ2NodalVelocityBasis m l
  let ψ := stokesFittedTaylorHoodPressureBasis M anchor
  have hi : (φ i : StokesVelocity G) = stokesRectQ2Q1CenterTest M e 0 :=
    centerBasis_eq m l e 0
  let f (x : V) : ℝ := if x = q.val.val then 1 else 0
  have hv : stokesBoundaryTrace G (rectangularCavity_traceFamily h h) univ (φ i) = 0 :=
    cavityFittedVelocity_le_tests M h h (φ i).property
  have hp : (ψ q : StokesPressure G) =
      stokesPressureMeanZeroProjection G (stokesRectQ1PressureOfData M f) := by
    rw [← pressureHat_eq m l q.val f (fun _ => rfl), stokesFittedTaylorHoodPressureBasis_apply]
    rfl
  have hrow : F.divergence q i =
      (q2q1CenterPressureRows (M.cells e).width (M.cells e).height *ᵥ
        (fun k => f ((M.cells e).vertex k))) 0 := by
    change -stokesPressureForm G (ψ q) (φ i) = _
    rw [hp, stokesPressureForm_meanZeroProjection_eq G _
      (stokesDivergence_integral_eq_zero_of_fullTrace G _ hv), hi]
    exact stokesRectQ2Q1CenterTest_row f e 0
  let d := poissonSquareLevelWidth m l 1
  have hw : 0 < d := poissonSquareLevelWidth_pos m l
  have hcell := poissonSquareQ2VelocityMesh_cells m l e
  have hx : (M.cells e).width = d := congrArg PoissonRectangle.width hcell
  have hy : (M.cells e).height = d := congrArg PoissonRectangle.height hcell
  have hinj : Function.Injective (M.cells e).vertex := by
    intro u v huv
    have hnode := (M.cells e).linearPart.injective (add_right_cancel huv)
    apply (show Function.Injective quadrilateralVertexIndex from by decide)
    funext k
    exact q1Axis_injective (congrArg (fun x : V => x k) hnode)
  change (M.cells e).vertex j = q.val.val at hj
  have hnodal : (fun k => f ((M.cells e).vertex k)) = Pi.single j 1 := by
    funext k
    simp [f, ← hj, hinj.eq_iff, Pi.single_apply]
  constructor
  · rw [hrow, hnodal, mulVec_single_one]
    change |q2q1CenterPressureRows (M.cells e).width (M.cells e).height 0 j| = 2 * d / 9
    rw [hx, hy]
    fin_cases j <;> norm_num [q2q1CenterPressureRows, abs_div, abs_mul, abs_of_pos hw]
  · change stokesVelocityForm G (φ i) (φ i) ≤ _
    rw [hi]
    have hs : (M.cells e).aspect = 1 := by
      unfold PoissonRectangle.aspect
      rw [hx, hy, div_self hw.ne', max_self]
    simpa only [hs, mul_one] using stokesRectQ2Q1CenterTest_energy (M := M) e 0

/-- Every actual pressure patch has a Schur pivot at least
$5h^2/576$, where $h$ is its physical square-cell width. The bound
uses one adjacent cell center and holds throughout the stable hierarchy. -/
theorem poissonSquareVankaStokesPatch_pivot_lower (m l : ℕ) (hn : 0 < N[m,l])
    (anchor : (M[m,l]).Vertex) (q : {v : (M[m,l]).Vertex // v ≠ anchor}) :
    let F := poissonSquareVankaStokesForms m l anchor
    (5 / 576) * (poissonSquareLevelWidth m l 1) ^ 2 ≤
      stokesVankaRowSchur F.velocity F.divergence q := by
  classical
  intro F
  obtain ⟨⟨e, j⟩, hj⟩ := q.val.property
  obtain ⟨hentry, henergy⟩ := center_entry m l anchor q e j hj
  let i := ((poissonSquareQ2FreeNodeEquiv m l).symm (poissonSquareVankaCenterNode m l e),
    (0 : Fin 2))
  let d := poissonSquareLevelWidth m l 1
  have hw : 0 < d := poissonSquareLevelWidth_pos m l
  change |F.divergence q i| = 2 * d / 9 at hentry
  change F.velocity i i ≤ 256 / 45 at henergy
  have hcoupled : F.divergence q i ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hentry
    linarith
  have hA : F.velocity.PosDef :=
    (poissonSquareVankaStokesForms_posDef_injective m l hn anchor).1
  have hp : 0 < F.velocity i i := hA.diag_pos
  have hs : (F.divergence q i) ^ 2 = (2 * d / 9) ^ 2 := by
    rw [← hentry, sq_abs]
  calc
    (5 / 576) * d ^ 2 = (2 * d / 9) ^ 2 / (256 / 45) := by ring
    _ ≤ (F.divergence q i) ^ 2 / F.velocity i i := by
      rw [← hs]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hp henergy
    _ ≤ stokesVankaRowSchur F.velocity F.divergence q :=
      stokesVankaRowSchur_ge_entry F.velocity F.divergence q hA ⟨i, hcoupled⟩

end

end ElmanSilvesterWathen.Chapter09
