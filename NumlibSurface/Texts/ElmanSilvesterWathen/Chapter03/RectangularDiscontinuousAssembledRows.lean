/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularTensorAssembly
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousCellRows

/-!
# Elman, Silvester and Wathen, Chapter 3: Assembled rectangular center-node divergence rows

The physical center test on a fitted rectangle is the conforming tensor interpolant of unit data at
its center. Its representative vanishes on all cell edges, and its weak class gives the homogeneous
assembled velocity tests in equations (3.61)–(3.63) of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

open Classical in
/-- Unit nodal data at the physical center of a rectangle. -/
def stokesRectCenterNodalData (T : PoissonRectangle) (x : V) : ℝ :=
  if x = T.center then 1 else 0

private theorem center_mem_cell (T : PoissonRectangle) : T.center ∈ (T.cell : Set V) := by
  have hw := T.width_pos
  have hh := T.height_pos
  rw [PoissonRectangle.cell, EuclideanSpace.mem_rect]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem tensorNode_center (T : PoissonRectangle) :
    T.tensorNode G₂ (poissonBubbleTensorIndex none) = T.center := by
  have hzero : poissonReferenceTensorNode (G₂).axis (poissonBubbleTensorIndex none) = 0 := by
    ext d
    change (G₂).axis (poissonBubbleTensorIndex none d) = 0
    rw [PoissonRectangleNodalGrid.evenlySpaced_two_axis]
    fin_cases d <;> norm_num [q2Axis, poissonBubbleTensorIndex]
  simp [PoissonRectangle.tensorNode, hzero]

private theorem tensorNode_injective (T : PoissonRectangle) :
    Function.Injective (T.tensorNode G₂) := by
  intro n m h
  unfold PoissonRectangle.tensorNode at h
  have href := T.linearPart.injective (add_right_cancel h)
  funext d
  apply (G₂).injective
  exact congrArg (fun y : V => y d) href

private theorem tensorInterpolate_center (T : PoissonRectangle) :
    T.tensorInterpolate (G₂).axis (stokesRectCenterNodalData T) =
      poissonRectangleBubble T none := by
  classical
  have hnode (n : Fin 2 → Fin 3) :
      stokesRectCenterNodalData T (T.tensorNode G₂ n) =
        if n = poissonBubbleTensorIndex none then 1 else 0 := by
    simp only [stokesRectCenterNodalData, ← tensorNode_center T, (tensorNode_injective T).eq_iff]
  simp only [PoissonRectangle.tensorNode] at hnode
  funext x
  simp only [PoissonRectangle.tensorInterpolate, Function.comp_apply, poissonReferenceTensor,
    nodalInterp_apply, PoissonRectangle.pullback, hnode,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [PoissonRectangleNodalGrid.evenlySpaced_two_axis]
  rfl

variable {Ω : Opens V} {I : Type*}

private theorem center_notMem_other_closedCell (M : PoissonRectangleQ1Mesh Ω I)
    {i j : I} (h : i ≠ j) :
    (M.cells j).center ∉ closure ((M.cells i).cell : Set V) :=
  disjoint_left.mp ((M.pairwise_disjoint h.symm).closure_right (M.cells j).cell.isOpen)
    (center_mem_cell (M.cells j))

open Classical in
/-- The assembled center interpolant equals the physical bubble on the selected
closed cell and vanishes on every other closed cell. -/
theorem stokesRectCenterNodalData_glued_on_cell (M : PoissonRectangleQ1Mesh Ω I) (j i : I) :
    EqOn (M.tensorGlued G₂ (stokesRectCenterNodalData (M.cells j)))
      (if i = j then poissonRectangleBubble (M.cells i) none else 0)
      (closure ((M.cells i).cell : Set V)) := by
  intro x hx
  rw [M.tensorGlued_on_cell G₂ _ i hx]
  by_cases h : i = j
  · subst i
    rw [ite_eq_left rfl, tensorInterpolate_center]
  · rw [ite_eq_right h]
    have hnode (n : Fin 2 → Fin 3) :
        stokesRectCenterNodalData (M.cells j) ((M.cells i).tensorNode G₂ n) = 0 := by
      have hne : (M.cells i).tensorNode G₂ n ≠ (M.cells j).center :=
        fun he => center_notMem_other_closedCell M h
          (he ▸ (M.cells i).tensorNode_mem_closure_cell G₂ n)
      exact ite_eq_right hne
    simp only [PoissonRectangle.tensorNode] at hnode
    simp [PoissonRectangle.tensorInterpolate, poissonReferenceTensor,
      PoissonRectangle.pullback, hnode]

/-- On the closed domain the assembled function is the physical center bubble
extended by zero from the open target cell. -/
theorem stokesRectCenterNodalData_glued_eqOn_indicator (M : PoissonRectangleQ1Mesh Ω I) (j : I) :
    EqOn (M.tensorGlued G₂ (stokesRectCenterNodalData (M.cells j)))
      (((M.cells j).cell : Set V).indicator (poissonRectangleBubble (M.cells j) none))
      (closure (Ω : Set V)) := by
  classical
  intro x hx
  by_cases hxj : x ∈ ((M.cells j).cell : Set V)
  · rw [indicator_of_mem hxj, stokesRectCenterNodalData_glued_on_cell M j j (subset_closure hxj),
      ite_eq_left rfl]
  · rw [indicator_of_notMem hxj]
    obtain ⟨t, ht⟩ := mem_iUnion.mp (M.triangulation.closure_eq_iUnion_closedK ▸ hx)
    have hcell := M.triangle_in_cell t ht
    rw [stokesRectCenterNodalData_glued_on_cell M j (M.owner t) hcell]
    by_cases hi : M.owner t = j
    · rw [ite_eq_left hi, hi]
      apply poissonRectangleCenterBubble_eq_zero_on_frontier (M.cells j)
      rw [(M.cells j).cell.isOpen.frontier_eq]
      exact ⟨hi ▸ hcell, hxj⟩
    · rw [ite_eq_right hi, Pi.zero_apply]

/-- Any weak lift of the zero-extended physical center bubble is the
assembled interpolant of the unit center datum. -/
theorem stokesRectCenterNodalData_tensorInterp_eq_of_ae_eq (M : PoissonRectangleQ1Mesh Ω I)
    (j : I) {w : SobolevEuclidean 2 1 2 Ω}
    (hw : fn w =ᵐ[volume.restrict (Ω : Set V)]
      ((M.cells j).cell : Set V).indicator (poissonRectangleBubble (M.cells j) none)) :
    M.tensorInterp G₂ (stokesRectCenterNodalData (M.cells j)) = w := by
  apply ext_of_fn_ae_eq
  have h : M.tensorGlued G₂ (stokesRectCenterNodalData (M.cells j))
      =ᵐ[volume.restrict (Ω : Set V)]
        ((M.cells j).cell : Set V).indicator (poissonRectangleBubble (M.cells j) none) :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono
      (fun _ hx => stokesRectCenterNodalData_glued_eqOn_indicator M j (subset_closure hx))
  exact (M.fn_tensorInterp G₂ _).trans (h.trans hw.symm)

/-- The assembled center function vanishes pointwise on every physical cell edge. -/
theorem stokesRectCenterNodalData_glued_on_edge (M : PoissonRectangleQ1Mesh Ω I)
    (j i : I) (e : Fin 4) :
    EqOn (M.tensorGlued G₂ (stokesRectCenterNodalData (M.cells j))) 0 ((M.cells i).edge e) := by
  classical
  intro x hx
  rw [stokesRectCenterNodalData_glued_on_cell M j i
    ((M.cells i).edge_subset_closure_cell e hx)]
  by_cases h : i = j
  · rw [ite_eq_left h]
    rw [PoissonRectangle.edge, segment_eq_image_lineMap] at hx
    obtain ⟨s, _, rfl⟩ := hx
    simpa using poissonRectangleBubble_on_side (M.cells i) none e s
  · rw [ite_eq_right h]

/-- The weak center interpolant belongs to the homogeneous tensor test space
for any selection of sides, including the full Dirichlet selection. -/
theorem stokesRectCenterNodalData_mem_tensorTestSpace (M : PoissonRectangleQ1Mesh Ω I)
    (j : I) {B : BoundaryData Ω} (tr : B.TraceFamily) (sides : Finset (I × Fin 4)) :
    M.tensorInterp G₂ (stokesRectCenterNodalData (M.cells j)) ∈ M.tensorTestSpace G₂ tr sides := by
  refine ⟨M.tensorInterp_mem G₂ _, ?_⟩
  have h : M.AgreeOnSideNodes G₂ sides (stokesRectCenterNodalData (M.cells j)) 0 := by
    intro e _ a
    rw [← M.tensorGlued_sideNode G₂ (stokesRectCenterNodalData (M.cells j)) e.1 e.2 a]
    exact stokesRectCenterNodalData_glued_on_edge M j e.1 e.2
      ((M.cells e.1).sideNode_mem_edge G₂ e.2 a)
  change poissonBoundaryTrace tr (M.essentialSides sides)
    (M.tensorInterp G₂ (stokesRectCenterNodalData (M.cells j))) = 0
  rw [M.tensorInterp_trace_eq_of_agree G₂ tr sides h]
  have hzero : M.tensorInterp G₂ (0 : V → ℝ) = 0 := (M.tensorInterpLinear G₂).map_zero
  rw [hzero, map_zero]

open Classical in
/-- **Equations (3.61)–(3.63)** of [elman2014finite] for the actual assembled
homogeneous velocity tests. The active weak component is the interpolant of
unit data at the selected physical center. Its signed pairing with the
physical pressure basis is the Cartesian center row on that cell and zero
on the other cells. -/
theorem stokesRectDiscontinuousAssembledCellRows (M : PoissonRectangleQ1Mesh Ω I)
    (j : I) (a : Fin 2) :
    ∃ u : stokesZeroBoundaryVelocity Ω,
      (∀ c, (u : StokesVelocity Ω) c =
        if c = a then M.tensorInterp G₂ (stokesRectCenterNodalData (M.cells j)) else 0) ∧
      (∀ c, (u : StokesVelocity Ω) c ∈ M.tensorSpace G₂) ∧
      (∀ {B : BoundaryData Ω} (tr : B.TraceFamily) (sides : Finset (I × Fin 4)) c,
        (u : StokesVelocity Ω) c ∈ M.tensorTestSpace G₂ tr sides) ∧
      ∀ i b, -stokesPressureForm Ω (stokesRectPhysicalPressureBasis M i b) u =
        if i = j then
          stokesRectPMinusOneDivergenceTranspose (M.cells j).width (M.cells j).height a b
        else 0 := by
  classical
  obtain ⟨u, F, _, _, hF, hu, _, _, hrows⟩ := stokesRectDiscontinuousConformingCellRows M j a
  have hrep : F =ᵐ[volume.restrict (Ω : Set V)]
      ((M.cells j).cell : Set V).indicator (poissonRectangleBubble (M.cells j) none) :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx => hF (subset_closure hx)
  have heq (c : Fin 2) : (u : StokesVelocity Ω) c =
      if c = a then M.tensorInterp G₂ (stokesRectCenterNodalData (M.cells j)) else 0 := by
    by_cases hc : c = a
    · rw [ite_eq_left hc]
      have hcF := hu c
      rw [ite_eq_left hc] at hcF
      exact (stokesRectCenterNodalData_tensorInterp_eq_of_ae_eq M j (hcF.trans hrep)).symm
    · rw [ite_eq_right hc]
      apply ext_of_fn_ae_eq
      have hc₀ := hu c
      rw [ite_eq_right hc] at hc₀
      exact hc₀.trans fn_zero.symm
  refine ⟨u, heq, ?_, ?_, hrows⟩
  · intro c
    rw [heq]
    split
    · exact M.tensorInterp_mem G₂ _
    · exact Submodule.zero_mem _
  · intro B tr sides c
    rw [heq]
    split
    · exact stokesRectCenterNodalData_mem_tensorTestSpace M j tr sides
    · exact Submodule.zero_mem _

end

end ElmanSilvesterWathen.Chapter03
