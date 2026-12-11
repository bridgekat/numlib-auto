/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesZeroBoundaryVelocity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleVertexPaths

/-!
# Elman, Silvester and Wathen, Chapter 3: The physical enclosed rectangular velocity space

This module accompanies Chapter 3 of [elman2014finite]. The physical exterior sides are precisely
the exterior edges in the whole-side refinement, with either choice of orientation.
-/

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2

section Fitted

variable {Ω : Opens V} {I : Type*} [Fintype I]
  (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)

local notation "U" => StokesVelocity Ω
local notation "H" => SobolevEuclidean 2 1 2 Ω
local notation "S" => poissonRectangleDirichletSides M R
local notation "Γ" => M.essentialSides S

/-- The physical exterior sides are precisely the exterior edges in the
whole-side refinement, with either choice of orientation. -/
theorem poissonRectangleDirichletSides_essential_eq_triangular :
    Γ = poissonP1EssentialEdges M.triangulation M.triangulation.boundaryEdges := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨e, he, hx⟩ := Set.mem_iUnion₂.mp hx
    have heB : poissonRectangleIsBoundarySide M R e := by
      simpa only [poissonRectangleDirichletSides, Finset.mem_filter, Finset.mem_univ, true_and]
        using he
    let t := (R.side e).val
    have ht : t ∈ M.triangulation.boundaryEdges := M.triangulation.mem_boundaryEdges.mpr heB
    refine Set.mem_iUnion₂.mpr ⟨t, ht, ?_⟩
    change x ∈ segment ℝ (t.1.val t.2) (t.1.val (t.2 + 1))
    rcases R.endpoints e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
      exact hx
    · rw [h₁, h₂, segment_symm]
      exact hx
  · intro hx
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hx
    have htB := M.triangulation.mem_boundaryEdges.mp ht
    let e := R.side.symm (⟨t, Or.inl htB⟩ : {t // M.IsPhysicalIncidence t})
    have he : (R.side e).val = t := congrArg Subtype.val (R.side.apply_symm_apply _)
    have heB : poissonRectangleIsBoundarySide M R e := by
      change M.triangulation.IsBoundaryEdge (R.side e).val.1 (R.side e).val.2
      rw [he]
      exact htB
    have hes : e ∈ S := by
      simp only [poissonRectangleDirichletSides, Finset.mem_filter, Finset.mem_univ, true_and]
      exact heB
    refine Set.mem_iUnion₂.mpr ⟨e, hes, ?_⟩
    change x ∈ segment ℝ (t.1.val t.2) (t.1.val (t.2 + 1)) at hxt
    rw [← he] at hxt
    rcases R.endpoints e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rwa [h₁, h₂] at hxt
    · rwa [h₁, h₂, segment_symm] at hxt

/-- On a fitted enclosed mesh a continuous volume representative with
zero trace vanishes on the entire frontier when the exterior sides
cover it. -/
theorem poissonRectangle_eq_zero_on_frontier_of_trace
    (hI : M.triangulation.InteriorEdgesSubset) (hcover : frontier (Ω : Set V) ⊆ Γ)
    (u : H) (f : V → ℝ) (hf : fn u =ᵐ[volume.restrict (Ω : Set V)] f)
    (hc : ContinuousOn f (closure (Ω : Set V)))
    (hzero : poissonBoundaryTrace (M.triangulation.traceFamily hI) Γ u = 0) :
    EqOn f 0 (frontier (Ω : Set V)) := by
  have hΓ := poissonRectangleDirichletSides_essential_eq_triangular M R
  have hf₀ : EqOn f 0 (poissonP1EssentialEdges M.triangulation M.triangulation.boundaryEdges) :=
    poissonP1EssentialEdges_eq_zero_of_trace M.triangulation hI _ (fun _ he =>
      M.triangulation.mem_boundaryEdges.mp he) u hf hc (hΓ ▸ hzero)
  exact (hΓ.symm ▸ hf₀).mono hcover

/-- The actual conforming rectangular velocity carrier has a homogeneous
Q1 component on each coordinate. -/
def stokesRectangleQ1VelocityTestSpace (hI : M.triangulation.InteriorEdgesSubset) :
    Submodule ℝ U where
  carrier := {v | ∀ a, v a ∈ M.q1TestSpace (M.triangulation.traceFamily hI) S}
  zero_mem' _a := (M.q1TestSpace (M.triangulation.traceFamily hI) S).zero_mem
  add_mem' hu hv a := (M.q1TestSpace (M.triangulation.traceFamily hI) S).add_mem (hu a) (hv a)
  smul_mem' c _v hv a := (M.q1TestSpace (M.triangulation.traceFamily hI) S).smul_mem c (hv a)

/-- The geometric rectangular velocity carrier is finite-dimensional. -/
theorem finiteDimensional_stokesRectangleQ1VelocityTestSpace
    (hI : M.triangulation.InteriorEdgesSubset) :
    FiniteDimensional ℝ (stokesRectangleQ1VelocityTestSpace M R hI) := by
  classical
  let T := stokesRectangleQ1VelocityTestSpace M R hI
  let : Fintype M.Vertex := M.vertexFintype
  let : FiniteDimensional ℝ M.q1Space := M.q1NodalInterpolation.finiteDimensional
  let L : T →ₗ[ℝ] Fin 2 → M.q1Space := LinearMap.pi fun a =>
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => H) a).toLinearMap).comp T.subtype).codRestrict
      M.q1Space (fun v => (v.property a).1)
  apply FiniteDimensional.of_injective L
  intro v w he
  apply Subtype.ext
  apply PiLp.ext
  intro a
  exact congrArg (fun g : Fin 2 → M.q1Space => (g a : H)) he

/-- The physical Q1 test space embeds in the zero-boundary Sobolev
velocity space on a fitted enclosed grid. -/
theorem stokesRectangleQ1VelocityTestSpace_le_zeroBoundary
    (hI : M.triangulation.InteriorEdgesSubset) (hcover : frontier (Ω : Set V) ⊆ Γ) :
    stokesRectangleQ1VelocityTestSpace M R hI ≤ stokesZeroBoundaryVelocity Ω := by
  intro v hv a
  obtain ⟨hq, ht⟩ := hv a
  obtain ⟨g, hg⟩ := hq
  have hrep := (M.fn_q1Interp g)
  have hc := M.continuousOn_glued g
  rw [← hg] at ht ⊢
  have hz := poissonRectangle_eq_zero_on_frontier_of_trace M R hI hcover
    (M.q1Interp g) (M.glued g) hrep hc ht
  exact SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier
    ENNReal.ofNat_ne_top _ hrep hc hz

end Fitted

end
end ElmanSilvesterWathen.Chapter03
