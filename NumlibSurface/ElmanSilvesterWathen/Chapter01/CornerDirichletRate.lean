/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.PDE.Elliptic.DirichletRitz
import NumlibSurface.ElmanSilvesterWathen.Chapter01.CornerGalerkinRate

/-! # The full Dirichlet energy rate for the harmonic corner

Compactly supported tests give the weak equation directly for the corner profile.
On a fitted rectangular mesh, the continuous discrete test functions have zero
boundary values and belong to the zero-boundary Sobolev space.
-/

namespace ElmanSilvesterWathen.Chapter01

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal Laplacian

local notation "V" => FlowSpace 2
local notation "D₀" => cornerOpens
local notation "μ₀" => volume.restrict lShapedDomain

/-- The harmonic L-shaped profile satisfies the homogeneous interior equation
against all zero-boundary Sobolev tests, including across the reentrant corner. -/
theorem cornerPhysicalProfile_dirichletForm_eq_zero
    {u : SobolevEuclidean 2 1 2 D₀}
    (hu : fn u =ᵐ[volume.restrict (D₀ : Set V)] cornerPhysicalProfile)
    {v : SobolevEuclidean 2 1 2 D₀} (hv : v ∈ SobolevEuclideanZero 2 1 2 D₀) :
    Elliptic.dirichletForm D₀ u v = 0 := by
  refine SobolevMultiIndexZero.eqOn_of_eqOn_testFunctions
    (f := Elliptic.dirichletForm D₀ u) (g := fun _ => 0)
    (Elliptic.dirichletForm D₀ u).continuous continuous_const ?_ hv
  rintro w ⟨φ, hφ⟩
  have hc : ContDiffOn ℝ 2 cornerPhysicalProfile (D₀ : Set V) :=
    fun x hx => (cornerPhysicalProfile_harmonic x hx).1.contDiffWithinAt
  rw [Elliptic.dirichletForm_eq_integral_neg_laplacian_mul D₀ hc hu hφ]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  rw [(cornerPhysicalProfile_harmonic x hx).2.self_of_nhds]
  simp

/-- On a fitted rectangular mesh whose essential sides cover the whole frontier,
every homogeneous discrete test belongs to $H^1_0$. -/
theorem PoissonRectangleQ1Mesh.q1TestSpace_le_sobolevZero_of_cover
    {D : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh D I)
    (hI : M.triangulation.InteriorEdgesSubset) (sides : Finset (I × Fin 4))
    (hs : M.AreBoundarySides sides) (hc : frontier (D : Set V) ⊆ M.essentialSides sides) :
    M.q1TestSpace (M.triangulation.traceFamily hI) sides ≤ SobolevEuclideanZero 2 1 2 D := by
  intro v hv
  obtain ⟨⟨g, hg⟩, ht⟩ := hv
  change M.q1Interp g = v at hg
  subst v
  have hz : poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides sides)
      (M.q1Interp g) = 0 := ht
  have he : EqOn (M.glued g) 0 (M.essentialSides sides) := by
    refine M.eqOn_essentialSides_of_trace hI sides hs _ (M.fn_q1Interp g)
      (M.continuousOn_glued g) continuousOn_const ?_
    rw [hz]
    exact Lp.coeFn_zero _ _ _
  exact SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier (by norm_num)
    (M.q1Interp g) (M.fn_q1Interp g) (M.continuousOn_glued g) (he.mono hc)


/-- The full Dirichlet Galerkin approximation to the harmonic corner problem
of Example 1.1.4 attains the cutoff rate with the physical nodal boundary lift. -/
theorem poissonCornerGalerkinRate_fullDirichlet :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh D₀ I) (hI : M.triangulation.InteriorEdgesSubset)
      (sides : Finset (I × Fin 4)), M.AreBoundarySides sides →
      frontier lShapedDomain ⊆ M.essentialSides sides →
      ∀ β : ℝ, 0 ≤ β → (∀ i, (M.cells i).aspect ≤ β) → M.meshSize ≤ 1 / 2 →
      ∀ (u uh : SobolevEuclidean 2 1 2 D₀), fn u =ᵐ[μ₀] cornerPhysicalProfile →
      isPoissonGalerkinSolution (M.q1TestSpace (M.triangulation.traceFamily hI) sides)
        (M.q1EssentialLift cornerPhysicalProfile) 0 uh →
      gradNorm (u - uh) ≤ C * (1 + β) * M.meshSize ^ (2 / 3 : ℝ) := by
  obtain ⟨C, hC, htrial⟩ := exists_poissonCornerQ1Trial
  refine ⟨C, hC, ?_⟩
  intro I _ _ M hI sides hs hcover β hβ haspect hsmall u uh hu hdisc
  obtain ⟨vh, hvh, hrate⟩ := htrial M hI sides hs β hβ haspect hsmall u hu
  have hdifference :
      uh - vh ∈ M.q1TestSpace (M.triangulation.traceFamily hI) sides := by
    have he : uh - vh =
        (uh - M.q1EssentialLift cornerPhysicalProfile) -
          (vh - M.q1EssentialLift cornerPhysicalProfile) := by abel
    rw [he]
    exact Submodule.sub_mem _ hdisc.1 hvh
  refine (Elliptic.gradNorm_error_le_of_orthogonal ?_).trans hrate
  rw [map_sub (Elliptic.dirichletForm D₀) u uh, sub_apply,
    cornerPhysicalProfile_dirichletForm_eq_zero hu
      (M.q1TestSpace_le_sobolevZero_of_cover hI sides hs hcover hdifference),
    hdisc.2 _ hdifference, zero_apply, sub_self]

end ElmanSilvesterWathen.Chapter01
