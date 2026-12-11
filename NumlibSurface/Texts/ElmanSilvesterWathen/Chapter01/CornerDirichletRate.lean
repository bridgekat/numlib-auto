/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.PDE.Elliptic.DirichletRitz
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.CornerGalerkinRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.TriangularPolynomialError

/-!
# Elman, Silvester and Wathen, Chapter 1: The full Dirichlet energy rate for the harmonic corner

Compactly supported tests give the weak equation directly for the corner profile. The continuous
discrete test functions on fitted triangular and rectangular meshes have zero boundary values and
belong to the zero-boundary Sobolev space. This material accompanies Chapter 1 of [elman2014finite].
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

private theorem rectangular_mem_sobolevZero_of_cover
    {D : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh D I)
    (hI : M.triangulation.InteriorEdgesSubset) (sides : Finset (I × Fin 4))
    (hs : M.AreBoundarySides sides) (hc : frontier (D : Set V) ⊆ M.essentialSides sides)
    (v : SobolevEuclidean 2 1 2 D) {r : V → ℝ}
    (hr : fn v =ᵐ[volume.restrict (D : Set V)] r)
    (hcont : ContinuousOn r (closure (D : Set V)))
    (hz : poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides sides) v = 0) :
    v ∈ SobolevEuclideanZero 2 1 2 D := by
  have he : EqOn r 0 (M.essentialSides sides) := by
    refine M.eqOn_essentialSides_of_trace hI sides hs v hr hcont continuousOn_const ?_
    rw [hz]
    exact Lp.coeFn_zero _ _ _
  exact SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier (by norm_num)
    v hr hcont (he.mono hc)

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
  exact rectangular_mem_sobolevZero_of_cover M hI sides hs hc _ (M.fn_q1Interp g)
    (M.continuousOn_glued g) ht

/-- The assembled positive-degree tensor test space with all boundary sides
essential is contained in the zero-boundary Sobolev space. -/
theorem PoissonRectangleQ1Mesh.tensorTestSpace_le_sobolevZero_of_cover
    {D : Opens V} {I : Type*} {k : ℕ} (G : PoissonRectangleNodalGrid k)
    (M : PoissonRectangleQ1Mesh D I) (hI : M.triangulation.InteriorEdgesSubset)
    (sides : Finset (I × Fin 4)) (hs : M.AreBoundarySides sides)
    (hc : frontier (D : Set V) ⊆ M.essentialSides sides) :
    M.tensorTestSpace G (M.triangulation.traceFamily hI) sides ≤ SobolevEuclideanZero 2 1 2 D := by
  intro v hv
  obtain ⟨⟨g, hg⟩, ht⟩ := hv
  change M.tensorInterp G g = v at hg
  subst v
  exact rectangular_mem_sobolevZero_of_cover M hI sides hs hc _ (M.fn_tensorInterp G g)
    (M.continuousOn_tensorGlued G g) ht

private theorem cornerGradNorm_error_le_of_sobolevZero
    {u uh vh lift : SobolevEuclidean 2 1 2 D₀}
    {free : Submodule ℝ (SobolevEuclidean 2 1 2 D₀)}
    (hfree : free ≤ SobolevEuclideanZero 2 1 2 D₀)
    (hu : fn u =ᵐ[μ₀] cornerPhysicalProfile)
    (hdisc : isPoissonGalerkinSolution free lift 0 uh)
    (hvh : vh ∈ poissonDiscreteSpaces free lift) :
    gradNorm (u - uh) ≤ gradNorm (u - vh) := by
  have hdifference : uh - vh ∈ free := by
    have he : uh - vh = (uh - lift) - (vh - lift) := by abel
    rw [he]
    exact Submodule.sub_mem _ hdisc.1 hvh
  refine Elliptic.gradNorm_error_le_of_orthogonal ?_
  rw [map_sub (Elliptic.dirichletForm D₀) u uh, sub_apply,
    cornerPhysicalProfile_dirichletForm_eq_zero hu (hfree hdifference),
    hdisc.2 _ hdifference, zero_apply, sub_self]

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
  exact (cornerGradNorm_error_le_of_sobolevZero
    (M.q1TestSpace_le_sobolevZero_of_cover hI sides hs hcover) hu hdisc hvh).trans hrate

/-- The full Dirichlet problem of Example 1.1.4 has energy error of order
$h^{2/3}$ for every fixed positive-degree conforming rectangular tensor grid. -/
theorem poissonCornerTensorGalerkinRate_fullDirichlet {k : ℕ} (hk : 1 ≤ k)
    (G : PoissonRectangleNodalGrid k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh D₀ I) (hI : M.triangulation.InteriorEdgesSubset)
      (sides : Finset (I × Fin 4)), M.AreBoundarySides sides →
      frontier lShapedDomain ⊆ M.essentialSides sides →
      ∀ β : ℝ, 0 ≤ β → (∀ i, (M.cells i).aspect ≤ β) → M.meshSize ≤ 1 / 2 →
      ∀ (u uh : SobolevEuclidean 2 1 2 D₀), fn u =ᵐ[μ₀] cornerPhysicalProfile →
      isPoissonGalerkinSolution (M.tensorTestSpace G (M.triangulation.traceFamily hI) sides)
        (M.tensorEssentialLift G cornerPhysicalProfile) 0 uh →
      gradNorm (u - uh) ≤ C * (1 + β) * M.meshSize ^ (2 / 3 : ℝ) := by
  obtain ⟨C, hC, htrial⟩ := exists_poissonCornerTensorTrial hk G
  refine ⟨C, hC, ?_⟩
  intro I _ _ M hI sides hs hcover β hβ haspect hsmall u uh hu hdisc
  obtain ⟨vh, hvh, hrate⟩ := htrial M hI sides hs β hβ haspect hsmall u hu
  exact (cornerGradNorm_error_le_of_sobolevZero
    (M.tensorTestSpace_le_sobolevZero_of_cover G hI sides hs hcover) hu hdisc hvh).trans hrate

/-- **Equation (1.86)** of [elman2014finite] for the conforming rectangular
$Q_k$ spaces with the physical Dirichlet data of Example 1.1.4. -/
theorem poissonCornerFractionalRate {k : ℕ} (hk : 1 ≤ k) (G : PoissonRectangleNodalGrid k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh D₀ I) (hI : M.triangulation.InteriorEdgesSubset)
      (sides : Finset (I × Fin 4)), M.AreBoundarySides sides →
      frontier lShapedDomain ⊆ M.essentialSides sides →
      ∀ β : ℝ, 0 ≤ β → (∀ i, (M.cells i).aspect ≤ β) → M.meshSize ≤ 1 / 2 →
      ∀ (u uh : SobolevEuclidean 2 1 2 D₀), fn u =ᵐ[μ₀] cornerPhysicalProfile →
      isPoissonGalerkinSolution (M.tensorTestSpace G (M.triangulation.traceFamily hI) sides)
        (M.tensorEssentialLift G cornerPhysicalProfile) 0 uh →
      ∀ ε : ℝ, 0 < ε →
        gradNorm (u - uh) ≤ C * (1 + β) * M.meshSize ^ ((2 / 3 : ℝ) - ε) := by
  obtain ⟨C, hC, hrate⟩ := poissonCornerTensorGalerkinRate_fullDirichlet hk G
  refine ⟨C, hC, ?_⟩
  intro I _ _ M hI sides hs hcover β hβ haspect hsmall u uh hu hdisc ε hε
  have hh : 0 < M.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.trans_le (le_max_left _ _)).trans_le (M.size_le_meshSize i)
  refine (hrate M hI sides hs hcover β hβ haspect hsmall u uh hu hdisc).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh (hsmall.trans (by norm_num))
      (sub_le_self _ hε.le)) (by positivity)

private theorem cornerTriangleMeshSize_pos (M : Triangulation D₀) :
    0 < M.meshSize := by
  let x : V := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]
  have hx : x ∈ (D₀ : Set V) := by
    change x ∈ lShapedDomain
    norm_num [x, lShapedDomain, squareDomain]
  obtain ⟨T, _⟩ := mem_iUnion.mp (M.subset_iUnion_closedK hx)
  have ht := (poissonTriangleSimplex M T).diam_pos
  change 0 < poissonTriangleSize (poissonTriangleSimplex M T) at ht
  rw [poissonTriangleSize_eq_diam_K M T] at ht
  exact ht.trans_le (M.diam_le_meshSize T)

/-- Homogeneous triangular lattice nodal values on all physical exterior sides
give a test in the zero-boundary Sobolev space. -/
theorem triangleFreeNodalSpace_le_sobolevZero_of_cover
    {D : Opens V} {k : ℕ} (M : Triangulation D) (hk : 0 < k)
    (hI : M.InteriorEdgesSubset) (edges : Finset (M.elems × Fin 3))
    (he : ∀ e ∈ edges, M.IsBoundaryEdge e.1 e.2)
    (hc : frontier (D : Set V) ⊆ triangleEssentialEdgeUnion M edges) :
    ((triangleFreeNodalSpace (conformingTrianglePk M hk) (triangleEssentialEdgeUnion M edges)).map
      (M.polySpace 2 k).subtype) ≤ SobolevEuclideanZero 2 1 2 D := by
  rintro _ ⟨w, hw, rfl⟩
  let Γ := triangleEssentialEdgeUnion M edges
  let tr := M.traceFamily hI
  have ht : poissonBoundaryTrace tr Γ w.val = 0 :=
    triangleFreeNodalSpace_le_traceKer (conformingTrianglePk M hk) tr
      (measurableSet_triangleEssentialEdgeUnion M edges)
      (triangleEssentialEdgeUnion_cover M edges) (LagrangeElement.isEdgeUnisolvent hk)
      ⟨w, hw, rfl⟩
  have hz : EqOn (M.polySpaceRep 2 w) 0 Γ := by
    refine triangleEssentialEdgeUnion_eqOn_of_trace M hI edges he w.val
      (M.fn_ae_eq_polySpaceRep 2 w) (M.continuousOn_polySpaceRep 2 w) continuousOn_const ?_
    rw [ht]
    exact Lp.coeFn_zero _ _ _
  exact SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier (by norm_num)
    w.val (M.fn_ae_eq_polySpaceRep 2 w) (M.continuousOn_polySpaceRep 2 w) (hz.mono hc)

/-- The full Dirichlet problem of Example 1.1.4 has an order-$h^{2/3}$ energy
error for fixed positive-degree triangular lattice interpolation on meshes
with a common positive minimum angle. -/
theorem poissonCornerTriangularGalerkinRate_fullDirichlet {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : Triangulation D₀) (_hI : M.InteriorEdgesSubset)
      (edges : Finset (M.elems × Fin 3)), (∀ e ∈ edges, M.IsBoundaryEdge e.1 e.2) →
      frontier lShapedDomain ⊆ triangleEssentialEdgeUnion M edges →
      ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi / 3 →
      (∀ T, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M T)) → M.meshSize ≤ 1 / 2 →
      ∀ (u uh : SobolevEuclidean 2 1 2 D₀), fn u =ᵐ[μ₀] cornerPhysicalProfile →
      let Γ := triangleEssentialEdgeUnion M edges
      let E := conformingTrianglePk M hk
      isPoissonGalerkinSolution ((triangleFreeNodalSpace E Γ).map (M.polySpace 2 k).subtype)
        (triangleEssentialNodalLift E Γ cornerPhysicalProfile).val 0 uh →
      gradNorm (u - uh) ≤ C * (1 + (Real.sin θ)⁻¹) * M.meshSize ^ (2 / 3 : ℝ) := by
  obtain ⟨A, hA, hinterp⟩ := poissonPkInterpolation_gradNorm_le_of_H2 hk
  obtain ⟨C, hC, hrate⟩ := gradNorm_cornerCutoffInterpolation_le A hA
  refine ⟨C, hC, ?_⟩
  intro M hI edges he hcover θ hθ hθ' hangle hsmall u uh hu Γ E hdisc
  have hh := cornerTriangleMeshSize_pos M
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ (hθ'.trans_lt (by linarith [Real.pi_pos]))
  let v := cornerCutoffProfile M.meshSize
  let vh := (poissonPkInterpolant M hk v).val
  have hvh := poissonPkInterpolant_mem_trial M hk Γ v cornerPhysicalProfile
    ((cornerCutoffProfile_eqOn_frontier hh hsmall).mono
      (triangleEssentialEdgeUnion_subset_frontier M edges he))
  have hbest := cornerGradNorm_error_le_of_sobolevZero
    (triangleFreeNodalSpace_le_sobolevZero_of_cover M hk hI edges he hcover) hu hdisc hvh
  refine hbest.trans (hrate hh (inv_nonneg.mpr hsin.le) u vh hu ?_)
  intro w hw
  simpa only [div_eq_mul_inv] using
    hinterp M w v hw (continuousOn_cornerCutoffProfile _) θ hθ hθ' hangle

/-- **Equation (1.86)** of [elman2014finite] for conforming triangular $P_k$
with the physical Dirichlet data of Example 1.1.4. -/
theorem poissonCornerTriangularFractionalRate {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : Triangulation D₀) (_hI : M.InteriorEdgesSubset)
      (edges : Finset (M.elems × Fin 3)), (∀ e ∈ edges, M.IsBoundaryEdge e.1 e.2) →
      frontier lShapedDomain ⊆ triangleEssentialEdgeUnion M edges →
      ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi / 3 →
      (∀ T, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M T)) → M.meshSize ≤ 1 / 2 →
      ∀ (u uh : SobolevEuclidean 2 1 2 D₀), fn u =ᵐ[μ₀] cornerPhysicalProfile →
      let Γ := triangleEssentialEdgeUnion M edges
      let E := conformingTrianglePk M hk
      isPoissonGalerkinSolution ((triangleFreeNodalSpace E Γ).map (M.polySpace 2 k).subtype)
        (triangleEssentialNodalLift E Γ cornerPhysicalProfile).val 0 uh →
      ∀ ε : ℝ, 0 < ε →
        gradNorm (u - uh) ≤ C * (1 + (Real.sin θ)⁻¹) * M.meshSize ^ ((2 / 3 : ℝ) - ε) := by
  obtain ⟨C, hC, hrate⟩ := poissonCornerTriangularGalerkinRate_fullDirichlet hk
  refine ⟨C, hC, ?_⟩
  intro M hI edges he hcover θ hθ hθ' hangle hsmall u uh hu Γ E hdisc ε hε
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ (hθ'.trans_lt (by linarith [Real.pi_pos]))
  refine (hrate M hI edges he hcover θ hθ hθ' hangle hsmall u uh hu hdisc).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (cornerTriangleMeshSize_pos M)
      (hsmall.trans (by norm_num)) (sub_le_self _ hε.le)) (by positivity)

end ElmanSilvesterWathen.Chapter01
