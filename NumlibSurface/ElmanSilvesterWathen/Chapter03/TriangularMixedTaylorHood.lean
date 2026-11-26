/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodRate
import NumlibSurface.ElmanSilvesterWathen.Chapter03.OpenNaturalOutletFlux
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FullPressureOutletStability

/-! # Full-pressure inf–sup for fitted triangular Taylor–Hood with a natural outlet -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 Chapter08 EuclideanSpace Matrix MeasureTheory Module Set
  SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H3to1" => navierStokesVelocityToH1 _ (by decide : 1 ≤ 3)
local notation "hk" => (by decide : 0 < (2 : ℕ))

variable {Ω : Opens V} {B : BoundaryData Ω}

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω

/-- The physical triangular quadratic velocity with homogeneous essential
trace and free natural trace. -/
def stokesTriangleP2MixedVelocity (M : Triangulation Ω) (tr : B.TraceFamily) (Γ : Set V) :
    Submodule ℝ U :=
  (Submodule.pi univ fun _ : Fin 2 => M.polySpace 2 2).comap
    (WithLp.linearEquiv 2 ℝ (Fin 2 → SobolevEuclidean 2 1 2 Ω)).toLinearMap ⊓
    (stokesBoundaryTrace Ω tr Γ).ker

/-- The actual enclosed velocity is available as a mixed velocity test. -/
theorem stokesTriangleP2Velocity_le_mixed (M : Triangulation Ω)
    (hfront : M.FrontierSubsetEdges) (tr : B.TraceFamily) (Γ : Set V) :
    stokesTriangleP2Velocity M hfront ≤ stokesTriangleP2MixedVelocity M tr Γ := by
  intro u hu
  refine ⟨Submodule.mem_pi.mpr fun a _ => ?_,
    stokesZeroBoundaryVelocity_le_ker_trace Ω tr Γ (stokesTriangleP2Velocity_le_zeroBoundary M
      hfront hu)⟩
  change u a ∈ M.polySpace 2 2
  obtain ⟨v, hv, he⟩ := (mem_stokesTriangleP2Velocity_iff M hfront u).mp hu a
  exact he ▸ M.coe_mem_polySpace_of_mem_polySpaceZero 2 hv

/-- Each component is interpolated at the actual degree-two lattice nodes. -/
def stokesTriangleP2VelocityInterpolant (M : Triangulation Ω) (f : Fin 2 → V → ℝ) : U :=
  WithLp.toLp 2 (fun a => (poissonPkInterpolant M hk (f a)).val)

set_option maxHeartbeats 3700000 in
-- Zero essential nodal data preserve the physical restricted trace of the vector interpolant.
/-- A continuous field vanishing on the essential frontier has a mixed
homogeneous quadratic interpolant whenever that frontier is fitted by
entire closed exterior triangle edges. -/
theorem stokesTriangleP2VelocityInterpolant_mem_mixed
    (M : Triangulation Ω) (tr : B.TraceFamily) {Γ : Set V} (hΓ : MeasurableSet Γ)
    (hfit : ∃ edges : Finset (M.elems × Fin 3),
      (∀ e ∈ edges, M.IsBoundaryEdge e.1 e.2) ∧ triangleEssentialEdgeUnion M edges = Γ)
    (f : Fin 2 → V → ℝ) (hf : ∀ a, EqOn (f a) 0 (frontier (Ω : Set V) ∩ Γ)) :
    stokesTriangleP2VelocityInterpolant M f ∈ stokesTriangleP2MixedVelocity M tr Γ := by
  refine ⟨Submodule.mem_pi.mpr fun a _ => (poissonPkInterpolant M hk (f a)).property, ?_⟩
  obtain ⟨edges, hext, he⟩ := hfit
  let E := conformingTrianglePk M hk
  have hfront := triangleEssentialEdgeUnion_subset_frontier M edges hext
  have hcover x (hx : x ∈ Γ) := triangleEssentialEdgeUnion_cover M edges x (he.symm ▸ hx)
  have hfree := triangleFreeNodalSpace_le_traceKer E tr hΓ hcover
    (LagrangeElement.isEdgeUnisolvent hk)
  change stokesBoundaryTrace Ω tr Γ (stokesTriangleP2VelocityInterpolant M f) = 0
  apply PiLp.ext
  intro a
  rw [stokesBoundaryTrace_apply, PiLp.zero_apply]
  change poissonBoundaryTrace tr Γ (poissonPkInterpolant M hk (f a)).val = 0
  apply hfree
  refine ⟨poissonPkInterpolant M hk (f a), ?_, rfl⟩
  intro i hi
  exact (poissonPkInterpolant_apply_node M hk (f a) i).trans (hf a ⟨hfront hi, he ▸ hi⟩)

set_option maxHeartbeats 3900000 in
-- The componentwise interpolation estimate is combined in the physical velocity energy.
/-- The quadratic triangular interpolant has second-order gradient error
for a weak $H^3$ velocity and its continuous representative. -/
theorem exists_stokesTriangleP2VelocityInterpolant_gradient_error_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} (M : Triangulation Ω)
      (u : Fin 2 → SobolevEuclidean 2 3 2 Ω) (f : Fin 2 → V → ℝ),
      (∀ a, fn (u a) =ᵐ[volume.restrict (Ω : Set V)] f a) →
      (∀ a, ContinuousOn (f a) (closure (Ω : Set V))) →
      ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi / 3 →
      (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M i)) →
      stokesVelocityGradientNorm (H3to1 (WithLp.toLp 2 u) -
        stokesTriangleP2VelocityInterpolant M f) ≤
        C / Real.sin θ * M.meshSize ^ 2 *
          Real.sqrt (∑ i, poissonTopDerivativeSq (u i)) := by
  obtain ⟨C, hC, herr⟩ := poissonPkInterpolation_gradNorm_le hk
  refine ⟨C, hC, ?_⟩
  intro Ω M u f hf hc θ hθ hθ' ha
  let e := H3to1 (WithLp.toLp 2 u) - stokesTriangleP2VelocityInterpolant M f
  let K := C / Real.sin θ * M.meshSize ^ 2
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hcomp (i : Fin 2) : gradNorm (e i) ≤ K * Real.sqrt (poissonTopDerivativeSq (u i)) :=
    herr M (u i) (f i) (hf i) (hc i) θ hθ hθ' ha
  change stokesVelocityGradientNorm e ≤ K * Real.sqrt (∑ i, poissonTopDerivativeSq (u i))
  apply (sq_le_sq₀ (by unfold stokesVelocityGradientNorm; positivity) (by positivity)).mp
  rw [← stokesVelocityForm_self_eq_gradientNorm_sq, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => poissonTopDerivativeSq_nonneg (u i)),
    stokesVelocityForm_apply, Finset.mul_sum]
  simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := (sq_le_sq₀ (gradNorm_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _))).mpr (hcomp i)
  rwa [mul_pow, Real.sq_sqrt (poissonTopDerivativeSq_nonneg (u i))] at hi

set_option maxHeartbeats 8900000 in
-- The enclosed mean-free pressure test and the fitted outlet lift use the same physical velocity.
/-- On a bounded connected planar Lipschitz domain with an exposed open
natural boundary region, the fitted triangular Taylor–Hood pair controls
the full pressure uniformly on sufficiently fine meshes with a common
positive angle bound. -/
theorem stokesTriangleP2P1Mixed_uniformInfSup_of_openNaturalOutlet
    (tr : B.TraceFamily) (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hconn : IsConnected (Ω : Set V))
    {Γ O : Set V} (hΓ : MeasurableSet Γ) (hessential : B.σ Γ ≠ 0)
    (hO : IsOpen O) (hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hmeasure : B.σ O ≠ 0) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ ε > 0, ∃ β > 0, ∀ (M : Triangulation Ω),
      3 ≤ Fintype.card M.elems →
      (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M i)) →
      (∃ edges : Finset (M.elems × Fin 3),
        (∀ e ∈ edges, M.IsBoundaryEdge e.1 e.2) ∧ triangleEssentialEdgeUnion M edges = Γ) →
      M.meshSize ≤ ε →
      ∀ p : stokesTriangleP1Pressure M,
        β * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : P)).comp
          (stokesTriangleP2MixedVelocity M tr Γ).subtypeL‖ := by
  let := B.isFiniteMeasure_volume_restrict
  obtain ⟨u, f, hu, hfc, hzero, _, hflux⟩ :=
    exists_stokesSmoothNaturalOutletFlux_of_open tr hO hnatural hmeasure
  let u₀ := H3to1 (WithLp.toLp 2 u)
  have htrace₀ : u₀ ∈ (stokesBoundaryTrace Ω tr Γ).ker :=
    stokesVelocityOfH3_trace_eq_zero_of_eqOn tr hΓ u f hu hfc hzero
  obtain ⟨α, hα, hcoer⟩ :=
    stokesMixedVelocity_coercive tr hLipschitz hconn.isPreconnected hessential
  obtain ⟨C, hC, happ⟩ := exists_stokesTriangleP2VelocityInterpolant_gradient_error_le
  obtain ⟨β₀, hβ₀, hmean⟩ :=
    stokesTriangleP2P1_uniformInfSup_overlappingTriples hLipschitz B.isBounded hconn hθ hθ'
  let F := stokesPressureForm Ω (stokesConstantPressure Ω)
  have hF (w : U) : F w = stokesBoundaryFlux Ω B tr w :=
    stokesPressureForm_one_eq_boundaryFlux Ω B tr (stokesConstantPressure Ω)
      (memLp_const (1 : ℝ)).coeFn_toLp w
  let δ := stokesBoundaryFlux Ω B tr u₀ / 2
  have hδ : 0 < δ := div_pos hflux (by norm_num)
  let L := C / Real.sin θ / Real.sqrt α * Real.sqrt (∑ i, poissonTopDerivativeSq (u i))
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let D := (‖F‖ + 1) * (L + 1)
  have hD : 0 < D := by dsimp only [D]; positivity
  let ε := min 1 (δ / D)
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hδ hD)
  have hK : 0 ≤ ‖u₀‖ + L := add_nonneg (norm_nonneg _) hL
  obtain ⟨β, hβ, hfull⟩ := stokesFullPressureInfSup_of_constantTest Ω hβ₀ hδ hK
  refine ⟨ε, hε, β, hβ, ?_⟩
  intro M hcard hshape hfit hm p
  let X := stokesTriangleP2MixedVelocity M tr Γ
  let Q := stokesTriangleP1Pressure M
  let hfront := M.frontierSubsetEdges_of_regularOpen hLipschitz.interior_closure_eq
  let X₀ := stokesTriangleP2Velocity M hfront
  let uh := stokesTriangleP2VelocityInterpolant M f
  have huh : uh ∈ X := stokesTriangleP2VelocityInterpolant_mem_mixed M tr hΓ hfit f hzero
  let e := u₀ - uh
  have he : e ∈ (stokesBoundaryTrace Ω tr Γ).ker := sub_mem htrace₀ huh.2
  have hco := hcoer ⟨e, he⟩
  change α * ‖e‖ ^ 2 ≤ stokesVelocityForm Ω e e at hco
  rw [stokesVelocityForm_self_eq_gradientNorm_sq] at hco
  have hgrad : ‖e‖ ≤ stokesVelocityGradientNorm e / Real.sqrt α := by
    apply (sq_le_sq₀ (norm_nonneg _) (by unfold stokesVelocityGradientNorm; positivity)).mp
    rw [div_pow, Real.sq_sqrt hα.le, le_div_iff₀ hα, mul_comm]
    exact hco
  have he₁ : ‖e‖ ≤ L * M.meshSize ^ 2 :=
    (hgrad.trans (div_le_div_of_nonneg_right (happ M u f hu hfc θ hθ hθ' hshape)
      (Real.sqrt_nonneg α))).trans_eq (by dsimp only [L]; ring)
  have hm₀ : 0 ≤ M.meshSize := M.meshSize_nonneg
  have hm₁ : M.meshSize ≤ 1 := hm.trans (min_le_left _ _)
  have he₂ : ‖e‖ ≤ L * M.meshSize :=
    he₁.trans (mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hm₀ (sub_nonneg.mpr hm₁)])
      hL)
  have huK : ‖uh‖ ≤ ‖u₀‖ + L := by
    rw [show uh = u₀ - e by dsimp only [e]; abel]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl
      (he₂.trans ((mul_le_mul_of_nonneg_left hm₁ hL).trans_eq (mul_one L))))
  have hFbound : ‖F e‖ ≤ δ := calc
    _ ≤ ‖F‖ * ‖e‖ := F.le_opNorm _
    _ ≤ ‖F‖ * (L * M.meshSize) := mul_le_mul_of_nonneg_left he₂ (norm_nonneg _)
    _ = (‖F‖ * L) * M.meshSize := by ring
    _ ≤ D * M.meshSize := mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)
        hL (add_nonneg (norm_nonneg _) zero_le_one)) hm₀
    _ ≤ δ := (le_div_iff₀' hD).mp (hm.trans (min_le_right _ _))
  have hfδ : δ ≤ ‖F uh‖ := by
    have h := (le_abs_self (F e)).trans (by simpa only [Real.norm_eq_abs] using hFbound)
    change F (u₀ - uh) ≤ δ at h
    rw [map_sub, hF u₀] at h
    have hpos : δ ≤ F uh := by dsimp only [δ] at h ⊢; linarith only [h]
    exact hpos.trans (by simpa only [Real.norm_eq_abs] using le_abs_self (F uh))
  have hzero₀ (v : X₀) : stokesPressureForm Ω (stokesConstantPressure Ω) v = 0 := by
    change ⟪stokesConstantPressure Ω, stokesDivergence Ω (v : U)⟫_ℝ = 0
    rw [stokesConstantPressure_inner]
    exact stokesDivergence_integral_eq_zero_of_fullTrace Ω tr
      (stokesZeroBoundaryVelocity_le_ker_trace Ω tr univ
        (stokesTriangleP2Velocity_le_zeroBoundary M hfront v.property))
  exact hfull X₀ X Q (stokesTriangleP2Velocity_le_mixed M hfront tr Γ)
    (stokesConstantPressure_mem_triangleP1 M) hzero₀ (hmean M hfront hcard hshape)
    ⟨uh, huh⟩ huK hfδ p

end

end ElmanSilvesterWathen.Chapter03
