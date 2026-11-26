/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzRegularOpen
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangleClementCentered
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodMidpointMoments
import NumlibSurface.ElmanSilvesterWathen.Chapter08.TriangularNavierStokesReliability

/-! # Physical triangular residual reliability near a nonsingular solution -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," Ω "]" => SobolevEuclidean 2 k 2 Ω

variable {D : Opens V} (M : Triangulation D) (hI : M.InteriorEdgesSubset)

local notation "U" => StokesVelocity D
local notation "P" => StokesPressure D
local notation "T" => stokesBoundaryTrace D (M.traceFamily hI) univ
local notation "X" => homogeneousVelocitySpace D T
local notation "K°[" K "]" => M.Kopens K

set_option maxHeartbeats 5000000 in
-- The affine trace condition, gauged pressure, and dependent broken Sobolev spaces interact.
/-- The local weighted reliability estimate after (8.67) on a triangular enclosure.
The inverse of the weak Jacobian at the exact solution controls the error up to
quadratic absorption in a positive velocity radius. -/
theorem navierStokes_triangular_weighted_of_nonsingular
    {C : ℝ} (hC : 0 ≤ C) (happrox : PoissonTriangleP1WeightedApproximation M C)
    (A : NavierStokesL4Embedding D) (Q : Submodule ℝ P) (ν : ℝ) (f : Fin 2 → P)
    {g : StokesBoundaryValues (M.boundaryData.σ.restrict univ)}
    {u : U} {p : P} (hu : IsWeakNavierStokes D A T g ν f u p)
    (hJ : (navierStokesWeakJacobian D A T Q ν u).IsInvertible) :
    ∃ δ > 0, ∀ (uh : U) (ph : P),
      T uh = g → p - ph ∈ Q → ‖u - uh‖ ≤ δ →
      ∀ (w : ∀ K : M.elems, Fin 2 → H[2,K°[K]]) (r : ∀ K : M.elems, H[1,K°[K]]),
      (∀ K i, stokesVelocityOfH2 K°[K] (w K) i = navierStokesCellTest M K (uh i)) →
      (∀ K, weakDeriv (r K) 0 = navierStokesCellL2 M K ph) →
      (∀ v : X, (∀ i, (v : U) i ∈ poissonTriangleP1ClosedTestSpace M) →
        (navierStokesGaugeResidual A T Q ν (navierStokesLoad D f) uh ph).1 v = 0) →
      stokesVelocityGradientNorm (u - uh) + ‖p - ph‖ ≤
        4 * ‖(navierStokesWeakJacobian D A T Q ν u).inverse‖ * max (2 * C) 1 *
          Real.sqrt (navierStokesTriangularExplicitEstimatorSq M ν f w r) := by
  let ℓ := navierStokesLoad D f
  let J := ‖(navierStokesWeakJacobian D A T Q ν u).inverse‖
  obtain ⟨δ, hδ, hlocal⟩ := navierStokesGaugeResidual_controls_error_of_nonsingular A T Q hu hJ
  refine ⟨δ, hδ, ?_⟩
  intro uh ph htrace hp hclose w r hw hr horth
  let e : X := ⟨u - uh, by
    change T (u - uh) = 0
    have ht : T u = g := hu.1
    rw [map_sub, ht, htrace, sub_self]⟩
  let x : X × Q := (e, ⟨p - ph, hp⟩)
  have hx := hlocal x hclose
  have h₁ : u - (x.1 : U) = uh := sub_sub_cancel _ _
  have h₂ : p - (x.2 : P) = ph := sub_sub_cancel _ _
  rw [h₁, h₂] at hx
  have hres := navierStokesTriangularGaugeResidual_le_estimator M hI hC happrox
    A Q ν f uh ph w r hw hr horth
  let η := Real.sqrt (navierStokesTriangularExplicitEstimatorSq M ν f w r)
  calc
    _ ≤ ‖x‖ + ‖x‖ :=
      add_le_add ((stokesVelocityGradientNorm_le _).trans (norm_fst_le x)) (norm_snd_le x)
    _ ≤ 2 * J * ‖navierStokesGaugeResidual A T Q ν ℓ uh ph‖ +
        2 * J * ‖navierStokesGaugeResidual A T Q ν ℓ uh ph‖ := add_le_add hx hx
    _ ≤ 2 * J * (max (2 * C) 1 * η) + 2 * J * (max (2 * C) 1 * η) :=
      add_le_add (mul_le_mul_of_nonneg_left hres (by positivity))
        (mul_le_mul_of_nonneg_left hres (by positivity))
    _ = _ := by ring

set_option maxHeartbeats 5800000 in
-- The triangulated trace and pressure gauge are carried by dependent local test spaces.
/-- The explicit residual estimate after **Proposition 8.9** of [elman2014finite].
On a triangulated Lipschitz enclosure the averaging constant depends only on
the angle floor. The stability factor is the inverse at the nonsingular exact
solution, and the comparison velocity is in its local absorption radius. -/
theorem navierStokes_residual_reliability
    [IsFiniteMeasure (volume.restrict (D : Set V))]
    (hD : IsLipschitzDomain (D : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ C > 0, ∀ (mesh : Triangulation D),
      let hI := mesh.interiorEdgesSubset_of_regularOpen hD.interior_closure_eq
      let traceD := stokesBoundaryTrace D (mesh.traceFamily hI) univ
      let Q := stokesMeanZeroPressure D
      (∀ K : mesh.elems, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex mesh K)) →
      ∀ (A : NavierStokesL4Embedding D) (ν : ℝ) (f : Fin 2 → P)
        (g : StokesBoundaryValues (mesh.boundaryData.σ.restrict univ))
        {u : U} {p : Q}, IsWeakNavierStokes D A traceD g ν f u p →
      (navierStokesWeakJacobian D A traceD Q ν u).IsInvertible →
      ∃ δ > 0, ∀ (uh : U) (ph : Q), traceD uh = g → ‖u - uh‖ ≤ δ →
        ∀ (w : ∀ K : mesh.elems, Fin 2 → H[2,mesh.Kopens K])
          (r : ∀ K : mesh.elems, H[1,mesh.Kopens K]),
        (∀ K i, stokesVelocityOfH2 (mesh.Kopens K) (w K) i =
          navierStokesCellTest mesh K (uh i)) →
        (∀ K, weakDeriv (r K) 0 = navierStokesCellL2 mesh K (ph : P)) →
        (∀ v : homogeneousVelocitySpace D traceD,
          (∀ i, (v : U) i ∈ poissonTriangleP1ClosedTestSpace mesh) →
          (navierStokesGaugeResidual A traceD Q ν (navierStokesLoad D f) uh ph).1 v = 0) →
        stokesVelocityGradientNorm (u - uh) + ‖(p : P) - (ph : P)‖ ≤
          C * ‖(navierStokesWeakJacobian D A traceD Q ν u).inverse‖ *
            Real.sqrt (navierStokesTriangularExplicitEstimatorSq mesh ν f w r) := by
  obtain ⟨K, hK, hgeom⟩ := exists_poissonTriangleP1WeightedApproximation_of_minAngle hθ hθ'
  refine ⟨4 * max (2 * K) 1, by positivity, ?_⟩
  intro mesh hI traceD Q hangle A ν f g u p hu hJ
  have happ := hgeom mesh hD.interior_closure_eq
    (mesh.connectedVertexStars_of_isLipschitzDomain hD) hangle
  obtain ⟨δ, hδ, hlocal⟩ :=
    navierStokes_triangular_weighted_of_nonsingular mesh hI hK.le happ A Q ν f hu hJ
  refine ⟨δ, hδ, ?_⟩
  intro uh ph ht hnear w r hw hr horth
  have hp : (p : P) - (ph : P) ∈ Q := Q.sub_mem p.property ph.property
  have hh := hlocal uh ph ht hp hnear w r hw hr horth
  calc
    _ ≤ _ := hh
    _ = _ := by ring

set_option maxHeartbeats 5000000 in
-- Identify the Sobolev representatives under order restriction and cell value restriction.
/-- The conforming physical P₁ velocity and cellwise constant pressure supply
the broken Sobolev data used in the traction and convection residuals. -/
theorem exists_navierStokesTriangularP1PZeroCellData
    (uh : U) (ph : P) (hP1 : ∀ j, uh j ∈ M.polySpace 2 1) (pc : M.elems → ℝ)
    (hP0 : ∀ K, (ph : V → ℝ) =ᵐ[volume.restrict (M.K K)] fun _ => pc K) :
    ∃ (w : ∀ K : M.elems, Fin 2 → H[2,K°[K]]) (r : ∀ K : M.elems, H[1,K°[K]]),
      (∀ K i, stokesVelocityOfH2 K°[K] (w K) i = navierStokesCellTest M K (uh i)) ∧
      (∀ K, weakDeriv (r K) 0 = navierStokesCellL2 M K ph) := by
  let u₁ (i : Fin 2) : M.polySpace 2 1 := ⟨uh i, hP1 i⟩
  let g (K : M.elems) (i : Fin 2) (x : V) :=
    M.polySpaceRep 2 (u₁ i) (K.val 0) + stokesTriangleP1CellDerivative M (u₁ i) K (x - K.val 0)
  have hg (K : M.elems) (i : Fin 2) : ContDiff ℝ 2 (g K i) := by
    dsimp only [g]
    fun_prop
  have hw (K : M.elems) (i : Fin 2) : ∃ z : H[2,K°[K]],
      fn z =ᵐ[volume.restrict (M.K K)] g K i :=
    (((hg K i).memSobolev_of_isBounded (M.isBounded_K K) 2).memSobolevMultiIndex
      (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  have hr (K : M.elems) : ∃ z : H[1,K°[K]],
      fn z =ᵐ[volume.restrict (M.K K)] fun _ => pc K :=
    (((contDiff_const : ContDiff ℝ 1 (fun _ : V => pc K)).memSobolev_of_isBounded
      (M.isBounded_K K) 2).memSobolevMultiIndex
        (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  choose w hw using hw
  choose r hr using hr
  refine ⟨w, r, ?_, ?_⟩
  · intro K i
    apply ext_of_fn_ae_eq
    rw [stokesVelocityOfH2_fn]
    refine (hw K i).trans ?_
    have hz : fn (uh i) =ᵐ[volume.restrict (M.K K)] M.polySpaceRep 2 (u₁ i) :=
      (M.fn_ae_eq_polySpaceRep 2 (u₁ i)).filter_mono
        (ae_mono (Measure.restrict_mono (M.K_subset K) le_rfl))
    have hz' : M.polySpaceRep 2 (u₁ i) =ᵐ[volume.restrict (M.K K)] g K i := by
      filter_upwards [ae_restrict_mem (M.isOpen_K K).measurableSet] with x hx
      exact stokesTriangleP1Pressure_cell_affine M (u₁ i) K (M.K_subset_closedK K hx)
    exact (hz.trans hz').symm.trans (fn_restrictL (M.Kopens_le K) (uh i)).symm
  · intro K
    apply Lp.ext
    exact (hr K).trans ((Lp.coeFn_monoMeasureL
      (Measure.restrict_mono (M.K_subset K) le_rfl) ph).trans (hP0 K)).symm

set_option maxHeartbeats 5000000 in
-- The discrete momentum row uses the same test embedding as physical residual localization.
/-- The triangular residual estimate for an actual conforming P₁ velocity and
cellwise P₀ pressure. The exact Galerkin momentum row suffices for orthogonality.
The divergence indicator uses the comparison velocity's physical divergence. -/
theorem navierStokes_triangular_p1pzero_weighted_of_nonsingular
    {C : ℝ} (hC : 0 ≤ C) (happrox : PoissonTriangleP1WeightedApproximation M C)
    (A : NavierStokesL4Embedding D) (Q : Submodule ℝ P) (ν : ℝ) (f : Fin 2 → P)
    {g : StokesBoundaryValues (M.boundaryData.σ.restrict univ)}
    {u : U} {p : P} (hu : IsWeakNavierStokes D A T g ν f u p)
    (hJ : (navierStokesWeakJacobian D A T Q ν u).IsInvertible) :
    ∃ δ > 0, ∀ (uh : U) (ph : P), T uh = g → p - ph ∈ Q → ‖u - uh‖ ≤ δ →
      (∀ j, uh j ∈ M.polySpace 2 1) →
      (∀ K, ∃ c : ℝ, (ph : V → ℝ) =ᵐ[volume.restrict (M.K K)] fun _ => c) →
      (∀ v : U, (∀ j, v j ∈ poissonTriangleP1ClosedTestSpace M) →
        ν * stokesVelocityForm D uh v + navierStokesConvection D A uh uh v -
          stokesPressureForm D ph v = navierStokesLoad D f v) →
      ∃ (w : ∀ K : M.elems, Fin 2 → H[2,K°[K]]) (r : ∀ K : M.elems, H[1,K°[K]]),
        (∀ K j, stokesVelocityOfH2 K°[K] (w K) j = navierStokesCellTest M K (uh j)) ∧
        (∀ K, weakDeriv (r K) 0 = navierStokesCellL2 M K ph) ∧
        stokesVelocityGradientNorm (u - uh) + ‖p - ph‖ ≤
          4 * ‖(navierStokesWeakJacobian D A T Q ν u).inverse‖ * max (2 * C) 1 *
            Real.sqrt (navierStokesTriangularExplicitEstimatorSq M ν f w r) := by
  obtain ⟨δ, hδ, hlocal⟩ :=
    navierStokes_triangular_weighted_of_nonsingular M hI hC happrox A Q ν f hu hJ
  refine ⟨δ, hδ, ?_⟩
  intro uh ph ht hp hnear hP1 hP0 hmom
  choose pc hc using hP0
  obtain ⟨w, r, hw, hr⟩ := exists_navierStokesTriangularP1PZeroCellData M uh ph hP1 pc hc
  refine ⟨w, r, hw, hr, hlocal uh ph ht hp hnear w r hw hr ?_⟩
  intro v hv
  change navierStokesLoad D f v - navierStokesConvection D A uh uh v -
    ν * stokesVelocityForm D uh v + stokesPressureForm D ph v = 0
  linarith only [hmom v hv]

end

end ElmanSilvesterWathen.Chapter08
