/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedEnclosedPCDPressure
import NumlibSurface.ElmanSilvesterWathen.Chapter09.SobolevPCDSkewSpectrum

/-! # Constant-mode compatibility for the full skew Sobolev PCD pressure system -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter08 Matrix MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {BD : BoundaryData Ω}
local notation "H" => SobolevEuclidean d 1 2 Ω
local notation "U" => StokesVelocity Ω

variable {ι : Type*} [Fintype ι] {P : Submodule ℝ (SobolevEuclidean d 1 2 Ω)}

set_option maxSynthPendingDepth 8 in
set_option maxRecDepth 1000 in
set_option maxHeartbeats 5200000 in
-- Test both constant slots using the discrete pressure equations in the assembled basis.
/-- A partition-of-unity pressure space and pressure-tested incompressibility
give both constant null modes of the full skew pressure matrix. Its
diffusive energy is exact on all pressure coefficients. -/
theorem sobolevPCD_skew_fullPressureLaws (φ : Module.Basis ι ℝ P)
    (hΩ : IsPreconnected (Ω : Set (FlowSpace d))) (hφ : IsPoissonPartitionOfUnity φ)
    (T : BD.TraceFamily) (E : NavierStokesL4Embedding Ω)
    (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω) (z : U)
    (hz : stokesBoundaryTrace Ω T Set.univ z = 0)
    (hb : ∀ q : P, stokesPressureForm Ω (poissonVolumeValue (q : H)) z = 0) (a : Fin d) (ν : ℝ) :
    let ψ := fun i => (φ i : H)
    let A := pressureLaplacianMatrix Ω ψ
    let F := (sobolevPressureSkewDiffusion E z a ν).gramMatrix ψ
    F *ᵥ (1 : ι → ℝ) = 0 ∧
      (∀ p, F *ᵥ p ∈ enclosedPressureGauge 1) ∧
        ∀ p, p ⬝ᵥ (F *ᵥ p) = ν * (p ⬝ᵥ (A *ᵥ p)) := by
  classical
  intro ψ A F
  let c : H := ∑ i, ψ i
  let N := (sobolevPressureSkewTransport E z a).gramMatrix ψ
  have hsplit : F = ν • A + N := by
    ext i j
    change sobolevPressureSkewDiffusion E z a ν (ψ j) (ψ i) =
      ν * Elliptic.dirichletForm Ω (ψ j) (ψ i) + sobolevPressureSkewTransport E z a (ψ j) (ψ i)
    simp only [sobolevPressureSkewDiffusion, add_apply, smul_apply, smul_eq_mul]
  have hconstant (q : P) : sobolevPressureSkewTransport E z a c q = 0 ∧
      sobolevPressureSkewTransport E z a q c = 0 := by
    apply sobolevPressureSkewTransport_constant_of_pressureTest T E hd z hz a c q hφ
    simpa only [poissonVolumeValue, fnL_eq_weakDeriv_zero] using hb q
  have hA₁ : A *ᵥ (1 : ι → ℝ) = 0 := by
    change (1 : ι → ℝ) ∈ (poissonStiffness φ).mulVecLin.ker
    rw [poissonStiffness_ker φ hΩ hφ]
    exact Submodule.mem_span_singleton_self _
  have hAsym : Aᵀ = A := by
    change (poissonStiffness φ)ᵀ = poissonStiffness φ
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (poissonStiffness_posSemidef φ).isHermitian.eq
  have hN₁ : N *ᵥ (1 : ι → ℝ) = 0 := by
    funext i
    change (N *ᵥ (1 : ι → ℝ)) i = 0
    let e : ι → ℝ := Pi.single i 1
    have he : ∑ j, e j • ψ j = ψ i := by
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hj
        simp [e, Pi.single_eq_of_ne hj]
      · simp
    have hx : e ⬝ᵥ (N *ᵥ (1 : ι → ℝ)) = 0 := by
      rw [show N = (sobolevPressureSkewTransport E z a).gramMatrix ψ from rfl,
        SesqForm.dotProduct_gramMatrix_mulVec_real, he]
      simp only [Pi.one_apply, one_smul]
      exact (hconstant (φ i)).1
    simpa only [e, single_dotProduct, one_mul] using hx
  have h₁N (p : ι → ℝ) : (1 : ι → ℝ) ⬝ᵥ (N *ᵥ p) = 0 := by
    let q : P := ∑ i, p i • φ i
    have hq : (q : H) = ∑ i, p i • ψ i := by
      simp only [q, ψ, Submodule.coe_sum, Submodule.coe_smul]
    rw [show N = (sobolevPressureSkewTransport E z a).gramMatrix ψ from rfl,
      SesqForm.dotProduct_gramMatrix_mulVec_real, ← hq]
    simp only [Pi.one_apply, one_smul]
    exact (hconstant q).2
  refine ⟨?_, ?_, ?_⟩
  · rw [hsplit, add_mulVec, smul_mulVec, hA₁, hN₁, smul_zero, add_zero]
  · intro p
    have h₁A : (1 : ι → ℝ) ⬝ᵥ (A *ᵥ p) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hAsym, hA₁, zero_dotProduct]
    rw [mem_enclosedPressureGauge, hsplit, add_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, h₁A, h₁N, smul_zero, add_zero]
  · intro p
    rw [show A = poissonStiffness φ from rfl, poissonStiffness_quadratic]
    rw [show F = (sobolevPressureSkewDiffusion E z a ν).gramMatrix ψ from rfl,
      SesqForm.dotProduct_gramMatrix_mulVec_real, sobolevPressureSkewDiffusion_self]

set_option maxSynthPendingDepth 8 in
set_option maxRecDepth 1000 in
set_option maxHeartbeats 4300000 in
-- The positive energy on the compatible gauge gives the same assembled response proof.
/-- The full skew Sobolev PCD response kills precisely constant pressure
and gives an invertible action on the Euclidean load gauge. The wind need
only be divergence-free against the conforming pressure space. -/
theorem sobolevPCD_skew_fullResponse_gauge [DecidableEq ι] [Nonempty ι]
    (φ : Module.Basis ι ℝ P)
    (hΩ : IsPreconnected (Ω : Set (FlowSpace d))) (hφ : IsPoissonPartitionOfUnity φ)
    (T : BD.TraceFamily) (E : NavierStokesL4Embedding Ω)
    (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω) (z : U)
    (hz : stokesBoundaryTrace Ω T Set.univ z = 0)
    (hb : ∀ q : P, stokesPressureForm Ω (poissonVolumeValue (q : H)) z = 0)
    (a : Fin d) {ν : ℝ} (hν : 0 < ν) :
    let ψ := fun i => (φ i : H)
    let F := (sobolevPressureSkewDiffusion E z a ν).gramMatrix ψ
    let J : Module.End ℝ (ι → ℝ) := pcd_inverse_on_enclosed_pressure_gauge (1 : ι → ℝ) one_ne_zero
      (pcdPressureMass Ω φ) F (enclosedPCDLaplacianEquiv φ hΩ hφ)
    (∀ p, J p ∈ enclosedPressureGauge 1) ∧
      (∀ p, J p = 0 ↔ ∃ r : ℝ, p = r • (1 : ι → ℝ)) ∧
        ∃ e : enclosedPressureGauge (1 : ι → ℝ) ≃ₗ[ℝ] enclosedPressureGauge (1 : ι → ℝ),
          ∀ p, (e p : ι → ℝ) = J p := by
  intro ψ F J
  obtain ⟨hc, _, he⟩ := sobolevPCD_skew_fullPressureLaws φ hΩ hφ T E hd z hz hb a ν
  apply enclosedPCDResponse_gauge
  apply enclosedPCDTransportOnGauge_injective _ _ _ _ (pcdPressureMass_posDef φ) hc
  intro p hp hp₀
  rw [he]
  exact mul_pos hν (enclosedPCD_laplacian_gauge_pos φ hΩ hφ p hp hp₀)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

set_option maxSynthPendingDepth 8 in
set_option maxHeartbeats 3100000 in
-- Assemble in the full unpinned physical pressure basis.
/-- The fitted skew PCD pressure inverse applies the exact mass, skew
pressure momentum and homogeneous Neumann stiffness in the full basis. -/
def fittedRectangleSkewPCDFullResponse
    {D : Opens (FlowSpace 2)} {I : Type*} [Fintype I]
    [IsFiniteMeasure (volume.restrict (D : Set (FlowSpace 2)))]
    (mesh : PoissonRectangleQ1Mesh D I) [Nonempty mesh.Vertex]
    (hD : IsPreconnected (D : Set (FlowSpace 2)))
    (E : NavierStokesL4Embedding D) (z : stokesRectangleQ2VelocitySpace mesh) (ν : ℝ) :
    Module.End ℝ (mesh.Vertex → ℝ) :=
  let φ := poissonQ1MassBasis mesh
  let hφ := fittedPCD_pressure_partitionOfUnity mesh
  let ψ := fun i => (φ i : SobolevEuclidean 2 1 2 D)
  let F := (sobolevPressureSkewDiffusion E z 0 ν).gramMatrix ψ
  pcd_inverse_on_enclosed_pressure_gauge (1 : mesh.Vertex → ℝ) one_ne_zero
    (pcdPressureMass D φ) F (enclosedPCDLaplacianEquiv φ hD hφ)

set_option maxSynthPendingDepth 8 in
set_option maxRecDepth 1000 in
set_option maxHeartbeats 4300000 in
-- The full coefficient space is the physical fitted bilinear Galerkin pressure space.
/-- Every pressure-tested incompressible no-slip rectangular Taylor–Hood
iterate gives a well-defined full skew PCD pressure response, with the
constant mode removed by the coefficient gauge. -/
theorem fittedRectanglePCD_skew_fullResponse_gauge
    {D : Opens (FlowSpace 2)} {I : Type*} [Fintype I]
    [IsFiniteMeasure (volume.restrict (D : Set (FlowSpace 2)))]
    (mesh : PoissonRectangleQ1Mesh D I) [Nonempty mesh.Vertex]
    {B : BoundaryData D} (T : B.TraceFamily) (E : NavierStokesL4Embedding D)
    (hD : IsPreconnected (D : Set (FlowSpace 2)))
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 D)
    (z : stokesRectangleQ2VelocitySpace mesh)
    (hb : ∀ q : stokesRectangleQ1PressureSpace mesh, stokesPressureForm D q z = 0)
    {ν : ℝ} (hν : 0 < ν) :
    let J := fittedRectangleSkewPCDFullResponse mesh hD E z ν
    (∀ p, J p ∈ enclosedPressureGauge 1) ∧
      (∀ p, J p = 0 ↔ ∃ r : ℝ, p = r • (1 : mesh.Vertex → ℝ)) ∧
        ∃ e : enclosedPressureGauge (1 : mesh.Vertex → ℝ) ≃ₗ[ℝ]
          enclosedPressureGauge (1 : mesh.Vertex → ℝ), ∀ p, (e p : mesh.Vertex → ℝ) = J p := by
  classical
  intro J
  have hz : stokesBoundaryTrace D T Set.univ z = 0 := by
    apply (stokesFullTrace_eq_zero_iff D T z).2
    intro i
    exact T.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top (z.property i).2
  have htest (q : mesh.q1Space) : stokesPressureForm D (poissonVolumeValue
      (q : SobolevEuclidean 2 1 2 D)) z = 0 := by
    exact hb ⟨poissonVolumeValue (q : SobolevEuclidean 2 1 2 D), q, q.property, rfl⟩
  exact sobolevPCD_skew_fullResponse_gauge (poissonQ1MassBasis mesh) hD
    (fittedPCD_pressure_partitionOfUnity mesh) T E hd z hz htest 0 hν

set_option maxSynthPendingDepth 8 in
set_option maxRecDepth 1000 in
set_option maxHeartbeats 5300000 in
-- Combine the full pressure gauge with the actual unstabilized Stokes Schur kernel.
/-- For the full fitted rectangular Taylor–Hood saddle system with skew
PCD, the right-preconditioned kernel consists precisely of zero velocity
together with constant pressure. The wind is pressure-tested incompressible. -/
theorem fittedRectanglePCD_skew_ungauged_kernel
    {D : Opens (FlowSpace 2)} {I : Type*} [Fintype I] [Nontrivial I]
    [IsFiniteMeasure (volume.restrict (D : Set (FlowSpace 2)))]
    (mesh : PoissonRectangleQ1Mesh D I) [Nonempty mesh.Vertex]
    (ref : PoissonRectangleSideRefinement mesh)
    (hLipschitz : IsLipschitzDomain (D : Set (FlowSpace 2)))
    (hb : Bornology.IsBounded (D : Set (FlowSpace 2)))
    (hreg : interior (closure (D : Set (FlowSpace 2))) = D)
    (hc : IsConnected (D : Set (FlowSpace 2)))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hshape : ∀ i, (mesh.cells i).aspect ≤ ρ)
    (E : NavierStokesL4Embedding D)
    (z : stokesRectangleQ2VelocitySpace mesh)
    (hdiv : ∀ q : stokesRectangleQ1PressureSpace mesh, stokesPressureForm D q z = 0)
    {ν : ℝ} (hν : 0 < ν)
    (u : Fin (Module.finrank ℝ (stokesRectangleQ2VelocitySpace mesh)) → ℝ)
    (p : mesh.Vertex → ℝ) :
    let K := Chapter04.stokesFittedTaylorHoodFullMatrices mesh
    let F := sobolevPCDSkewMomentum E z ν (Chapter04.stokesFittedTaylorHoodVelocityBasis mesh)
    let J := fittedRectangleSkewPCDFullResponse mesh hc.isPreconnected E z ν
    (navierStokesSystemMatrix F K.divergence 0 *
      navierStokesTriangularResponse F K.divergence (LinearMap.toMatrix' J)) *ᵥ Sum.elim u p = 0 ↔
      u = 0 ∧ ∃ r : ℝ, p = r • (1 : mesh.Vertex → ℝ) := by
  intro K F J
  obtain ⟨hA, hSchur⟩ :=
    Chapter04.stokesFittedTaylorHoodFullSchur_kernel mesh ref hLipschitz hb hreg hc hρ hshape
  have hpos (x : Fin (Module.finrank ℝ (stokesRectangleQ2VelocitySpace mesh)) → ℝ) (hx : x ≠ 0) :
      0 < x ⬝ᵥ (F *ᵥ x) := by
    rw [show F = sobolevPCDSkewMomentum E z ν
      (Chapter04.stokesFittedTaylorHoodVelocityBasis mesh) from rfl, sobolevPCDSkewMomentum_energy]
    have hAx : 0 < x ⬝ᵥ (K.velocity *ᵥ x) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx
    exact mul_pos hν hAx
  have hF : IsUnit F := isUnit_of_posDef_hermitianPart
    ((posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos _).mpr hpos)
  have hker (q : mesh.Vertex → ℝ) (hq : K.divergenceᵀ *ᵥ q = 0) :
      ∃ r : ℝ, q = r • (1 : mesh.Vertex → ℝ) := by
    have hz := (Chapter04.stokesPressureSchur_mulVec_eq_zero_iff hA K.divergence q).2 hq
    have hmem : q ∈ (Chapter04.stokesPressureSchur K.velocity K.divergence 0).mulVecLin.ker :=
      LinearMap.mem_ker.mpr hz
    rw [hSchur, Submodule.mem_span_singleton] at hmem
    obtain ⟨r, hr⟩ := hmem
    exact ⟨r, hr.symm⟩
  obtain ⟨hJrange, hJker, _⟩ := fittedRectanglePCD_skew_fullResponse_gauge mesh
    (hLipschitz.traceFamily hb) E hc.isPreconnected
    (hLipschitz.hasSmoothDensity hb ENNReal.ofNat_ne_top) z hdiv hν
  apply enclosedFlow_rightPreconditioned_kernel F F K.divergence (LinearMap.toMatrix' J)
    one_ne_zero Matrix.PosSemidef.zero hF hF hpos (fun q hq _ => hker q hq)
  · intro q
    rw [LinearMap.toMatrix'_mulVec]
    exact hJrange q
  · intro q
    rw [LinearMap.toMatrix'_mulVec]
    exact hJker q

end

end ElmanSilvesterWathen.Chapter09
