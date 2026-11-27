/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.SmallWindPCDAnnulus
import NumlibSurface.ElmanSilvesterWathen.Chapter09.SobolevPCDPressureBound

/-! # Spectral bounds for PCD with matched Sobolev skew transport -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter03 Chapter08 Chapter10 Matrix TopologicalSpace

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {ι : Type*} [Fintype ι]
variable {X : Submodule ℝ (StokesVelocity Ω)}

set_option maxSynthPendingDepth 8 in
set_option maxRecDepth 1000 in
set_option maxHeartbeats 3000000 in
-- Assemble two real sesquilinear forms in the same velocity basis.
/-- The Galerkin momentum matrix with viscous diffusion and the projected
weak skew convection of a Sobolev wind. -/
def sobolevPCDSkewMomentum (E : NavierStokesL4Embedding Ω) (z : StokesVelocity Ω) (ν : ℝ)
    (φ : Module.Basis ι ℝ X) : Matrix ι ι ℝ :=
  fun i j => ν * stokesVelocityForm Ω (φ j : StokesVelocity Ω) (φ i : StokesVelocity Ω) +
    navierStokesSkewConvection Ω E z (φ j : StokesVelocity Ω) (φ i : StokesVelocity Ω)

open Chapter01 MeasureTheory SobolevMultiIndex

variable {BD : BoundaryData Ω}
local notation "H" => SobolevEuclidean d 1 2 Ω
local notation "U" => StokesVelocity Ω
local notation "μ" => volume.restrict (Ω : Set (FlowSpace d))
local macro "energy" ppSpace A:term:max ppSpace x:term:max : term => `($x ⬝ᵥ ($A *ᵥ $x))

omit [Fintype ι] in
private theorem sobolevPCDSkewMomentum_eq_gramMatrix
    (E : NavierStokesL4Embedding Ω) (z : U) (ν : ℝ) (φ : Module.Basis ι ℝ X) :
    sobolevPCDSkewMomentum E z ν φ = ν • mixedStokesStiffness Ω φ +
      SesqForm.gramMatrix (navierStokesSkewConvection Ω E z) (fun i => (φ i : U)) := rfl

set_option maxHeartbeats 1900000 in
-- The momentum matrix and the ordinary stiffness matrix use the same velocity basis.
/-- The skew term preserves the exact viscous quadratic energy. -/
theorem sobolevPCDSkewMomentum_energy (E : NavierStokesL4Embedding Ω) (z : U) (ν : ℝ)
    (φ : Module.Basis ι ℝ X) (x : ι → ℝ) :
    energy (sobolevPCDSkewMomentum E z ν φ) x = ν * energy (mixedStokesStiffness Ω φ) x := by
  rw [sobolevPCDSkewMomentum_eq_gramMatrix, add_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, SesqForm.dotProduct_gramMatrix_mulVec_real,
    navierStokesSkewConvection_self, add_zero]

set_option maxHeartbeats 3000000 in
-- Bound the two skew terms with the same physical mass–stiffness Poincaré inequality.
/-- A physical velocity Poincaré constant and an essentially bounded wind give
a mesh-independent continuity constant for the skew momentum in the stiffness metric. -/
theorem sobolevPCDSkewMomentum_continuity (E : NavierStokesL4Embedding Ω) (z : U)
    (φ : Module.Basis ι ℝ X) {ν M C : ℝ} (hν : 0 ≤ ν) (hM : 0 ≤ M)
    (hW : ∀ᵐ x ∂μ, navierStokesVelocityMagnitude Ω z x ≤ M)
    (hP : ∀ u : X, ‖velocityToL2 Ω u‖ ≤ C * √(stokesVelocityForm Ω u u))
    (hA : (mixedStokesStiffness Ω φ).PosDef) (x y : ι → ℝ) :
    let A := mixedStokesStiffness Ω φ
    let F := sobolevPCDSkewMomentum E z ν φ
    (y ⬝ᵥ (F *ᵥ x)) ^ 2 ≤ (ν + C * M) ^ 2 * energy A x * energy A y := by
  intro A F
  let u : X := ∑ i, x i • φ i
  let v : X := ∑ i, y i • φ i
  have hu : (u : U) = ∑ i, x i • (φ i : U) := by
    simp only [u, Submodule.coe_sum, Submodule.coe_smul]
  have hv : (v : U) = ∑ i, y i • (φ i : U) := by
    simp only [v, Submodule.coe_sum, Submodule.coe_smul]
  have henergy (t : ι → ℝ) :
      energy A t = stokesVelocityForm Ω (∑ i, t i • (φ i : U)) (∑ i, t i • (φ i : U)) :=
    SesqForm.dotProduct_gramMatrix_mulVec_real (stokesVelocityForm Ω)
      (fun i => (φ i : U)) t t
  have hnonneg (t : ι → ℝ) : 0 ≤ energy A t := by
    rw [henergy]
    exact stokesVelocityForm_self_nonneg Ω _
  have hAu : energy A x = stokesVelocityForm Ω u u := by rw [henergy, hu]
  have hAv : energy A y = stokesVelocityForm Ω v v := by rw [henergy, hv]
  have ha : |y ⬝ᵥ (A *ᵥ x)| ≤ √(energy A x) * √(energy A y) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt (hnonneg x), Real.sq_sqrt (hnonneg y), pow_two]
    simpa only [star_trivial, mul_comm] using hA.star_dotProduct_mulVec_mul_le y x
  have hadv (r s : X) :
      |navierStokesConvection Ω E z r s| ≤
        C * M * √(stokesVelocityForm Ω r r) * √(stokesVelocityForm Ω s s) := by
    refine (navierStokesConvection_le_of_ae_wind_bound Ω E z r s hM hW).trans ?_
    calc
      _ ≤ M * (C * √(stokesVelocityForm Ω s s)) * √(stokesVelocityForm Ω r r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP s) hM) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hskew :
      |navierStokesSkewConvection Ω E z u v| ≤ C * M * √(energy A x) * √(energy A y) := by
    rw [navierStokesSkewConvection_apply, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      div_le_iff₀ (by norm_num : (0 : ℝ) < 2), hAu, hAv]
    refine (by simpa only [sub_eq_add_neg, abs_neg] using
      (abs_add_le (navierStokesConvection Ω E z u v) (-navierStokesConvection Ω E z v u))
      : |navierStokesConvection Ω E z u v - navierStokesConvection Ω E z v u| ≤ _).trans
        ((add_le_add (hadv u v) (hadv v u)).trans_eq ?_)
    ring
  have hbound : |y ⬝ᵥ (F *ᵥ x)| ≤ (ν + C * M) * √(energy A x) * √(energy A y) := by
    rw [show F = sobolevPCDSkewMomentum E z ν φ from rfl, sobolevPCDSkewMomentum_eq_gramMatrix,
      add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      SesqForm.dotProduct_gramMatrix_mulVec_real, ← hu, ← hv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hν]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha hν) hskew).trans_eq (by ring)
  have h := pow_le_pow_left₀ (abs_nonneg _) hbound 2
  rwa [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (hnonneg x), Real.sq_sqrt (hnonneg y)] at h

set_option maxSynthPendingDepth 6 in
set_option maxRecDepth 850 in
set_option maxHeartbeats 4800000 in
-- Compose the two physical stiffness estimates and the pressure mass transport estimates.
/-- The matched skew momentum and pressure blocks give a positive spectral
annulus for the right-preconditioned enclosed PCD saddle operator. The
constants depend on the physical pressure and velocity Poincaré bounds and
the Stokes Schur comparison, the viscosity, the wind and its weak divergence. -/
theorem sobolevPCD_skew_spectrum_annulus [DecidableEq ι]
    (T : BD.TraceFamily) (E : NavierStokesL4Embedding Ω)
    (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (z : U) (hz : stokesBoundaryTrace Ω T Set.univ z = 0) (a : Fin d)
    {ν Cₚ Cᵥ M D γ Γ : ℝ} (hν : 0 < ν) (hCₚ : 0 ≤ Cₚ) (hCᵥ : 0 ≤ Cᵥ)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hγ : 0 < γ) (hΓ : 0 ≤ Γ)
    (hW : ∀ᵐ x ∂μ, navierStokesVelocityMagnitude Ω z x ≤ M)
    (hv : ∀ᵐ x ∂μ, |stokesDivergence Ω z x| ≤ D)
    (φ : Module.Basis ι ℝ X)
    (hV : ∀ u : X, ‖velocityToL2 Ω u‖ ≤ Cᵥ * √(stokesVelocityForm Ω u u))
    (hA : (mixedStokesStiffness Ω φ).PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Submodule ℝ H}
    (ψ : Module.Basis κ ℝ P)
    (hP : ∀ p : P, ‖poissonVolumeValue (p : H)‖ ≤ Cₚ * gradNorm (p : H))
    (B : Matrix κ ι ℝ)
    (hS : ∀ p, γ ^ 2 * energy (pcdPressureMass Ω ψ) p ≤
      energy (stokesPressureSchur (mixedStokesStiffness Ω φ) B) p ∧
        energy (stokesPressureSchur (mixedStokesStiffness Ω φ) B) p ≤
          Γ ^ 2 * energy (pcdPressureMass Ω ψ) p) :
    let F := sobolevPCDSkewMomentum E z ν φ
    let Q := pcdPressureMass Ω ψ
    let basis := fun i => (ψ i : H)
    let Ap := pressureLaplacianMatrix Ω basis
    let Fp := (sobolevPressureSkewDiffusion E z a ν).gramMatrix basis
    let K := M + Cₚ * D / 2
    let L := ν + Cᵥ * M
    let lower := min 1 ((ν / (1 + Cₚ * K / ν)) * (ν * γ ^ 2 / L ^ 2))
    let upper := max 1 ((ν + Cₚ * K) * (Γ ^ 2 / ν))
    0 < lower ∧ ∀ ζ ∈ spectrum ℂ (complexify
      (navierStokesSystemMatrix F B 0 *
        (navierStokesBlockTriangular F B (pressureConvectionDiffusionPreconditioner Q Fp Ap))⁻¹)),
      lower ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ upper := by
  intro F Q basis Ap Fp K L lower upper
  let A := mixedStokesStiffness Ω φ
  have hA' : A.PosDef := hA
  have hQ : Q.PosDef := pcdPressureMass_posDef ψ
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have ha : 0 < ν / (1 + Cₚ * K / ν) := by positivity
  have hb : 0 ≤ ν + Cₚ * K := by positivity
  obtain ⟨hAp, hFp, hT⟩ :=
    sobolevPCD_pressure_transport_massBounds T E hd z hz a hν hCₚ hM hD hW hv ψ hP
  have hcoer (u : ι → ℝ) : ν * energy A u ≤ energy F u :=
    (sobolevPCDSkewMomentum_energy E z ν φ u).ge
  have hcont := sobolevPCDSkewMomentum_continuity E z φ hν.le hM hW hV hA
  refine ⟨lt_min zero_lt_one (by positivity), fun ζ hζ => ?_⟩
  apply (pcd_triangular_spectrum_annulus hA' hQ B hν hL hΓ hcoer hcont hS Ap Fp hAp.isUnit hFp
    ha hb hγ (fun x => ?_) hζ).2
  simpa only [← mulVec_mulVec] using hT x

end

end ElmanSilvesterWathen.Chapter09
