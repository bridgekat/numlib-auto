/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.BoundedWindPCDAnnulus
import NumlibSurface.ElmanSilvesterWathen.Chapter09.TriangularEnclosedPCDStability

/-! # The mesh-uniform PCD pencil annulus on a fixed Lipschitz enclosure -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 Matrix MeasureTheory Module Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D

variable {D : Opens V} {P : Submodule ℝ H[D]} {p : Type*}

/-- The volume pressure basis uses the same coordinates as the two
conforming auxiliary pressure operators. -/
def enclosedPCDVolumeBasis (ψ : Basis p ℝ P) :
    Basis p ℝ (P.map poissonVolumeValue.toLinearMap : Submodule ℝ (StokesPressure D)) :=
  ψ.map (Submodule.equivMapOfInjective _ (fun _ _ h => fnL_injective h) P)

/-- The mass in the pressure preconditioner is the one in the physical
velocity-pressure discretization. -/
theorem enclosedPCDVolumeBasis_mass
    {X : Submodule ℝ (StokesVelocity D)} {v : Type*}
    (φ : Basis v ℝ X) (ψ : Basis p ℝ P) :
    (stokesMatrixForms D φ (enclosedPCDVolumeBasis ψ) 0).pressureMass = pcdPressureMass D ψ := by
  ext i j
  simp only [stokesMatrixForms, stokesPressureMass, of_apply, pcdPressureMass,
    SesqForm.gramMatrix_apply, enclosedPCDVolumeBasis, Basis.map_apply]
  exact real_inner_comm _ _

private lemma pencilVector_mem_spectrum {i : Type*} [Fintype i] [DecidableEq i]
    (K M : Matrix i i ℝ) (hM : IsUnit M) {μ : ℂ} {x : i → ℂ} (hx : x ≠ 0)
    (he : complexify K *ᵥ x = μ • (complexify M *ᵥ x)) :
    μ ∈ spectrum ℂ (complexify (K * M⁻¹)) := by
  have hleft := (mem_spectrum_inv_mul_iff_exists_mulVec_eq_smul K hM μ).mpr ⟨x, hx, he⟩
  apply (mem_spectrum_complexify_iff _ _).mpr
  rw [Matrix.charpoly_mul_comm]
  exact (mem_spectrum_complexify_iff _ _).mp hleft

set_option maxHeartbeats 14000000 in
-- The continuous inf–sup and pressure Poincaré estimates use the actual basis images.
open scoped Classical in
/-- **Theorem 9.9** of [elman2014finite] on a fixed bounded connected
planar Lipschitz enclosure. Stable conforming velocity and pressure spaces
give a uniform positive annulus for the complex generalized eigenvalues of the
PCD-preconditioned linearized system. The no-slip velocity has the stated
stiffness accretivity and continuity constants. Both auxiliary operators are
assembled on the same conforming volume-mean-zero pressure space. The radii
depend on the physical domain, viscosity, wind bound and stability constants. -/
theorem theorem_9_9 (D : Opens V)
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) [IsFiniteMeasure (volume.restrict (D : Set V))]
    {β η L ν : ℝ} (hβ : 0 < β) (hη : 0 < η) (hL : 0 < L) (hν : 0 < ν)
    {ω : ℝ} (hω : 0 ≤ ω) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (X : Submodule ℝ (StokesVelocity D)) (P : Submodule ℝ H[D]),
      X ≤ stokesZeroBoundaryVelocity D →
      (∀ q : P, poissonVolumeValue (q : H[D]) ∈ stokesMeanZeroPressure D) →
      (∀ q : P, β * ‖poissonVolumeValue (q : H[D])‖ ≤
        ‖(stokesPressureForm D (poissonVolumeValue (q : H[D]))).comp X.subtypeL‖) →
      ∀ {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
        (φ : Basis v ℝ X) (ψ : Basis p ℝ P)
        (W : EnclosedPCDWind (hD.boundaryData hb)) (_hW : ‖W.toLp‖ ≤ ω),
      let K₀ := stokesMatrixForms D φ (enclosedPCDVolumeBasis ψ) 0
      let A := K₀.velocity
      let B := K₀.divergence
      let Q := pcdPressureMass D ψ
      let shapes := fun i => (ψ i : H[D])
      let Ap := pressureLaplacianMatrix D shapes
      let Fp := pressureConvectionDiffusionMatrix D ν W.toLp shapes
      let S := pressureConvectionDiffusionPreconditioner Q Fp Ap
      ∀ F : Matrix v v ℝ,
      (∀ u, η * (u ⬝ᵥ (A *ᵥ u)) ≤ u ⬝ᵥ (F *ᵥ u)) →
      (∀ u v, (v ⬝ᵥ (F *ᵥ u)) ^ 2 ≤ L ^ 2 * (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v))) →
      let K := navierStokesSystemMatrix F B 0
      let M := navierStokesBlockTriangular F B S
      IsUnit M ∧ ∀ (μ : ℂ) (x : (v ⊕ p) → ℂ), x ≠ 0 →
        complexify K *ᵥ x = μ • (complexify M *ᵥ x) → c₁ ≤ ‖μ‖ ∧ ‖μ‖ ≤ c₂ := by
  obtain ⟨C, hC, hPoincare⟩ := enclosedPCD_volumeMean_poincare_lipschitz D hD hb hc
  let a := ν / (1 + C * ω / ν)
  let b := ν + C * ω
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb₀ : 0 ≤ b := by dsimp only [b]; positivity
  refine ⟨min 1 (a * (η * β ^ 2 / L ^ 2)), max 1 (b * ((1 : ℝ) ^ 2 / η)),
    lt_min zero_lt_one (by positivity), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro X P hX hmean hstab v p _ _ _ _ φ ψ W hW K₀ A B Q shapes Ap Fp S F hcoer hcont K M
  let tr := hD.traceFamily hb
  have hd : SobolevEuclidean.HasSmoothDensity 2 2 D := hD.hasSmoothDensity hb ENNReal.ofNat_ne_top
  let ζ := enclosedPCDVolumeBasis ψ
  have hA : A.PosDef :=
    stokesMatrixForms_velocity_posDef_of_zeroTrace_dimension D hb φ ζ 0
      (fun u i => hX u.property i)
  have hQ : Q.PosDef := pcdPressureMass_posDef ψ
  have hP (q : P) := hPoincare q (hmean q)
  obtain ⟨hAp, hFp, htransport⟩ :=
    enclosedPCD_pressure_transport_boundedWind_massBounds D tr hd W ψ hν hC.le hP
  have hS (q : p → ℝ) :
      β ^ 2 * (q ⬝ᵥ (Q *ᵥ q)) ≤ q ⬝ᵥ (Chapter03.stokesPressureSchur A B *ᵥ q) ∧
        q ⬝ᵥ (Chapter03.stokesPressureSchur A B *ᵥ q) ≤ (1 : ℝ) ^ 2 * (q ⬝ᵥ (Q *ᵥ q)) := by
    let z := ψ.equivFun.symm q
    have hz : (ζ.equivFun.symm q : StokesPressure D) = poissonVolumeValue (z : H[D]) := by
      let Y := P.map (poissonVolumeValue : H[D] →L[ℝ] StokesPressure D).toLinearMap
      let L := (poissonVolumeValue : H[D] →L[ℝ] StokesPressure D).toLinearMap.comp P.subtype
      change Y.subtype ((enclosedPCDVolumeBasis ψ).equivFun.symm q) = L (ψ.equivFun.symm q)
      simp only [Basis.equivFun_symm_apply, map_sum, map_smul]
      rfl
    have hlo := stokesMatrixForms_schur_lower_of_weakInfSup φ ζ 0 hA hβ.le q
      (by rw [hz]; exact hstab z)
    have hhi := stokesMatrixForms_schur_upper_dirichlet_dimension D φ ζ 0
      (fun u => hX u.property) hA q
    have hmass : K₀.pressureMass = Q := enclosedPCDVolumeBasis_mass φ ψ
    change β ^ 2 * (q ⬝ᵥ (K₀.pressureMass *ᵥ q)) ≤
      q ⬝ᵥ (Chapter03.stokesPressureSchur A B *ᵥ q) at hlo
    change q ⬝ᵥ (Chapter03.stokesPressureSchur A B *ᵥ q) ≤
      q ⬝ᵥ (K₀.pressureMass *ᵥ q) at hhi
    rw [hmass] at hlo hhi
    simpa only [one_pow, one_mul] using And.intro hlo hhi
  have ha' : a ≤ ν / (1 + C * ‖W.toLp‖ / ν) := by
    apply div_le_div_of_nonneg_left hν.le (by positivity)
    gcongr
  have hb' : ν + C * ‖W.toLp‖ ≤ b :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hW hC.le)
  have hT (q : p → ℝ) :
      a * √(q ⬝ᵥ (Q *ᵥ q)) ≤
        √(((Ap⁻¹ * Fp) *ᵥ q) ⬝ᵥ (Q *ᵥ ((Ap⁻¹ * Fp) *ᵥ q))) ∧
      √(((Ap⁻¹ * Fp) *ᵥ q) ⬝ᵥ (Q *ᵥ ((Ap⁻¹ * Fp) *ᵥ q))) ≤ b * √(q ⬝ᵥ (Q *ᵥ q)) := by
    simp only [← mulVec_mulVec]
    have h := htransport q
    exact ⟨(mul_le_mul_of_nonneg_right ha' (Real.sqrt_nonneg _)).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_right hb' (Real.sqrt_nonneg _))⟩
  have hF : IsUnit F := by
    apply isUnit_of_posDef_hermitianPart
    apply (posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos F).mpr
    intro u hu
    have hAu : 0 < u ⬝ᵥ (A *ᵥ u) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hu
    simpa only [RCLike.re_to_real, star_trivial] using (mul_pos hη hAu).trans_le (hcoer u)
  have hSunit : IsUnit S := (hQ.isUnit.mul (isUnit_nonsing_inv_iff.mpr hFp)).mul hAp.isUnit
  have hM : IsUnit M := isUnit_fromBlocks_zero₂₁.mpr ⟨hF, hSunit.neg⟩
  refine ⟨hM, fun μ x hx he => ?_⟩
  have hm := pencilVector_mem_spectrum K M hM hx he
  exact (pcd_triangular_spectrum_annulus hA hQ B hη hL (Γ := 1) zero_le_one hcoer hcont
    hS Ap Fp hAp.isUnit hFp ha hb₀ hβ hT hm).2

end

end ElmanSilvesterWathen.Chapter09
