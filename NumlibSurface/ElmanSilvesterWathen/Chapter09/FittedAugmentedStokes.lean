/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedTaylorHoodSchur
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section04

/-!
# Augmented pressure preconditioning for fitted enclosed Stokes flow

The zero-wind velocity block is the viscosity times the physical stiffness.
The augmented pressure block has explicit mass-relative form and spectral
bounds at every positive viscosity. On the fitted enclosed Taylor–Hood
family the constants come from the actual mean-zero pressure stability.

The physical specialization uses the full gauged pressure mass. The general
comparison also accepts a pressure approximation with stated form bounds.
-/

open Matrix MeasureTheory TopologicalSpace
open scoped Matrix

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03

noncomputable section

local notation "V" => FlowSpace 2
private abbrev pressureQuadraticForm {i : Type*} [Fintype i]
    (D : Matrix i i ℝ) (q : i → ℝ) : ℝ := q ⬝ᵥ (D *ᵥ q)

local notation "form" => pressureQuadraticForm

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

private theorem pressureForm_smul {i : Type*} [Fintype i] (c : ℝ) (D : Matrix i i ℝ)
    (x : i → ℝ) : x ⬝ᵥ ((c • D) *ᵥ x) = c * (x ⬝ᵥ (D *ᵥ x)) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem pressureForm_add {i : Type*} [Fintype i] (D E : Matrix i i ℝ)
    (x : i → ℝ) : x ⬝ᵥ ((D + E) *ᵥ x) = (x ⬝ᵥ (D *ᵥ x)) + (x ⬝ᵥ (E *ᵥ x)) := by
  rw [add_mulVec, dotProduct_add]

private theorem inv_smul_posDef {i : Type*} [Fintype i] [DecidableEq i]
    {D : Matrix i i ℝ} (hD : D.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • D)⁻¹ = c⁻¹ • D⁻¹ := by
  apply inv_eq_left_inv
  rw [smul_mul_smul, inv_mul_cancel₀ hc.ne', one_smul,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hD.isUnit)]

/-- **Section 9.4**, following (9.80) of [elman2014finite], at zero wind.
If the unscaled viscous Schur form is between `a • T` and `b • T`, the
augmented inverse form is between `(ν / b + γ) • T⁻¹` and
`(ν / a + γ) • T⁻¹`. Inverting gives the reciprocal direct form bounds.
The pressure coordinate space has already been gauged. -/
theorem augmentedStokesPressureMass_bounds {A : Matrix n n ℝ} {B : Matrix p n ℝ}
    {T : Matrix p p ℝ} (hA : A.PosDef) (hT : T.PosDef) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hform : ∀ q, a * form T q ≤ form (Chapter04.stokesPressureSchur A B 0) q ∧
      form (Chapter04.stokesPressureSchur A B 0) q ≤ b * form T q)
    {ν γ : ℝ} (hν : 0 < ν) (hγ : 0 ≤ γ) :
    let F := ν • A
    let G := F + γ • (Bᵀ * T⁻¹ * B)
    let S := augmentedNavierStokesSchurComplement F B T γ
    G.PosDef ∧ S.PosDef ∧
      (∀ q, (ν / b + γ) * form T⁻¹ q ≤ form S⁻¹ q ∧
        form S⁻¹ q ≤ (ν / a + γ) * form T⁻¹ q) ∧
      (∀ q, (ν / a + γ)⁻¹ * form T q ≤ form S q ∧
        form S q ≤ (ν / b + γ)⁻¹ * form T q) := by
  let S₀ := Chapter04.stokesPressureSchur A B 0
  let F := ν • A
  let G := F + γ • (Bᵀ * T⁻¹ * B)
  let S := augmentedNavierStokesSchurComplement F B T γ
  have hS₀ : S₀.PosDef :=
    PosDef.of_dotProduct_mulVec_pos (Chapter04.stokesPressureSchur_posSemidef hA B).1
      (fun q hq => (mul_pos ha (by simpa using hT.dotProduct_mulVec_pos hq)).trans_le
        ((hform q).1))
  have hB : Function.Injective Bᵀ.mulVec := by
    intro x y hxy
    apply hS₀.mulVec_injective
    change S₀ *ᵥ x = S₀ *ᵥ y
    simp only [S₀, Chapter04.stokesPressureSchur, add_zero, ← mulVec_mulVec]
    exact congrArg (fun q => B *ᵥ (A⁻¹ *ᵥ q)) hxy
  have hF : F.PosDef := hA.smul hν
  have hGram : (Bᵀ * T⁻¹ * B).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hT.inv.posSemidef.conjTranspose_mul_mul_same B
  have hG : G.PosDef := hF.add_posSemidef (hGram.smul hγ)
  have hS : S.PosDef := by
    change (navierStokesSchurComplement G B 0).PosDef
    exact Chapter04.stokesPressureSchur_posDef hG hB PosSemidef.zero
  have hSF : navierStokesSchurComplement F B 0 = ν⁻¹ • S₀ := by
    simp [F, S₀, navierStokesSchurComplement, Chapter04.stokesPressureSchur,
      inv_smul_posDef hA hν, Matrix.mul_smul, Matrix.smul_mul]
  have hinv : S⁻¹ = ν • S₀⁻¹ + γ • T⁻¹ := by
    have hSF' : (navierStokesSchurComplement F B 0).PosDef := by
      rw [hSF]
      exact hS₀.smul (inv_pos.mpr hν)
    rw [show S⁻¹ = _ from augmentedNavierStokesSchurComplement_inv F B T γ
      hF.isUnit hG.isUnit hSF'.isUnit, hSF, inv_smul_posDef hS₀ (inv_pos.mpr hν), inv_inv]
  have haInv (q : p → ℝ) : form S₀⁻¹ q ≤ a⁻¹ * form T⁻¹ q := by
    have h := (Chapter04.lemma_4_6 (hT.smul ha) hS₀).mp
      (fun x => by rw [pressureForm_smul]; exact (hform x).1) q
    rwa [inv_smul_posDef hT ha, pressureForm_smul] at h
  have hbInv (q : p → ℝ) : b⁻¹ * form T⁻¹ q ≤ form S₀⁻¹ q := by
    have h := (Chapter04.lemma_4_6 hS₀ (hT.smul hb)).mp
      (fun x => by rw [pressureForm_smul]; exact (hform x).2) q
    rwa [inv_smul_posDef hT hb, pressureForm_smul] at h
  have hInverse (q : p → ℝ) :
      (ν / b + γ) * form T⁻¹ q ≤ form S⁻¹ q ∧
        form S⁻¹ q ≤ (ν / a + γ) * form T⁻¹ q := by
    simp only [pressureQuadraticForm, hinv, pressureForm_add, pressureForm_smul]
    constructor
    · have h := mul_le_mul_of_nonneg_left (hbInv q) hν.le
      rw [div_eq_mul_inv, add_mul, mul_assoc]
      exact add_le_add h le_rfl
    · have h := mul_le_mul_of_nonneg_left (haInv q) hν.le
      rw [div_eq_mul_inv, add_mul, mul_assoc]
      exact add_le_add h le_rfl
  refine ⟨hG, hS, hInverse, fun q => ⟨?_, ?_⟩⟩
  · have hc : 0 < ν / a + γ := add_pos_of_pos_of_nonneg (div_pos hν ha) hγ
    have h := (Chapter04.lemma_4_6 hS.inv (hT.inv.smul hc)).mp
      (fun x => by rw [pressureForm_smul]; exact (hInverse x).2) q
    rwa [inv_smul_posDef hT.inv hc, nonsing_inv_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp
      hT.isUnit), nonsing_inv_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hS.isUnit),
      pressureForm_smul] at h
  · have hc : 0 < ν / b + γ := add_pos_of_pos_of_nonneg (div_pos hν hb) hγ
    have h := (Chapter04.lemma_4_6 (hT.inv.smul hc) hS.inv).mp
      (fun x => by rw [pressureForm_smul]; exact (hInverse x).1) q
    rwa [inv_smul_posDef hT.inv hc, nonsing_inv_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp
      hT.isUnit), nonsing_inv_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hS.isUnit),
      pressureForm_smul] at h

/-- The full complex spectrum of the scaled inverse-mass pressure
preconditioner at zero wind is real and obeys the mass-relative bounds. -/
theorem augmentedStokesPressureMass_spectrum {A : Matrix n n ℝ} {B : Matrix p n ℝ}
    {T : Matrix p p ℝ} (hA : A.PosDef) (hT : T.PosDef) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hform : ∀ q, a * form T q ≤ form (Chapter04.stokesPressureSchur A B 0) q ∧
      form (Chapter04.stokesPressureSchur A B 0) q ≤ b * form T q)
    {ν γ : ℝ} (hν : 0 < ν) (hγ : 0 ≤ γ) :
    let S := augmentedNavierStokesSchurComplement (ν • A) B T γ
    spectrum ℂ (complexify (augmentedNavierStokesInverseMassModel T ν γ * S)) ⊆
      Complex.ofReal '' Set.Icc ((ν + γ) / (ν / a + γ)) ((ν + γ) / (ν / b + γ)) := by
  let S := augmentedNavierStokesSchurComplement (ν • A) B T γ
  let P := (ν + γ)⁻¹ • T
  have hpos : 0 < ν + γ := add_pos_of_pos_of_nonneg hν hγ
  have hP : P.PosDef := hT.smul (inv_pos.mpr hpos)
  obtain ⟨_, hS, _, hs⟩ := augmentedStokesPressureMass_bounds hA hT ha hb hform hν hγ
  have he : P⁻¹ = augmentedNavierStokesInverseMassModel T ν γ := by
    rw [show P = (ν + γ)⁻¹ • T from rfl, inv_smul_posDef hT (inv_pos.mpr hpos), inv_inv]
    rfl
  have hscale (d : ℝ) : (ν + γ) / d * (ν + γ)⁻¹ = d⁻¹ := by
    rw [div_eq_mul_inv, mul_comm _ (ν + γ)⁻¹, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  change spectrum ℂ (complexify (augmentedNavierStokesInverseMassModel T ν γ * S)) ⊆ _
  rw [← he]
  refine spectrum_inv_mul_subset_of_posDef hS.1 hP (fun q => ?_) (fun q => ?_)
  · rw [dotProduct_comm (P *ᵥ q), dotProduct_comm (S *ᵥ q)]
    change _ * form ((ν + γ)⁻¹ • T) q ≤ _
    simp only [pressureQuadraticForm, pressureForm_smul, ← mul_assoc, hscale]
    exact (hs q).1
  · rw [dotProduct_comm (P *ᵥ q), dotProduct_comm (S *ᵥ q)]
    change _ ≤ _ * form ((ν + γ)⁻¹ • T) q
    simp only [pressureQuadraticForm, pressureForm_smul, ← mul_assoc, hscale]
    exact (hs q).2

/-- The lower spectral endpoint lies between the unaugmented lower
constant and one for any nonnegative augmentation. -/
theorem augmentedStokesPressure_lowerEndpoint_bounds {a ν γ : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hν : 0 < ν) (hγ : 0 ≤ γ) :
    a ≤ (ν + γ) / (ν / a + γ) ∧ (ν + γ) / (ν / a + γ) ≤ 1 := by
  have hden : 0 < ν / a + γ := add_pos_of_pos_of_nonneg (div_pos hν ha) hγ
  constructor
  · rw [le_div_iff₀ hden, mul_add, mul_div_cancel₀ _ ha.ne']
    exact add_le_add le_rfl (mul_le_of_le_one_left hγ ha₁)
  · rw [div_le_iff₀ hden, one_mul]
    exact add_le_add (by rw [le_div_iff₀ ha]; exact mul_le_of_le_one_right hν.le ha₁) le_rfl

/-- For the source choice `γ = 1 / ν`, the zero-wind lower endpoint
differs from one by at most `(1 - a) / a * ν²`. -/
theorem augmentedStokesPressure_tunedEndpoint_gap {a ν : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hν : 0 < ν) :
    1 - (ν + ν⁻¹) / (ν / a + ν⁻¹) ≤ (1 - a) / a * ν ^ 2 := by
  have hden : 0 < ν / a + ν⁻¹ := by positivity
  have hgap : (1 - (ν + ν⁻¹) / (ν / a + ν⁻¹)) * (ν / a + ν⁻¹) =
      ((1 - a) / a) * ν := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hden.ne']
    field_simp [ha.ne']
    ring
  have hc : 0 ≤ (1 - a) / a := div_nonneg (sub_nonneg.mpr ha₁) ha.le
  have hm : ν⁻¹ ≤ ν / a + ν⁻¹ := le_add_of_nonneg_left (by positivity)
  apply le_of_mul_le_mul_right _ hden
  rw [hgap]
  calc
    _ = ((1 - a) / a * ν ^ 2) * ν⁻¹ := by
      rw [pow_two, ← mul_assoc, mul_assoc ((1 - a) / a * ν), mul_inv_cancel₀ hν.ne', mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

/-- **Section 9.4**, following (9.80) of [elman2014finite]. The
nonsymmetric pressure spectrum is obtained from the unaugmented inverse
Schur spectrum in the chosen pressure mass. The transfer applies to an
Oseen matrix whenever the displayed blocks are invertible. -/
theorem augmentedNavierStokes_pressureSpectrum_transfer
    (F : Matrix n n ℝ) (B : Matrix p n ℝ) (T : Matrix p p ℝ) (ν γ : ℝ)
    (hF : IsUnit F) (hG : IsUnit (F + γ • (Bᵀ * T⁻¹ * B)))
    (hT : IsUnit T) (hS : IsUnit (navierStokesSchurComplement F B 0))
    (hSa : IsUnit (augmentedNavierStokesSchurComplement F B T γ)) (hνγ : ν + γ ≠ 0) :
    let S := navierStokesSchurComplement F B 0
    let Sa := augmentedNavierStokesSchurComplement F B T γ
    spectrum ℂ (complexify (augmentedNavierStokesInverseMassModel T ν γ * Sa)) ⊆
      (fun z : ℂ => ((ν : ℂ) + γ) / (z + γ)) '' spectrum ℂ (complexify (S⁻¹ * T)) := by
  let S := navierStokesSchurComplement F B 0
  let Sa := augmentedNavierStokesSchurComplement F B T γ
  let U := augmentedNavierStokesInverseMassModel T ν γ * Sa
  let L := S⁻¹ * T
  have hTd := (isUnit_iff_isUnit_det T).mp hT
  have hSad := (isUnit_iff_isUnit_det Sa).mp hSa
  have he : L + γ • 1 = Sa⁻¹ * T := by
    rw [show Sa⁻¹ = S⁻¹ + γ • T⁻¹ from
      augmentedNavierStokesSchurComplement_inv F B T γ hF hG hS,
      Matrix.add_mul, Matrix.smul_mul, nonsing_inv_mul _ hTd]
  have hp : (L + γ • 1) * U = (ν + γ) • 1 := by
    rw [he]
    change (Sa⁻¹ * T) * (((ν + γ) • T⁻¹) * Sa) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc Sa⁻¹ T,
      ← Matrix.mul_assoc T T⁻¹ Sa, mul_nonsing_inv _ hTd, Matrix.one_mul,
      nonsing_inv_mul _ hSad]
  have hpC : (complexify L + (γ : ℂ) • 1) * complexify U =
      ((ν : ℂ) + γ) • 1 := by
    simpa only [complexify_mul, complexify_add, complexify_smul, complexify_one,
      Complex.ofReal_add] using congrArg complexify hp
  change spectrum ℂ (complexify U) ⊆
    (fun z : ℂ => ((ν : ℂ) + (γ : ℂ)) / (z + (γ : ℂ))) '' spectrum ℂ (complexify L)
  intro μ hμ
  obtain ⟨x, hx, heig⟩ :=
    (mem_spectrum_iff_exists_mulVec_eq_smul (complexify U) μ).mp hμ
  have hcomp := congrArg (fun M : Matrix p p ℂ => M *ᵥ x) hpC
  rw [← mulVec_mulVec, heig, mulVec_smul, add_mulVec, smul_mulVec, one_mulVec,
    smul_mulVec, one_mulVec] at hcomp
  have hpos : (ν : ℂ) + γ ≠ 0 := by exact_mod_cast hνγ
  have hμ₀ : μ ≠ 0 := by
    rintro rfl
    exact (smul_ne_zero hpos hx) (by simpa only [zero_smul] using hcomp.symm)
  let z : ℂ := ((ν : ℂ) + γ) / μ - γ
  have hz : complexify L *ᵥ x = z • x := by
    have h := congrArg (fun y : p → ℂ => μ⁻¹ • y) hcomp
    simp only [smul_smul, inv_mul_cancel₀ hμ₀, one_smul] at h
    change _ = (((ν : ℂ) + γ) / μ - γ) • x
    rw [sub_smul, div_eq_mul_inv, mul_comm ((ν : ℂ) + γ), ← h, add_sub_cancel_right]
  refine ⟨z, (mem_spectrum_iff_exists_mulVec_eq_smul (complexify L) z).mpr ⟨x, hx, hz⟩, ?_⟩
  change ((ν : ℂ) + γ) / ((((ν : ℂ) + γ) / μ - γ) + γ) = μ
  rw [sub_add_cancel]
  field_simp [hpos, hμ₀]

/-- At the source tuning `γ = 1 / ν`, the inverse Schur spectral bounds
give an annulus in the pressure mass. The upper radius allows for a mass
comparison constant `b ≥ 1`. -/
theorem augmentedNavierStokes_tunedPressureSpectrum_annulus_of_massComparison
    (F : Matrix n n ℝ) (B : Matrix p n ℝ) (T : Matrix p p ℝ) {ν b C : ℝ}
    (hν : 0 < ν) (hb : 1 ≤ b) (hC : 0 ≤ C)
    (hF : IsUnit F) (hG : IsUnit (F + ν⁻¹ • (Bᵀ * T⁻¹ * B))) (hT : IsUnit T)
    (hS : IsUnit (navierStokesSchurComplement F B 0))
    (hSa : IsUnit (augmentedNavierStokesSchurComplement F B T ν⁻¹))
    (hσ : ∀ z ∈ spectrum ℂ (complexify ((navierStokesSchurComplement F B 0)⁻¹ * T)),
      ν / b ≤ z.re ∧ ‖z‖ ≤ C * (ν + ν⁻¹)) :
    ∀ μ ∈ spectrum ℂ (complexify (augmentedNavierStokesInverseMassModel T ν ν⁻¹ *
      augmentedNavierStokesSchurComplement F B T ν⁻¹)), (1 + C)⁻¹ ≤ ‖μ‖ ∧ ‖μ‖ ≤ b := by
  intro μ hμ
  have hc : 0 < ν + ν⁻¹ := by positivity
  have h := augmentedNavierStokes_pressureSpectrum_transfer F B T ν ν⁻¹ hF hG hT hS hSa hc.ne'
  obtain ⟨z, hz, rfl⟩ := h hμ
  obtain ⟨hre, habs⟩ := hσ z hz
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hl : ν / b + ν⁻¹ ≤ ‖z + (ν⁻¹ : ℝ)‖ := by
    calc
      _ ≤ (z + (ν⁻¹ : ℝ)).re := by
        rw [Complex.add_re, Complex.ofReal_re]
        exact add_le_add hre le_rfl
      _ ≤ _ := Complex.re_le_norm _
  have hh : ‖z + (ν⁻¹ : ℝ)‖ ≤ (1 + C) * (ν + ν⁻¹) := by
    calc
      _ ≤ ‖z‖ + ‖((ν⁻¹ : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ C * (ν + ν⁻¹) + ν⁻¹ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hν.le)]
        exact add_le_add habs le_rfl
      _ ≤ _ := by nlinarith
  rw [norm_div, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hden : 0 < ‖z + (ν⁻¹ : ℝ)‖ :=
    (add_pos (div_pos hν hb₀) (inv_pos.mpr hν)).trans_le hl
  refine ⟨(le_div_iff₀ hden).mpr ?_, (div_le_iff₀ hden).mpr ?_⟩
  · calc
      _ ≤ (1 + C)⁻¹ * ((1 + C) * (ν + ν⁻¹)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity : 1 + C ≠ 0), one_mul]
  · calc
      ν + ν⁻¹ ≤ b * (ν / b + ν⁻¹) := by
        rw [mul_add, mul_div_cancel₀ _ hb₀.ne']
        exact add_le_add_right (le_mul_of_one_le_left (inv_nonneg.mpr hν.le) hb) _
      _ ≤ b * _ := mul_le_mul_of_nonneg_left hl hb₀.le

/-- At the source tuning `γ = 1 / ν`, an inverse Schur spectral bound
of size `C (ν + 1 / ν)` and real part at least `ν` give a uniform
annulus for the preconditioned pressure spectrum. The hypotheses here
are on the working inverse Schur spectrum, including with nonzero wind. -/
theorem augmentedNavierStokes_tunedPressureSpectrum_annulus
    (F : Matrix n n ℝ) (B : Matrix p n ℝ) (T : Matrix p p ℝ) {ν C : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C)
    (hF : IsUnit F) (hG : IsUnit (F + ν⁻¹ • (Bᵀ * T⁻¹ * B))) (hT : IsUnit T)
    (hS : IsUnit (navierStokesSchurComplement F B 0))
    (hSa : IsUnit (augmentedNavierStokesSchurComplement F B T ν⁻¹))
    (hσ : ∀ z ∈ spectrum ℂ (complexify ((navierStokesSchurComplement F B 0)⁻¹ * T)),
      ν ≤ z.re ∧ ‖z‖ ≤ C * (ν + ν⁻¹)) :
    ∀ μ ∈ spectrum ℂ (complexify (augmentedNavierStokesInverseMassModel T ν ν⁻¹ *
      augmentedNavierStokesSchurComplement F B T ν⁻¹)), (1 + C)⁻¹ ≤ ‖μ‖ ∧ ‖μ‖ ≤ 1 := by
  apply augmentedNavierStokes_tunedPressureSpectrum_annulus_of_massComparison
    F B T hν le_rfl hC hF hG hT hS hSa
  simpa only [div_one] using hσ

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

set_option maxHeartbeats 800000 in
-- The actual mesh basis specializes the independently indexed pressure and velocity matrices.
/-- The physical enclosed Taylor–Hood family satisfies the augmented Stokes
form bounds and real pressure spectral interval at every positive viscosity.
The anchor fixes the coordinates of the physical mean-zero Q₁ basis.
The constant `a` depends on the domain and aspect bound, uniformly in the
mesh, the anchor, the viscosity, and the nonnegative augmentation. -/
theorem fittedTaylorHoodAugmentedStokes
    (Ω : Opens V) [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hbounded : Bornology.IsBounded (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hconnected : IsConnected (Ω : Set V)) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_R : PoissonRectangleSideRefinement M)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (anchor : M.Vertex),
      let K := Chapter04.stokesFittedTaylorHoodMatrices M anchor
      let Q := K.pressureMass
      ∀ {ν γ : ℝ}, 0 < ν → 0 ≤ γ →
      let S := augmentedNavierStokesSchurComplement (ν • K.velocity) K.divergence Q γ
      (ν • K.velocity + γ • (K.divergenceᵀ * Q⁻¹ * K.divergence)).PosDef ∧ S.PosDef ∧
      (∀ q, (ν + γ) * form Q⁻¹ q ≤ form S⁻¹ q ∧
        form S⁻¹ q ≤ (ν / a + γ) * form Q⁻¹ q) ∧
      (∀ q, (ν / a + γ)⁻¹ * form Q q ≤ form S q ∧
        form S q ≤ (ν + γ)⁻¹ * form Q q) ∧
      spectrum ℂ (complexify (augmentedNavierStokesInverseMassModel Q ν γ * S)) ⊆
        Complex.ofReal '' Set.Icc ((ν + γ) / (ν / a + γ)) 1 ∧
      spectrum ℂ (complexify (augmentedNavierStokesInverseMassModel Q ν γ * S)) ⊆
        Complex.ofReal '' Set.Icc a 1 := by
  obtain ⟨β, hβ, hstable⟩ :=
    Chapter04.stokesFittedTaylorHoodSchur Ω hLipschitz hbounded hreg hconnected hρ
  let a := min (β ^ 2) 1
  have ha : 0 < a := lt_min (pow_pos hβ 2) zero_lt_one
  refine ⟨a, ⟨ha, min_le_right _ _⟩, ?_⟩
  intro I _ _ M R hshape anchor K Q ν γ hν hγ S
  classical
  obtain ⟨hA, hQ, hS⟩ := hstable M R hshape (Chapter04.stokesFittedTaylorHoodVelocityBasis M)
    (Chapter04.stokesFittedTaylorHoodPressureBasis M anchor)
  change K.velocity.PosDef at hA
  change Q.PosDef at hQ
  have hform (q : {v : M.Vertex // v ≠ anchor} → ℝ) :
      a * form Q q ≤ form (Chapter04.stokesPressureSchur K.velocity K.divergence 0) q ∧
        form (Chapter04.stokesPressureSchur K.velocity K.divergence 0) q ≤ 1 * form Q q := by
    rw [one_mul]
    obtain ⟨hl, hu⟩ := hS q
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by
      simpa using hQ.posSemidef.dotProduct_mulVec_nonneg q)).trans hl, hu⟩
  obtain ⟨hG, hSA, hi, hf⟩ :=
    augmentedStokesPressureMass_bounds hA hQ ha zero_lt_one hform hν hγ
  have hsharp : spectrum ℂ (complexify (augmentedNavierStokesInverseMassModel Q ν γ * S)) ⊆
      Complex.ofReal '' Set.Icc ((ν + γ) / (ν / a + γ)) 1 := by
    simpa only [div_one, div_self (add_pos_of_pos_of_nonneg hν hγ).ne'] using
      augmentedStokesPressureMass_spectrum hA hQ ha zero_lt_one hform hν hγ
  refine ⟨hG, hSA, ?_, ?_, hsharp, hsharp.trans (Set.image_mono ?_)⟩
  · simpa only [div_one] using hi
  · simpa only [div_one] using hf
  · intro r hr
    exact ⟨(augmentedStokesPressure_lowerEndpoint_bounds ha (min_le_right _ _) hν hγ).1.trans hr.1,
      hr.2⟩

end

end ElmanSilvesterWathen.Chapter09
