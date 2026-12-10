/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Differentiable
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section07.SmoothedFischerBurmeister

/-!
# Smoothed mixed complementarity residual and its derivative
-/

open Set Complementarity Complementarity.InteriorPoint ContinuousLinearMap

namespace FacchineiPang.Chapter11

variable {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

local notation "V" => EuclideanSpace ℝ ι
local notation "W" => WithLp 2 (V × Z)
local notation "P" => V × V × Z

/-- The smoothed complementarity block in §11.7 of [facchinei2003finite]. -/
noncomputable def smoothedComplementarityResidual (μ : ℝ) (p : P) : V :=
  WithLp.toLp 2 (fun i => smoothedFischerBurmeister μ (p.1 i) (p.2.1 i))

/-- The smoothed augmented field in §11.7 of [facchinei2003finite]. -/
noncomputable def smoothedMixedResidual (H : P → W) (μ : ℝ) (p : P) :
    WithLp 2 (V × W) :=
  WithLp.toLp 2 (smoothedComplementarityResidual μ p, H p)

omit [InnerProductSpace ℝ Z] in
/-- Zeros of the smoothed mixed residual are nonnegative mixed pairs
with common complementary product and vanishing field. -/
theorem smoothedMixedResidual_eq_zero_iff {H : P → W} {μ : ℝ} {p : P} (hμ : 0 ≤ μ) :
    smoothedMixedResidual H μ p = 0 ↔
      p ∈ domain ι Z ∧ (∀ i, p.1 i * p.2.1 i = μ) ∧ H p = 0 := by
  rw [smoothedMixedResidual, WithLp.toLp_eq_zero]
  change (smoothedComplementarityResidual μ p, H p) = (0, 0) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨hprod, hH⟩
    have hi (i : ι) := (smoothedFischerBurmeister_eq_zero_iff hμ).mp
      (congrArg (fun x : V => x i) hprod)
    exact ⟨⟨fun i => (hi i).1, fun i => (hi i).2.1, mem_univ _⟩, fun i => (hi i).2.2, hH⟩
  · rintro ⟨hp, hp₀, hH⟩
    refine ⟨?_, hH⟩
    ext i
    exact (smoothedFischerBurmeister_eq_zero_iff hμ).mpr ⟨hp.1 i, hp.2.1 i, hp₀ i⟩

omit [InnerProductSpace ℝ Z] in
/-- The squared norm of the mixed residual is the sum of the field
residual and the coordinatewise squared complementarity residuals. -/
theorem smoothedMixedResidual_sq (H : P → W) (μ : ℝ) (p : P) :
    ‖smoothedMixedResidual H μ p‖ ^ 2 =
      ‖H p‖ ^ 2 + ∑ i, smoothedFischerBurmeister μ (p.1 i) (p.2.1 i) ^ 2 := by
  rw [smoothedMixedResidual, WithLp.prod_norm_sq_eq_of_L2]
  rw [EuclideanSpace.norm_sq_eq]
  simp [smoothedComplementarityResidual, Real.norm_eq_abs, sq_abs, add_comm]

omit [InnerProductSpace ℝ Z] in
/-- A change of smoothing parameter affects the squared mixed residual
by at most the scalar estimate times the number of pairs. -/
theorem abs_smoothedMixedResidual_sq_sub_le (H : P → W) {μ ν : ℝ}
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (p : P) :
    |‖smoothedMixedResidual H μ p‖ ^ 2 - ‖smoothedMixedResidual H ν p‖ ^ 2| ≤
      ((2 + 2 * Real.sqrt 2) * Fintype.card ι) * |μ - ν| := by
  rw [smoothedMixedResidual_sq, smoothedMixedResidual_sq, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, (2 + 2 * Real.sqrt 2) * |μ - ν| :=
      Finset.sum_le_sum (fun i _ => lemma_11_7_1_c_corrected hμ hν (p.1 i) (p.2.1 i))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private noncomputable def smoothedRadicand (μ : ℝ) (p : P) (i : ι) : ℝ :=
  p.1 i ^ 2 + p.2.1 i ^ 2 + 2 * μ

private noncomputable def firstCoord (i : ι) : P →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (fst ℝ V (V × Z))

private noncomputable def secondCoord (i : ι) : P →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp ((fst ℝ V Z).comp (snd ℝ V (V × Z)))

/-- The derivative of the smoothed complementarity block has the two
diagonal coefficients from Lemma 11.7.3. -/
noncomputable def smoothedMixedDerivative (μ : ℝ) (p : P) : P →L[ℝ] V :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      (p.1 i / Real.sqrt (smoothedRadicand μ p i) - 1) • firstCoord i +
      (p.2.1 i / Real.sqrt (smoothedRadicand μ p i) - 1) • secondCoord i)

omit [Fintype ι] in
/-- The derivative acts coordinatewise on the two complementary blocks. -/
theorem smoothedMixedDerivative_apply (μ : ℝ) (p d : P) (i : ι) :
    smoothedMixedDerivative μ p d i =
      (p.1 i / Real.sqrt (p.1 i ^ 2 + p.2.1 i ^ 2 + 2 * μ) - 1) * d.1 i +
      (p.2.1 i / Real.sqrt (p.1 i ^ 2 + p.2.1 i ^ 2 + 2 * μ) - 1) * d.2.1 i := rfl

omit [Fintype ι] in
/-- Differentiating the smoothed mixed residual adjoins the coordinate
derivative to the derivative of the field. -/
theorem hasFDerivAt_smoothedMixedResidual [Finite ι] {H : P → W} {p : P} {μ : ℝ} (hμ : 0 < μ)
    {D : P →L[ℝ] W} (hH : HasFDerivAt H D p) :
    HasFDerivAt (smoothedMixedResidual H μ)
      ((WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap.comp
        ((smoothedMixedDerivative μ p).prod D)) p := by
  let := Fintype.ofFinite ι
  have hF : HasFDerivAt (smoothedComplementarityResidual μ) (smoothedMixedDerivative μ p) p := by
    let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap
    apply T.hasFDerivAt.comp p
    apply hasFDerivAt_pi.mpr
    intro i
    have h₁ := (firstCoord (Z := Z) i).hasFDerivAt (x := p)
    have h₂ := (secondCoord (Z := Z) i).hasFDerivAt (x := p)
    have hb : 0 < smoothedRadicand μ p i := by unfold smoothedRadicand; positivity
    have h := (((((h₁.pow 2).add (h₂.pow 2)).add_const (2 * μ)).sqrt hb.ne').sub h₁).sub h₂
    convert h using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro d
      simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, pow_one,
        show (2 - 1 : ℕ) = 1 by decide, Pi.add_apply, nsmul_eq_mul, Nat.cast_ofNat]
      change (p.1 i / Real.sqrt (smoothedRadicand μ p i) - 1) * d.1 i +
          (p.2.1 i / Real.sqrt (smoothedRadicand μ p i) - 1) * d.2.1 i =
        (1 / (2 * Real.sqrt (smoothedRadicand μ p i))) *
          (2 * p.1 i * d.1 i + 2 * p.2.1 i * d.2.1 i) - d.1 i - d.2.1 i
      ring
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap.hasFDerivAt.comp p
    (hF.prodMk hH)

omit [Fintype ι] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] in
private theorem smoothed_negative_coefficients {μ : ℝ} (hμ : 0 < μ) (p : P) (i : ι) :
    0 < 1 - p.1 i / Real.sqrt (smoothedRadicand μ p i) ∧
      0 < 1 - p.2.1 i / Real.sqrt (smoothedRadicand μ p i) := by
  have hb : 0 < smoothedRadicand μ p i := by unfold smoothedRadicand; positivity
  have hr : 0 < Real.sqrt (smoothedRadicand μ p i) := Real.sqrt_pos.2 hb
  have hs := Real.sq_sqrt hb.le
  change (Real.sqrt (smoothedRadicand μ p i)) ^ 2 = p.1 i ^ 2 + p.2.1 i ^ 2 + 2 * μ at hs
  constructor <;> apply sub_pos.mpr <;> apply (div_lt_one hr).mpr <;>
    apply lt_of_le_of_lt (le_abs_self _) <;> apply abs_lt_of_sq_lt_sq _ hr.le
  · nlinarith only [hs, hμ, sq_nonneg (p.2.1 i)]
  · nlinarith only [hs, hμ, sq_nonneg (p.1 i)]

/-- Lemma 11.7.3 of [facchinei2003finite]. A mixed P₀ Jacobian makes
the smoothed augmented derivative invertible at every positive parameter. -/
theorem lemma_11_7_3 [FiniteDimensional ℝ Z] {H : P → W}
    {p : P} {μ : ℝ} (hμ : 0 < μ) (hH : DifferentiableAt ℝ H p)
    (hP : IsMixedPZero (firstBlock (fderiv ℝ H p).toLinearMap)
      (secondBlock (fderiv ℝ H p).toLinearMap) (freeBlock (fderiv ℝ H p).toLinearMap)) :
    ∃ A : P ≃L[ℝ] WithLp 2 (V × W),
      fderiv ℝ (smoothedMixedResidual H μ) p = A.toContinuousLinearMap := by
  let D := fderiv ℝ H p
  let J := (smoothedMixedDerivative μ p).prod D
  have hinj : Function.Injective J := by
    change Function.Injective J.toLinearMap
    rw [← LinearMap.ker_eq_bot (f := J.toLinearMap), LinearMap.ker_eq_bot']
    intro d hd
    have hd₁ : smoothedMixedDerivative μ p d = 0 := congrArg Prod.fst hd
    have hd₂ : D d = 0 := congrArg Prod.snd hd
    have hs : firstBlock D.toLinearMap (WithLp.ofLp d.1) +
        secondBlock D.toLinearMap (WithLp.ofLp d.2.1) + freeBlock D.toLinearMap d.2.2 = 0 := by
      change D (d.1, 0) + D (0, d.2.1, 0) + D (0, 0, d.2.2) = 0
      rw [← map_add, ← map_add]
      simpa only [Prod.mk_add_mk, add_zero, zero_add] using hd₂
    obtain ⟨ha, hb, hc⟩ := isMixedPZero_iff_positive_augmentation.mp hP
      (fun i => 1 - p.1 i / Real.sqrt (smoothedRadicand μ p i))
      (fun i => 1 - p.2.1 i / Real.sqrt (smoothedRadicand μ p i))
      (fun i => (smoothed_negative_coefficients hμ p i).1)
      (fun i => (smoothed_negative_coefficients hμ p i).2)
      (WithLp.ofLp d.1) (WithLp.ofLp d.2.1) d.2.2 (fun i => by
        have hi := congrArg (fun q : V => q i) hd₁
        rw [smoothedMixedDerivative_apply, PiLp.zero_apply] at hi
        change (1 - p.1 i / Real.sqrt (smoothedRadicand μ p i)) * d.1 i +
          (1 - p.2.1 i / Real.sqrt (smoothedRadicand μ p i)) * d.2.1 i = 0
        change (p.1 i / Real.sqrt (smoothedRadicand μ p i) - 1) * d.1 i +
          (p.2.1 i / Real.sqrt (smoothedRadicand μ p i) - 1) * d.2.1 i = 0 at hi
        linear_combination -hi) hs
    exact Prod.ext ((WithLp.equiv 2 (ι → ℝ)).injective ha)
      (Prod.ext ((WithLp.equiv 2 (ι → ℝ)).injective hb) hc)
  let e : P ≃ₗ[ℝ] V × W := (LinearEquiv.refl ℝ V).prodCongr
    (WithLp.linearEquiv 2 ℝ (V × Z)).symm
  let A := ((LinearEquiv.ofInjectiveEndo (e.symm.toLinearMap.comp J.toLinearMap)
    (e.symm.injective.comp hinj)).trans e).toContinuousLinearEquiv
  refine ⟨A.trans (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm,
    (hasFDerivAt_smoothedMixedResidual hμ hH.hasFDerivAt).fderiv.trans ?_⟩
  apply ContinuousLinearMap.ext
  intro d
  change WithLp.toLp 2 (J d) = WithLp.toLp 2 (e (e.symm (J d)))
  rw [e.apply_symm_apply]

end FacchineiPang.Chapter11
