/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.PDE.Elliptic.MaximumPrinciple
import NumlibSurface.ElmanSilvesterWathen.Chapter06.ConstantWindInteriorRegularity
import NumlibSurface.ElmanSilvesterWathen.Chapter06.TiltedJumpWeakCorrection

/-!
# Elman, Silvester and Wathen, Chapter 6: The distributional equation of the tilted problem with exact Dirichlet jumps

This module accompanies Chapter 6 of [elman2014finite]. The physical candidate is the sum of the
exact jump lift and its homogeneous-trace finite-energy correction.
-/

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 Chapter03 EuclideanSpace Filter InnerProductSpace MeasureTheory Set
open SobolevMultiIndex
open scoped ContDiff Distributions ENNReal InnerProductSpace Laplacian RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "S" => squareStokesDomain
local notation "B" => squareStokesBoundaryData
local notation "T" => squareStokesTraceFamily
local notation "H" => SobolevEuclidean 2 1 2 S
local notation "μS" => volume.restrict (S : Set V)
local notation "e" => fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ)
local notation "tiltedB" => example_6_1_3.wind (0 : V)

private theorem tiltedWindLp_ae_eq :
    (example613WindLp : V → V) =ᵐ[μS] fun _ => tiltedB := by
  exact coeFn_closureWindLp B (show ContinuousOn example_6_1_3.wind (closure (S : Set V))
    from continuousOn_const)

/-- The physical candidate is the sum of the exact jump lift and its
homogeneous-trace finite-energy correction. -/
def example613TotalField (u : H) (x : V) : ℝ := example613BoundaryLift x + fn u x

/-- The total field has the sum of the classical lift derivative and
the weak derivative of the finite-energy correction. -/
def example613TotalPartial (u : H) (i : Fin 2) (x : V) : ℝ :=
  fderiv ℝ example613BoundaryLift x (e i) + weakDeriv u (MultiIndexLE.single i) x

private theorem hasWeakPartial_correction (u : H) (i : Fin 2) :
    HasWeakIteratedLineDerivOn ![e i] (fn u) (weakDeriv u (MultiIndexLE.single i)) S volume := by
  simpa only [EuclideanSpace.basisFun_toBasis_apply, EuclideanSpace.basisFun_apply] using
    (hasWeakIteratedLineDerivOn u (MultiIndexLE.single i)).of_perm
      (multiIndexTuple_single_perm _ i)

/-- The total field has the claimed weak partial derivatives in the interior. -/
theorem example613TotalField_hasWeakPartial (u : H) (i : Fin 2) :
    HasWeakIteratedLineDerivOn ![e i] (example613TotalField u)
      (example613TotalPartial u i) S volume :=
  ((example613BoundaryLift_contDiffOn.of_le (by decide)).hasWeakIteratedLineDerivOn_single S i).add
    (hasWeakPartial_correction u i)

/-- The total field has local finite energy in the open square. -/
theorem example613TotalField_memSobolevLoc (u : H) :
    MemSobolevMultiIndexLoc (basisFun (Fin 2) ℝ).toBasis (example613TotalField u) 1 2 S volume := by
  have hL : MemSobolevMultiIndexLoc (basisFun (Fin 2) ℝ).toBasis
      example613BoundaryLift 1 2 S volume :=
    example613BoundaryLift_contDiffOn.memSobolevMultiIndexLoc (by norm_num)
  intro U hU hUS
  exact (hL U hU hUS).add ((memSobolevMultiIndex u).memSobolevMultiIndexLoc U hU hUS)

private theorem tiltedLift_partialDiff (i : Fin 2) :
    ContDiffOn ℝ 1 (fun x => fderiv ℝ example613BoundaryLift x (e i)) (S : Set V) :=
  (example613BoundaryLift_contDiffOn.fderiv_of_isOpen (S).isOpen (m := 1) le_rfl).clm_apply
    contDiffOn_const

private theorem fderiv_apply_tilted (f : V → ℝ) (x : V) :
    fderiv ℝ f x tiltedB = ∑ i : Fin 2, tiltedB i * fderiv ℝ f x (e i) := by
  conv_lhs => rw [← (basisFun (Fin 2) ℝ).sum_repr tiltedB]
  simp only [basisFun_repr, basisFun_apply, map_sum, map_smul, smul_eq_mul]

private theorem tiltedLift_integration_by_parts (φ : 𝓓(S, ℝ)) :
    (∫ x, ∑ i : Fin 2, fderiv ℝ example613BoundaryLift x (e i) * fderiv ℝ φ x (e i) ∂μS)
      = -∫ x, Δ example613BoundaryLift x * φ x ∂μS := by
  let f (i : Fin 2) (x : V) := fderiv ℝ example613BoundaryLift x (e i)
  let g (i : Fin 2) (x : V) := fderiv ℝ (f i) x (e i)
  have hl (i : Fin 2) : HasWeakIteratedLineDerivOn ![e i] (f i) (g i) S volume :=
    (tiltedLift_partialDiff i).hasWeakIteratedLineDerivOn_single S i
  have Ii (i : Fin 2) : Integrable (fun x => f i x * fderiv ℝ φ x (e i)) μS := by
    have h := (hl i).integrable_smul (φ.fderivApply (e i))
    simpa only [IntegrableOn, TestFunction.fderivApply_apply, smul_eq_mul, mul_comm] using
      h.integrableOn
  have Ig (i : Fin 2) : Integrable (fun x => g i x * φ x) μS := by
    have h := (hl i).integrable_smul_weakDeriv φ
    simpa only [IntegrableOn, smul_eq_mul, mul_comm] using h.integrableOn
  have hParts (i : Fin 2) : (∫ x, f i x * fderiv ℝ φ x (e i) ∂μS) =
      -∫ x, g i x * φ x ∂μS := by
    have h := (hl i).integral_smul_eq_of_contDiff_one
      (φ.contDiff.of_le (by simp)) φ.hasCompactSupport φ.tsupport_subset
    simpa only [smul_eq_mul, mul_comm] using h
  change (∫ x, ∑ i : Fin 2, f i x * fderiv ℝ φ x (e i) ∂μS) =
    -∫ x, Δ example613BoundaryLift x * φ x ∂μS
  rw [integral_finsetSum Finset.univ (fun i _ => Ii i)]
  simp_rw [hParts]
  rw [Finset.sum_neg_distrib, neg_inj, ← integral_finsetSum Finset.univ (fun i _ => Ig i)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (S).isOpen.measurableSet] with x hx
  rw [Elliptic.laplacian_eq_sum_fderiv_fderiv S example613BoundaryLift_contDiffOn hx,
    Finset.sum_mul]

/-- The weak equation of the finite-energy correction, tested against a smooth,
compactly supported function and expressed in physical coordinates. -/
theorem example613Correction_test_equation (ε : ℝ) (u : H) (φ : 𝓓(S, ℝ))
    (hu : ∀ v : H, poissonBoundaryTrace T univ v = 0 →
      convectionDiffusionForm S ε example613WindLp u v =
        ∫ x, example613LiftCorrectionSource ε x * fn v x ∂μS) :
    ε * (∫ x, ∑ i : Fin 2, weakDeriv u (MultiIndexLE.single i) x *
      fderiv ℝ φ x (e i) ∂μS) +
      (∫ x, (∑ i : Fin 2, tiltedB i * weakDeriv u (MultiIndexLE.single i) x) * φ x ∂μS) =
      ∫ x, example613LiftCorrectionSource ε x * φ x ∂μS := by
  obtain ⟨Φ, hΦ₀, hΦ⟩ := φ.exists_mem_sobolevMultiIndex_testFunctions
    (b := (basisFun (Fin 2) ℝ).toBasis) (k := 1) (p := 2) (μ := volume)
  have hzero := (T).traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top
    (SobolevMultiIndexZero.testFunctions_le hΦ₀)
  have ht : poissonBoundaryTrace T univ Φ = 0 := by
    simp [poissonBoundaryTrace, hzero]
  have h := hu Φ ht
  rw [convectionDiffusionForm_apply, Elliptic.dirichletForm_apply, convectionForm_apply] at h
  have hd (i : Fin 2) := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn S
    (φ.contDiff.contDiffOn.of_le (by simp)) hΦ i
  have hD : (∫ x, ∑ i : Fin 2, weakDeriv u (MultiIndexLE.single i) x *
      weakDeriv Φ (MultiIndexLE.single i) x ∂μS) =
      ∫ x, ∑ i : Fin 2, weakDeriv u (MultiIndexLE.single i) x * fderiv ℝ φ x (e i) ∂μS := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hd] with x hx
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z => _ * z) (hx i)
  have hC : (∫ x, ⟪example613WindLp x, gradFn u x⟫_ℝ * fn Φ x ∂μS) =
      ∫ x, (∑ i : Fin 2, tiltedB i * weakDeriv u (MultiIndexLE.single i) x) * φ x ∂μS := by
    apply integral_congr_ae
    filter_upwards [tiltedWindLp_ae_eq, hΦ] with x hw hφ
    rw [hw, hφ, EuclideanSpace.real_inner_eq_sum]
    simp only [gradFn_apply]
  rw [hD, hC] at h
  exact h.trans (integral_congr_ae ((EventuallyEq.rfl : _ =ᵐ[μS] _).mul hΦ))

set_option maxHeartbeats 1000000 in
-- Cancel the full classical residual of the singular lift against the weak correction.
/-- The actual tilted problem holds distributionally for the sum of the
singular boundary lift and its homogeneous-trace correction. -/
theorem example613TotalField_weak_equation (ε : ℝ) (u : H)
    (hu : ∀ v : H, poissonBoundaryTrace T univ v = 0 →
      convectionDiffusionForm S ε example613WindLp u v =
        ∫ x, example613LiftCorrectionSource ε x * fn v x ∂μS)
    (φ : 𝓓(S, ℝ)) :
    ε * (∫ x, ∑ i : Fin 2, example613TotalPartial u i x * fderiv ℝ φ x (e i) ∂μS) +
      (∫ x, (∑ i : Fin 2, tiltedB i * example613TotalPartial u i x) * φ x ∂μS) = 0 := by
  let dF (i : Fin 2) (x : V) := fderiv ℝ example613BoundaryLift x (e i)
  let du (i : Fin 2) (x : V) := weakDeriv u (MultiIndexLE.single i) x
  have hF (i : Fin 2) :=
    (example613BoundaryLift_contDiffOn.of_le (by decide : (1 : ℕ∞ω) ≤ 2))
      |>.hasWeakIteratedLineDerivOn_single S i
  have hI (f : V → ℝ) (d : Fin 2 → V → ℝ)
      (h : ∀ i : Fin 2, HasWeakIteratedLineDerivOn ![e i] f (d i) S volume) :
      Integrable (fun x => ∑ i : Fin 2, d i x * fderiv ℝ φ x (e i)) μS ∧
      Integrable (fun x => (∑ i : Fin 2, tiltedB i * d i x) * φ x) μS := by
    constructor
    · apply integrable_finsetSum
      intro i _
      have he := (h i).integrable_smul_weakDeriv (φ.fderivApply (e i))
      simpa only [IntegrableOn, TestFunction.fderivApply_apply, smul_eq_mul, mul_comm]
        using he.integrableOn
    · simp only [Finset.sum_mul]
      apply integrable_finsetSum
      intro i _
      have he := ((h i).integrable_smul_weakDeriv φ).const_mul (tiltedB i)
      have heSet : IntegrableOn _ (S : Set V) volume := he.integrableOn
      simpa only [IntegrableOn, smul_eq_mul, mul_assoc, mul_comm (φ _)] using heSet
  have hIF := hI example613BoundaryLift dF hF
  have hIu := hI (fn u) du (hasWeakPartial_correction u)
  have h := example613Correction_test_equation ε u φ hu
  have hΔ := tiltedLift_integration_by_parts φ
  have hc : (∫ x, (∑ i : Fin 2, tiltedB i * dF i x) * φ x ∂μS) =
      ∫ x, fderiv ℝ example613BoundaryLift x tiltedB * φ x ∂μS :=
    integral_congr_ae (.of_forall fun x => congrArg (fun z => z * φ x)
      (fderiv_apply_tilted example613BoundaryLift x).symm)
  have hSource : (∫ x, example613LiftCorrectionSource ε x * φ x ∂μS) =
      ε * (∫ x, Δ example613BoundaryLift x * φ x ∂μS) -
        ∫ x, fderiv ℝ example613BoundaryLift x tiltedB * φ x ∂μS := by
    have hΔc (i : Fin 2) :=
      (tiltedLift_partialDiff i).hasWeakIteratedLineDerivOn_single S i
    have hΔint : Integrable (fun x => Δ example613BoundaryLift x * φ x) μS := by
      have he (i : Fin 2) := ((hΔc i).integrable_smul_weakDeriv φ).integrableOn (s := (S : Set V))
      refine (integrable_finsetSum Finset.univ
        (fun i _ => show Integrable (fun x => fderiv ℝ (dF i) x (e i) * φ x) μS from
          by simpa only [IntegrableOn, smul_eq_mul, mul_comm] using he i)).congr ?_
      filter_upwards [ae_restrict_mem (S).isOpen.measurableSet] with x hx
      rw [Elliptic.laplacian_eq_sum_fderiv_fderiv S example613BoundaryLift_contDiffOn hx,
        Finset.sum_mul]
    have hbint : Integrable (fun x => fderiv ℝ example613BoundaryLift x tiltedB * φ x) μS :=
      hIF.2.congr (.of_forall fun x => congrArg (fun z => z * φ x)
        (fderiv_apply_tilted example613BoundaryLift x).symm)
    rw [← integral_const_mul, ← integral_sub (hΔint.const_mul ε) hbint]
    apply integral_congr_ae
    exact .of_forall fun x => by
      change (ε * Δ example613BoundaryLift x - fderiv ℝ example613BoundaryLift x tiltedB) * φ x = _
      ring
  change ε * (∫ x, ∑ i : Fin 2, (dF i x + du i x) * fderiv ℝ φ x (e i) ∂μS) +
    (∫ x, (∑ i : Fin 2, tiltedB i * (dF i x + du i x)) * φ x ∂μS) = 0
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  rw [integral_add hIF.1 hIu.1, integral_add hIF.2 hIu.2, hc, hΔ]
  rw [hSource] at h
  linarith only [h]


/-- The unique-correction candidate has a smooth representative solving
the actual homogeneous convection–diffusion equation in the open square. -/
theorem example613TotalField_exists_classical {ε : ℝ} (hε : 0 < ε) (u : H)
    (hu : ∀ v : H, poissonBoundaryTrace T univ v = 0 →
      convectionDiffusionForm S ε example613WindLp u v =
        ∫ x, example613LiftCorrectionSource ε x * fn v x ∂μS) :
    ∃ v : V → ℝ, ContDiffOn ℝ ∞ v (S : Set V) ∧
      example613TotalField u =ᵐ[μS] v ∧
      ∀ x ∈ (S : Set V), convectionDiffusionOperator ε example_6_1_3.wind v x = 0 := by
  obtain ⟨v, hv, hAE, hL, _⟩ :=
    exists_contDiffOn_convectionDiffusionOperator_eq_zero_of_constantWind_test hε
      (example613TotalField_memSobolevLoc u) (example613TotalField_hasWeakPartial u)
      (example613TotalField_weak_equation ε u hu)
  exact ⟨v, hv, hAE, hL⟩

/-- The physical tilted solution has a bounded smooth representative solving
the full equation in the interior, with values between zero and one. -/
theorem example613TotalField_exists_boundedClassical {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : H) (v : V → ℝ),
      poissonBoundaryTrace T univ u = 0 ∧
      (∀ w : H, poissonBoundaryTrace T univ w = 0 →
        convectionDiffusionForm S ε example613WindLp u w =
          ∫ x, example613LiftCorrectionSource ε x * fn w x ∂μS) ∧
      ContDiffOn ℝ ∞ v (S : Set V) ∧ example613TotalField u =ᵐ[μS] v ∧
      ∀ x ∈ (S : Set V), v x ∈ Icc (0 : ℝ) 1 ∧
        convectionDiffusionOperator ε example_6_1_3.wind v x = 0 := by
  obtain ⟨u, ⟨hu, hweak⟩, _⟩ := example613_existsUnique_weakCorrection hε
  obtain ⟨v, hv, hae, hL⟩ := example613TotalField_exists_classical hε u hweak
  have h : ∀ᵐ x ∂μS, v x ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hae, example613TotalField_mem_Icc_ae hε hu hweak] with x hx hy
    exact hx ▸ hy
  have hup := Elliptic.forall_le_of_ae_le_of_continuousOn (Ω := S) hv.continuousOn
    (h.mono fun _ hx => hx.2)
  have hlow := Elliptic.forall_le_of_ae_le_of_continuousOn (Ω := S) hv.continuousOn.neg
    (h.mono fun _ hx => neg_nonpos.mpr hx.1)
  exact ⟨u, v, hu, hweak, hv, hae, fun x hx => ⟨⟨neg_nonpos.mp (hlow x hx), hup x hx⟩, hL x hx⟩⟩


end

end ElmanSilvesterWathen.Chapter06
