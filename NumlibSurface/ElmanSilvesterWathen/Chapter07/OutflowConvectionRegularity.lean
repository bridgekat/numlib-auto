/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.OutflowMixedPoissonRegularity
import NumlibSurface.ElmanSilvesterWathen.Chapter07.GalerkinVolumeApproximation

/-! # Primal Hessian regularity for positive horizontal wind and a natural outlet -/

open MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter06 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "D" => rectangularCavity (1 / 2) 1
local notation "hL" => (by norm_num : (0 : ℝ) < 1 / 2)
local notation "K" => rectangularOutflowSpace hL zero_lt_one
local notation "H₁" => SobolevEuclidean 2 1 2 D
local notation "H₂" => SobolevEuclidean 2 2 2 D
local notation "V₂" => poissonVolumeValue

set_option maxHeartbeats 900000 in
-- Represent the lower-order term as a physical L² load for the mixed Poisson solve.
/-- Arbitrary volume data for the physical convection–diffusion problem on the
half-square admit a primal H² solution with a homogeneous normal derivative
at the outlet. The nonnegative constant horizontal wind gives coercivity.
The Sobolev bound is uniform over the volume loads at fixed wind and diffusivity. -/
theorem outflowHalfSquare_convectionH2_primal {ε speed : ℝ} (hε : 0 < ε) (hs : 0 ≤ speed) :
    let w := rectangularOutflowWind hL zero_lt_one speed
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : poissonL2 D, ∃ u : H₂, poissonH2ToH1 u ∈ K ∧
      rectangularOutletDerivative hL zero_lt_one u = 0 ∧
      (∀ v ∈ K, convectionDiffusionForm D ε w (poissonH2ToH1 u) v = ⟪f, V₂ v⟫_ℝ) ∧
      ‖u‖ ≤ C * ‖f‖ := by
  intro w
  obtain ⟨L, hLp, hP⟩ := rectangularOutflow_poincare hL zero_lt_one
  let : CompleteSpace K := (rectangularOutflowSpace_isClosed hL zero_lt_one).completeSpace_coe
  let A : SesqForm ℝ K := (convectionDiffusionForm D ε w).restrict K
  let d := windDerivative D w
  let c := ε / L ^ 2
  let R := 2 * Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2))
  have hc : 0 < c := by dsimp [c]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hA : A.IsCoerciveWith c := by
    apply (A.isCoerciveWith_real_iff c).2
    intro v
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg v.val) (hP v.val v.property) 2) hc.le
    have hfac : c * (L * gradNorm v.val) ^ 2 = ε * gradNorm v.val ^ 2 := by
      dsimp [c]
      field_simp
    rw [hfac] at h
    exact h.trans (rectangularOutflow_coercive hL zero_lt_one hs ε v.val v.property)
  refine ⟨R / ε * (1 + ‖d‖ * (L ^ 2 / ε)), by positivity, fun f => ?_⟩
  obtain ⟨u, hu, _⟩ := A.laxMilgram ((Elliptic.load D f).comp (K).subtypeL) hc hA
  have hnorm : ‖u.val‖ ≤ (L ^ 2 / ε) * ‖f‖ := by
    by_cases hz : ‖u.val‖ = 0
    · rw [hz]
      positivity
    · have hp := lt_of_le_of_ne (norm_nonneg u.val) (Ne.symm hz)
      have h := calc
        c * ‖u.val‖ ^ 2 ≤ A u u := (A.isCoerciveWith_real_iff c).1 hA u
        _ = ⟪f, V₂ u.val⟫_ℝ := hu u
        _ ≤ ‖f‖ * ‖V₂ u.val‖ := real_inner_le_norm _ _
        _ ≤ ‖f‖ * ‖u.val‖ := mul_le_mul_of_nonneg_left (norm_fnL_apply_le _) (norm_nonneg _)
      have h' : (‖u.val‖ * c) * ‖u.val‖ ≤ ‖f‖ * ‖u.val‖ := by
        convert h using 1; ring
      have h'' := (le_div_iff₀ hc).2 (le_of_mul_le_mul_right h' hp)
      refine h''.trans_eq ?_
      dsimp [c]
      field_simp
  let g := ε⁻¹ • (f - d u.val)
  have hweak (v : K) : Elliptic.dirichletForm D u.val v.val = ⟪g, V₂ v.val⟫_ℝ := by
    have h : convectionDiffusionForm D ε w u.val v.val = ⟪f, V₂ v.val⟫_ℝ := hu v
    rw [convectionDiffusionForm_apply, convectionForm_apply_inner] at h
    change _ = ⟪ε⁻¹ • (f - d u.val), V₂ v.val⟫_ℝ
    rw [real_inner_smul_left, inner_sub_left, ← h]
    field_simp
    ring
  have hg : ‖g‖ ≤ (1 / ε * (1 + ‖d‖ * (L ^ 2 / ε))) * ‖f‖ := by
    rw [show g = ε⁻¹ • (f - d u.val) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hε.le)]
    calc
      _ ≤ ε⁻¹ * (‖f‖ + ‖d u.val‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hε.le)
      _ ≤ ε⁻¹ * (‖f‖ + ‖d‖ * ((L ^ 2 / ε) * ‖f‖)) := by
        gcongr
        exact (d.le_opNorm u.val).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
      _ = _ := by ring
  obtain ⟨z, hz, hzN, hzΔ, hzH⟩ := outflowHalfSquare_poissonH2 g
  let e := poissonH2ToH1 z - u.val
  have he : e ∈ K := (K).sub_mem hz u.property
  let Q := Elliptic.dirichletForm D
  have heq : Q e e = 0 := by
    have h := rectangularOutflow_green hL zero_lt_one z e he
    rw [hzΔ, hzN, inner_zero_left, add_zero] at h
    change Q (poissonH2ToH1 z - u.val) e = 0
    rw [map_sub Q, sub_apply]
    exact sub_eq_zero.mpr (h.trans (hweak ⟨e, he⟩).symm)
  have hgrad : gradNorm e = 0 := by
    change Elliptic.dirichletForm D e e = 0 at heq
    rwa [Elliptic.dirichletForm_self_eq_gradNorm_sq, sq_eq_zero_iff] at heq
  have hzu : poissonH2ToH1 z = u.val := by
    have h := hP e he
    rw [hgrad, mul_zero, norm_le_zero_iff] at h
    exact sub_eq_zero.mp h
  refine ⟨z, hz, hzN, fun v hv => ?_, ?_⟩
  · rw [hzu]
    exact hu ⟨v, hv⟩
  · exact hzH.trans ((mul_le_mul_of_nonneg_left hg hR).trans_eq (by ring))

end

end ElmanSilvesterWathen.Chapter07
