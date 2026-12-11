/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand.Operations
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section02.FirstOrderStability

/-!
# Strong Bouligand derivatives and strong stability
-/

open Filter Metric Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem globallyLipschitzHomeomorphism_of_surjective_antilipschitz {B : E → E}
    {K L : ℝ≥0} (hLip : LipschitzWith K B) (hInv : AntilipschitzWith L B)
    (hSurj : Function.Surjective B) : IsGloballyLipschitzHomeomorphism B := by
  let e := Equiv.ofBijective B ⟨hInv.injective, hSurj⟩
  have he : (e : E → E) = B := rfl
  have hL : LipschitzWith L e.symm := LipschitzWith.of_dist_le_mul fun u v => by
    have h := hInv.le_mul_dist (e.symm u) (e.symm v)
    rw [← he, e.apply_symm_apply, e.apply_symm_apply] at h
    exact h
  let homeo : E ≃ₜ E := ⟨e, hLip.continuous, hL.continuous⟩
  exact ⟨homeo, rfl, K, L, hLip, hL⟩

/-- **Theorem 5.2.14** of [facchinei2003finite]. Strong stability of a zero
of a strongly Bouligand-differentiable map is equivalent to global
bi-Lipschitz invertibility of its derivative. The same condition is
equivalent to strong stability of the derivative and to the original
estimates on one bounded isolating neighborhood. -/
theorem theorem_5_2_14 {D : Set E} {H : E → E} {a : E}
    (hD : IsOpen D) (haD : a ∈ D) (hH : ContinuousOn H D) (ha : H a = 0)
    (hB : StronglyBouligandDifferentiableAt H a) :
    let B := bouligandDerivative H a
    let p := definition_5_2_6 univ B 0
    let q := IsGloballyLipschitzHomeomorphism B
    let r := definition_5_2_6 D H a
    let s := ∃ U, IsEquationRootNeighborhood D H a U ∧ ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ),
      (∀ G, EquationPerturbationWithin D H (closure U) ε G → ∃ x ∈ U, G x = 0) ∧
      ∀ G, EquationPerturbationWithin D H (closure U) ε G →
        ∀ k, EquationPerturbationWithin D H (closure U) ε k →
          ∀ x ∈ U, ∀ y ∈ U, G x = 0 → k y = 0 → ‖x - y‖ ≤ c * ‖H x - H y‖
    (p ↔ q) ∧ (q ↔ r) ∧ (r ↔ s) := by
  obtain ⟨B, hSB⟩ := hB
  dsimp only
  rw [hSB.1.bouligandDerivative_eq]
  have hHom (t : ℝ) (ht : 0 ≤ t) (v : E) : B (t • v) = t • B v :=
    hSB.1.map_nonneg_smul ht v
  have hB₀ : B 0 = 0 := by simpa using hHom 0 le_rfl 0
  obtain ⟨K, W, hW, hKW⟩ := hSB.1.1
  have hBL := hSB.1.lipschitzWith hW hKW
  have hBC := hBL.continuous
  let Γ (z : E) := B (z - a)
  have hΓpos (t : ℝ) (ht : 0 ≤ t) (v : E) :
      Γ (a + t • v) = t • Γ (a + v) := by
    simp only [Γ, add_sub_cancel_left, hHom t ht]
  have hΓC : Continuous Γ := hBC.comp (continuous_id.sub continuous_const)
  have hΓ₀ : Γ a = 0 := by simp only [Γ, sub_self, hB₀]
  have hErr : HasStrictFDerivAt (fun z => H z - Γ z) (0 : E →L[ℝ] E) a := by
    simpa only [ha, sub_zero, Γ] using hSB.2
  have hEq : IsEquationStronglyStableZero D H a ↔ IsEquationStronglyStableZero D Γ a :=
    (proposition_5_2_15_b hΓC.continuousOn hH (ha.trans hΓ₀.symm) hErr).symm
  have hpq (hp : IsEquationStronglyStableZero univ B 0) :
      IsGloballyLipschitzHomeomorphism B := by
    have hinj := theorem_5_2_8_c hBC.continuousOn ⟨K, univ, univ_mem, hBL.lipschitzOnWith⟩ hp
    obtain ⟨U, _, hU, h0U, _, L, _, hInv⟩ := hinj
    have h₀ := hBL.hasBouligandDerivativeAt_zero_of_posHomogeneous hHom
    have hAnti := h₀.antilipschitzWith (hU.mem_nhds h0U) hInv
    have hSurj := (hp.isEquationStableZero hBC.continuousOn).isEquationRegularZero hBC.continuousOn
    exact globallyLipschitzHomeomorphism_of_surjective_antilipschitz hBL hAnti
      (hSurj.surjective_of_nonneg_homogeneous_about (fun t ht v => by simpa using hHom t ht v))
  have hqp (hq : IsGloballyLipschitzHomeomorphism B) :
      IsEquationStronglyStableZero univ B 0 := by
    obtain ⟨e, he, _, L, _, hInv⟩ := hq
    have hRange : B '' (univ : Set E) ∈ 𝓝 (0 : E) := by
      rw [image_univ, ← he, e.surjective.range_eq]
      exact univ_mem
    refine (IsEquationStronglyRegularZero.of_local_inverse (c := (L : ℝ) + 1)
      hBC.continuousOn hB₀ subset_rfl isOpen_univ (mem_univ 0) hRange (by positivity)
      ?_).isEquationStronglyStableZero hBC.continuousOn
    intro x _ y _
    have h := hInv.dist_le_mul (e x) (e y)
    rw [e.symm_apply_apply, e.symm_apply_apply, dist_eq_norm, dist_eq_norm, he] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hqr (hq : IsGloballyLipschitzHomeomorphism B) : IsEquationStronglyStableZero D H a := by
    obtain ⟨e, he, _, L, _, hInv⟩ := hq
    let P := (fun x : E => a + x) ⁻¹' D
    have hP : IsOpen P := hD.preimage (continuous_const.add continuous_id)
    have hRange : Γ '' D = e '' P := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x - a, ?_, ?_⟩
        · change a + (x - a) ∈ D
          simpa only [add_sub_cancel] using hx
        · rw [he]
      · rintro ⟨v, hv, rfl⟩
        refine ⟨a + v, hv, ?_⟩
        change B (a + v - a) = e v
        rw [add_sub_cancel_left, he]
    have hImg : Γ '' D ∈ 𝓝 (0 : E) := by
      rw [hRange]
      apply (e.isOpenMap P hP).mem_nhds
      refine ⟨0, ?_, ?_⟩
      · change a + 0 ∈ D
        simpa only [add_zero] using haD
      · rw [he, hB₀]
    apply hEq.mpr
    refine (IsEquationStronglyRegularZero.of_local_inverse (c := (L : ℝ) + 1)
      hΓC.continuousOn hΓ₀ subset_rfl hD haD hImg (by positivity)
      ?_).isEquationStronglyStableZero hΓC.continuousOn
    intro x _ y _
    have h := hInv.dist_le_mul (e (x - a)) (e (y - a))
    rw [e.symm_apply_apply, e.symm_apply_apply, dist_eq_norm, dist_eq_norm,
      sub_sub_sub_cancel_right, he] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hrq (hr : IsEquationStronglyStableZero D H a) : IsGloballyLipschitzHomeomorphism B := by
    obtain ⟨U, _, hU, haU, _, L, _, hInv⟩ := theorem_5_2_8_c hH ⟨K, W, hW, hKW⟩ hr
    have hAnti := hSB.1.antilipschitzWith (hU.mem_nhds haU) hInv
    have hΓStable := (hEq.mp hr).isEquationStableZero hΓC.continuousOn
    have hΓReg := hΓStable.isEquationRegularZero hΓC.continuousOn
    have hΓSurj := hΓReg.surjective_of_nonneg_homogeneous_about hΓpos
    refine globallyLipschitzHomeomorphism_of_surjective_antilipschitz hBL hAnti fun v => ?_
    obtain ⟨x, hx⟩ := hΓSurj v
    exact ⟨x - a, hx⟩
  refine ⟨⟨hpq, hqp⟩, ⟨hqr, hrq⟩, ?_⟩
  constructor
  · intro hr
    obtain ⟨U, hU⟩ := hr.1.2
    obtain ⟨ε, hε, c, hc, hex, hp⟩ := hr.2 U hU
    exact ⟨U, hU, ε, hε, c, hc, hex, hp⟩
  · rintro ⟨U, hU, ε, hε, c, hc, hex, hp⟩
    exact IsEquationStronglyStableZero.of_rootNeighborhood hU hH ha hε hc hex hp

end FacchineiPang.Chapter05
