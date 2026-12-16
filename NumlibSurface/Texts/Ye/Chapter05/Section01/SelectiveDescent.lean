/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section01.SelectiveDirection

/-!
# Ye, Section 5.1: Potential reduction with a retained diagonal scale

Section 5.1 of [ye1997interior] modifies the potential reduction estimate of Theorem 4.9 for the
selectively scaled step: the potential decreases by at least
$\frac{\alpha}{1.1}\min(\eta\sqrt{n/(n+\eta^2)}, 1-\eta) - \frac{(1.1\alpha)^2}{2(1-1.1\alpha)}$.
This module proves the bound of Exercise 5.1 on the change of the primal potential along the fixed
selective step, and the two alternatives of Lemma 4.8 for the selective residual: a large residual
gives a uniform primal decrease, and a small residual gives an improving dual trial.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty n]

private abbrev l2 {ι : Type*} (u : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 u

omit [DecidableEq m] [Nonempty n] in
/-- On feasible directions the derivative of the primal potential pairs the
selective gradient with the displacement relative to its retained scale. -/
private theorem selectivePotentialGradient_pairing (P : LinearProgram m n)
    {x d : n → ℝ} (hx : ∀ i, 0 < x i) (hd : ∀ i, 0 < d i)
    (K : Matrix m m ℝ) (z ρ : ℝ) {v : n → ℝ} (hv : P.A *ᵥ v = 0) :
    let g := P.primalObjective x - z
    let β := (Fintype.card n : ℝ) + ρ
    β * ((P.c ⬝ᵥ v) / g) - ∑ i, v i / x i =
      selectivePotentialGradient P x d K z ρ ⬝ᵥ (fun i ↦ v i / d i) := by
  intro g β
  let trial := selectivePotentialDualTrial P x d K z ρ
  have horth : (P.Aᵀ *ᵥ trial.1) ⬝ᵥ v = 0 := by
    rw [dotProduct_comm, dotProduct_transpose_mulVec, hv, dotProduct_zero]
  have hpair : P.c ⬝ᵥ v = trial.2 ⬝ᵥ v := by
    change P.c ⬝ᵥ v = (P.c - P.Aᵀ *ᵥ trial.1) ⬝ᵥ v
    rw [sub_dotProduct, horth, sub_zero]
  rw [hpair, show β * ((trial.2 ⬝ᵥ v) / g) = β / g * (trial.2 ⬝ᵥ v) by ring]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change β / g * (trial.2 i * v i) - v i / x i =
    (d i / x i) * (β / g * (x i * trial.2 i) - 1) * (v i / d i)
  field_simp [(hx i).ne', (hd i).ne']

/-- The fixed selective primal step obeys the potential bound in §5.1.
The first-order term has negative sign, and the logarithmic remainder
uses the relative displacement in the current primal coordinates. -/
theorem selectivePotentialPrimalStep_potential_le {P : LinearProgram m n}
    {q : PrimalDualPotentialState P} {d : n → ℝ} {K : Matrix m m ℝ} {ρ α : ℝ}
    (hd : ∀ i, 0 < d i)
    (hret : ∀ i, InteriorPoint.retainScale (1 / 10) (q.x i) (d i)) (hρ : 0 ≤ ρ)
    (hα : 0 ≤ α) (hα₁ : (11 / 10 : ℝ) * α < 1)
    (hK : K = (P.A * diagonal d * diagonal d * P.Aᵀ)⁻¹)
    (hG : IsUnit (P.A * diagonal d * diagonal d * P.Aᵀ).det) :
    let z := P.dualObjective q.ys
    let p := selectivePotentialGradient P q.x d K z ρ
    let u := selectivePotentialPrimalStep P q.x d K z ρ α
    lpPrimalDualPotential ρ u q.ys.2 - q.potential ρ ≤
      -α * ‖l2 p‖ + ((11 / 10 : ℝ) * α) ^ 2 / (2 * (1 - (11 / 10 : ℝ) * α)) := by
  intro z p u
  let v := u - q.x
  let w : n → ℝ := fun i ↦ v i / q.x i
  let wD : n → ℝ := fun i ↦ v i / d i
  let γ := (11 / 10 : ℝ) * α
  let β := (Fintype.card n : ℝ) + ρ
  let g := P.primalObjective q.x - z
  let g' := P.primalObjective u - z
  let r := ‖l2 p‖
  let t := α / r
  have hN : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  have hβ : 0 < β := add_pos_of_pos_of_nonneg hN hρ
  have hg : 0 < g := q.gap_pos
  have hγ : 0 ≤ γ := mul_nonneg (by norm_num) hα
  have hx : ∀ i, 0 < q.x i := q.primalInterior.2
  obtain ⟨hu, _, hnorm⟩ := selectivePotentialPrimalStep_bounds hd hret hρ hα hα₁ hK hG
  have hv : P.A *ᵥ v = 0 := by rw [mulVec_sub, hu.1.1, q.primalInterior.1.1, sub_self]
  have hg' : 0 < g' := (⟨u, q.ys, hu, q.dualInterior⟩ : PrimalDualPotentialState P).gap_pos
  have hlogGap : Real.log g' - Real.log g ≤ (g' - g) / g := by
    have h := Real.log_le_sub_one_of_pos (div_pos hg' hg)
    rw [Real.log_div hg'.ne' hg.ne'] at h
    rw [sub_div, div_self hg.ne']
    exact h
  have hwu (i : n) : u i = q.x i * (1 + w i) := by
    change u i = q.x i * (1 + (u i - q.x i) / q.x i)
    field_simp [(hx i).ne']
    ring
  have hwInf : ‖w‖ ≤ γ := (pi_norm_le_iff_of_nonneg hγ).mpr fun i ↦
    (PiLp.norm_apply_le (l2 w) i).trans hnorm
  have hpos (i : n) : 0 < 1 + w i := by
    have hp : 0 < u i := hu.2 i
    rw [hwu] at hp
    exact pos_of_mul_pos_right (by simpa only [mul_comm] using hp) (hx i).le
  have hlogs (i : n) : Real.log (u i) = Real.log (q.x i) + Real.log (1 + w i) := by
    rw [hwu, Real.log_mul (hx i).ne' (hpos i).ne']
  have hdiff : g' - g = P.c ⬝ᵥ v := by
    change (P.c ⬝ᵥ u - z) - (P.c ⬝ᵥ q.x - z) = _
    rw [dotProduct_sub]
    ring
  have hlin : β * ((g' - g) / g) - ∑ i, w i = p ⬝ᵥ wD := by
    rw [hdiff]
    exact selectivePotentialGradient_pairing P hx hd K z ρ hv
  have hD : wD = (-t) • p := by
    funext j
    change ((q.x - t • (diagonal d *ᵥ p)) j - q.x j) / d j = (-t) * p j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal]
    field_simp [(hd j).ne']
    ring
  have hdesc : p ⬝ᵥ wD = -α * r := by
    rw [hD, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq]
    change -(α / r) * r ^ 2 = _
    by_cases hr : r = 0
    · simp [hr]
    · field_simp [hr]
  have hlog := (lemma_3_1 w (hwInf.trans_lt hα₁)).1
  have hrem : ‖l2 w‖ ^ 2 / (2 * (1 - ‖w‖)) ≤ γ ^ 2 / (2 * (1 - γ)) := by
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) ?_).trans ?_
    · exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hwInf.trans hα₁.le))
    · exact div_le_div_of_nonneg_left (sq_nonneg γ) (mul_pos (by norm_num) (sub_pos.mpr hα₁))
        (by linarith only [hwInf])
  have hlogGap' := mul_le_mul_of_nonneg_left hlogGap hβ.le
  rw [lpPrimalDualPotential_eq_lpPrimalPotential_sub ρ hu q.dualInterior,
    PrimalDualPotentialState.potential,
    lpPrimalDualPotential_eq_lpPrimalPotential_sub ρ q.primalInterior q.dualInterior]
  change (β * Real.log g' - (∑ i, Real.log (u i)) - dualAnalyticPotential q.ys.2) -
    (β * Real.log g - (∑ i, Real.log (q.x i)) - dualAnalyticPotential q.ys.2) ≤ _
  simp_rw [hlogs, Finset.sum_add_distrib]
  rw [mul_sub] at hlogGap'
  linarith only [hlogGap', hlog, hrem, hlin, hdesc]

/-- The threshold in Lemma 4.8 with the neighborhood parameter of §5.1. -/
noncomputable def selectivePotentialResidualThreshold (n : ℕ) : ℝ :=
  min ((43 / 100 : ℝ) * Real.sqrt ((n : ℝ) / (n + (43 / 100 : ℝ) ^ 2))) (1 - 43 / 100)

omit [DecidableEq m] in
/-- Lemma 4.8 applies to the residual formed with the selective trial
slack. A small residual therefore produces an improving dual candidate. -/
theorem selectivePotentialDualTrial_decreases {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (d : n → ℝ) (K : Matrix m m ℝ)
    (hsmall : ‖l2 (selectivePotentialResidual P q.x d K (P.dualObjective q.ys)
      (Real.sqrt (Fintype.card n : ℝ)))‖ < selectivePotentialResidualThreshold (Fintype.card n)) :
    let ρ := Real.sqrt (Fintype.card n : ℝ)
    let trial := selectivePotentialDualTrial P q.x d K (P.dualObjective q.ys) ρ
    trial ∈ P.dualInterior ∧
      lpPrimalDualPotential ρ q.x trial.2 ≤ q.potential ρ - 51 / 1000 := by
  intro ρ trial
  let N : ℝ := Fintype.card n
  let η : ℝ := 43 / 100
  let g₀ := q.gap
  let μ₀ := g₀ / N
  let g := q.x ⬝ᵥ trial.2
  let μ := g / N
  have hN : 0 < N := by
    change 0 < (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hN
  have hg₀ : 0 < g₀ := q.gap_pos
  have hNg : N * μ₀ = g₀ := mul_div_cancel₀ _ hN.ne'
  have hμ₀ : 0 < μ₀ := div_pos hg₀ hN
  change ‖l2 (fun i ↦ ((N + ρ) / g₀) * (q.x i * trial.2 i) - 1)‖ <
    min (η * Real.sqrt (N / (N + η ^ 2))) (1 - η) at hsmall
  rw [← hNg] at hsmall
  obtain ⟨hv, hclose, hcut⟩ := InteriorPoint.centered_of_small_scaledGradient
    (fun i ↦ q.x i * trial.2 i) hμ₀ (by
      simpa only [EuclideanSpace.norm_eq, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using hsmall)
  have hs : ∀ i, 0 < trial.2 i :=
    fun i ↦ pos_of_mul_pos_right (hv i) (q.primalInterior.2 i).le
  refine ⟨P.mem_dualInterior.mpr ⟨selectivePotentialDualTrial_affine P q.x d K _ _, hs⟩, ?_⟩
  have hc : ‖l2 (fun i ↦ q.x i * trial.2 i - μ)‖ ≤ η * μ := by
    simpa only [EuclideanSpace.norm_eq, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, μ, g, dotProduct]
      using hclose.le
  have hg : 0 < g := Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
  have hratio : g / g₀ ≤ 1 - η / (2 * ρ) := by
    have hratio' : μ / μ₀ < 1 - η / (2 * ρ) := (div_lt_iff₀ hμ₀).mpr hcut
    have he : μ / μ₀ = g / g₀ := by
      change (g / N) / (g₀ / N) = g / g₀
      field_simp [hN.ne', hg₀.ne']
    exact (he ▸ hratio').le
  have hlog : Real.log g - Real.log g₀ ≤ -η / (2 * ρ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hg hg₀)
    rw [Real.log_div hg.ne' hg₀.ne'] at h
    rw [neg_div]
    linarith only [h, hratio]
  have hprod := mul_le_mul_of_nonneg_left hlog hρ.le
  have hcancel : ρ * (-η / (2 * ρ)) = -(η / 2) := by field_simp [hρ.ne']
  rw [mul_sub, hcancel] at hprod
  have hup := analyticPrimalDualPotential_le_of_centerProximity q.primalInterior.2 hs
    (by norm_num : 0 ≤ η) (by norm_num : η < 1) hc
  have hlo := (analyticPrimalDualPotential_min q.primalInterior.2 q.dualInterior.2).1
  have hnum : -(η / 2) + η ^ 2 / (2 * (1 - η)) ≤ -(51 / 1000 : ℝ) := by norm_num [η]
  rw [PrimalDualPotentialState.potential, lpPrimalDualPotential_eq, lpPrimalDualPotential_eq,
    ← q.gap_eq_dotProduct]
  change analyticPrimalDualPotential q.x trial.2 + ρ * Real.log g ≤
    analyticPrimalDualPotential q.x q.ys.2 + ρ * Real.log g₀ - 51 / 1000
  linarith only [hup, hlo, hprod, hnum]

/-- The fixed selective primal step has a uniform potential decrease when
the current-coordinate residual meets the threshold. -/
theorem selectivePotentialPrimalTrial_decreases {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) {d : n → ℝ} {K : Matrix m m ℝ}
    (hd : ∀ i, 0 < d i) (hret : ∀ i, InteriorPoint.retainScale (1 / 10) (q.x i) (d i))
    (hK : K = (P.A * diagonal d * diagonal d * P.Aᵀ)⁻¹)
    (hG : IsUnit (P.A * diagonal d * diagonal d * P.Aᵀ).det)
    (hlarge : selectivePotentialResidualThreshold (Fintype.card n) ≤
      ‖l2 (selectivePotentialResidual P q.x d K (P.dualObjective q.ys)
        (Real.sqrt (Fintype.card n : ℝ)))‖) :
    let ρ := Real.sqrt (Fintype.card n : ℝ)
    let u := selectivePotentialPrimalStep P q.x d K (P.dualObjective q.ys) ρ (1 / 4)
    lpPrimalDualPotential ρ u q.ys.2 ≤ q.potential ρ - 9 / 250 := by
  intro ρ u
  let a := selectivePotentialResidualThreshold (Fintype.card n)
  let N : ℝ := Fintype.card n
  let η : ℝ := 43 / 100
  let z := P.dualObjective q.ys
  let p := selectivePotentialGradient P q.x d K z ρ
  have hN : 1 ≤ N := by
    change 1 ≤ (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have ha : (39 / 100 : ℝ) ≤ a := by
    apply le_min
    · have h₀ : (39 / 43 : ℝ) ^ 2 ≤ N / (N + η ^ 2) := by
        apply (le_div_iff₀ (by positivity)).mpr
        norm_num [η]
        linarith only [hN]
      have hroot := Real.le_sqrt_of_sq_le h₀
      have he := mul_le_mul_of_nonneg_left hroot (by norm_num [η] : 0 ≤ η)
      change (39 / 100 : ℝ) ≤ η * Real.sqrt (N / (N + η ^ 2))
      simpa only [η, show (43 / 100 : ℝ) * (39 / 43) = 39 / 100 by norm_num] using he
    · norm_num
  have hnorm := selectivePotentialResidual_norm_le P q.primalInterior.2 hd hret K z ρ
  have hp' : (39 / 100 : ℝ) ≤ (11 / 10 : ℝ) * ‖l2 p‖ := ha.trans (hlarge.trans hnorm)
  have hdes := selectivePotentialPrimalStep_potential_le (q := q) (ρ := ρ) (α := 1 / 4)
    hd hret (Real.sqrt_nonneg _) (by norm_num) (by norm_num) hK hG
  change lpPrimalDualPotential ρ u q.ys.2 - q.potential ρ ≤
    -(1 / 4 : ℝ) * ‖l2 p‖ +
      ((11 / 10 : ℝ) * (1 / 4)) ^ 2 / (2 * (1 - (11 / 10 : ℝ) * (1 / 4))) at hdes
  norm_num at hdes hp' ⊢
  linarith only [hdes, hp']

end Ye
