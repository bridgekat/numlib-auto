/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import NumlibSurface.Texts.Ye.Chapter02.Section05.NonlinearCentralPath

/-!
# Ye, Section 2.5: A nonlinear central path without a limit

The extension after Corollary 2.19 of [ye1997interior] claims convergence
for a continuous monotone field. Let $g(t)=t^2(5+\sin(\log t))$ and
$a=g(t)/(1+x)$. The example uses the field
$(-a^2+y, 2a g'(t), 1-x)$ on the nonnegative orthant. The first two
coordinates without the $y$ term are the gradient of $g(t)^2/(1+x)$.
The coupling between $x$ and $y$ is skew and preserves monotonicity.

For two sequences of positive times ending at zero, the ratio
$2t g'(t)/g(t)$ takes respective constant values $22/5$ and $18/5$.
The central equations then give distinct fixed first coordinates on
the corresponding sequences of central points.

## Deviations from the source

* **Paragraph after Corollary 2.19** (correction). The central path of a monotone complementarity
  problem need not converge. See `Ye.exists_ncpCentralPath_without_limit`.
-/

open Filter Set Topology Matrix
open scoped Matrix

namespace Ye

private noncomputable def oscillatingScalar (t : ℝ) := t ^ 2 * (5 + Real.sin (Real.log t))

private noncomputable def oscillatingDerivative (t : ℝ) :=
  t * (10 + 2 * Real.sin (Real.log t) + Real.cos (Real.log t))

private theorem tendsto_mul_of_real_abs_bound {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ t, |f t| ≤ C) :
    Tendsto (fun t ↦ t * f t) (𝓝 0) (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have hu : Tendsto (fun t : ℝ ↦ |t| * C) (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero, zero_mul] using
      (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mul_const C
  apply squeeze_zero (fun _ ↦ abs_nonneg _) _ hu
  intro t
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h t) (abs_nonneg _)

private theorem oscillatingDerivative_continuous : Continuous oscillatingDerivative := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst t
    have h := tendsto_mul_of_real_abs_bound (C := 13)
      (f := fun t ↦ 10 + 2 * Real.sin (Real.log t) + Real.cos (Real.log t))
      (fun t ↦ by
        refine abs_le.mpr ⟨?_, ?_⟩
        · linarith [Real.neg_one_le_sin (Real.log t), Real.neg_one_le_cos (Real.log t)]
        · linarith [Real.sin_le_one (Real.log t), Real.cos_le_one (Real.log t)])
    change Tendsto oscillatingDerivative (𝓝 0) (𝓝 (oscillatingDerivative 0))
    rw [show oscillatingDerivative 0 = 0 by simp [oscillatingDerivative]]
    exact h
  · unfold oscillatingDerivative
    have hl := Real.continuousAt_log ht
    fun_prop

private theorem oscillatingScalar_hasDerivAt (t : ℝ) :
    HasDerivAt oscillatingScalar (oscillatingDerivative t) t := by
  by_cases ht : t = 0
  · subst t
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h := tendsto_mul_of_real_abs_bound (C := 6) (f := fun t ↦ 5 + Real.sin (Real.log t))
      (fun t ↦ by
        exact abs_le.mpr ⟨by linarith [Real.neg_one_le_sin (Real.log t)],
          by linarith [Real.sin_le_one (Real.log t)]⟩)
    rw [show oscillatingDerivative 0 = 0 by simp [oscillatingDerivative]]
    refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := ({(0 : ℝ)}ᶜ))] with z hz
    have hz' : z ≠ 0 := by simpa using hz
    simp only [oscillatingScalar, zero_add, zero_pow (by decide : 2 ≠ 0), zero_mul,
      sub_zero, smul_eq_mul]
    field_simp [hz']
  · have hl := Real.hasDerivAt_log ht
    have h := ((hasDerivAt_id t).pow 2).mul
      ((hl.sin).const_add (5 : ℝ))
    unfold oscillatingScalar oscillatingDerivative
    refine h.congr_deriv ?_
    simp only [id_eq, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one]
    field_simp [ht]
    ring

private theorem oscillatingDerivative_hasDerivAt {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt oscillatingDerivative
      (10 + Real.sin (Real.log t) + 3 * Real.cos (Real.log t)) t := by
  have hl := Real.hasDerivAt_log ht
  have h := (hasDerivAt_id t).mul
    ((((hl.sin).const_mul (2 : ℝ)).const_add (10 : ℝ)).add hl.cos)
  unfold oscillatingDerivative
  refine h.congr_deriv ?_
  simp only [id_eq, Pi.add_apply, one_mul]
  field_simp [ht]
  ring

private theorem oscillatingScalar_convex : ConvexOn ℝ (Ici 0) oscillatingScalar := by
  have hd : Differentiable ℝ oscillatingScalar :=
    fun t ↦ (oscillatingScalar_hasDerivAt t).differentiableAt
  have he : deriv oscillatingScalar = oscillatingDerivative :=
    funext fun t ↦ (oscillatingScalar_hasDerivAt t).deriv
  apply convexOn_of_deriv2_nonneg (convex_Ici _) hd.continuous.continuousOn
    hd.differentiableOn
  · intro t ht
    have ht' : 0 < t := by simpa only [interior_Ici, mem_Ioi] using ht
    rw [he]
    exact (oscillatingDerivative_hasDerivAt ht'.ne').differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : 0 < t := by simpa only [interior_Ici, mem_Ioi] using ht
    change 0 ≤ deriv (deriv oscillatingScalar) t
    rw [he, (oscillatingDerivative_hasDerivAt ht'.ne').deriv]
    linarith [Real.neg_one_le_sin (Real.log t), Real.neg_one_le_cos (Real.log t)]

private theorem oscillatingScalar_tangent {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    oscillatingScalar t + oscillatingDerivative t * (u - t) ≤ oscillatingScalar u := by
  rcases lt_trichotomy t u with hlt | rfl | hgt
  · have h := oscillatingScalar_convex.le_slope_of_hasDerivAt ht hu hlt
      (oscillatingScalar_hasDerivAt t)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at h
    linarith only [h]
  · simp
  · have h := oscillatingScalar_convex.slope_le_of_hasDerivAt hu ht hgt
      (oscillatingScalar_hasDerivAt t)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at h
    linarith only [h]

private noncomputable def oscillatingRatio (x t : ℝ) := oscillatingScalar t / (1 + x)

private noncomputable def oscillatingPotential (x t : ℝ) :=
  oscillatingRatio x t ^ 2 * (1 + x)

private theorem oscillatingScalar_pos {t : ℝ} (ht : 0 < t) : 0 < oscillatingScalar t :=
  mul_pos (sq_pos_of_pos ht) (by linarith [Real.neg_one_le_sin (Real.log t)])

private theorem oscillatingDerivative_pos {t : ℝ} (ht : 0 < t) :
    0 < oscillatingDerivative t :=
  mul_pos ht (by linarith [Real.neg_one_le_sin (Real.log t), Real.neg_one_le_cos (Real.log t)])

private theorem oscillatingPotential_tangent {x z t u : ℝ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    oscillatingPotential x t - oscillatingRatio x t ^ 2 * (z - x) +
        2 * oscillatingRatio x t * oscillatingDerivative t * (u - t) ≤
      oscillatingPotential z u := by
  have hxp : 0 < 1 + x := by positivity
  have hzp : 0 < 1 + z := by positivity
  have ht0 : 0 ≤ oscillatingScalar t := by
    rcases ht.eq_or_lt with h | h
    · simp [← h, oscillatingScalar]
    · exact (oscillatingScalar_pos h).le
  have hng : 0 ≤ 2 * oscillatingRatio x t := by
    unfold oscillatingRatio
    positivity
  have hga : oscillatingRatio x t * (1 + x) = oscillatingScalar t :=
    div_mul_cancel₀ _ hxp.ne'
  have hgb : oscillatingRatio z u * (1 + z) = oscillatingScalar u :=
    div_mul_cancel₀ _ hzp.ne'
  have hlin := mul_le_mul_of_nonneg_left (oscillatingScalar_tangent ht hu) hng
  have hsq := mul_nonneg (show 0 ≤ 1 + z from hzp.le)
    (sq_nonneg (oscillatingRatio z u - oscillatingRatio x t))
  rw [← hga, ← hgb] at hlin
  unfold oscillatingPotential
  nlinarith only [hlin, hsq]

private noncomputable def oscillatingField (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-oscillatingRatio (v 0) (v 1) ^ 2 + v 2,
    2 * oscillatingRatio (v 0) (v 1) * oscillatingDerivative (v 1), 1 - v 0]

private theorem oscillatingField_monotone (v w : Fin 3 → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ (v - w) ⬝ᵥ (oscillatingField v - oscillatingField w) := by
  have h₁ := oscillatingPotential_tangent (hv 0) (hw 0) (hv 1) (hw 1)
  have h₂ := oscillatingPotential_tangent (hw 0) (hv 0) (hw 1) (hv 1)
  simp [dotProduct, Fin.sum_univ_three, oscillatingField]
  nlinarith only [h₁, h₂]

private theorem oscillatingField_continuousOn : ContinuousOn oscillatingField {v | 0 ≤ v} := by
  have hC : Continuous oscillatingScalar :=
    continuous_iff_continuousAt.mpr fun t ↦ (oscillatingScalar_hasDerivAt t).continuousAt
  have hR : ContinuousOn (fun v : Fin 3 → ℝ ↦ oscillatingRatio (v 0) (v 1)) {v | 0 ≤ v} := by
    unfold oscillatingRatio
    exact (hC.comp (continuous_apply 1)).continuousOn.div
      (continuous_const.add (continuous_apply 0)).continuousOn
      (fun v hv ↦ by
        have hv0 : 0 ≤ v 0 := hv 0
        linarith)
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact (hR.pow 2).neg.add (continuous_apply 2).continuousOn
  · exact (continuousOn_const.mul hR).mul
      (oscillatingDerivative_continuous.comp (continuous_apply 1)).continuousOn
  · exact (continuous_const.sub (continuous_apply 0)).continuousOn

private theorem exists_oscillating_x {R : ℝ} (hR : 0 < R) :
    ∃ x ∈ Ioo (1 / 2 : ℝ) 1, R * (2 * x - 1) * (1 + x) = x * (1 - x) := by
  let h (x : ℝ) := R * (2 * x - 1) * (1 + x) - x * (1 - x)
  have hc : Continuous h := by
    unfold h
    fun_prop
  have h₀ : h (1 / 2) < 0 := by norm_num [h]
  have h₁ : 0 < h 1 := by
    dsimp [h]
    linarith
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hc.continuousOn (show (0 : ℝ) ∈ Icc (h (1 / 2)) (h 1) from ⟨h₀.le, h₁.le⟩)
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun heq ↦ ?_, lt_of_le_of_ne hx.2 fun heq ↦ ?_⟩,
    sub_eq_zero.mp he⟩
  · rw [heq, he] at h₀
    exact lt_irrefl 0 h₀
  · rw [← heq, he] at h₁
    exact lt_irrefl 0 h₁

private noncomputable def oscillatingParameter (x t : ℝ) :=
  2 * oscillatingRatio x t * oscillatingDerivative t * t

private noncomputable def oscillatingPrimal (x t : ℝ) : Fin 3 → ℝ :=
  ![x, t, oscillatingParameter x t / (1 - x)]

private theorem oscillatingCentral {R x t : ℝ} (hx : x ∈ Ioo (1 / 2 : ℝ) 1) (ht : 0 < t)
    (hR : R * oscillatingScalar t = 2 * oscillatingDerivative t * t)
    (he : R * (2 * x - 1) * (1 + x) = x * (1 - x)) :
    IsNCPCentralPoint oscillatingField (oscillatingParameter x t)
      (oscillatingPrimal x t) (oscillatingField (oscillatingPrimal x t)) := by
  let a := oscillatingRatio x t
  let μ := oscillatingParameter x t
  have hxpos : 0 < x := (by norm_num : (0 : ℝ) < 1 / 2).trans hx.1
  have hxm : 0 < 1 - x := sub_pos.mpr hx.2
  have hxp : 0 < 1 + x := by positivity
  have hg : a * (1 + x) = oscillatingScalar t := div_mul_cancel₀ _ hxp.ne'
  have ha : 0 < a := div_pos (oscillatingScalar_pos ht) hxp
  have hμ : 0 < μ := by
    dsimp only [μ, oscillatingParameter]
    exact mul_pos (mul_pos (mul_pos zero_lt_two ha) (oscillatingDerivative_pos ht)) ht
  have hval : μ = a ^ 2 * R * (1 + x) := calc
    μ = a * (2 * oscillatingDerivative t * t) := by
      dsimp [μ, oscillatingParameter, a]
      ring
    _ = a * (R * oscillatingScalar t) := by rw [hR]
    _ = a ^ 2 * R * (1 + x) := by rw [← hg]; ring
  have hxprod : x * (-a ^ 2 + μ / (1 - x)) = μ := by
    apply (mul_left_cancel₀ hxm.ne')
    field_simp [hxm.ne']
    rw [hval]
    linear_combination (a ^ 2) * he
  have hpos : ∀ j, 0 < oscillatingPrimal x t j := by
    intro j
    fin_cases j
    · exact hxpos
    · exact ht
    · exact div_pos hμ hxm
  have hprod (j : Fin 3) :
      oscillatingPrimal x t j * oscillatingField (oscillatingPrimal x t) j = μ := by
    fin_cases j
    · exact hxprod
    · change t * (2 * a * oscillatingDerivative t) = μ
      dsimp [μ, oscillatingParameter, a]
      ring
    · exact div_mul_cancel₀ μ hxm.ne'
  have hspos (j : Fin 3) : 0 < oscillatingField (oscillatingPrimal x t) j :=
    pos_of_mul_pos_right ((hprod j).symm ▸ hμ) (hpos j).le
  exact ⟨⟨rfl, fun j ↦ (hpos j).le, fun j ↦ (hspos j).le⟩, hpos, hspos, hμ, hprod⟩

private noncomputable def oscillatingTime (d : ℝ) (k : ℕ) :=
  Real.exp (d - k * (2 * Real.pi))

private theorem oscillatingTime_tendsto (d : ℝ) :
    Tendsto (oscillatingTime d) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (mul_pos zero_lt_two Real.pi_pos)
  refine Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun b ↦ ?_)
  exact ((tendsto_atTop.mp h) (d - b)).mono fun k hk ↦ by linarith only [hk]

private theorem oscillatingTime_rate {d c : ℝ} (hsin : Real.sin d = 0) (hcos : Real.cos d = c)
    (k : ℕ) :
    (2 * (10 + c) / 5) * oscillatingScalar (oscillatingTime d k) =
      2 * oscillatingDerivative (oscillatingTime d k) * oscillatingTime d k := by
  unfold oscillatingScalar oscillatingDerivative oscillatingTime
  rw [Real.log_exp, Real.sin_sub_nat_mul_two_pi, Real.cos_sub_nat_mul_two_pi, hsin, hcos]
  ring

private theorem oscillatingPhase {d c x : ℝ} (hsin : Real.sin d = 0) (hcos : Real.cos d = c)
    (hx : x ∈ Ioo (1 / 2 : ℝ) 1)
    (he : (2 * (10 + c) / 5) * (2 * x - 1) * (1 + x) = x * (1 - x)) :
    (∀ k : ℕ, IsNCPCentralPoint oscillatingField (oscillatingParameter x (oscillatingTime d k))
      (oscillatingPrimal x (oscillatingTime d k))
      (oscillatingField (oscillatingPrimal x (oscillatingTime d k)))) ∧
    Tendsto (fun k ↦ oscillatingParameter x (oscillatingTime d k)) atTop (𝓝[>] 0) := by
  have hc (k : ℕ) := oscillatingCentral hx (Real.exp_pos _)
    (oscillatingTime_rate hsin hcos k) he
  refine ⟨hc, tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦
    (hc k).2.2.2.1⟩⟩
  have hC : Continuous oscillatingScalar :=
    continuous_iff_continuousAt.mpr fun t ↦ (oscillatingScalar_hasDerivAt t).continuousAt
  have ht : Continuous (oscillatingParameter x) := by
    unfold oscillatingParameter oscillatingRatio
    exact ((continuous_const.mul (hC.div_const _)).mul
      oscillatingDerivative_continuous).mul continuous_id
  rw [← show oscillatingParameter x 0 = 0 by simp [oscillatingParameter]]
  exact (ht.continuousAt (x := (0 : ℝ))).tendsto.comp (oscillatingTime_tendsto d)

/-- **Paragraph after Corollary 2.19** of [ye1997interior], counterexample. There is a
continuous monotone field on the nonnegative orthant of $\mathbb{R}^3$ with a strictly feasible
point whose central path $\mu \mapsto (x(\mu), s(\mu))$ has no limit as $\mu \to 0^+$.

**Correction.** The source states that Corollary 2.19, including the convergence of the
central path, also applies to monotone complementarity problems. This declaration refutes the
convergence. The corrected statements are `Ye.ncpCentralPath_cluster_maximal`,
`Ye.ncpCentralPath_exists_maximal_cluster` and, for a semianalytic graph,
`Ye.ncpCentralPath_tendsto_of_isSemianalytic_graph`. -/
theorem exists_ncpCentralPath_without_limit :
    ∃ f : (Fin 3 → ℝ) → Fin 3 → ℝ, ContinuousOn f {x | 0 ≤ x} ∧
      (∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (x - z) ⬝ᵥ (f x - f z)) ∧
      (∃ x₀, (∀ j, 0 < x₀ j) ∧ ∀ j, 0 < f x₀ j) ∧
      ∃ p : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ),
        (∀ μ > 0, IsNCPCentralPoint f μ (p μ).1 (p μ).2) ∧
        ¬ ∃ a, Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  obtain ⟨x, hx, hex⟩ := exists_oscillating_x (R := 2 * (10 + 1) / 5) (by norm_num)
  obtain ⟨z, hz, hez⟩ := exists_oscillating_x (R := 2 * (10 + (-1)) / 5) (by norm_num)
  have hne : x ≠ z := by
    intro h
    rw [← h] at hez
    have hp : 0 < (2 * x - 1) * (1 + x) :=
      mul_pos (by linarith [hx.1]) (by linarith [hx.1])
    nlinarith only [hex, hez, hp]
  obtain ⟨hxcent, hxlim⟩ := oscillatingPhase Real.sin_zero Real.cos_zero hx hex
  obtain ⟨hzcent, hzlim⟩ := oscillatingPhase Real.sin_pi Real.cos_pi hz hez
  have hfeas : ∃ x₀, (∀ j, 0 < x₀ j) ∧ ∀ j, 0 < oscillatingField x₀ j :=
    ⟨_, (hxcent 0).2.1, (hxcent 0).2.2.1⟩
  let hcent {μ : ℝ} (hμ : 0 < μ) :=
    ncpCentral_existsUnique oscillatingField_continuousOn oscillatingField_monotone hfeas hμ
  let p (μ : ℝ) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    if hμ : 0 < μ then (hcent hμ).exists.choose else 0
  have hp {μ : ℝ} (hμ : 0 < μ) : IsNCPCentralPoint oscillatingField μ (p μ).1 (p μ).2 := by
    simpa only [p, dite_eq_left hμ] using (hcent hμ).exists.choose_spec
  refine ⟨oscillatingField, oscillatingField_continuousOn, oscillatingField_monotone,
    hfeas, p, fun _ ↦ hp, ?_⟩
  rintro ⟨a, ha⟩
  have ha₀ : Tendsto (fun μ ↦ (p μ).1 0) (𝓝[>] (0 : ℝ)) (𝓝 (a.1 0)) :=
    (continuous_apply 0).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp ha)
  have phase_unique {w : ℝ} {τ : ℕ → ℝ} {v : ℕ → Fin 3 → ℝ}
      (hc : ∀ k, IsNCPCentralPoint oscillatingField (τ k) (v k) (oscillatingField (v k)))
      (hv : ∀ k, v k 0 = w) (hl : Tendsto τ atTop (𝓝[>] 0)) : a.1 0 = w := by
    apply tendsto_nhds_unique_of_eventuallyEq (ha₀.comp hl) tendsto_const_nhds
    refine Eventually.of_forall fun k ↦ ?_
    have hμ : 0 < τ k := (hc k).2.2.2.1
    have hpair : p (τ k) = (v k, oscillatingField (v k)) :=
      (hcent hμ).unique (hp hμ) (hc k)
    change (p (τ k)).1 0 = w
    rw [hpair, ← hv k]
  have hex' : a.1 0 = x := phase_unique hxcent (fun _ ↦ rfl) hxlim
  have hez' : a.1 0 = z := phase_unique hzcent (fun _ ↦ rfl) hzlim
  exact hne (hex'.symm.trans hez')

end Ye
