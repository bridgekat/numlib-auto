/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Subproblem.Secular
import Numlib.Optimization.Subproblem.TrustRegion

/-!
# Ye, Section 9.4.3: Bisection for the ball multiplier

The positive definite shifted solves are classified by the radius test.
Bisection keeps an accepted right endpoint and halves the uncertainty
even when the exact multiplier is at the spectral threshold.
-/

open Subproblem
open scoped RealInnerProductSpace

namespace Ye

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_lt_of_rightShiftedSolve {g v w : E} {H : E →L[ℝ] E}
    {lam μ : ℝ} (hμ : lam < μ) (hv : 0 < ‖v‖)
    (hl : ∀ u, 0 ≤ ⟪(H + lam • (1 : E →L[ℝ] E)) u, u⟫)
    (hsv : (H + lam • (1 : E →L[ℝ] E)) v = -g)
    (hsw : (H + μ • (1 : E →L[ℝ] E)) w = -g) :
    ‖w‖ < ‖v‖ := by
  let T := H + lam • (1 : E →L[ℝ] E)
  have hTw : T w = -g - (μ - lam) • w := by
    change H w + μ • w = -g at hsw
    change H w + lam • w = _
    rw [← hsw, sub_smul]
    abel
  have ht : T (v - w) = (μ - lam) • w := by
    rw [map_sub, show T v = -g from hsv, hTw]
    abel
  have h := hl (v - w)
  change 0 ≤ ⟪T (v - w), v - w⟫ at h
  rw [ht, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
  have hc := sub_nonneg.mp (nonneg_of_mul_nonneg_right h (sub_pos.mpr hμ))
  have hC := (le_abs_self _).trans (abs_real_inner_le_norm w v)
  by_contra! hn
  have hwp : 0 < ‖w‖ := hv.trans_le hn
  have hle : ‖w‖ ≤ ‖v‖ := by
    apply le_of_mul_le_mul_left _ hwp
    nlinarith only [hc, hC]
  have heq := le_antisymm hn hle
  have hnorm : ‖v - w‖ ^ 2 = 0 := by
    apply le_antisymm ?_ (sq_nonneg _)
    rw [norm_sub_sq_real, real_inner_comm w v, heq]
    linarith only [hc]
  have hwv : v - w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  rw [hwv, map_zero] at ht
  have hw0 := (smul_eq_zero.mp ht.symm).resolve_left (sub_pos.mpr hμ).ne'
  simp [hw0] at hwp

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- **§9.4.3** of [ye1997interior]. The shift passes the search test when
the shifted operator is positive definite and the resolvent lies in the ball.
The spectral threshold is equivalent to positive definiteness by
`Subproblem.isSymmetricCoercive_add_smul_iff`. -/
def indefiniteQpShiftAccepts (g : E) (H : E →L[ℝ] E)
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (α μ : ℝ) : Prop :=
  -leftmost hH < μ ∧ ‖step g H μ‖ ≤ α

/-- **§9.4.3** of [ye1997interior]. On the positive definite side the
radius test accepts exactly at and above the active multiplier. The
active-radius hypothesis covers the indefinite ball problem. -/
theorem indefiniteQpShiftAccepts_iff (g : E) (H : E →L[ℝ] E)
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {α μstar μ : ℝ} {w : E}
    (hα : 0 < α) (hw : ‖w‖ = α) (hmul : IsTrustRegionMultiplier g H α w μstar) :
    indefiniteQpShiftAccepts g H hH α μ ↔ -leftmost hH < μ ∧ μstar ≤ μ := by
  refine and_congr_right fun hμ ↦ ?_
  have hs := step_spec (hH := hH) (g := g) hμ
  constructor
  · intro hv
    by_contra! hlt
    have hpos : 0 < ‖step g H μ‖ := by
      by_contra! hz
      have hn := norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
      have hg : g = 0 := by
        have hh := hs.1
        rwa [hn, map_zero, eq_comm, neg_eq_zero] at hh
      have hh := hmul.shifted
      have hsNe : -leftmost hH < μstar := hμ.trans hlt
      rw [hg, neg_zero] at hh
      have hw0 := (injective_add_smul (hH := hH) hsNe) (hh.trans (map_zero _).symm)
      rw [hw0, norm_zero] at hw
      linarith only [hw, hα]
    have hPSD := (isPositive_add_smul_iff (hH := hH) μ).mpr hμ.le
    have hh := norm_lt_of_rightShiftedSolve hlt hpos hPSD.inner_nonneg_left hs.1 hmul.shifted
    rw [hw] at hh
    linarith only [hh, hv]
  · intro hle
    rcases hle.eq_or_lt with he | hlt
    · subst μ
      rw [← hs.2 w hmul.shifted, hw]
    · have hh := norm_lt_of_rightShiftedSolve hlt (hw ▸ hα)
        hmul.isPositive.inner_nonneg_left hmul.shifted hs.1
      exact hh.le.trans_eq hw

/-- **§9.4.3** of [ye1997interior]. At each midpoint, the shifted
definiteness and radius test determine which half interval to keep. -/
noncomputable def indefiniteQpMultiplierBisection
    (g : E) (H : E →L[ℝ] E) (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (α : ℝ)
    (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | k + 1 =>
    let interval := indefiniteQpMultiplierBisection g H hH α a b k
    let mid := (interval.1 + interval.2) / 2
    open Classical in
    if indefiniteQpShiftAccepts g H hH α mid then (interval.1, mid) else (mid, interval.2)

/-- **§9.4.3** of [ye1997interior]. After `k` bisections the exact
multiplier remains bracketed and the right endpoint is accepted. Its
error is at most the original width divided by `2 ^ k`. -/
theorem indefiniteQpMultiplierBisection_spec (g : E) (H : E →L[ℝ] E)
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {α μstar a b : ℝ} {w : E}
    (hα : 0 < α) (hw : ‖w‖ = α) (hmul : IsTrustRegionMultiplier g H α w μstar)
    (ha : a ≤ μstar) (hb : indefiniteQpShiftAccepts g H hH α b) (k : ℕ) :
    let ab := indefiniteQpMultiplierBisection g H hH α a b k
    ab.1 ≤ μstar ∧ μstar ≤ ab.2 ∧ indefiniteQpShiftAccepts g H hH α ab.2 ∧
      ab.2 - ab.1 = (b - a) / 2 ^ k := by
  classical
  have hstar : -leftmost hH ≤ μstar := (isPositive_add_smul_iff (hH := hH) μstar).mp hmul.isPositive
  induction k with
  | zero =>
    exact ⟨ha, ((indefiniteQpShiftAccepts_iff g H hH hα hw hmul).mp hb).2, hb, by simp
      [indefiniteQpMultiplierBisection]⟩
  | succ k ih =>
    let ab := indefiniteQpMultiplierBisection g H hH α a b k
    let mid := (ab.1 + ab.2) / 2
    obtain ⟨hlo, hhi, hright, hwidth⟩ := ih
    change ab.1 ≤ μstar at hlo
    change μstar ≤ ab.2 at hhi
    change indefiniteQpShiftAccepts g H hH α ab.2 at hright
    change ab.2 - ab.1 = (b - a) / 2 ^ k at hwidth
    have hhalf : (b - a) / 2 ^ (k + 1) = (ab.2 - ab.1) / 2 := by
      rw [pow_succ, ← div_div, ← hwidth]
    change let p := if indefiniteQpShiftAccepts g H hH α mid then (ab.1, mid) else (mid, ab.2)
      p.1 ≤ μstar ∧ μstar ≤ p.2 ∧ indefiniteQpShiftAccepts g H hH α p.2 ∧
        p.2 - p.1 = (b - a) / 2 ^ (k + 1)
    by_cases hp : indefiniteQpShiftAccepts g H hH α mid
    · simp only [ite_eq_left hp]
      refine ⟨hlo, ((indefiniteQpShiftAccepts_iff g H hH hα hw hmul).mp hp).2, hp, ?_⟩
      rw [hhalf]
      dsimp [mid]
      ring
    · simp only [ite_eq_right hp]
      have hm : mid ≤ μstar := by
        by_contra! hm
        exact hp ((indefiniteQpShiftAccepts_iff g H hH hα hw hmul).mpr ⟨hstar.trans_lt hm, hm.le⟩)
      refine ⟨hm, hhi, hright, ?_⟩
      rw [hhalf]
      dsimp [mid]
      ring

/-- **§9.4.3** of [ye1997interior]. The number of interval halvings
needed for the target width is the natural ceiling of the base-two
logarithm of the starting width divided by the tolerance. -/
noncomputable def indefiniteQpMultiplierBisectionSteps (a b η : ℝ) : ℕ :=
  ⌈Real.log ((b - a) / η) / Real.log 2⌉₊

/-- **§9.4.3** of [ye1997interior]. After the logarithmic iteration
count, the accepted right endpoint exceeds the true multiplier by at
most the specified tolerance. -/
theorem indefiniteQpMultiplierBisection_tolerance (g : E) (H : E →L[ℝ] E)
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {α μstar a b η : ℝ} {w : E}
    (hα : 0 < α) (hw : ‖w‖ = α) (hmul : IsTrustRegionMultiplier g H α w μstar)
    (ha : a ≤ μstar) (hb : indefiniteQpShiftAccepts g H hH α b) (hη : 0 < η) :
    let k := indefiniteQpMultiplierBisectionSteps a b η
    let μ := (indefiniteQpMultiplierBisection g H hH α a b k).2
    indefiniteQpShiftAccepts g H hH α μ ∧ μstar ≤ μ ∧ μ - μstar ≤ η := by
  dsimp only
  let k := indefiniteQpMultiplierBisectionSteps a b η
  let ab := indefiniteQpMultiplierBisection g H hH α a b k
  obtain ⟨hlo, hhi, hright, hwidth⟩ := indefiniteQpMultiplierBisection_spec g H hH
    hα hw hmul ha hb k
  change ab.1 ≤ μstar at hlo
  change ab.2 - ab.1 = (b - a) / (2 : ℝ) ^ k at hwidth
  have hba := ha.trans ((indefiniteQpShiftAccepts_iff g H hH hα hw hmul).mp hb).2
  have hdivide : (b - a) / (2 : ℝ) ^ k ≤ η := by
    rcases hba.eq_or_lt with he | hlt
    · simp [he, hη.le]
    · have hp : 0 < (2 : ℝ) ^ k := by positivity
      have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hk : Real.log ((b - a) / η) / Real.log 2 ≤ (k : ℝ) := Nat.le_ceil _
      have ht : (b - a) / η ≤ (2 : ℝ) ^ k := by
        apply (Real.log_le_log_iff (div_pos (sub_pos.mpr hlt) hη) hp).mp
        rw [Real.log_pow]
        exact (div_le_iff₀ hlog2).mp hk
      exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using (div_le_iff₀ hη).mp ht)
  have hupper : ab.2 - μstar ≤ ab.2 - ab.1 := sub_le_sub_left hlo _
  refine ⟨hright, hhi, hupper.trans ?_⟩
  rw [hwidth]
  exact hdivide

end Ye
