/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section05
import NumlibSurface.Texts.Ye.Chapter04.Section01.Algorithm

/-!
# Ye, Section 4.1: Termination of Karmarkar's algorithm

At a central start, the starting slacks control the average ratio of current to
initial primal coordinates. This bounds the potential from below while the
gap remains above the tolerance [ye1997interior].

## Main results

* Theorem 4.4, `Ye.theorem_4_4`. Algorithm 4.1 reaches the gap tolerance in at most
  $\lceil(15/4)((n+1)\log(g_0/\epsilon)+n\log 2)\rceil_+$ iterations.

## Deviations from the source

* **Theorem 4.4** (typo). The source prints $z^k\le b^Ty^k<z^*$; the dual objective satisfies
  $b^Ty^k\le z^*$ and can equal $z^*$. See `Ye.theorem_4_4`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
/-- Before termination, the potential of any feasible iterate is bounded below
by the central initial potential plus the logarithmic tolerance term. -/
theorem karmarkar_potential_lower_of_gap [Nonempty n] {P : LinearProgram m n}
    {q₀ q : KarmarkarState P} {μ₀ ε : ℝ} (h₀ : IsLPCentralPoint P μ₀ q₀.x q₀.ys)
    (hε : 0 < ε) (hε₀ : ε ≤ q₀.gap) (hgap : ε < q.gap) :
    q₀.potential + (Fintype.card n + 1) * Real.log (ε / q₀.gap) -
      Fintype.card n * Real.log 2 < q.potential := by
  let N : ℝ := Fintype.card n
  let a := 2 * (q.gap / ε)
  have hN : 0 < N := by positivity
  have hg := hε.trans hgap
  have hg₀ := hε.trans_le hε₀
  have ha : 0 < a := mul_pos two_pos (div_pos hg hε)
  have hμ := h₀.2.2.1
  have hx := (P.mem_primalInterior.mp q.primalInterior).2
  have hx₀ := (P.mem_primalInterior.mp h₀.1).2
  have hs₀ := (P.mem_dualInterior.mp h₀.2.1).2
  have hg₀_eq : q₀.gap = N * μ₀ :=
    (P.dualityGap_eq_dotProduct h₀.primalFeasible h₀.dualFeasible).trans h₀.dotProduct_eq
  have hval := P.weak_duality_theorem_1_11 h₀.primalFeasible q.dualFeasible
  have hdot : q.x ⬝ᵥ q₀.ys.2 ≤ q.gap + q₀.gap := by
    rw [← P.dualityGap_eq_dotProduct q.primalInterior.1 h₀.dualFeasible]
    unfold KarmarkarState.gap LinearProgram.dualityGap
    linarith only [hval]
  have hratio : 1 + q.gap / q₀.gap ≤ a := by
    have h₁ : 1 ≤ q.gap / ε := (one_le_div hε).2 hgap.le
    have h₂ := div_le_div_of_nonneg_left hg.le hε hε₀
    dsimp only [a]
    linarith only [h₁, h₂]
  have hbound : ∑ j, q.x j / q₀.x j ≤ N * a := by
    have he (j : n) : q.x j / q₀.x j = (q.x j * q₀.ys.2 j) / μ₀ := by
      rw [← h₀.2.2.2 j]
      field_simp [(hx₀ j).ne', (hs₀ j).ne']
    rw [Finset.sum_congr rfl (fun j _ ↦ he j), ← Finset.sum_div]
    change (q.x ⬝ᵥ q₀.ys.2) / μ₀ ≤ N * a
    have hsum := div_le_div_of_nonneg_right hdot hμ.le
    have hb : (q.gap + q₀.gap) / μ₀ = N * (1 + q.gap / q₀.gap) := by
      rw [hg₀_eq]
      field_simp [hμ.ne', hN.ne']
      ring
    rw [hb] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_left hratio hN.le)
  have hlogsum : dualAnalyticPotential q.x - dualAnalyticPotential q₀.x ≤ N * Real.log a := by
    have hnorm : (∑ j, (q.x j / (a * q₀.x j) - 1)) ≤ 0 := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      simp_rw [mul_comm a, ← div_div, ← Finset.sum_div]
      exact sub_nonpos.mpr ((div_le_iff₀ ha).2 hbound)
    have ht := (Real.sum_log_sub_sum_log_le_sum_div_sub_one
      (fun j ↦ mul_pos ha (hx₀ j)) hx).trans hnorm
    simp_rw [Real.log_mul ha.ne' (hx₀ _).ne'] at ht
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
    unfold dualAnalyticPotential
    linarith only [ht]
  have hloga : Real.log a = Real.log 2 + (Real.log q.gap - Real.log ε) := by
    change Real.log (2 * (q.gap / ε)) = _
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (div_pos hg hε).ne',
      Real.log_div hg.ne' hε.ne']
  rw [hloga] at hlogsum
  have ht := Real.log_lt_log hε hgap
  rw [Real.log_div hε.ne' hg₀.ne']
  change (N + 1) * Real.log q₀.gap - dualAnalyticPotential q₀.x +
    (N + 1) * (Real.log ε - Real.log q₀.gap) - N * Real.log 2 <
      (N + 1) * Real.log q.gap - dualAnalyticPotential q.x
  linarith only [hlogsum, ht]

/-- **Theorem 4.4** of [ye1997interior]. Starting from a central pair, the
objective-improving ratio test and projected steps achieve the tolerance within
$\lceil (15/4)((n+1)\log(g_0/\epsilon)+n\log 2)\rceil_+$ iterations.
The terminal pair is strictly primal feasible and dual feasible.

**Typo.** The source also prints $b^Ty^k<z^*$ with a strict inequality. The ratio search of
Step 2 can return an optimal multiplier on the boundary of the dual feasible set (for
instance when $A=b=c=1$, it returns $y=1$), so the dual objective satisfies
$b^Ty^k\le z^*$; weak duality gives the non-strict form, which is what the gap bound uses. -/
theorem theorem_4_4 [Nonempty n] {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A)
    (hb : P.b ≠ 0) {ε μ₀ : ℝ} (hε : 0 < ε) (q₀ : KarmarkarState P)
    (h₀ : IsLPCentralPoint P μ₀ q₀.x q₀.ys) :
    let N : ℝ := Fintype.card n
    ∃ k ≤ ⌈(15 / 4) * ((N + 1) * Real.log (q₀.gap / ε) + N * Real.log 2)⌉₊,
      (karmarkarRun hA hb hε q₀ k).gap ≤ ε := by
  let N : ℝ := Fintype.card n
  let B := (N + 1) * Real.log (q₀.gap / ε) + N * Real.log 2
  let δ : ℝ := 4 / 15
  let K : ℕ := ⌈(15 / 4) * B⌉₊
  let q := karmarkarRun hA hb hε q₀
  change ∃ k ≤ K, (q k).gap ≤ ε
  by_contra! hnone
  have hε₀ : ε < q₀.gap := hnone 0 (Nat.zero_le _)
  have hg₀ := hε.trans hε₀
  have hK : B ≤ (K : ℝ) * δ := by
    apply (div_le_iff₀ (by norm_num : 0 < δ)).1
    have he : B / δ = (15 / 4) * B := by dsimp only [δ]; ring
    rw [he]
    exact Nat.le_ceil _
  have hdesc (k : ℕ) (hk : k ≤ K) : (q k).potential ≤ q₀.potential - (k : ℝ) * δ := by
    induction k with
    | zero => simp [q]
    | succ k ih =>
      have hstep := (karmarkarRun_succ_iteration hA hb hε q₀ k).decrease hA hε (hnone _ hk)
      change (q (k + 1)).potential ≤ (q k).potential - δ at hstep
      have hprev := ih ((Nat.le_succ k).trans hk)
      push_cast
      linarith only [hstep, hprev]
  have hlow := karmarkar_potential_lower_of_gap h₀ hε hε₀.le (hnone K le_rfl)
  have hlog : Real.log (ε / q₀.gap) = -Real.log (q₀.gap / ε) := by
    rw [Real.log_div hε.ne' hg₀.ne', Real.log_div hg₀.ne' hε.ne']
    ring
  rw [hlog] at hlow
  change q₀.potential + (N + 1) * (-Real.log (q₀.gap / ε)) - N * Real.log 2 <
    (q K).potential at hlow
  have hbound : q₀.potential - B < (q K).potential := by
    convert hlow using 1
    dsimp only [B]
    ring
  linarith only [hdesc K le_rfl, hbound, hK]

end Ye
