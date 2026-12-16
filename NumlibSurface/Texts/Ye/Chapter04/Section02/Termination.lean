/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section02.Algorithm

/-!
# Ye, Section 4.2: Termination of dual path following

The objective threshold of Algorithm 4.2 converges geometrically to the optimal value
while the original primal–dual gap exceeds the tolerance [ye1997interior].

## Main results

* Theorem 4.7, `Ye.theorem_4_7`. The run reaches the printed primal–dual tolerance
  in at most $\lceil(25/2)\sqrt n\log((3/2)g_0/\epsilon)\rceil_+$ iterations.
* `Ye.theorem_4_7_levelGap` bounds the threshold gap by $\epsilon$ when the run uses
  primal–dual tolerance $2\epsilon/5$.

## Deviations from the source

* **Theorem 4.7** (correction). The printed stopping rule bounds the primal–dual gap but not
  the threshold gap $c^Tx(z^k)-z^k$; that bound needs the tolerance $2\epsilon/5$.
  Counterexample: `Ye.algorithm_4_2_levelGap_counterexample`. See `Ye.theorem_4_7` and
  `Ye.theorem_4_7_levelGap`.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [Nonempty n] [DecidableEq m] [DecidableEq n]

/-- **Theorem 4.7** of [ye1997interior] for the stopping test in Algorithm 4.2.
The run with proximity bound $1/5$ attains the true LP gap tolerance in at most
$\left\lceil (25/2)\sqrt n\log((3/2)g_0/\epsilon)\right\rceil_+$ iterations, where
$g_0=c^Tx^0-z^0$.

**Correction.** The source also claims $c^Tx(z^k)-z^k\le\epsilon$ at termination. The
guard of Algorithm 4.2 tests only $c^Tx(z^k)-b^Ty^k$, and
`Ye.algorithm_4_2_levelGap_counterexample` exhibits a run that meets this tolerance while its
threshold gap stays above it. The threshold bound holds with the tighter tolerance of
`Ye.theorem_4_7_levelGap`. -/
theorem theorem_4_7 {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A) {ε : ℝ}
    (hε : 0 < ε) (q₀ : DualPathFollowingState P) :
    let N := Real.sqrt (Fintype.card n : ℝ)
    ∃ k ≤ ⌈(25 / 2) * N * Real.log ((3 / 2) * (q₀.levelGap / ε))⌉₊,
      (dualPathFollowingRun hA ε q₀ k).gap ≤ ε := by
  obtain ⟨xStar, hxStar, ysStar, hysStar, hopt⟩ := P.lp_duality_theorem_1_13
    ⟨q₀.primal, (q₀.primal_mem hA).1⟩
    ⟨(q₀.dual, polytopeSlack P.A P.c q₀.dual), q₀.dual_mem.1⟩
  let zStar := P.primalObjective xStar
  let N := Real.sqrt (Fintype.card n : ℝ)
  let κ := (2 / 25) / N
  let L := Real.log ((3 / 2) * (q₀.levelGap / ε))
  let K : ℕ := ⌈(25 / 2) * N * L⌉₊
  let q := dualPathFollowingRun hA ε q₀
  let d (r : DualPathFollowingState P) := zStar - r.level
  have hN : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hκ : 0 < κ := div_pos (by norm_num) hN
  have hκinv : (25 / 2) * N * κ = 1 := by
    dsimp [κ]
    field_simp [hN.ne']
  have hK : L ≤ (K : ℝ) * κ := by
    have h := mul_le_mul_of_nonneg_right (Nat.le_ceil ((25 / 2) * N * L)) hκ.le
    have he : (25 / 2) * N * L * κ = L := by
      rw [mul_right_comm, hκinv, one_mul]
    simpa only [he] using h
  have hdual (r : DualPathFollowingState P) : P.b ⬝ᵥ r.dual ≤ zStar :=
    P.weak_duality_theorem_1_11 hxStar.1 r.dual_mem.1
  have hprimal (r : DualPathFollowingState P) : zStar ≤ P.primalObjective r.primal := by
    rw [show zStar = P.dualObjective ysStar from hopt]
    exact P.weak_duality_theorem_1_11 (r.primal_mem hA).1 hysStar.1
  have hpos (r : DualPathFollowingState P) : 0 < d r :=
    sub_pos.mpr (r.level_lt.trans_le (hdual r))
  have hd₀ : d q₀ ≤ q₀.levelGap := sub_le_sub_right (hprimal q₀) q₀.level
  have hgap (r : DualPathFollowingState P) : r.gap ≤ (3 / 2) * d r :=
    (r.gap_bounds hA).2.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hdual r) r.level) (by norm_num))
  change ∃ k ≤ K, (q k).gap ≤ ε
  by_contra! hnone
  have hdesc (k : ℕ) (hk : k ≤ K) :
      Real.log (d (q k)) ≤ Real.log (d q₀) - (k : ℝ) * κ := by
    induction k with
    | zero => simp [q]
    | succ k ih =>
      have hk' := (Nat.le_succ k).trans hk
      have hprev := ih hk'
      have hstep : d (q (k + 1)) ≤ (1 - κ) * d (q k) := by
        change d (dualPathFollowingRun hA ε q₀ (k + 1)) ≤ _
        rw [dualPathFollowingRun_succ_of_gap_gt hA ε q₀ k (hnone k hk')]
        exact (q k).advance_threshold_contracts hA (hprimal (q k))
      have hratio : d (q (k + 1)) / d (q k) ≤ 1 - κ :=
        (div_le_iff₀ (hpos (q k))).2 hstep
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hpos (q (k + 1))) (hpos (q k)))
      rw [Real.log_div (hpos (q (k + 1))).ne' (hpos (q k)).ne'] at hlog
      push_cast
      linarith only [hprev, hratio, hlog]
  let τ := ε / (3 / 2)
  have hτ : 0 < τ := div_pos hε (by norm_num)
  have hlast : τ < d (q K) := (div_lt_iff₀' (by norm_num)).2
    ((hnone K le_rfl).trans_le (hgap (q K)))
  have hlb : Real.log (d q₀ / τ) ≤ L := by
    apply Real.log_le_log (div_pos (hpos q₀) hτ)
    have h := div_le_div_of_nonneg_right hd₀ hτ.le
    have he : q₀.levelGap / τ = (3 / 2) * (q₀.levelGap / ε) := by
      dsimp [τ]
      field_simp [hε.ne']
    rw [← he]
    exact h
  rw [Real.log_div (hpos q₀).ne' hτ.ne'] at hlb
  have hlog := Real.log_lt_log hτ hlast
  linarith only [hdesc K le_rfl, hlog, hlb, hK]

/-- **Theorem 4.7** of [ye1997interior], the threshold bound. Algorithm 4.2 run with the
primal–dual gap tolerance $2\epsilon/5$ reaches, within
$\lceil(25/2)\sqrt n\log((15/4)g_0/\epsilon)\rceil_+$ iterations, a state whose primal–dual gap
is at most its threshold gap $c^Tx(z^k)-z^k$, and whose threshold gap is at most $\epsilon$.

**Correction.** The source claims the threshold bound for the tolerance $\epsilon$ itself,
which `Ye.algorithm_4_2_levelGap_counterexample` refutes. The threshold gap exceeds the
primal–dual gap by the positive objective slack, hence the tighter guard. -/
theorem theorem_4_7_levelGap {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A) {ε : ℝ}
    (hε : 0 < ε) (q₀ : DualPathFollowingState P) :
    let N := Real.sqrt (Fintype.card n : ℝ)
    ∃ k ≤ ⌈(25 / 2) * N * Real.log ((15 / 4) * (q₀.levelGap / ε))⌉₊,
      (dualPathFollowingRun hA ((2 / 5) * ε) q₀ k).gap ≤
        (dualPathFollowingRun hA ((2 / 5) * ε) q₀ k).levelGap ∧
      (dualPathFollowingRun hA ((2 / 5) * ε) q₀ k).levelGap ≤ ε := by
  have hε' : 0 < (2 / 5) * ε := mul_pos (by norm_num) hε
  obtain ⟨k, hk, hgap⟩ := theorem_4_7 hA hε' q₀
  let q := dualPathFollowingRun hA ((2 / 5) * ε) q₀ k
  have he : (3 / 2) * (q₀.levelGap / ((2 / 5) * ε)) = (15 / 4) * (q₀.levelGap / ε) := by
    field_simp [hε.ne']
    ring
  rw [he] at hk
  refine ⟨k, hk, ?_, ?_⟩
  · have h := q.level_lt
    unfold DualPathFollowingState.gap DualPathFollowingState.levelGap
    linarith only [h]
  · have h := q.levelGap_le_gap hA
    change q.gap ≤ (2 / 5) * ε at hgap
    linarith only [h, hgap]

/-- Counterexample to the threshold bound printed in **Theorem 4.7** of [ye1997interior].
The guard of Algorithm 4.2 can stop with threshold gap above its tolerance,
even at an exact analytic center of the objective-level polytope. In one dimension
take $A=b=c=1$, $y=0$, and $z=-1$ to obtain gaps $1$ and $2$. -/
theorem algorithm_4_2_levelGap_counterexample :
    ∃ (P : LinearProgram Unit Unit) (hA : LinearIndependent ℝ P.A)
      (q₀ : DualPathFollowingState P),
      P.b ≠ 0 ∧ IsDualAnalyticCenter (lpObjectiveLevelMatrix P Unit)
        (lpObjectiveLevelCost P Unit q₀.level) q₀.dual ∧
      ∀ k, (dualPathFollowingRun hA 1 q₀ k).gap = 1 ∧
        (dualPathFollowingRun hA 1 q₀ k).levelGap = 2 := by
  let P : LinearProgram Unit Unit := ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  let A := lpObjectiveLevelMatrix P Unit
  let s := repeatedObjectiveSlack P (-1) 0
  let e : Unit ⊕ Unit → ℝ := fun _ ↦ 1
  have hA : LinearIndependent ℝ P.A := by
    apply linearIndependent_unique_iff.mpr
    intro he
    have h := congrFun he ()
    change (1 : ℝ) = 0 at h
    norm_num at h
  have hs : s = e := by
    funext j
    rcases j with (⟨⟩ | ⟨⟩) <;>
      simp [s, e, P, repeatedObjectiveSlack, polytopeSlack]
  have hspos : ∀ j, 0 < s j := by rw [hs]; exact fun _ ↦ zero_lt_one
  have heker : A *ᵥ e = 0 := by
    rw [lpObjectiveLevelMatrix_mulVec]
    funext i
    simp [P, e, mulVec, dotProduct]
  have hη : dualCenterProximity A s = 0 := by
    have hb := dualCenterProximity_le_primalDualCenterProximity A
      (linearIndependent_lpObjectiveLevelMatrix (k := Unit) P hA) hspos heker
    have hp : primalDualCenterProximity e s = 0 := by
      simp [hs, primalDualCenterProximity, e, Pi.zero_def]
    rw [hp] at hb
    exact le_antisymm hb (norm_nonneg _)
  let q₀ : DualPathFollowingState P := ⟨-1, 0, hspos, hη.le.trans (by norm_num)⟩
  have hx : q₀.primal () = 1 := by
    have hk := (P.mem_primalInterior.mp (q₀.primal_mem hA)).1
    have h := congrFun hk ()
    simpa [P, mulVec, dotProduct] using h
  have hgap : q₀.gap = 1 := by
    simp [DualPathFollowingState.gap, LinearProgram.primalObjective, q₀, P, dotProduct, hx]
  have hlevel : q₀.levelGap = 2 := by
    norm_num [DualPathFollowingState.levelGap, LinearProgram.primalObjective, q₀, P,
      dotProduct, hx]
  have hstop (k : ℕ) : dualPathFollowingRun hA 1 q₀ k = q₀ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h : (dualPathFollowingRun hA 1 q₀ k).gap ≤ 1 := by rw [ih, hgap]
      rw [dualPathFollowingRun_succ_of_gap_le hA 1 q₀ k h, ih]
  have hslack : polytopeSlack A (lpObjectiveLevelCost P Unit (-1)) 0 = e :=
    (repeatedObjectiveSlack_eq_polytopeSlack P (-1) 0).symm.trans hs
  have ha : IsDualAnalyticCenter A (lpObjectiveLevelCost P Unit (-1)) 0 := by
    apply (isDualAnalyticCenter_iff_mulVec_inv_eq_zero ?_).2
    · simpa only [hslack, e, inv_one] using heker
    · exact repeatedObjectiveSlack_eq_polytopeSlack P (-1) 0 ▸ hspos
  have hb : P.b ≠ 0 := by
    intro he
    have h := congrFun he ()
    change (1 : ℝ) = 0 at h
    norm_num at h
  exact ⟨P, hA, q₀, hb, ha, fun k ↦ by rw [hstop, hgap, hlevel]; norm_num⟩

end Ye
