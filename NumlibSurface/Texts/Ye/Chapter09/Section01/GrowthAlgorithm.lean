/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthProgress

/-!
# Ye, Section 9.1: The von Neumann central-section algorithm

Algorithm 9.1 of [ye1997interior] increases the growth factor and then
recenters once. The stopped run uses the evaluated barrier and the
lower bound of Lemma 9.3. Its outer iteration budget depends on the
initial evaluated barrier.

## Deviations from the source

* **Theorem 9.8** (reading). The count is explicit and retains the initial barrier; the printed
  order holds for entries of $B$ at most one. See `Ye.theorem_9_8` and `Ye.theorem_9_8_normalized`.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A feasible pair within the fixed proximity budget of Algorithm 9.1. -/
structure GrowthAlgorithmState (A B : Matrix m n ℝ) where
  /-- Current growth factor. -/
  factor : ℝ
  /-- Output slack. -/
  output : m → ℝ
  /-- Dual price. -/
  price : m → ℝ
  /-- Normalized productive intensity. -/
  intensity : n → ℝ
  /-- Dual slack. -/
  slack : n → ℝ
  /-- The growth factor is nonnegative. -/
  factor_nonneg : 0 ≤ factor
  /-- The primal system is feasible. -/
  primal : GrowthPrimalFeasible A B factor output intensity
  /-- The dual system is feasible. -/
  dual : GrowthDualFeasible A B factor price slack
  /-- The joint complementarity proximity lies within the algorithm's budget. -/
  proximity : growthCenterProximity output price intensity slack ≤ growthAlgorithmProximity

open scoped Classical in
/-- One factor increase and one Newton recentering of Algorithm 9.1. -/
noncomputable def growthAlgorithmStep [Nonempty n] {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hcol : growthNoZeroInputColumn A)
    {γstar : ℝ} (hstar : IsGreatest (growthFactors A B) γstar)
    (q : GrowthAlgorithmState A B) : GrowthAlgorithmState A B :=
  let Δ := growthFactorIncrease A q.price q.intensity growthAlgorithmFraction
  let g := q.factor + Δ
  let sb := q.output - Δ • (A *ᵥ q.intensity)
  let zb := q.slack + Δ • (Aᵀ *ᵥ q.price)
  let d := growthNewtonDirection (B - g • A) sb q.price q.intensity zb
  have h := theorem_9_7 hA hcol hstar q.primal q.dual q.proximity
  ⟨g, sb + d.slack, q.price + d.price, q.intensity + d.intensity, zb + d.dualSlack,
    q.factor_nonneg.trans h.1.le, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

/-- The unstopped recursion of Algorithm 9.1, with a given approximate
center pair for the starting factor zero. -/
noncomputable def algorithm_9_1 [Nonempty n] {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hcol : growthNoZeroInputColumn A)
    {γstar : ℝ} (hstar : IsGreatest (growthFactors A B) γstar)
    (initial : GrowthAlgorithmState A B) (hzero : initial.factor = 0) :
    ℕ → GrowthAlgorithmState A B
  | 0 => initial
  | k + 1 => growthAlgorithmStep hA hcol hstar (algorithm_9_1 hA hcol hstar initial hzero k)

/-- The successor of the recursion has a strictly larger factor below the
optimum and decreases the evaluated barrier by the fixed amount. -/
theorem growthAlgorithmStep_progress [Nonempty n] {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hcol : growthNoZeroInputColumn A)
    {γstar : ℝ} (hstar : IsGreatest (growthFactors A B) γstar)
    (q : GrowthAlgorithmState A B) :
    let q' := growthAlgorithmStep hA hcol hstar q
    q.factor < q'.factor ∧ q'.factor < γstar ∧
      growthBarrier A B q'.factor q'.intensity ≤
        growthBarrier A B q.factor q.intensity - growthAlgorithmDecrease := by
  obtain ⟨hinc, hopt, _, _, _, _, _, _, _, hpot⟩ :=
    theorem_9_7 hA hcol hstar q.primal q.dual q.proximity
  exact ⟨hinc, hopt, hpot⟩

/-- Positive coordinate products at an algorithm state follow from its
proximity budget. -/
theorem GrowthAlgorithmState.positive {A B : Matrix m n ℝ}
    (q : GrowthAlgorithmState A B) :
    (∀ i, 0 < q.output i) ∧ (∀ i, 0 < q.price i) ∧
      (∀ j, 0 < q.intensity j) ∧ (∀ j, 0 < q.slack j) := by
  let d : m ⊕ n → ℝ := Sum.elim (fun i => q.price i * q.output i - 1)
    (fun j => q.slack j * q.intensity j - 1)
  have hd (k : m ⊕ n) : |d k| ≤ growthAlgorithmProximity :=
    (PiLp.norm_apply_le (WithLp.toLp 2 d) k).trans q.proximity
  have h₁ (i : m) : 0 < q.price i * q.output i := by
    have h := (abs_le.mp (hd (Sum.inl i))).1
    change -growthAlgorithmProximity ≤ q.price i * q.output i - 1 at h
    unfold growthAlgorithmProximity at h
    linarith only [h]
  have h₂ (j : n) : 0 < q.slack j * q.intensity j := by
    have h := (abs_le.mp (hd (Sum.inr j))).1
    change -growthAlgorithmProximity ≤ q.slack j * q.intensity j - 1 at h
    unfold growthAlgorithmProximity at h
    linarith only [h]
  exact ⟨fun i => pos_of_mul_pos_right (h₁ i) (q.dual.2.1 i),
    fun i => pos_of_mul_pos_left (h₁ i) (q.primal.2.2.1 i),
    fun j => pos_of_mul_pos_right (h₂ j) (q.dual.2.2 j),
    fun j => pos_of_mul_pos_left (h₂ j) (q.primal.2.2.2 j)⟩

/-- Every state of Algorithm 9.1 has a strictly feasible intensity. -/
theorem GrowthAlgorithmState.strictLevel {A B : Matrix m n ℝ}
    (q : GrowthAlgorithmState A B) :
    q.intensity ∈ strictGrowthLevelSet A B q.factor :=
  ⟨q.primal.2.1, q.positive.2.2.1, q.primal.1 ▸ q.positive.1⟩

/-- The logarithmic threshold for the stopping test of Algorithm 9.1.
The margin below the bound of Lemma 9.3 absorbs the approximation error
of the current barrier evaluation, including at equality in the test. -/
noncomputable def growthStoppingThreshold (m n : Type*) [Fintype m] [Fintype n]
    (R ε : ℝ) : ℝ :=
  ((Fintype.card m : ℝ) + Fintype.card n) * Real.log (ε / R) -
    Fintype.card m * Real.log 2 - Fintype.card n * Real.log (Fintype.card n) - 1 / 132

/-- **Theorem 9.8** of [ye1997interior], outer-iteration bound. Given an initial approximate center,
the first state satisfying the evaluated barrier test achieves the stated relative accuracy. The
explicit bound retains the initial barrier, which is sensitive to the scale of the output matrix.

**Reading.** The source states an iteration count $O((m+n)(\log(R/\epsilon)+\log n))$ for a suitable
choice of $\delta$ and $\beta$. Here the proximity budget and the step constant are fixed, and the
explicit count retains the evaluated barrier of the initial center, which depends on the scale of
$B$. For entries of $B$ at most one the printed order follows, see `Ye.theorem_9_8_normalized`. -/
theorem theorem_9_8 [Nonempty m] [Nonempty n] {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (hcol : growthNoZeroInputColumn A)
    {γstar : ℝ} (hstar : IsGreatest (growthFactors A B) γstar)
    {ystar : n → ℝ} (hystar : ystar ∈ growthLevelSet A B γstar)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hπR : ∀ i, 1 / R ≤ ((B + A) *ᵥ ystar) i)
    (hξR : 1 / R ≤ growthMixingLimit A γstar ((B + A) *ᵥ ystar))
    (initial : GrowthAlgorithmState A B) (hzero : initial.factor = 0) :
    let q := algorithm_9_1 hA hcol hstar initial hzero
    let T := growthStoppingThreshold m n R ε
    let V (k : ℕ) := growthBarrier A B (q k).factor (q k).intensity
    ∃ k : ℕ, (k : ℝ) ≤ 1 + max 0 ((V 0 - T) / growthAlgorithmDecrease) ∧
      V k ≤ T ∧ (∀ j < k, T < V j) ∧
      (q k).intensity ∈ growthLevelSet A B (q k).factor ∧
      (γstar - (q k).factor) / (γstar + 1) ∈ Ioo 0 ε := by
  let q := algorithm_9_1 hA hcol hstar initial hzero
  let T := growthStoppingThreshold m n R ε
  let V (k : ℕ) := growthBarrier A B (q k).factor (q k).intensity
  have hstep (k : ℕ) : V (k + 1) ≤ V k - growthAlgorithmDecrease :=
    (growthAlgorithmStep_progress hA hcol hstar (q k)).2.2
  have hdesc (k : ℕ) : V k ≤ V 0 - (k : ℝ) * growthAlgorithmDecrease := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      linarith only [ih, hstep k]
  have hex : ∃ k : ℕ, V k ≤ T := by
    by_contra! hn
    obtain ⟨k, hk⟩ := exists_nat_gt ((V 0 - T) / growthAlgorithmDecrease)
    have hb := (div_lt_iff₀ growthAlgorithmDecrease_pos).mp hk
    linarith only [hb, hdesc k, hn k]
  classical
  let k := Nat.find hex
  have hk : V k ≤ T := Nat.find_spec hex
  have hfirst (j : ℕ) (hj : j < k) : T < V j := lt_of_not_ge (Nat.find_min hex hj)
  have hbound : (k : ℝ) ≤ 1 + max 0 ((V 0 - T) / growthAlgorithmDecrease) := by
    cases hkEq : k with
    | zero =>
        exact le_trans (by norm_num) (le_add_of_nonneg_right (le_max_left _ _))
    | succ j =>
        rw [Nat.cast_succ, add_comm (j : ℝ), add_le_add_iff_left]
        apply le_trans _ (le_max_right _ _)
        apply (le_div_iff₀ growthAlgorithmDecrease_pos).mpr
        linarith only [hfirst j (hkEq.symm ▸ Nat.lt_succ_self j), hdesc j]
  let p := q k
  have hopt := lt_growthFactor_of_strictLevel hstar p.strictLevel
  have hden : 0 < γstar + 1 := by linarith only [p.factor_nonneg, hopt]
  have hlower : 0 < (γstar - p.factor) / (γstar + 1) :=
    div_pos (sub_pos.mpr hopt) hden
  have hupper : (γstar - p.factor) / (γstar + 1) < ε := by
    by_contra! hge
    have hmin := lemma_9_3 hA hB p.factor_nonneg hopt hystar hR hε hπR hξR hge
    obtain ⟨hs, hx, hy, hz⟩ := p.positive
    have hgap := growthBarrier_gap_le p.primal p.dual hs hx hy hz p.proximity
      (by norm_num [growthAlgorithmProximity])
    change growthMaxPotential A B p.factor - V k ≤ _ at hgap
    norm_num [growthAlgorithmProximity] at hgap
    unfold T growthStoppingThreshold at hk
    linarith only [hk, hgap, hmin]
  refine ⟨k, hbound, hk, hfirst, ?_, hlower, hupper⟩
  exact ⟨p.primal.2.1, p.primal.2.2.2, p.primal.1 ▸ p.primal.2.2.1⟩


omit [Fintype m] in
private theorem normalizedGrowthIntensity_le_one {A B : Matrix m n ℝ} {γ : ℝ}
    {y : n → ℝ} (hy : y ∈ strictGrowthLevelSet A B γ) (j : n) : y j ≤ 1 :=
  (Finset.single_le_sum (fun l _ => (hy.2.1 l).le) (Finset.mem_univ j)).trans_eq hy.1

/-- If the output matrix is scaled entrywise to at most one, the initial
evaluated barrier at growth factor zero is nonpositive. -/
theorem growthBarrier_zero_nonpos {A B : Matrix m n ℝ}
    (hscale : ∀ i j, B i j ≤ 1) {y : n → ℝ} (hy : y ∈ strictGrowthLevelSet A B 0) :
    growthBarrier A B 0 y ≤ 0 := by
  have hy' (j : n) : Real.log (y j) ≤ 0 :=
    Real.log_nonpos (hy.2.1 j).le (normalizedGrowthIntensity_le_one hy j)
  have hs (i : m) : ((B - (0 : ℝ) • A) *ᵥ y) i ≤ 1 := by
    simp only [zero_smul, sub_zero, mulVec, dotProduct]
    calc
      ∑ j, B i j * y j ≤ ∑ j, y j :=
        Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (hy.2.1 j).le (hscale i j)
      _ = 1 := hy.1
  exact add_nonpos (Finset.sum_nonpos fun i _ => Real.log_nonpos (hy.2.2 i).le (hs i))
    (Finset.sum_nonpos fun j _ => hy' j)

/-- With normalized outputs and tolerance at most one, the explicit bound
of Theorem 9.8 has the stated order in the dimensions and logarithms.
Each outer step uses the Newton solve from Equation (9.7). -/
theorem theorem_9_8_normalized [Nonempty m] [Nonempty n] {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (hscale : ∀ i j, B i j ≤ 1)
    (hcol : growthNoZeroInputColumn A)
    {γstar : ℝ} (hstar : IsGreatest (growthFactors A B) γstar)
    {ystar : n → ℝ} (hystar : ystar ∈ growthLevelSet A B γstar)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hπR : ∀ i, 1 / R ≤ ((B + A) *ᵥ ystar) i)
    (hξR : 1 / R ≤ growthMixingLimit A γstar ((B + A) *ᵥ ystar))
    (initial : GrowthAlgorithmState A B) (hzero : initial.factor = 0) :
    let q := algorithm_9_1 hA hcol hstar initial hzero
    ∃ k : ℕ, (k : ℝ) ≤ 1 + 3 * ((Fintype.card m : ℝ) + Fintype.card n) *
        (Real.log (R / ε) + Real.log (Fintype.card n)) / growthAlgorithmDecrease ∧
      growthBarrier A B (q k).factor (q k).intensity ≤ growthStoppingThreshold m n R ε ∧
      (q k).intensity ∈ growthLevelSet A B (q k).factor ∧
      (γstar - (q k).factor) / (γstar + 1) ∈ Ioo 0 ε := by
  let M : ℝ := Fintype.card m
  let N : ℝ := Fintype.card n
  let C := growthAlgorithmDecrease
  let T := growthStoppingThreshold m n R ε
  let L := Real.log (R / ε) + Real.log N
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hN : 1 ≤ N := by
    have hn : 1 ≤ Fintype.card n := Nat.succ_le_of_lt Fintype.card_pos
    change (1 : ℝ) ≤ (Fintype.card n : ℝ)
    exact_mod_cast hn
  have hMN : 1 ≤ M + N := by linarith only [hM, hN]
  have hstarPos : 0 < γstar :=
    hzero ▸ lt_growthFactor_of_strictLevel hstar initial.strictLevel
  have hπ (i : m) : 0 < ((B + A) *ᵥ ystar) i := (one_div_pos.mpr hR).trans_le (hπR i)
  have hξ := (growthMixingLimit_spec hA (by linarith only [hstarPos]) hπ).2.1
  have hR₂ : 2 ≤ R := by
    have he := (div_le_iff₀ hR).mp (hξR.trans hξ)
    linarith only [he]
  have hlog₂ : Real.log 2 ≤ Real.log (R / ε) := by
    apply Real.log_le_log (by norm_num)
    apply (le_div_iff₀ hε).2
    linarith only [hR₂, hε₁]
  have hhalflog : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    norm_num at h
    linarith only [h]
  have hlogR : 1 / 2 ≤ Real.log (R / ε) := hhalflog.trans hlog₂
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hL : 0 ≤ L := by dsimp only [L]; linarith only [hlogR, hlogN]
  have hbudget : -T ≤ 3 * (M + N) * L := by
    change -((M + N) * Real.log (ε / R) - M * Real.log 2 - N * Real.log N - 1 / 132) ≤ _
    have hlog : Real.log (ε / R) = -Real.log (R / ε) := by
      rw [Real.log_div hε.ne' hR.ne', Real.log_div hR.ne' hε.ne']
      ring
    have ha : M * Real.log 2 ≤ (M + N) * Real.log (R / ε) :=
      (mul_le_mul_of_nonneg_left hlog₂ hM).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by linarith only [hN]))
          (by linarith only [hlogR]))
    have hb : N * Real.log N ≤ (M + N) * Real.log N :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM) hlogN
    have hc : 1 / 132 ≤ (M + N) * Real.log (R / ε) := by
      have he := mul_le_mul hMN hlogR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by linarith only [hMN])
      linarith only [he]
    dsimp only [L]
    rw [hlog]
    nlinarith only [ha, hb, hc, mul_nonneg (by linarith only [hMN] : 0 ≤ M + N) hlogN]
  obtain ⟨k, hk, htest, _, hfeas, hgap⟩ :=
    theorem_9_8 hA hB hcol hstar hystar hR hε hπR hξR initial hzero
  have hV : growthBarrier A B initial.factor initial.intensity ≤ 0 := by
    rw [hzero]
    exact growthBarrier_zero_nonpos hscale (hzero ▸ initial.strictLevel)
  change (k : ℝ) ≤ 1 + max 0 ((growthBarrier A B initial.factor initial.intensity - T) / C)
    at hk
  have hcomp : max 0 ((growthBarrier A B initial.factor initial.intensity - T) / C) ≤
      3 * (M + N) * L / C := by
    apply max_le
    · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hMN])) hL)
        growthAlgorithmDecrease_pos.le
    · apply div_le_div_of_nonneg_right _ growthAlgorithmDecrease_pos.le
      linarith only [hbudget, hV]
  exact ⟨k, hk.trans (add_le_add le_rfl hcomp), htest, hfeas, hgap⟩

end Ye
