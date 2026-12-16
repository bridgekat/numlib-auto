/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthDuality

/-!
# Ye, Section 9.1: The endpoint of the algorithm for reducible growth models

Under the standing growth assumptions the primal central-section iteration
approaches the least dual factor. Positive optimal activity makes that
factor coincide with the greatest primal factor. Applying the same
iteration to the reciprocal transposed model addresses the other side
of a possible duality overlap [ye1997interior, §9.1.3].
-/

open Matrix Set Filter
open scoped Matrix Topology

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem growthBarrier_lower_of_better_reference {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {γ a : ℝ} (hγ : γ ≤ a) {y : n → ℝ}
    (hy : y ∈ strictGrowthLevelSet A B a) :
    y ∈ strictGrowthLevelSet A B γ ∧ growthBarrier A B a y ≤ growthBarrier A B γ y := by
  have he : (B - γ • A) *ᵥ y = (B - a • A) *ᵥ y + (a - γ) • (A *ᵥ y) := by
    simp only [sub_mulVec, smul_mulVec, sub_smul]
    abel
  have hs (i : m) : ((B - a • A) *ᵥ y) i ≤ ((B - γ • A) *ᵥ y) i := by
    rw [he]
    have hAy : 0 ≤ (A *ᵥ y) i :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hy.2.1 j).le
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hγ) hAy)
  exact ⟨⟨hy.1, hy.2.1, fun i => (hy.2.2 i).trans_le (hs i)⟩,
    add_le_add (Finset.sum_le_sum fun i _ => Real.log_le_log (hy.2.2 i) (hs i)) le_rfl⟩

/-- Without positive optimal activity, the unstopped primal algorithm
approaches the least dual growth factor under the standing hypotheses. -/
theorem algorithm_9_1_factor_tendsto_dualLeast [Nonempty n]
    {A B : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hcol : growthNoZeroInputColumn A)
    {γstar ηstar : ℝ} (hγ : IsGreatest (growthFactors A B) γstar)
    (hη : IsLeast (dualGrowthFactors A B) ηstar)
    (initial : GrowthAlgorithmState A B) (hzero : initial.factor = 0) :
    Tendsto (fun k => (algorithm_9_1 hA hcol hγ initial hzero k).factor) atTop (𝓝 ηstar) := by
  let q := algorithm_9_1 hA hcol hγ initial hzero
  let V (k : ℕ) := growthBarrier A B (q k).factor (q k).intensity
  have hs (k : ℕ) := growthAlgorithmStep_progress hA hcol hγ (q k)
  have hmono : StrictMono (fun k => (q k).factor) :=
    strictMono_nat_of_lt_succ (fun k => (hs k).1)
  have hopt (k : ℕ) : (q k).factor ≤ ηstar :=
    growthDualFactors_lower_of_strictLevel hA (q k).strictLevel hη.1
  have hdec (k : ℕ) : V k ≤ V 0 - (k : ℝ) * growthAlgorithmDecrease := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : V (k + 1) ≤ V k - growthAlgorithmDecrease := (hs k).2.2
      rw [Nat.cast_succ]
      linarith only [ih, hstep]
  apply tendsto_order.2
  refine ⟨fun a ha => ?_, fun a ha => .of_forall (fun k => (hopt k).trans_lt ha)⟩
  have hk : ∃ k, a < (q k).factor := by
    by_contra! hn
    obtain ⟨y, hy⟩ := strictGrowthLevelSet_nonempty_below_dual hη ha
    let L := growthBarrier A B a y - 1 / 264
    have hL (k : ℕ) : L ≤ V k := by
      let p := q k
      obtain ⟨hy', hb⟩ := growthBarrier_lower_of_better_reference hA (hn k) hy
      have hb' := hb.trans (growthBarrier_le_growthMaxPotential hy')
      obtain ⟨hsp, hxp, hyp, hzp⟩ := p.positive
      have hgap := growthBarrier_gap_le p.primal p.dual hsp hxp hyp hzp p.proximity
        (by norm_num [growthAlgorithmProximity])
      norm_num [growthAlgorithmProximity] at hgap
      change L ≤ growthBarrier A B p.factor p.intensity
      dsimp only [L]
      linarith only [hb', hgap]
    obtain ⟨k, hlarge⟩ := exists_nat_gt ((V 0 - L) / growthAlgorithmDecrease)
    have hbudget := (div_lt_iff₀ growthAlgorithmDecrease_pos).1 hlarge
    linarith only [hbudget, hL k, hdec k]
  obtain ⟨k, hk⟩ := hk
  exact eventually_atTop.2 ⟨k, fun j hj => hk.trans_le (hmono.monotone hj)⟩


/-- Transposing and interchanging the input and output matrices exchanges
the positive extremal factors by reciprocation. -/
theorem growth_transposed_extrema {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hcol : growthNoZeroInputColumn A)
    {γstar ηstar : ℝ} (hγpos : 0 < γstar) (hηpos : 0 < ηstar)
    (hγ : IsGreatest (growthFactors A B) γstar)
    (hη : IsLeast (dualGrowthFactors A B) ηstar) :
    IsGreatest (growthFactors Bᵀ Aᵀ) ηstar⁻¹ ∧
      IsLeast (dualGrowthFactors Bᵀ Aᵀ) γstar⁻¹ := by
  refine ⟨⟨(mem_dualGrowthFactors_iff_inv_mem_growthFactors hηpos).1 hη.1, ?_⟩, ⟨?_, ?_⟩⟩
  · intro η hη'
    by_cases hp : 0 < η
    · have hpinv : 0 < η⁻¹ := inv_pos.mpr hp
      have hd : η⁻¹ ∈ dualGrowthFactors A B :=
        (mem_dualGrowthFactors_iff_inv_mem_growthFactors hpinv).2 (by simpa only [inv_inv])
      have hb := hη.2 hd
      simpa only [inv_inv] using inv_anti₀ hηpos hb
    · exact (le_of_not_gt hp).trans (inv_nonneg.mpr hηpos.le)
  · have hp : 0 < γstar⁻¹ := inv_pos.mpr hγpos
    apply (mem_dualGrowthFactors_iff_inv_mem_growthFactors hp).2
    simpa only [inv_inv, transpose_transpose] using hγ.1
  · intro γ hγ'
    have hp : 0 < γ := growthDualFactor_pos (fun j i => hB i j)
      (fun j i => hA i j) (show growthNoZeroOutputRow Aᵀ from hcol) hγ'
    have hf : γ⁻¹ ∈ growthFactors A B := by
      simpa only [transpose_transpose] using
        (mem_dualGrowthFactors_iff_inv_mem_growthFactors hp).1 hγ'
    have hb := hγ.2 hf
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hp) hb

/-- Applied to the transposed reciprocal model, the algorithm recovers the
greatest primal factor as the limit of reciprocals of the new factors. -/
theorem algorithm_9_1_transposed_inv_factor_tendsto_primalGreatest [Nonempty m] [Nonempty n]
    {A B : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hcol : growthNoZeroInputColumn A) (hrow : growthNoZeroOutputRow B)
    {γstar ηstar : ℝ} (hγ : IsGreatest (growthFactors A B) γstar)
    (hη : IsLeast (dualGrowthFactors A B) ηstar)
    (initial : GrowthAlgorithmState Bᵀ Aᵀ) (hzero : initial.factor = 0) :
    let hγ' := (growth_transposed_extrema hA hB hcol
      (lt_growthFactor_of_strictLevel hγ
        (strictGrowthLevelSet_nonempty_of_nonpos hA hB hrow le_rfl).choose_spec)
      (growthDualFactor_pos hA hB hrow hη.1) hγ hη).1
    Tendsto (fun k => (algorithm_9_1 (fun j i => hB i j) hrow hγ' initial hzero k).factor⁻¹)
      atTop (𝓝 γstar) := by
  obtain ⟨y, hy⟩ := strictGrowthLevelSet_nonempty_of_nonpos hA hB hrow le_rfl
  have hγpos := lt_growthFactor_of_strictLevel hγ hy
  have hηpos := growthDualFactor_pos hA hB hrow hη.1
  obtain ⟨hγ', hη'⟩ := growth_transposed_extrema hA hB hcol hγpos hηpos hγ hη
  have hlim := algorithm_9_1_factor_tendsto_dualLeast (fun j i => hB i j) hrow
    hγ' hη' initial hzero
  simpa only [inv_inv] using hlim.inv₀ (inv_pos.mpr hγpos).ne'

end Ye
