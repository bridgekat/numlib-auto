/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter10.Section03.StepBound

/-!
# Ye, Section 10.3.2: Iteration bound of the high-order method

This module proves Theorem 10.2 of [ye1997interior]. The largest admissible parameter of
Algorithm 10.1 is bounded below uniformly over the wide neighborhood, and the affine gap identity
gives geometric decrease of the gap in every iteration above the tolerance. The number of
iterations is $O(n^{(r+1)/(2r)}\log((x^0)^T s^0/\varepsilon))$.

## Main results

* Theorem 10.2, `Ye.theorem_10_2`: the iteration bound with an explicit constant $C(\eta, \gamma)$.
-/

namespace Ye

open Matrix Set

variable {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]

/-- A run of Algorithm 10.1 starts in the wide neighborhood and follows its
line search, staying at the terminal point after reaching tolerance. -/
def higherOrderRun (P : LinearProgram m n) (r : ℕ) (η γ ε : ℝ)
    (q : ℕ → HigherOrderLPDirection m n) : Prop :=
  higherOrderWideNeighborhood P η (q 0) ∧ ∀ k, algorithm_10_1 P r η γ ε (q k) (q (k + 1))

omit [Nonempty n] in
/-- An admissible higher-order step preserves the wide neighborhood. -/
theorem algorithm_10_1_step_mem_neighborhood {P : LinearProgram m n} {r : ℕ}
    {η γ ε : ℝ} {q q' : HigherOrderLPDirection m n}
    (hq : higherOrderWideNeighborhood P η q) (hs : algorithm_10_1 P r η γ ε q q') :
    higherOrderWideNeighborhood P η q' := by
  rcases hs with ⟨_, rfl⟩ | ⟨_, d, _, t, ht, rfl, _⟩
  · exact hq
  · exact ht.2 t ⟨ht.1, le_rfl⟩

/-- The algorithm admits a run from every wide-neighborhood initial point
when the constraint rows are linearly independent. -/
theorem higherOrderRun_exists {P : LinearProgram m n} {r : ℕ} (hr : 1 ≤ r)
    (hA : LinearIndependent ℝ P.A) {η γ ε : ℝ} (hη : 0 < η) (hγ : γ < 1) (hε : 0 < ε)
    {q₀ : HigherOrderLPDirection m n} (hq : higherOrderWideNeighborhood P η q₀) :
    ∃ q, higherOrderRun P r η γ ε q ∧ q 0 = q₀ := by
  classical
  let S := {q : HigherOrderLPDirection m n // higherOrderWideNeighborhood P η q}
  have hex (q : S) : ∃ q' : S, algorithm_10_1 P r η γ ε q.val q'.val := by
    obtain ⟨q', hq', hstep⟩ :=
      algorithm_10_1_step_exists_of_linearIndependent hA hη hγ hε q.2 hr
    exact ⟨⟨q', hq'⟩, hstep⟩
  let f (q : S) : S := Classical.choose (hex q)
  let s : ℕ → S := Nat.rec ⟨q₀, hq⟩ fun _ ↦ f
  exact ⟨fun k ↦ (s k).val, ⟨hq, fun k ↦ Classical.choose_spec (hex (s k))⟩, rfl⟩

/-- The guaranteed proportional decrease of the complementarity gap. -/
noncomputable def higherOrderGapReduction (N r : ℕ) (η γ : ℝ) : ℝ :=
  (1 - γ) * higherOrderGuaranteedStep (higherOrderCoefficientScale N η γ) r η γ

/-- The guaranteed proportional gap decrease lies strictly between zero and one. -/
theorem higherOrderGapReduction_mem_Ioo {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    {η γ : ℝ} (hη : η ∈ Ioo 0 1) (hγ : γ ∈ Ioo 0 1) :
    higherOrderGapReduction N r η γ ∈ Ioo 0 1 := by
  have hM := one_le_higherOrderCoefficientScale hN hη.1 hη.2.le hγ.1.le
  have hT := higherOrderGuaranteedStep_pos (zero_lt_one.trans_le hM) r hη hγ.1
  have hT₁ := higherOrderGuaranteedStep_le_quarter hr hM hη hγ.1
  refine ⟨mul_pos (sub_pos.mpr hγ.2) hT, ?_⟩
  have hg : 1 - γ ≤ 1 := sub_le_self _ hγ.1.le
  have hu := mul_le_mul hg hT₁ hT.le (show (0 : ℝ) ≤ 1 from zero_le_one)
  change (1 - γ) * higherOrderGuaranteedStep (higherOrderCoefficientScale N η γ) r η γ < 1
  linarith only [hu]

/-- Each step either reaches the gap tolerance or contracts by the guaranteed
uniform factor. -/
theorem algorithm_10_1_gap_contract {P : LinearProgram m n} {r : ℕ} (hr : 1 ≤ r)
    {η γ ε : ℝ} (hη : η ∈ Ioo 0 1) (hγ : γ ∈ Ioo 0 1) (hε : 0 < ε)
    {q q' : HigherOrderLPDirection m n} (hq : higherOrderWideNeighborhood P η q)
    (hs : algorithm_10_1 P r η γ ε q q') :
    q'.x ⬝ᵥ q'.s ≤ ε ∨
      q'.x ⬝ᵥ q'.s ≤
        (1 - higherOrderGapReduction (Fintype.card n) r η γ) * (q.x ⬝ᵥ q.s) := by
  rcases hs with ⟨hgap, rfl⟩ | ⟨hg, d, hd, t, _, rfl, hsearch⟩
  · exact Or.inl hgap
  rcases hsearch with htol | hmax
  · exact Or.inl htol
  right
  have hstep := hmax.2 (higherOrderGuaranteedStep_mem_admissible hη hγ hq hr hd)
  have hnew := higherOrderCurve_gap (ys := (q.y, q.s)) hr hd t
  dsimp only at hnew
  rw [hnew]
  apply mul_le_mul_of_nonneg_right _ (hε.trans hg).le
  unfold higherOrderGapReduction
  have h := mul_le_mul_of_nonneg_left hstep (sub_nonneg.mpr hγ.2.le)
  linarith only [h]

/-- A uniform relative gap decrease above tolerance gives a logarithmic
bound on the first iterate meeting the tolerance. -/
theorem higherOrder_first_stop_of_gap_contraction {g : ℕ → ℝ} {δ ε : ℝ}
    (hδ : δ ∈ Ioo 0 1) (hε : 0 < ε)
    (hstep : ∀ k, g (k + 1) ≤ ε ∨ g (k + 1) ≤ (1 - δ) * g k) :
    ∃ k ≤ ⌈Real.log (g 0 / ε) / δ⌉₊, g k ≤ ε := by
  let K : ℕ := ⌈Real.log (g 0 / ε) / δ⌉₊
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ.2
  change ∃ k ≤ K, g k ≤ ε
  by_contra! hnone
  have hg₀ : 0 < g 0 := hε.trans (hnone 0 (Nat.zero_le _))
  have hpow (k : ℕ) (hk : k ≤ K) : g k ≤ (1 - δ) ^ k * g 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hcontr := (hstep k).resolve_left (not_le.mpr (hnone (k + 1) hk))
      calc
        g (k + 1) ≤ (1 - δ) * g k := hcontr
        _ ≤ (1 - δ) * ((1 - δ) ^ k * g 0) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) hpos.le
        _ = _ := by rw [pow_succ]; ring
  have hceil : Real.log (g 0 / ε) ≤ δ * K := by
    have h := (div_le_iff₀ hδ.1).mp (Nat.le_ceil (Real.log (g 0 / ε) / δ))
    change Real.log (g 0 / ε) ≤ (K : ℝ) * δ at h
    rwa [mul_comm] at h
  have hexp : (1 - δ) ^ K ≤ Real.exp (-(δ * K)) := by
    have he : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
    rw [← neg_mul, mul_comm (-δ), Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hpos.le he _
  have hlast : Real.exp (-(δ * K)) * g 0 ≤ ε := by
    have h := Real.exp_le_exp.mpr (neg_le_neg hceil)
    have he : Real.exp (-Real.log (g 0 / ε)) = ε / g 0 := by
      rw [Real.exp_neg, Real.exp_log (div_pos hg₀ hε), inv_div]
    rw [he] at h
    calc
      _ ≤ (ε / g 0) * g 0 := mul_le_mul_of_nonneg_right h hg₀.le
      _ = _ := div_mul_cancel₀ _ hg₀.ne'
  exact (not_le.mpr (hnone K le_rfl))
    ((hpow K le_rfl).trans ((mul_le_mul_of_nonneg_right hexp hg₀.le).trans hlast))

/-- After the ceiling of the log-gap ratio divided by the guaranteed gap
reduction, a run has an iterate meeting tolerance. -/
theorem higherOrderRun_first_stop {P : LinearProgram m n} {r : ℕ} (hr : 1 ≤ r)
    {η γ ε : ℝ} (hη : η ∈ Ioo 0 1) (hγ : γ ∈ Ioo 0 1) (hε : 0 < ε)
    {q : ℕ → HigherOrderLPDirection m n} (hq : higherOrderRun P r η γ ε q) :
    let g₀ := (q 0).x ⬝ᵥ (q 0).s
    let δ := higherOrderGapReduction (Fintype.card n) r η γ
    ∃ k ≤ ⌈Real.log (g₀ / ε) / δ⌉₊, (q k).x ⬝ᵥ (q k).s ≤ ε := by
  have hδ : higherOrderGapReduction (Fintype.card n) r η γ ∈ Ioo 0 1 :=
    higherOrderGapReduction_mem_Ioo (Fintype.card_pos (α := n)) hr hη hγ
  have hqk (k : ℕ) : higherOrderWideNeighborhood P η (q k) := by
    induction k with
    | zero => exact hq.1
    | succ k ih => exact algorithm_10_1_step_mem_neighborhood ih (hq.2 k)
  exact higherOrder_first_stop_of_gap_contraction (g := fun k ↦ (q k).x ⬝ᵥ (q k).s) hδ hε
    (fun k ↦ algorithm_10_1_gap_contract hr hη hγ hε (hqk k) (hq.2 k))

/-- The constant in the uniform iteration bound, depending only on the wide
neighborhood and centering parameters. -/
noncomputable def higherOrderIterationConstant (η γ : ℝ) : ℝ :=
  4 * higherOrderCoefficientScale 1 η γ ^ 2 / ((1 - γ) * min 1 (γ * (1 - η) / η))

/-- The reciprocal gap reduction grows at most as $N^{(r+1)/(2r)}$ at fixed
neighborhood and centering parameters. -/
theorem higherOrderGapReduction_inv_le {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    {η γ : ℝ} (hη : η ∈ Ioo 0 1) (hγ : γ ∈ Ioo 0 1) :
    (higherOrderGapReduction N r η γ)⁻¹ ≤
      higherOrderIterationConstant η γ * (N : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
  let H := higherOrderCoefficientScale 1 η γ
  let M := higherOrderCoefficientScale N η γ
  let c := min 1 (γ * (1 - η) / η)
  have hH : 1 ≤ H := one_le_higherOrderCoefficientScale le_rfl hη.1 hη.2.le hγ.1.le
  have hM : 1 ≤ M := one_le_higherOrderCoefficientScale hN hη.1 hη.2.le hγ.1.le
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hg := sub_pos.mpr hγ.2
  have hc : 0 < c := lt_min zero_lt_one (div_pos (mul_pos hγ.1 (sub_pos.mpr hη.2)) hη.1)
  have hms : M = H * Real.sqrt N := by
    simp only [M, H, higherOrderCoefficientScale, Nat.cast_one,
      Real.sqrt_div (Nat.cast_nonneg N), Real.sqrt_div zero_le_one, Real.sqrt_one]
    ring
  have hR : (r : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hrpos).mpr (by exact_mod_cast hr)
  have hHp : H ^ (r : ℝ)⁻¹ ≤ H := calc
    _ ≤ H ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH hR
    _ = _ := Real.rpow_one H
  have hpower : Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ)) ^ (r : ℝ)⁻¹ =
      (N : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
    congr 1
    field_simp [hrpos.ne']
  have hmul : M * M ^ (r : ℝ)⁻¹ ≤ H ^ 2 * (N : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
    rw [hms, Real.mul_rpow (zero_le_one.trans hH) (Real.sqrt_nonneg _), mul_mul_mul_comm, hpower]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le _)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hHp (zero_le_one.trans hH)
  have hinv : (higherOrderGapReduction N r η γ)⁻¹ =
      4 * (M * M ^ (r : ℝ)⁻¹) / ((1 - γ) * c) := by
    change ((1 - γ) * (c / (4 * M * M ^ (r : ℝ)⁻¹)))⁻¹ = _
    have hMpos := zero_lt_one.trans_le hM
    have hrpow := Real.rpow_pos_of_pos hMpos (r : ℝ)⁻¹
    field_simp [hg.ne', hc.ne', hMpos.ne', hrpow.ne']
  rw [hinv]
  calc
    _ ≤ 4 * (H ^ 2 * (N : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) / ((1 - γ) * c) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num))
        (mul_nonneg hg.le hc.le)
    _ = _ := by unfold higherOrderIterationConstant; dsimp only [H, c]; ring

/-- **Theorem 10.2** of [ye1997interior], iteration bound. Above tolerance,
Algorithm 10.1 uses at most the ceiling of the log-gap ratio times
$C(η,γ)N^{(r+1)/(2r)}$. A run already at tolerance stops at index zero. -/
theorem theorem_10_2 {P : LinearProgram m n} {r : ℕ} (hr : 1 ≤ r)
    {η γ ε : ℝ} (hη : η ∈ Ioo 0 1) (hγ : γ ∈ Ioo 0 1) (hε : 0 < ε)
    {q : ℕ → HigherOrderLPDirection m n} (hq : higherOrderRun P r η γ ε q) :
    let g₀ := (q 0).x ⬝ᵥ (q 0).s
    ∃ k ≤ ⌈higherOrderIterationConstant η γ *
      (Fintype.card n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) * Real.log (g₀ / ε)⌉₊,
      (q k).x ⬝ᵥ (q k).s ≤ ε := by
  let g₀ := (q 0).x ⬝ᵥ (q 0).s
  by_cases hg : g₀ ≤ ε
  · exact ⟨0, Nat.zero_le _, hg⟩
  have hN : 1 ≤ Fintype.card n := Fintype.card_pos
  have hlog : 0 ≤ Real.log (g₀ / ε) := Real.log_nonneg
    ((le_div_iff₀ hε).mpr (by simpa using le_of_not_ge hg))
  obtain ⟨k, hk, htol⟩ := higherOrderRun_first_stop hr hη hγ hε hq
  refine ⟨k, hk.trans (Nat.ceil_mono ?_), htol⟩
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (higherOrderGapReduction_inv_le hN hr hη hγ) hlog

end Ye
