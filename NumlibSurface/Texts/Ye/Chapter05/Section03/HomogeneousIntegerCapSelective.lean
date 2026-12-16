/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerCapMargin

/-!
# Ye, Section 5.3.2: Theorem 5.10 for integer data through a central cap

The integer-data part of Theorem 5.10 and Exercise 5.8 of [ye1997interior] for the central-cap
method: with the dyadic cap radius, the stopping tolerance and the iteration count are computed from
the input width, and the operation count is $O(n^3L)$.

## Main results

* Theorem 5.10 and Exercise 5.8, `Ye.theorem_5_10_integer_homogeneous_cap_selective`: the integer
  operation count through the cap.
-/

open Matrix Set
open scoped Matrix BigOperators

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

local notation "R" => (m ⊕ Unit) ⊕ (n ⊕ Unit)
local notation "V" => (m ⊕ Unit) ⊕ ((m ⊕ Unit) ⊕ ((n ⊕ Unit) ⊕ (n ⊕ Unit)))

private theorem homogeneousCappedStart_product (P : LinearProgram m n) {r : ℝ}
    (hr : 0 < r) (i : V ⊕ Unit) :
    (homogeneousCappedStart P hr).x i * (homogeneousCappedStart P hr).ys.2 i =
      homogeneousCentralCapMean n := by
  rcases i with (i | ⟨⟩)
  · change homogeneousSplitStart r i * (homogeneousCentralCapMean n / homogeneousSplitStart r i) =
      homogeneousCentralCapMean n
    exact mul_div_cancel₀ _ ((homogeneousSplitStart_mem_primalInterior P hr).2 i).ne'
  · exact one_mul _

/-- The dimension, initial gap, and minimum initial slack of the capped LP
admit common linear-exponent bounds in the original integer width. -/
theorem homogeneousCappedStart_binary_bounds (I : IntegerLinearProgram m n) :
    let L := 52 * I.bitSize + 40
    let r := (2 : ℝ) ^ (6 * I.bitSize + 3)
    let q₀ := homogeneousCappedStart I.toLinearProgram (by positivity : 0 < r)
    (Fintype.card (V ⊕ Unit) : ℝ) ≤ 2 ^ L ∧ q₀.gap ≤ 2 ^ L ∧
      ∀ i, ((2 : ℝ) ^ L)⁻¹ ≤ q₀.ys.2 i := by
  intro L r q₀
  have hw := integerLinearProgram_card_sum_le_bitSize I
  have hdim : Fintype.card (V ⊕ Unit) ≤ 2 * I.bitSize + 5 := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have hdim' : (Fintype.card (V ⊕ Unit) : ℝ) ≤ 2 * (I.bitSize : ℝ) + 5 := by
    exact_mod_cast hdim
  have hL : (I.bitSize : ℝ) + 1 ≤ 2 ^ I.bitSize := by
    exact_mod_cast I.bitSize.lt_two_pow_self
  have h₁ : (1 : ℝ) ≤ 2 ^ I.bitSize := one_le_pow₀ (by norm_num)
  have hN : (Fintype.card (V ⊕ Unit) : ℝ) ≤ 2 ^ (I.bitSize + 3) := by
    rw [pow_add]
    norm_num only [show (2 : ℝ) ^ 3 = 8 by norm_num]
    linarith only [hdim', hL, h₁]
  have hμ : homogeneousCentralCapMean n ≤ 2 ^ (I.bitSize + 2) := by
    have hc : (Fintype.card n : ℝ) ≤ (I.bitSize : ℝ) := by
      exact_mod_cast (show Fintype.card n ≤ I.bitSize by omega)
    rw [homogeneousCentralCapMean, pow_add]
    norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num]
    linarith only [hc, hL]
  have hμ₁ : 1 ≤ homogeneousCentralCapMean n := by
    have hc : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
    unfold homogeneousCentralCapMean
    linarith only [hc]
  have hr : 2 ≤ r := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show 1 ≤ 6 * I.bitSize + 3 by omega))
  refine ⟨hN.trans (pow_le_pow_right₀ (by norm_num) (by dsimp only [L]; omega)), ?_, ?_⟩
  · calc
      q₀.gap = (Fintype.card (V ⊕ Unit) : ℝ) * homogeneousCentralCapMean n := by
        rw [q₀.gap_eq_dotProduct, dotProduct]
        simp only [q₀, homogeneousCappedStart_product, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (I.bitSize + 3) * (2 : ℝ) ^ (I.bitSize + 2) :=
        mul_le_mul hN hμ (zero_le_one.trans hμ₁) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by dsimp only [L]; omega)
  · intro i
    have hx : q₀.x i ≤ r := by
      rcases i with ((j | j | j | j) | ⟨⟩)
      · rcases j with (j | ⟨⟩)
        · exact le_rfl
        · exact hr
      · rcases j with (j | ⟨⟩)
        · exact le_rfl
        · exact one_le_two.trans hr
      · exact one_le_two.trans hr
      · exact one_le_two.trans hr
      · exact one_le_two.trans hr
    have he := homogeneousCappedStart_product I.toLinearProgram (by positivity : 0 < r) i
    change q₀.x i * q₀.ys.2 i = _ at he
    have hs : r⁻¹ ≤ q₀.ys.2 i := by
      rw [inv_le_iff_one_le_mul₀ (by dsimp only [r]; positivity)]
      rw [mul_comm]
      exact hμ₁.trans (he ▸ mul_le_mul_of_nonneg_right hx (q₀.dualInterior.2 i).le)
    apply le_trans _ hs
    exact inv_anti₀ (by dsimp only [r]; positivity)
      (pow_le_pow_right₀ (by norm_num) (by dsimp only [L]; omega))

open scoped Classical in
/-- **Theorem 5.10** and **Exercise 5.8** of [ye1997interior], accelerated
exact homogeneous optimization on integral data with independent constraint
rows. The explicitly centered cap uses a dyadic multiplier radius. The
stopping tolerance and count use the original binary width. The charge
counts exact-real arithmetic for the finite selective run and final
compatible projection. -/
theorem theorem_5_10_integer_homogeneous_cap_selective (I : IntegerLinearProgram m n)
    (hA : LinearIndependent ℝ I.toLinearProgram.A) :
    let L := 52 * I.bitSize + 40
    let r := (2 : ℝ) ^ (6 * I.bitSize + 3)
    let q₀ := homogeneousCappedStart I.toLinearProgram (by positivity : 0 < r)
    let hQ := homogeneousCappedStandard_linearIndependent I.toLinearProgram hA r
    let N := (Fintype.card (V ⊕ Unit) : ℝ)
    let B := (250 / 9 : ℝ) * ((10 * L + 5) * Real.log 2 + 1 / 24)
    let ε := ((2 : ℝ) ^ (9 * L + 5))⁻¹
    let run := finiteSelectiveRun hQ ε q₀
    ∃ k ≤ ⌈Real.sqrt N * B⌉₊,
      (run k).1.point.gap ≤ ε ∧ (∀ j < k, ε < (run j).1.point.gap) ∧
      let updates := ∑ i ∈ Finset.range k, ((selectivePotentialResetIndices
        (run i).1 (run (i + 1)).1.point).card : ℝ)
      rankOnePotentialArithmeticCharge (Fintype.card (R ⊕ Unit))
        (Fintype.card (V ⊕ Unit)) k updates 0 +
        (lpDenseCompatibleTryExactTermination (run k).2).2 ≤ 396 * N ^ 3 * (B + 1) ∧
      ∃ p, (lpDenseCompatibleTryExactTermination (run k).2).1 = some p ∧
        IsHomogeneousTerminationSolution I.toLinearProgram
          (homogeneousSplitPoint (p.1 ∘ Sum.inl)) := by
  classical
  intro L r q₀ hQ N B ε run
  let P := I.toLinearProgram
  let Q := homogeneousCappedStandard P r
  let σ := ((2 : ℝ) ^ L)⁻¹
  let ρ := Real.sqrt N
  have hr : 0 < r := by dsimp only [r]; positivity
  have hr₁ : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hqc : q₀ ∈ centralNeighborhoodTwo Q (1 / 4) :=
    homogeneousCappedStart_mem_centralNeighborhoodTwo P hr (by norm_num)
  have hdim : Fintype.card (R ⊕ Unit) ≤ Fintype.card (V ⊕ Unit) := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have hzero : Q.b ≠ 0 := by
    intro h
    have he := congrFun h (Sum.inl (Sum.inl (Sum.inr ())))
    change -(homogeneousSelfDualOffsets P 1 0 1).gap = 0 at he
    rw [homogeneousSelfDualOffsets_unitStart] at he
    have hn : (0 : ℝ) < Fintype.card n + 1 := by positivity
    exact (neg_ne_zero.mpr hn.ne') he
  have hN₁ : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast Fintype.card_pos (α := V ⊕ Unit)
  have hρ₁ : 1 ≤ ρ := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN₁
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ₁
  have hbal (i : V ⊕ Unit) :
      selectiveTrialBalance (V ⊕ Unit) * q₀.gap ≤ q₀.x i * q₀.ys.2 i := by
    have hβ : selectiveTrialBalance (V ⊕ Unit) ≤ 3 / (4 * N) := by
      change 1 / (2 * N) ≤ 3 / (4 * N)
      have hN : 0 < N := zero_lt_one.trans_le hN₁
      field_simp [hN.ne']
      linarith only [hN]
    exact (mul_le_mul_of_nonneg_right hβ q₀.gap_pos.le).trans
      (lpSupportBalance_of_centralNeighborhoodTwo hqc i)
  obtain ⟨q, hq, _⟩ := exists_integer_homogeneousTerminationSize_ge I
  have hqr := homogeneousSplitCapRadius_binary_bounds I hA hq
  obtain ⟨x, ys, hcomp, _⟩ := homogeneousCappedStandard_exists_margin I hr₁ hq hqr
  let C := Finset.univ.filter fun i ↦ 0 < x i
  have hC : (↑C : Set (V ⊕ Unit)) = {i | 0 < x i} := by
    ext i
    simp [C]
  obtain ⟨hN, hg, hσle⟩ := homogeneousCappedStart_binary_bounds I
  have hζ : projectionConditionBound Q.A C ≤ (2 : ℝ) ^ L := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      homogeneousCappedStandard_projectionCondition_le_binary I C
  have hξ : σ ≤ strictComplementaritySize Q := (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num) (show 8 * I.bitSize + 5 ≤ L by dsimp only [L]; omega))).trans
      (homogeneousCappedStandard_strictComplementaritySize_ge_binary I hA)
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  -- Forget the value of `ε` so that binder types mentioning it stay cheap to normalize.
  have hεdef : ε = ((2 : ℝ) ^ (9 * L + 5))⁻¹ := rfl
  clear_value ε
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hεbound : ε ≤ finiteSelectiveProjectionTolerance C q₀ σ :=
    hεdef ▸ finiteSelectiveProjectionTolerance_ge_binary q₀ hqc C L hN hg hζ hξ
  let T := rankOnePotentialIterationBudget q₀ ε / (9 / 250 : ℝ)
  have hlogg := Real.log_le_log q₀.gap_pos hg
  rw [Real.log_pow] at hlogg
  have hlogε : Real.log ε = -(9 * L + 5 : ℕ) * Real.log 2 := by
    rw [hεdef, Real.log_inv, Real.log_pow]
    ring
  have hE : q₀.barrierExcess ≤ 1 / 24 := by
    have hbar := analyticPrimalDualPotential_le_of_centerProximity q₀.primalInterior.2
      q₀.dualInterior.2 (η := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hqc
    unfold PrimalDualPotentialState.barrierExcess
    norm_num at hbar ⊢
    linarith only [hbar]
  have hE' : q₀.barrierExcess ≤ ρ * (1 / 24) := by
    have hh := mul_le_mul_of_nonneg_right hρ₁ (by norm_num : (0 : ℝ) ≤ 1 / 24)
    linarith only [hE, hh]
  have hT : T ≤ ρ * B := by
    change (q₀.potential ρ - N * Real.log N - ρ * Real.log ε) / (9 / 250 : ℝ) ≤ ρ * B
    rw [q₀.potential_eq_barrierExcess_add_log_gap, hlogε]
    have hh := mul_le_mul_of_nonneg_left hlogg hρ.le
    change _ ≤ ρ * (250 / 9 * ((10 * (L : ℝ) + 5) * Real.log 2 + 1 / 24))
    push_cast
    linarith only [hh, hE']
  have hBp : 0 ≤ B := by
    unfold B
    exact mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) (by norm_num))
  have hB : max (T / ρ) 0 ≤ B :=
    max_le ((div_le_iff₀ hρ).mpr (by simpa only [mul_comm] using hT)) hBp
  obtain ⟨k, hk, hgap, hfirst, hc, p, hp, _, _, _, _⟩ :=
    theorem_5_4_finite_selective_compatible_arithmetic Q hQ hdim hzero q₀ hbal hσ hσle
      hcomp C hC hε hεbound
  have hpcomp : Q.strictlyComplementary p.1 p.2 := by
    let saved := (run k).2
    let C' := lpDominantPrimalSupport saved.x saved.ys.2
    have hh := hp
    change (lpDenseCompatibleFaceProjection saved C').1.bind _ = some p at hh
    cases ho : (lpDenseCompatibleFaceProjection saved C').1 with
    | none => simp [ho] at hh
    | some d =>
      simp only [ho, Option.bind_some] at hh
      split at hh
      next hc =>
        obtain rfl := Option.some.inj hh
        exact hc
      next => simp at hh
  refine ⟨k, hk.trans (Nat.ceil_le_ceil hT), hgap, hfirst, ?_, p, hp, ?_⟩
  · exact hc.trans (mul_le_mul_of_nonneg_left (add_le_add hB le_rfl) (by positivity))
  · exact homogeneousCappedStandard_decode hr hq hqr hpcomp

end Ye
