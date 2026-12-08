import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt

/-!
# Lower bounds for scaled potential gradients

For positive weights, the squared scaled gradient of the primal-dual logarithmic
potential has a universal positive lower bound when the excess parameter is at least
the square root of the dimension.
-/

open Finset
open scoped BigOperators

namespace InteriorPoint

/-- For positive weights $v$ with minimum $m$ and total $S$, the squared scaled
potential gradient is at least $3/4$ when $\rho^2\ge n$. -/
theorem scaledGradient_sq_ge_three_quarters {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (hv : ∀ i, 0 < v i) (i₀ : ι) (hi₀ : ∀ i, v i₀ ≤ v i)
    {ρ : ℝ} (hρ : (Fintype.card ι : ℝ) ≤ ρ ^ 2) :
    (3 : ℝ) / 4 ≤ v i₀ * ∑ i, (1 - (Fintype.card ι + ρ) / (∑ j, v j) * v i) ^ 2 / v i := by
  classical
  let N : ℝ := Fintype.card ι
  let m := v i₀
  let t (i : ι) : ℝ := v i / m
  let T := ∑ i, t i
  let S := univ.erase i₀
  let U := ∑ i ∈ S, t i
  let W := ∑ i ∈ S, (t i)⁻¹
  have hm : 0 < m := hv i₀
  have ht (i : ι) : 1 ≤ t i := (le_div_iff₀ hm).mpr (by simpa using hi₀ i)
  have htp (i : ι) : 0 < t i := zero_lt_one.trans_le (ht i)
  have hti : t i₀ = 1 := div_self hm.ne'
  have hTsplit : 1 + U = T := by
    simpa only [S, hti] using add_sum_erase univ t (mem_univ i₀)
  have hsum : N ≤ T := by
    simpa only [N, sum_const, card_univ, nsmul_eq_mul, mul_one] using
      sum_le_sum (s := univ) (fun i _ => ht i)
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (Fintype.card ι : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨i₀⟩))
  have hT : 0 < T := zero_lt_one.trans_le (hN.trans hsum)
  have hcard : (S.card : ℝ) = N - 1 := by
    have hEq : S.card + 1 = Fintype.card ι := by
      change (univ.erase i₀).card + 1 = Fintype.card ι
      rw [card_erase_of_mem (mem_univ i₀), card_univ]
      exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i₀⟩)
    apply eq_sub_of_add_eq
    change (S.card : ℝ) + 1 = (Fintype.card ι : ℝ)
    exact_mod_cast hEq
  have hsumv : (∑ i, v i) = m * T := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp [t]
    field_simp
  have hiden :
      v i₀ * (∑ i, (1 - (Fintype.card ι + ρ) / (∑ j, v j) * v i) ^ 2 / v i) =
        1 + W + (ρ ^ 2 - N ^ 2) / T := by
    calc
      _ = ∑ i, (1 - (N + ρ) / T * t i) ^ 2 / t i := by
        change m * _ = _
        rw [mul_sum, hsumv]
        apply sum_congr rfl
        intro i _
        dsimp [t, N]
        field_simp [hm.ne', hT.ne', (hv i).ne']
      _ = ∑ i, ((t i)⁻¹ - 2 * ((N + ρ) / T) + ((N + ρ) / T) ^ 2 * t i) := by
        apply sum_congr rfl
        intro i _
        field_simp [(htp i).ne']
        ring
      _ = 1 + W + (ρ ^ 2 - N ^ 2) / T := by
        have hW : 1 + W = ∑ i, (t i)⁻¹ := by
          simpa only [S, hti, inv_one] using
            add_sum_erase univ (fun i => (t i)⁻¹) (mem_univ i₀)
        rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
          ← mul_sum, ← hW]
        change 1 + W - N * _ + (_ : ℝ) ^ 2 * T = _
        field_simp [hT.ne']
        ring
  rw [hiden]
  have hρ' : (N - N ^ 2) / T ≤ (ρ ^ 2 - N ^ 2) / T :=
    div_le_div_of_nonneg_right (sub_le_sub_right hρ _) hT.le
  have hW0 : 0 ≤ W := sum_nonneg (fun i _ => inv_nonneg.mpr (htp i).le)
  rcases S.eq_empty_or_nonempty with hS | hS
  · have hN' : N = 1 := by simp [hS] at hcard; linarith
    rw [hN'] at hρ' ⊢
    have ht0 : (1 - 1 ^ 2 : ℝ) / T = 0 := by norm_num
    rw [ht0] at hρ'
    linarith
  · have hU : 0 < U := sum_pos (fun i _ => htp i) hS
    have hCS : (N - 1) ^ 2 ≤ U * W := by
      have h := sum_sq_le_sum_mul_sum_of_sq_le_mul S (r := fun _ => (1 : ℝ))
        (f := t) (g := fun i => (t i)⁻¹) (fun i _ => (htp i).le)
        (fun i _ => inv_nonneg.mpr (htp i).le)
        (fun i _ => by rw [mul_inv_cancel₀ (htp i).ne', one_pow])
      simpa only [sum_const, nsmul_eq_mul, mul_one, hcard] using h
    have hInv : (N - 1) ^ 2 / U ≤ W :=
      (div_le_iff₀ hU).mpr (by rwa [mul_comm])
    have hquarter : (N - 1) * (T - N) / (T * U) ≤ 1 / 4 := by
      apply (div_le_iff₀ (mul_pos hT hU)).mpr
      calc
        (N - 1) * (T - N) ≤ U ^ 2 / 4 := by
          nlinarith only [sq_nonneg (U - 2 * (N - 1)),
            congrArg (fun x : ℝ => (N - 1) * x) hTsplit]
        _ ≤ 1 / 4 * (T * U) := by
          have h := mul_le_mul_of_nonneg_right (show U ≤ T by linarith only [hTsplit]) hU.le
          linarith only [h]
    have hrewrite : 1 + (N - 1) ^ 2 / U + (N - N ^ 2) / T =
        1 - (N - 1) * (T - N) / (T * U) := by
      rw [← hTsplit]
      field_simp [hTsplit ▸ hT.ne', hU.ne', show 1 + U ≠ 0 by positivity]
      ring
    linarith only [hquarter, hrewrite, hInv, hρ']

/-- Let $v$ be a positive vector of length $n$ and $m$ its smallest entry. When
$\rho\ge\sqrt n$, the Euclidean norm of the vector with entries
$(1-(n+\rho)v_i/\sum_jv_j)/\sqrt{v_i}$, times $\sqrt{m}$, is at least $\sqrt{3/4}$. -/
theorem scaledGradient_norm_ge_sqrt_three_quarters {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (hv : ∀ i, 0 < v i) (i₀ : ι) (hi₀ : ∀ i, v i₀ ≤ v i)
    {ρ : ℝ} (hρ : Real.sqrt (Fintype.card ι : ℝ) ≤ ρ) :
    Real.sqrt (3 / 4) ≤ Real.sqrt (v i₀) *
      ‖(WithLp.toLp 2 (fun i =>
        (1 - (Fintype.card ι + ρ) / (∑ j, v j) * v i) / Real.sqrt (v i)) :
          EuclideanSpace ℝ ι)‖ := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ) / 4), mul_pow, Real.sq_sqrt (hv i₀).le,
    EuclideanSpace.real_norm_sq_eq]
  simp only [div_pow, Real.sq_sqrt (hv _).le]
  have hs : (Fintype.card ι : ℝ) ≤ ρ ^ 2 := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg (Fintype.card ι))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hρ 2
  exact scaledGradient_sq_ge_three_quarters v hv i₀ hi₀ hs

end InteriorPoint
