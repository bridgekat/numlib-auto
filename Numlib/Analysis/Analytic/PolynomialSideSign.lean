/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.Order
import Mathlib.Order.Filter.Finite

/-!
# Right-hand signs of finite powers and analytic inward perturbations
-/

open Filter Set Topology
open scoped BigOperators

namespace RealAnalyticGeometry

/-- The first nonzero coefficient from a finite set of degrees is positive. -/
def IsFirstCoefficientPositive (I : Finset ℕ) (a : ℕ → ℝ) : Prop :=
  ∃ j ∈ I, 0 < a j ∧ ∀ i ∈ I, i < j → a i = 0

private theorem factor_finset_sum_pow (I : Finset ℕ) (a : ℕ → ℝ)
    {j : ℕ} (hj : j ∈ I) (hzero : ∀ i ∈ I, i < j → a i = 0) :
    ∃ q : ℝ → ℝ, Continuous q ∧ q 0 = a j ∧
      ∀ x : ℝ, (∑ i ∈ I, a i * x ^ i) = x ^ j * q x := by
  classical
  let q (x : ℝ) := ∑ i ∈ I, a i * x ^ (i - j)
  refine ⟨q, continuous_finsetSum _ (fun i _ ↦ continuous_const.mul (continuous_id.pow _)), ?_,
    ?_⟩
  · change (∑ i ∈ I, a i * (0 : ℝ) ^ (i - j)) = a j
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp
    · intro i hi hn
      rcases lt_or_gt_of_ne hn with h | h
      · simp [hzero i hi h]
      · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
  · intro x
    change (∑ i ∈ I, a i * x ^ i) = x ^ j * ∑ i ∈ I, a i * x ^ (i - j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : i < j
    · simp [hzero i hi h]
    · rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (Nat.le_of_not_gt h)]

private theorem eventually_pos_pow_of_pos (n : ℕ) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ^ n :=
  (show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).mono
    fun _ ht ↦ pow_pos ht n

/-- A real finite power sum is positive immediately to the right of zero exactly when
the first nonzero listed coefficient is positive. -/
theorem eventually_pos_finset_sum_pow_iff (I : Finset ℕ) (a : ℕ → ℝ) :
    (∀ᶠ t : ℝ in 𝓝[>] 0, 0 < ∑ i ∈ I, a i * t ^ i) ↔ IsFirstCoefficientPositive I a := by
  classical
  constructor
  · intro h
    have hn : ∃ j, j ∈ I ∧ a j ≠ 0 := by
      by_contra! hz
      obtain ⟨t, ht⟩ := h.exists
      have h0 : ∑ j ∈ I, a j * t ^ j = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hz i hi]
      rw [h0] at ht
      exact (lt_irrefl _ ht)
    let j := Nat.find hn
    obtain ⟨hj, hjn⟩ := Nat.find_spec hn
    have hzero : ∀ i ∈ I, i < j → a i = 0 := fun i hi hij ↦
      not_ne_iff.mp fun hnz ↦ (not_le_of_gt hij) (Nat.find_min' hn ⟨hi, hnz⟩)
    obtain ⟨q, hq, hq0, hfac⟩ := factor_finset_sum_pow I a hj hzero
    refine ⟨j, hj, ?_, hzero⟩
    rcases lt_or_gt_of_ne hjn with hn | hp
    · have hqn : ∀ᶠ t : ℝ in 𝓝[>] 0, q t < 0 := by
        have hneg : q 0 < 0 := hq0 ▸ hn
        have h' : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), q t < 0 :=
          hq.continuousAt.eventually_mem (Iio_mem_nhds hneg)
        exact h'.filter_mono nhdsWithin_le_nhds
      obtain ⟨t, ht, htn, htp⟩ := (h.and (hqn.and (eventually_pos_pow_of_pos j))).exists
      rw [hfac] at ht
      exact ((mul_neg_of_pos_of_neg htp htn).not_gt ht).elim
    · exact hp
  · rintro ⟨j, hj, hjp, hzero⟩
    obtain ⟨q, hq, hq0, hfac⟩ := factor_finset_sum_pow I a hj hzero
    have hqp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < q t := by
      have hpos : 0 < q 0 := by rwa [hq0]
      have h' : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < q t :=
        hq.continuousAt.eventually_mem (Ioi_mem_nhds hpos)
      exact h'.filter_mono nhdsWithin_le_nhds
    filter_upwards [hqp, eventually_pos_pow_of_pos j] with t hqt htp
    rw [hfac]
    exact mul_pos htp hqt

/-- A sufficiently high power of the parameter makes a finite analytic power sum
positive if its first nonzero coefficient is positive along the right-hand parameter germ. -/
theorem exists_eventually_pos_analytic_sum_pow_power (I : Finset ℕ) (a : ℕ → ℝ → ℝ)
    (ha : ∀ i ∈ I, AnalyticAt ℝ (a i) 0)
    (hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, IsFirstCoefficientPositive I (a · t)) :
    ∃ M : ℕ, ∀ N ≥ M, ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < ∑ i ∈ I, a i t * (t ^ N) ^ i := by
  classical
  have hn : ∃ j, j ∈ I ∧ analyticOrderAt (a j) 0 ≠ ⊤ := by
    by_contra! hnone
    have hz : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ I, a i t = 0 :=
      ((eventually_all_finset I).mpr
        (fun i hi ↦ analyticOrderAt_eq_top.mp (hnone i hi))).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ⟨j, hj, hp, _⟩, ht⟩ := (hpos.and hz).exists
    exact hp.ne' (ht j hj)
  let j := Nat.find hn
  obtain ⟨hj, hjn⟩ := Nat.find_spec hn
  let m := analyticOrderNatAt (a j) 0
  obtain ⟨u, hu, hu₀, hfac⟩ := ((ha j hj).analyticOrderNatAt_eq_iff hjn).mp
    (rfl : analyticOrderNatAt (a j) 0 = m)
  have hfac' : ∀ᶠ t : ℝ in 𝓝[>] 0, a j t = t ^ m * u t := by
    simpa only [sub_zero, smul_eq_mul] using
      hfac.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hlow : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ I.filter (· < j), a i t = 0 := by
    refine (show ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ I.filter (· < j), a i t = 0 from ?_).filter_mono
      nhdsWithin_le_nhds
    apply (eventually_all_finset (I.filter (· < j))).mpr
    intro i hi
    obtain ⟨hi, hij⟩ := Finset.mem_filter.mp hi
    apply analyticOrderAt_eq_top.mp
    by_contra hne
    exact (not_le_of_gt hij) (Nat.find_min' hn ⟨hi, hne⟩)
  have hup : 0 < u 0 := by
    by_contra! h
    have hneg : u 0 < 0 := h.lt_of_ne hu₀
    have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, u t < 0 := by
      have h' : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), u t < 0 :=
        hu.continuousAt.eventually_mem (Iio_mem_nhds hneg)
      exact h'.filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ⟨i, hi, hip, hfirst⟩, hz, he, ht, hneg'⟩ :=
      (hpos.and (hlow.and (hfac'.and ((eventually_pos_pow_of_pos m).and hnear)))).exists
    have hneq : a j t ≠ 0 := he ▸ (mul_ne_zero ht.ne' hneg'.ne)
    have hij : i = j := by
      apply le_antisymm
      · by_contra! hn
        exact hneq (hfirst j hj hn)
      · by_contra! hn
        exact hip.ne' (hz i (Finset.mem_filter.mpr ⟨hi, hn⟩))
    subst i
    change 0 < a j t at hip
    rw [he] at hip
    exact (mul_neg_of_pos_of_neg ht hneg').not_gt hip
  refine ⟨m + 1, ?_⟩
  intro N hN
  let J := I.filter (j < ·)
  let v (t : ℝ) := u t + ∑ i ∈ J, t ^ (N * (i - j) - m) * a i t
  have hgap (i : ℕ) (hi : i ∈ J) : m < N * (i - j) := by
    have hsub : 1 ≤ i - j := by
      have := (Finset.mem_filter.mp hi).2
      omega
    exact (Nat.lt_of_succ_le hN).trans_le (by simpa using Nat.mul_le_mul_left N hsub)
  have hv : ContinuousAt v 0 := by
    apply hu.continuousAt.add
    exact (Finset.analyticAt_fun_sum J (fun i hi ↦
      (analyticAt_id.pow _).mul (ha i (Finset.mem_filter.mp hi).1))).continuousAt
  have hv₀ : v 0 = u 0 := by
    change u 0 + (∑ i ∈ J, (0 : ℝ) ^ (N * (i - j) - m) * a i 0) = u 0
    rw [Finset.sum_eq_zero, add_zero]
    intro i hi
    simp [zero_pow (Nat.sub_ne_zero_of_lt (hgap i hi))]
  have hvp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < v t := by
    have h' : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < v t :=
      hv.eventually (eventually_gt_nhds (by rwa [hv₀]))
    exact h'.filter_mono nhdsWithin_le_nhds
  filter_upwards [hlow, hfac', hvp, eventually_pos_pow_of_pos (N * j + m)] with t hz he hvt htp
  have hsplit :
      (∑ i ∈ I, a i t * (t ^ N) ^ i) = a j t * (t ^ N) ^ j +
        ∑ i ∈ J, a i t * (t ^ N) ^ i := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := I) (p := fun i ↦ j < i)]
    rw [add_comm]
    congr 1
    have hmem : j ∈ I.filter (fun i ↦ ¬ j < i) := Finset.mem_filter.mpr ⟨hj, lt_irrefl j⟩
    rw [Finset.sum_eq_single_of_mem j hmem]
    intro i hi hin
    obtain ⟨hi, hni⟩ := Finset.mem_filter.mp hi
    have hij : i < j := by omega
    rw [hz i (Finset.mem_filter.mpr ⟨hi, hij⟩), zero_mul]
  rw [hsplit]
  have hlead : a j t * (t ^ N) ^ j = t ^ (N * j + m) * u t := by
    rw [he, ← pow_mul, pow_add]
    ring
  have hrest : (∑ i ∈ J, a i t * (t ^ N) ^ i) =
      t ^ (N * j + m) * ∑ i ∈ J, t ^ (N * (i - j) - m) * a i t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : j ≤ i := (Finset.mem_filter.mp hi).2.le
    have hmul : N * j + N * (i - j) = N * i := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hi']
    have hexp : N * j + m + (N * (i - j) - m) = N * i := by
      have := hgap i hi
      omega
    rw [← pow_mul, ← mul_assoc, ← pow_add, hexp, mul_comm]
  rw [hlead, hrest, ← mul_add]
  exact mul_pos htp hvt

/-- A finite family of strict analytic polynomial inequalities admits one common
power-law displacement into the positive sides. -/
theorem exists_eventually_pos_analytic_finset_sum_pow_power
    {ι : Type*} (I : Finset ι) (J : ι → Finset ℕ) (a : ι → ℕ → ℝ → ℝ)
    (ha : ∀ i ∈ I, ∀ j ∈ J i, AnalyticAt ℝ (a i j) 0)
    (hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ I, IsFirstCoefficientPositive (J i) (a i · t)) :
    ∃ N : ℕ, 0 < N ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ I, 0 < ∑ j ∈ J i, a i j t * (t ^ N) ^ j := by
  classical
  have h i (hi : i ∈ I) := exists_eventually_pos_analytic_sum_pow_power (J i) (a i)
    (ha i hi) (hpos.mono fun _ ht ↦ ht i hi)
  have h' (i : ι) : ∃ M : ℕ, i ∈ I → ∀ N ≥ M,
      ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < ∑ j ∈ J i, a i j t * (t ^ N) ^ j := by
    by_cases hi : i ∈ I
    · obtain ⟨M, hM⟩ := h i hi
      exact ⟨M, fun _ ↦ hM⟩
    · exact ⟨0, fun hmem ↦ (hi hmem).elim⟩
  choose M hM using h'
  let N := I.sup M + 1
  refine ⟨N, Nat.zero_lt_succ _, (eventually_all_finset I).mpr fun i hi ↦ ?_⟩
  exact hM i hi N ((Finset.le_sup hi).trans (Nat.le_succ _))

end RealAnalyticGeometry
