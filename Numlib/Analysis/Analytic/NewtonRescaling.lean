/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Factorial.Basic
import Numlib.Analysis.Analytic.CenteredPolynomials

/-!
# Newton rescaling of centered analytic polynomial families
-/

open Filter
open scoped BigOperators Polynomial Topology

namespace Polynomial

private theorem weightedOrder_mul_gap (d j m : ℕ) (hj : j < d) :
    ((d.factorial / (d - j)) * m) * (d - j) = d.factorial * m := by
  rw [mul_right_comm, Nat.div_mul_cancel (Nat.dvd_factorial (by omega) (Nat.sub_le d j))]

private theorem analyticOrderNatAt_pos_of_zero {a : ℝ → ℝ} (ha : AnalyticAt ℝ a 0)
    (ha₀ : a 0 = 0) (hn : analyticOrderAt a 0 ≠ ⊤) : 0 < analyticOrderNatAt a 0 := by
  obtain ⟨u, _, hu₀, he⟩ := (ha.analyticOrderNatAt_eq_iff hn).mp rfl
  by_contra! hm
  have he₀ := he.self_of_nhds
  rw [Nat.eq_zero_of_le_zero hm, pow_zero, one_smul, ha₀] at he₀
  exact hu₀ he₀.symm

/-- A nontrivial centered distinguished real analytic polynomial admits one Newton
rescaling, with a finite ramification of the horizontal variable. The central
residual polynomial remains centered and has vertical order strictly below the
original degree at every point. -/
theorem exists_newton_rescaling_of_centered_analytic_monic_family
    (d : ℕ) (hd : 0 < d) (a : ℕ → ℝ → ℝ)
    (ha : ∀ j, AnalyticAt ℝ (a j) 0) (ha₀ : ∀ j < d, a j 0 = 0)
    (hac : a (d - 1) = 0)
    (hnz : ∃ j < d, analyticOrderAt (a j) 0 ≠ ⊤)
    {ε : ℝ} (hε : ε ≠ 0) :
    ∃ (N k : ℕ) (b : ℕ → ℝ → ℝ), 0 < N ∧ 0 < k ∧
      (∀ j, AnalyticAt ℝ (b j) 0) ∧ b (d - 1) = 0 ∧
      (∀ z : ℝ, analyticOrderAt
        (fun t : ℝ ↦ (monicWithLowerCoefficients d (b · 0)).eval (z + t)) 0 < d) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ y : ℝ,
        (monicWithLowerCoefficients d (a · (ε * t ^ N))).eval (t ^ k * y) =
          t ^ (k * d) * (monicWithLowerCoefficients d (b · t)).eval y := by
  classical
  let N := d.factorial
  have hN : 0 < N := Nat.factorial_pos d
  let m (j : ℕ) := analyticOrderNatAt (a j) 0
  let w (j : ℕ) := (N / (d - j)) * m j
  let active (j : ℕ) := j < d ∧ analyticOrderAt (a j) 0 ≠ ⊤
  have hex : ∃ s : ℕ, ∃ j : ℕ, active j ∧ w j = s := by
    obtain ⟨j, hj, he⟩ := hnz
    exact ⟨w j, j, ⟨hj, he⟩, rfl⟩
  let k := Nat.find hex
  obtain ⟨j₀, hj₀, hmin⟩ := Nat.find_spec hex
  have hw (j : ℕ) (hj : active j) : k ≤ w j := Nat.find_min' hex ⟨j, hj, rfl⟩
  have hmul (j : ℕ) (hj : j < d) : w j * (d - j) = N * m j :=
    weightedOrder_mul_gap d j (m j) hj
  have hk : 0 < k := by
    have hm₀ : 0 < m j₀ := analyticOrderNatAt_pos_of_zero (ha j₀) (ha₀ j₀ hj₀.1) hj₀.2
    have hc : k * (d - j₀) = N * m j₀ := by
      change w j₀ = k at hmin
      rw [← hmin]
      exact hmul j₀ hj₀.1
    by_contra! hk₀
    rw [Nat.eq_zero_of_le_zero hk₀, zero_mul] at hc
    exact (Nat.mul_ne_zero hN.ne' hm₀.ne') hc.symm
  let τ (t : ℝ) := ε * t ^ N
  have hτ : AnalyticAt ℝ τ 0 := analyticAt_const.mul (analyticAt_id.pow N)
  have hτ₀ : τ 0 = 0 := by simp [τ, zero_pow hN.ne']
  have hτT : Tendsto τ (𝓝 0) (𝓝 0) := by
    simpa only [hτ₀] using hτ.continuousAt.tendsto
  have hB (j : ℕ) :
      ∃ b : ℝ → ℝ, AnalyticAt ℝ b 0 ∧
        (j < d → ∀ᶠ t in 𝓝 0, a j (τ t) = t ^ (k * (d - j)) * b t) ∧
        (analyticOrderAt (a j) 0 = ⊤ → b = 0) ∧
        (active j → w j = k → b 0 ≠ 0) := by
    by_cases hj : active j
    · obtain ⟨u, hu, hu₀, hfac⟩ := ((ha j).analyticOrderNatAt_eq_iff hj.2).mp
        (rfl : analyticOrderNatAt (a j) 0 = m j)
      let ℓ := N * m j - k * (d - j)
      let b (t : ℝ) := ε ^ m j * (t ^ ℓ * u (τ t))
      have hb : AnalyticAt ℝ b 0 :=
        analyticAt_const.mul ((analyticAt_id.pow ℓ).mul (hu.fun_comp_of_eq hτ hτ₀))
      refine ⟨b, hb, ?_, fun hz ↦ (hj.2 hz).elim, ?_⟩
      · intro hjd
        have hle : k * (d - j) ≤ N * m j := by
          rw [← hmul j hjd]
          exact Nat.mul_le_mul_right _ (hw j hj)
        have he : k * (d - j) + ℓ = N * m j := by omega
        filter_upwards [hτT.eventually hfac] with t ht
        rw [ht, sub_zero, smul_eq_mul]
        change (ε * t ^ N) ^ m j * u (τ t) =
          t ^ (k * (d - j)) * (ε ^ m j * (t ^ ℓ * u (τ t)))
        rw [mul_pow, ← pow_mul, ← he, pow_add]
        ring
      · intro _ he
        have hℓ : ℓ = 0 := by
          dsimp [ℓ]
          rw [← hmul j hj.1, he, Nat.sub_self]
        change ε ^ m j * ((0 : ℝ) ^ ℓ * u (τ 0)) ≠ 0
        rw [hℓ, pow_zero, one_mul, hτ₀]
        exact mul_ne_zero (pow_ne_zero _ hε) hu₀
    · refine ⟨0, analyticAt_const, ?_, fun _ ↦ rfl, fun h ↦ (hj h).elim⟩
      intro hjd
      have htop : analyticOrderAt (a j) 0 = ⊤ := by
        by_contra ne
        exact hj ⟨hjd, ne⟩
      exact (hτT.eventually (analyticOrderAt_eq_top.mp htop)).mono fun _ ht ↦ by simp [ht]
  choose b hba hbe hbzero hbnonzero using hB
  have hbcent : b (d - 1) = 0 := hbzero _ (by rw [hac]; exact analyticOrderAt_zero)
  have hres (z : ℝ) : analyticOrderAt
      (fun t : ℝ ↦ (monicWithLowerCoefficients d (b · 0)).eval (z + t)) 0 < d := by
    let P := monicWithLowerCoefficients d (b · 0)
    have hp : P.Monic := monic_monicWithLowerCoefficients _ _
    have hdeg : P.natDegree = d := natDegree_monicWithLowerCoefficients _ _
    have hprev : P.coeff (P.natDegree - 1) = 0 := by
      rw [hdeg, coeff_monicWithLowerCoefficients, ite_eq_left (by omega), hbcent]
      rfl
    have hnot : P ≠ X ^ P.natDegree := by
      intro he
      have h := congrArg (fun P : ℝ[X] ↦ P.coeff j₀) he
      have hjd : j₀ < d := hj₀.1
      dsimp only [P] at h
      rw [coeff_monicWithLowerCoefficients, ite_eq_left hjd, hdeg] at h
      have hzero : (X ^ d : ℝ[X]).coeff j₀ = 0 := by simp [coeff_X_pow, hjd.ne]
      exact hbnonzero j₀ hj₀ hmin (h.trans hzero)
    have hlt := rootMultiplicity_lt_natDegree_of_centered hp (hdeg.symm ▸ hd) hprev hnot z
    have horder := analyticOrderAt_eval_add_eq_rootMultiplicity hp.ne_zero z
    rw [horder]
    exact_mod_cast (hdeg ▸ hlt)
  refine ⟨N, k, b, hN, hk, hba, hbcent, hres, ?_⟩
  have hcoeff : ∀ᶠ t in 𝓝 0, ∀ j ∈ Finset.range d,
      a j (τ t) = t ^ (k * (d - j)) * b j t :=
    (eventually_all_finset (Finset.range d)).mpr fun j hj ↦ hbe j (Finset.mem_range.mp hj)
  filter_upwards [hcoeff] with t ht y
  change (monicWithLowerCoefficients d (fun j ↦ a j (τ t))).eval (t ^ k * y) = _
  simp only [eval_monicWithLowerCoefficients, mul_pow, ← pow_mul, mul_add, Finset.mul_sum]
  apply congrArg (fun C : ℝ ↦ t ^ (k * d) * y ^ d + C)
  apply Finset.sum_congr rfl
  intro j hj
  rw [ht j hj]
  have hsum : k * d = k * (d - j) + k * j := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Finset.mem_range.mp hj).le]
  rw [hsum, pow_add]
  ring

end Polynomial
