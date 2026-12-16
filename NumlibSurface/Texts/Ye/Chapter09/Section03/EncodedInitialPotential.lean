/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section02.Encoding
import NumlibSurface.Texts.Ye.Chapter09.Section03.DenseLcpRun

/-!
# Ye, Section 9.3.2: Starting potential versus encoded coordinate width

Positive binary rational entries have both lower and upper bounds on
their magnitudes. These control the barrier and gap logarithms.
-/

open Matrix

namespace Ye

/-- A positive encoded rational entry is at least two to the negative
of its binary width. -/
theorem BinaryRational.inv_pow_bitSize_le_value (a : BinaryRational) (ha : 0 < a.value) :
    ((2 : ℝ) ^ a.bitSize)⁻¹ ≤ a.value := by
  have hd : 0 < (a.denominator : ℝ) := by exact_mod_cast a.denominator_pos
  have hn : 0 < (a.numerator : ℝ) := by
    simpa only [BinaryRational.value, div_mul_cancel₀ _ hd.ne'] using mul_pos ha hd
  have hn' : (1 : ℝ) ≤ (a.numerator : ℝ) := by
    have h : (0 : ℤ) < a.numerator := by exact_mod_cast hn
    exact_mod_cast (show 1 ≤ a.numerator by omega)
  calc
    _ ≤ (a.denominator : ℝ)⁻¹ := inv_anti₀ hd a.magnitude_le_pow.2
    _ ≤ _ := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right hn' hd.le

variable {n d : Type*} [Fintype n] [Fintype d]

/-- The potential at a supplied strictly positive binary rational
triple is bounded by the dimension, the potential coefficient, and
the sum of the widths of its encoded coordinates. -/
theorem glcpPotential_le_encoded_width [Nonempty n]
    {p : GlcpPotentialPoint n d} {ρ : ℝ}
    (a : n ⊕ n ⊕ d → BinaryRational)
    (henc : ∀ i, glcpPotentialCoordinates p i = (a i).value)
    (hpos : ∀ i, 0 < glcpPotentialCoordinates p i) (hν : 0 ≤ (Fintype.card n : ℝ) + ρ) :
    let S := ∑ i, (a i).bitSize
    glcpPotential ρ p ≤ ((Fintype.card n : ℝ) + ρ) *
      ((Fintype.card n : ℝ) + 2 * (S : ℝ)) + (S : ℝ) := by
  let S := ∑ i, (a i).bitSize
  let ν : ℝ := Fintype.card n + ρ
  let Δ := glcpObjective p
  obtain ⟨hx, hs, _⟩ := (glcpPotentialCoordinates_pos_iff p).1 hpos
  have hΔ : 0 < Δ := glcpObjective_pos hx hs
  have hwidth (i : n ⊕ n ⊕ d) : (a i).bitSize ≤ S :=
    Finset.single_le_sum (f := fun j ↦ (a j).bitSize) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hu (i : n ⊕ n ⊕ d) : glcpPotentialCoordinates p i ≤ (2 : ℝ) ^ S := by
    rw [henc i]
    exact ((le_abs_self _).trans (a i).abs_value_le_pow).trans
      (pow_le_pow_right₀ (by norm_num) (hwidth i))
  have hl (i : n ⊕ n ⊕ d) : -Real.log (glcpPotentialCoordinates p i) ≤
      ((a i).bitSize : ℝ) * Real.log 2 := by
    have hi := BinaryRational.inv_pow_bitSize_le_value (a i) (henc i ▸ hpos i)
    have hL := Real.log_le_log (by positivity : 0 < ((2 : ℝ) ^ (a i).bitSize)⁻¹) hi
    rw [Real.log_inv, Real.log_pow] at hL
    rw [henc]
    linarith only [hL]
  have hbar : -(∑ i, Real.log (glcpPotentialCoordinates p i)) ≤ (S : ℝ) * Real.log 2 := by
    change _ ≤ ((∑ i, (a i).bitSize : ℕ) : ℝ) * Real.log 2
    rw [← Finset.sum_neg_distrib]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ hl i
  have hpairs (i : n) : p.1 i * p.2.1 i ≤ (2 : ℝ) ^ (2 * S) := by
    rw [two_mul, pow_add]
    exact mul_le_mul (hu (Sum.inl i)) (hu (Sum.inr (Sum.inl i))) (hs i).le (by positivity)
  have hgap : Δ ≤ (2 : ℝ) ^ (Fintype.card n + 2 * S) := calc
    _ ≤ ∑ _i : n, (2 : ℝ) ^ (2 * S) := Finset.sum_le_sum fun i _ ↦ hpairs i
    _ = (Fintype.card n : ℝ) * (2 : ℝ) ^ (2 * S) := by simp
    _ ≤ _ := by
      rw [pow_add]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Fintype.card n).lt_two_pow_self.le
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h]
  have hL : Real.log Δ ≤ (Fintype.card n : ℝ) + 2 * (S : ℝ) := by
    have h := Real.log_le_log hΔ hgap
    rw [Real.log_pow] at h
    push_cast at h
    exact h.trans (mul_le_of_le_one_right (by positivity) hlog2)
  have hS : 0 ≤ (S : ℝ) := Nat.cast_nonneg _
  have hbar' := hbar.trans (mul_le_of_le_one_right hS hlog2)
  have hscl := mul_le_mul_of_nonneg_left hL hν
  rw [glcpPotential_eq_packed ρ p hx hs]
  linarith only [hscl, hbar']

/-- **Corollary 9.25** of [ye1997interior], supplied encoded start.
The finite dense real-arithmetic budget is polynomial in the dimension,
reciprocal tolerance, and supplied coordinate width. -/
theorem corollary_9_25_interior_encoded_arithmetic {k : ℕ} (hk : 1 ≤ k)
    {M : Matrix (Fin k) (Fin k) ℝ} {q : Fin k → ℝ} {p₀ : (Fin k → ℝ) × (Fin k → ℝ)}
    {ε : ℝ} (hp₀ : p₀ ∈ lcpPotentialInterior M q) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (a : Fin k ⊕ Fin k ⊕ PEmpty.{1} → BinaryRational)
    (henc : ∀ i, glcpPotentialCoordinates (lcpPotentialPoint p₀) i = (a i).value) :
    let ρ := lcpApproxStationarityParameter k ε
    let fuel := glcpPotentialIterationBound (lcpPotentialPoint p₀) ρ 1 ε + 1
    let out := lcpDenseStationarityRun M ρ ε fuel p₀
    let S : ℝ := ((∑ i, (a i).bitSize : ℕ) : ℝ)
    let σ := (4 * (k : ℝ) * (1 / ε)) * ((k : ℝ) + 2 * S) + S
    ∃ p π, out.1 = some (p, π) ∧ p ∈ lcpPotentialInterior M q ∧
      (p.1 ⬝ᵥ p.2 < ε ∨ IsApproxGlcpKKTPoint M (-1) (0 : Matrix (Fin k) PEmpty.{1} ℝ)
        (-q) (lcpPotentialPoint p) (-π) ε) ∧
      (out.2 : ℝ) ≤ (70 * (k : ℝ) ^ 3) *
        (3 + 64 * (k : ℝ) ^ 2 * (1 / ε) ^ 3 + 16 * (k : ℝ) * (1 / ε) * σ) := by
  let : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let N : ℝ := k
  let t := 1 / ε
  let ρ := lcpApproxStationarityParameter k ε
  let ν := N + ρ
  let S : ℝ := ((∑ i, (a i).bitSize : ℕ) : ℝ)
  let σ := (4 * N * t) * (N + 2 * S) + S
  have hN : 1 ≤ N := by
    change 1 ≤ (k : ℝ)
    exact_mod_cast hk
  have hN₀ : 0 ≤ N := zero_le_one.trans hN
  have ht : 0 ≤ t := by positivity
  have hS : 0 ≤ S := Nat.cast_nonneg _
  have hν : ν = (2 * N + Real.sqrt (2 * N)) * t := by
    dsimp [ν, ρ, lcpApproxStationarityParameter, N, t]
    ring
  have hν₀ : 0 ≤ ν := hν.symm ▸ (by positivity : 0 ≤ (2 * N + Real.sqrt (2 * N)) * t)
  have hroot : Real.sqrt (2 * N) ≤ 2 * N := Real.sqrt_le_iff.2
    ⟨by positivity, by nlinarith only [hN, mul_nonneg hN₀ (sub_nonneg.2 hN)]⟩
  have hcoef : ν ≤ 4 * N * t := by
    rw [hν]
    exact mul_le_mul_of_nonneg_right (by linarith only [hroot]) ht
  have hν' : 0 ≤ (Fintype.card (Fin k) : ℝ) + ρ := by
    simpa only [Fintype.card_fin] using hν₀
  have hpos := (glcpPotentialCoordinates_pos_iff _).2 (lcpPotentialInterior_iff_glcp.mp hp₀).2
  have hinit := glcpPotential_le_encoded_width a henc hpos hν'
  have hσ : 0 ≤ σ := by positivity
  have hb : glcpPotential ρ (lcpPotentialPoint p₀) ≤ N * Real.log N + σ := by
    have hin : glcpPotential ρ (lcpPotentialPoint p₀) ≤ ν * (N + 2 * S) + S := by
      simpa only [Fintype.card_fin] using hinit
    have hh := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ N + 2 * S)
    have hnn := mul_nonneg hN₀ (Real.log_nonneg hN)
    dsimp only [σ]
    linarith only [hin, hh, hnn]
  exact corollary_9_25_interior_arithmetic hk hp₀ hε hε₁ hσ hb

end Ye
