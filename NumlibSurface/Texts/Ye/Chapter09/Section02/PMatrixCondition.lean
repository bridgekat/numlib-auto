/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section02.PMatrixNumber
import NumlibSurface.Texts.Ye.Chapter09.Section02.ConditionClasses

/-!
# Ye, Section 9.2.3: The P-matrix condition estimate

The small projected-gradient branch requires a sufficiently negative
multiplier quadratic form. A coordinate with a positive transposed
matrix product then forces the quantitative residual lower bound.

## Deviations from the source

* **Proposition 9.17** (reading). The bound is $1$ when $\lambda(M) \ge 0$. See
  `Ye.lcpPMatrixResidualBound`.
-/

open Matrix WithLp

namespace Ye

variable {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]

/-- **Proposition 9.17** of [ye1997interior]. The P-matrix lower bound on the squared residual,
including the nonnegative spectral case.

**Reading.** The source writes $\min\{n\theta(M)/|\lambda(M)|, 1\}$ and assumes $\lambda(M) < 0$ in
the proof. For $\lambda(M) \ge 0$ the bound is defined to be $1$, the bound that the source cites
for positive semidefinite matrices. -/
noncomputable def lcpPMatrixResidualBound (M : Matrix n n ℝ) : ℝ :=
  if lcpLeastSymmetricEigenvalue M < 0 then
    min ((Fintype.card n : ℝ) * pMatrixNumber M / |lcpLeastSymmetricEigenvalue M|) 1
  else 1

/-- **Proposition 9.17** of [ye1997interior]. The uniform P-matrix
squared residual bound is strictly positive. -/
theorem lcpPMatrixResidualBound_pos {M : Matrix n n ℝ} (hM : IsPMatrix M) :
    0 < lcpPMatrixResidualBound M := by
  have hN : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold lcpPMatrixResidualBound
  split
  · rename_i h
    exact lt_min (div_pos (mul_pos hN (pMatrixNumber_pos hM)) (abs_pos.mpr h.ne)) zero_lt_one
  · exact zero_lt_one

omit [Nonempty n] [DecidableEq n] in
private theorem lcpTwoBlock_norm_sq_lower (v : n ⊕ n ⊕ PEmpty.{1} → ℝ) (i : n) :
    v (Sum.inl i) ^ 2 + v (Sum.inr (Sum.inl i)) ^ 2 ≤
      ‖(toLp 2 v : EuclideanSpace ℝ (n ⊕ n ⊕ PEmpty.{1}))‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ ↦ ℝ)]
  simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact add_le_add
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v (Sum.inl j))) (Finset.mem_univ i))
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v (Sum.inr (Sum.inl j)))) (Finset.mem_univ i))

omit [Nonempty n] [DecidableEq n] in
private theorem lcpLinearizedGap_eq_trial (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) (π : n → ℝ) :
    lcpLinearizedGap M p π = (p.1 ⬝ᵥ p.2) +
      (p.1 - π) ⬝ᵥ (p.2 + Mᵀ *ᵥ π) + π ⬝ᵥ (Mᵀ *ᵥ π) := by
  simp only [lcpLinearizedGap, dotProduct_add, dotProduct_sub, sub_dotProduct,
    dotProduct_comm p.2 p.1, dotProduct_comm π p.2]
  ring

private theorem lcpPMatrix_residual_bound_nonnegative_eigenvalue
    {M : Matrix n n ℝ} {q : n → ℝ} {p : (n → ℝ) × (n → ℝ)} {ρ : ℝ}
    (hp : p ∈ lcpPotentialInterior M q)
    (hρ : 2 * (Fintype.card n : ℝ) + Real.sqrt (2 * (Fintype.card n : ℝ)) ≤ ρ)
    (he : 0 ≤ lcpLeastSymmetricEigenvalue M) :
    1 ≤ ‖(toLp 2 (lcpScaledGradient M p ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ PEmpty.{1}))‖ ^ 2 := by
  have hM (v : n → ℝ) : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    exact (mul_nonneg he (sq_nonneg _)).trans (lcpLeastSymmetricEigenvalue_mul_norm_sq_le M v)
  have hρ' : (Fintype.card n : ℝ) + Real.sqrt (2 * (Fintype.card n : ℝ)) ≤ ρ := by
    have hn : 0 ≤ (Fintype.card n : ℝ) := Nat.cast_nonneg _
    linarith only [hρ, hn]
  have hG := lcpProjectedGradient_norm_ge_one_of_monotone hp hM hρ'
  nlinarith only [hG, sq_nonneg
    (‖(toLp 2 (lcpScaledGradient M p ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ PEmpty.{1}))‖ - 1)]

/-- **Lemma 9.19** of [ye1997interior]. At every strictly feasible
pair of a P-matrix LCP, the squared norm satisfies the uniform bound. -/
theorem lemma_9_19 {M : Matrix n n ℝ} {q : n → ℝ} {p : (n → ℝ) × (n → ℝ)} {ρ : ℝ}
    (hp : p ∈ lcpPotentialInterior M q) (hM : IsPMatrix M)
    (hρ : 2 * (Fintype.card n : ℝ) + Real.sqrt (2 * (Fintype.card n : ℝ)) ≤ ρ) :
    lcpPMatrixResidualBound M ≤
      ‖(toLp 2 (lcpScaledGradient M p ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ PEmpty.{1}))‖ ^ 2 := by
  let N : ℝ := Fintype.card n
  let ν : ℝ := Fintype.card n + ρ
  let Δ := p.1 ⬝ᵥ p.2
  let c := ν / Δ
  let r := lcpScaledGradient M p ρ
  let G := ‖(toLp 2 r : EuclideanSpace ℝ (n ⊕ n ⊕ PEmpty.{1}))‖
  let π := lcpPotentialMultiplier M p ρ
  let θ := pMatrixNumber M
  let eig := lcpLeastSymmetricEigenvalue M
  let η := N * θ / |eig|
  have hN : 0 < N := by
    change 0 < (Fintype.card n : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card n)
  have hparam : 2 * N + Real.sqrt (2 * N) ≤ ν - N := by
    change 2 * N + Real.sqrt (2 * N) ≤ N + ρ - N
    linarith only [hρ]
  have hν : 0 < ν := by linarith only [hparam, hN, Real.sqrt_nonneg (2 * N)]
  have hΔ : 0 < Δ := glcpObjective_pos (p := lcpPotentialPoint p) hp.2.1 hp.2.2
  have hc : 0 < c := div_pos hν hΔ
  have hθ : 0 < θ := pMatrixNumber_pos hM
  unfold lcpPMatrixResidualBound
  by_cases he : eig < 0
  · rw [ite_eq_left he]
    change min η 1 ≤ G ^ 2
    by_cases hG : 1 ≤ G
    · exact (min_le_right _ _).trans (by nlinarith only [hG, sq_nonneg (G - 1)])
    obtain ⟨hs, hx, _, hhi⟩ := lemma_9_14 hp hν (not_le.mp hG)
    have hcross : 0 ≤ (p.1 - π) ⬝ᵥ (p.2 + Mᵀ *ᵥ π) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i).le (hs i).le
    have hscaledGap : c * lcpLinearizedGap M p π < ν - N := by
      change lcpLinearizedGap M p π < (2 * N + Real.sqrt (2 * N)) / ν * Δ at hhi
      rw [div_mul_eq_mul_div] at hhi
      have hhi' := (lt_div_iff₀ hν).1 hhi
      change ν / Δ * lcpLinearizedGap M p π < ν - N
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ hΔ).2
      have hh := mul_le_mul_of_nonneg_right hparam hΔ.le
      linarith only [hhi', hh]
    have hcΔ : c * Δ = ν := div_mul_cancel₀ _ hΔ.ne'
    rw [lcpLinearizedGap_eq_trial] at hscaledGap
    have hcQ : c * (π ⬝ᵥ (Mᵀ *ᵥ π)) < -N := by
      change c * (Δ + _ + _) < _ at hscaledGap
      nlinarith only [hscaledGap, hcΔ, mul_nonneg hc.le hcross]
    let P := ‖(toLp 2 π : EuclideanSpace ℝ n)‖ ^ 2
    have heig : eig * P ≤ π ⬝ᵥ (Mᵀ *ᵥ π) := lcpLeastSymmetricEigenvalue_mul_norm_sq_le M π
    have hP : N ≤ c * |eig| * P := by
      rw [abs_of_neg he]
      have hz := mul_le_mul_of_nonneg_left heig hc.le
      nlinarith only [hcQ, hz]
    obtain ⟨i, hi⟩ := pMatrixNumber_coordinate_bound M π
    have hi' : θ * P ≤ π i * (Mᵀ *ᵥ π) i := hi
    have hη : η ≤ c * (π i * (Mᵀ *ᵥ π) i) := by
      apply (div_le_iff₀ (abs_pos.mpr he.ne)).2
      have h₁ := mul_le_mul_of_nonneg_left hP hθ.le
      have h₂ := mul_le_mul_of_nonneg_left hi' (mul_nonneg hc.le (abs_nonneg eig))
      nlinarith only [h₁, h₂]
    let t := c * (p.1 i * p.2 i)
    let u := c * p.1 i * (Mᵀ *ᵥ π) i
    let w := -(c * p.2 i * π i)
    have ht : 0 ≤ t := mul_nonneg hc.le (mul_nonneg (hp.2.1 i).le (hp.2.2 i).le)
    obtain ⟨hR₁, hR₂⟩ := lcpScaledGradient_blocks M p ρ hp.2.1 hp.2.2 hν i
    have hr₁ : r (Sum.inl i) = t - 1 + u := by
      change r (Sum.inl i) = c * (p.1 i * (p.2 i + (Mᵀ *ᵥ π) i)) - 1 at hR₁
      rw [hR₁]
      dsimp [t, u]
      ring
    have hr₂ : r (Sum.inr (Sum.inl i)) = t - 1 + w := by
      change r (Sum.inr (Sum.inl i)) = c * (p.2 i * (p.1 i - π i)) - 1 at hR₂
      rw [hR₂]
      dsimp [t, w]
      ring
    have hnorm : (t - 1 + u) ^ 2 + (t - 1 + w) ^ 2 ≤ G ^ 2 := by
      simpa only [hr₁, hr₂] using lcpTwoBlock_norm_sq_lower r i
    have hlin : (t - 1) ^ 2 + 2 * t * η ≤ G ^ 2 := by
      have hsq := (lemma_9_18 (t - 1) u w).trans hnorm
      have hterm : -2 * u * w = (2 * t) * (c * (π i * (Mᵀ *ᵥ π) i)) := by
        dsimp [u, w, t]
        ring
      have hmul := mul_le_mul_of_nonneg_left hη (by linarith only [ht] : 0 ≤ 2 * t)
      nlinarith only [hsq, hterm, hmul]
    have hη₀ : 0 ≤ η := by positivity
    by_cases hη₁ : η ≤ 1
    · rw [min_eq_left hη₁]
      nlinarith only [hlin, sq_nonneg (t + η - 1), mul_nonneg hη₀ (sub_nonneg.mpr hη₁)]
    · rw [min_eq_right (le_of_not_ge hη₁)]
      nlinarith only [hlin, sq_nonneg t, mul_nonneg ht (sub_nonneg.mpr (le_of_not_ge hη₁))]
  · rw [ite_eq_right he]
    exact lcpPMatrix_residual_bound_nonnegative_eigenvalue hp hρ (le_of_not_gt he)

/-- **Proposition 9.17** of [ye1997interior]. Taking the infimum over
the strict feasible truncation preserves the uniform P-matrix bound. -/
theorem proposition_9_17 {M : Matrix n n ℝ} {q : n → ℝ} {ρ Ψ ε : ℝ}
    (hM : IsPMatrix M) (hρ : 2 * (Fintype.card n : ℝ) + Real.sqrt (2 * (Fintype.card n : ℝ)) ≤ ρ) :
    ((lcpPMatrixResidualBound M : ℝ) : EReal) ≤ lcpConditionNumber M q ρ Ψ ε :=
  lcpConditionNumber_ge_of_pointwise fun _ hp ↦ lemma_9_19 hp hM hρ

end Ye
