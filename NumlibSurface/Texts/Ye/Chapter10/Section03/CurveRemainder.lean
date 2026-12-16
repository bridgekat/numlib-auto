/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter10.Section03.CoefficientBounds

/-!
# Ye, Section 10.3.2: Complementarity remainder of the higher-order curve

This module studies the coordinate products along the curve of Algorithm 10.1 of [ye1997interior].
The recursion (10.16)–(10.17) cancels every nonlinear product coefficient up to the order $r$, so
the remaining error in $x(\theta)\circ s(\theta)$ is the part of degree above $r$ of the product of
the two direction polynomials, of magnitude at most $\tau r^2 (M\theta)^{r+1}$.
-/

namespace Ye

open Matrix Finset

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The part of the complementarity product above order $r$ in a coordinate. -/
def higherOrderComplementarityRemainder (r : ℕ) (d : ℕ → HigherOrderLPDirection m n)
    (t : ℝ) (i : n) : ℝ :=
  ∑ jk ∈ ((Finset.Icc 1 r) ×ˢ (Finset.Icc 1 r)).filter (fun jk ↦ r < jk.1 + jk.2),
    t ^ (jk.1 + jk.2) * (d jk.1).x i * (d jk.2).s i

private theorem sum_lowProduct_eq_sum_convolution (r : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ jk ∈ ((Finset.Icc 1 r) ×ˢ (Finset.Icc 1 r)).filter (fun jk ↦ jk.1 + jk.2 ≤ r),
      f jk.1 jk.2 =
    ∑ j ∈ Finset.Icc 1 r, ∑ k ∈ Finset.Ico 1 j, f k (j - k) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun jk ↦ ⟨jk.1 + jk.2, jk.1⟩) (fun j ↦ (j.2, j.1 - j.2))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, k⟩ h
    simp only [mem_filter, mem_product, mem_Icc] at h
    simp only [mem_sigma, mem_Icc, mem_Ico]
    omega
  · rintro ⟨j, k⟩ h
    simp only [mem_sigma, mem_Icc, mem_Ico] at h
    simp only [mem_filter, mem_product, mem_Icc]
    omega
  · rintro ⟨j, k⟩ _
    simp
  · rintro ⟨j, k⟩ h
    have hjk := (mem_Ico.mp (mem_sigma.mp h).2).2
    simp [Nat.add_sub_of_le hjk.le]
  · rintro ⟨j, k⟩ _
    simp

/-- Equations (10.16) and (10.17) cancel each nonlinear product coefficient
up to and including the predictor order. -/
theorem higherOrderCurve_coordinateProduct {P : LinearProgram m n} {x : n → ℝ}
    {ys : (m → ℝ) × (n → ℝ)} {r : ℕ} (hr : 1 ≤ r) {γ : ℝ}
    {d : ℕ → HigherOrderLPDirection m n} (hd : higherOrderCoefficients P x ys.2 r γ d)
    (t : ℝ) (i : n) :
    let q := higherOrderCurve x ys r d t
    q.x i * q.s i = (1 - t) * (x i * ys.2 i) + t * (γ * ((x ⬝ᵥ ys.2) / Fintype.card n)) +
      higherOrderComplementarityRemainder r d t i := by
  let I := Finset.Icc 1 r
  let μ := (x ⬝ᵥ ys.2) / (Fintype.card n : ℝ)
  let u j := (d j).x i
  let v j := (d j).s i
  let a := ∑ j ∈ I, t ^ j * u j
  let b := ∑ j ∈ I, t ^ j * v j
  let f (j k : ℕ) := t ^ (j + k) * u j * v k
  let L := ∑ j ∈ I, t ^ j * (ys.2 i * u j + x i * v j)
  let C := ∑ j ∈ I, ∑ k ∈ Finset.Ico 1 j, f k (j - k)
  have hL : ys.2 i * a + x i * b = L := by
    simp only [a, b, L, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  have hQ : a * b = C + higherOrderComplementarityRemainder r d t i := by
    have hp : a * b = ∑ jk ∈ I ×ˢ I, f jk.1 jk.2 := by
      dsimp only [a, b]
      rw [sum_mul, sum_product']
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      dsimp only [f]
      rw [pow_add]
      ring
    rw [hp, ← sum_filter_add_sum_filter_not _ (fun jk : ℕ × ℕ ↦ jk.1 + jk.2 ≤ r),
      sum_lowProduct_eq_sum_convolution r f]
    simp only [not_le]
    rfl
  have hLC : L + C = t * (γ * μ - x i * ys.2 i) := by
    simp only [L, C, ← sum_add_distrib]
    rw [sum_eq_single 1]
    · rw [show ys.2 i * u 1 + x i * v 1 = γ * μ - x i * ys.2 i from by
          simpa only [ite_true] using (hd 1 (mem_Icc.mpr ⟨le_rfl, hr⟩)).2.2 i]
      simp
    · intro j hj hj1
      have hj' : ys.2 i * u j + x i * v j = -∑ k ∈ Finset.Ico 1 j, u k * v (j - k) := by
        simpa only [ite_eq_right hj1] using (hd j hj).2.2 i
      have hc : ∑ k ∈ Finset.Ico 1 j, f k (j - k) =
          t ^ j * ∑ k ∈ Finset.Ico 1 j, u k * v (j - k) := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk ↦ ?_
        dsimp only [f]
        rw [Nat.add_sub_of_le (mem_Ico.mp hk).2.le, mul_assoc]
      rw [hj', hc, mul_neg, neg_add_cancel]
    · exact fun h ↦ (h (mem_Icc.mpr ⟨le_rfl, hr⟩)).elim
  have hx : (higherOrderCurve x ys r d t).x i = x i + a := by
    simp only [higherOrderCurve, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      a, u, I]
  have hs : (higherOrderCurve x ys r d t).s i = ys.2 i + b := by
    simp only [higherOrderCurve, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      b, v, I]
  change (higherOrderCurve x ys r d t).x i * (higherOrderCurve x ys r d t).s i =
    (1 - t) * (x i * ys.2 i) + t * (γ * μ) + higherOrderComplementarityRemainder r d t i
  rw [hx, hs]
  calc
    _ = x i * ys.2 i + (ys.2 i * a + x i * b) + a * b := by ring
    _ = _ := by rw [hL, hQ, ← add_assoc, add_assoc (x i * ys.2 i) L, hLC]; ring

omit [Fintype m] in
/-- If every normalized coefficient of order $j$ has norm at most $M^j$,
the coordinate product remainder has magnitude at most
$τr^2(Mt)^{r+1}$ for $0≤Mt≤1$. -/
theorem higherOrderComplementarityRemainder_abs_le {x s : n → ℝ} {τ M t : ℝ}
    (hτ : 0 < τ) (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hM : 0 ≤ M) (ht : 0 ≤ t) (hMt : M * t ≤ 1) {r : ℕ}
    {d : ℕ → HigherOrderLPDirection m n}
    (hcoeff : ∀ j ∈ Finset.Icc 1 r, let p := higherOrderScaledCoefficients x s τ d j
      max ‖p.1‖ ‖p.2‖ ≤ M ^ j) (i : n) :
    |higherOrderComplementarityRemainder r d t i| ≤ τ * (r : ℝ) ^ 2 * (M * t) ^ (r + 1) := by
  let I := Finset.Icc 1 r
  let F := (I ×ˢ I).filter (fun jk : ℕ × ℕ ↦ r < jk.1 + jk.2)
  let p := higherOrderScaledCoefficients x s τ d
  have hscale (j k : ℕ) : (d j).x i * (d k).s i = τ * ((p j).1 i * (p k).2 i) := by
    let L := Real.sqrt (x i * s i / τ)
    change (d j).x i * (d k).s i = τ *
      (L * ((d j).x i / x i) * (L * ((d k).s i / s i)))
    rw [show L * ((d j).x i / x i) * (L * ((d k).s i / s i)) =
      L ^ 2 * (((d j).x i / x i) * ((d k).s i / s i)) by ring,
      Real.sq_sqrt (div_nonneg (mul_nonneg (hx i).le (hs i).le) hτ.le)]
    field_simp [(hx i).ne', (hs i).ne', hτ.ne']
  have hsingle (jk : ℕ × ℕ) (hjk : jk ∈ F) :
      |t ^ (jk.1 + jk.2) * (d jk.1).x i * (d jk.2).s i| ≤ τ * (M * t) ^ (r + 1) := by
    obtain ⟨⟨hj, hk⟩, hdeg⟩ := (mem_filter.mp hjk).imp_left mem_product.mp
    have h1 : |(p jk.1).1 i| ≤ M ^ jk.1 :=
      ((by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p jk.1).1 i :
        |(p jk.1).1 i| ≤ ‖(p jk.1).1‖).trans (le_max_left _ _)).trans (hcoeff _ hj)
    have h2 : |(p jk.2).2 i| ≤ M ^ jk.2 :=
      ((by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p jk.2).2 i :
        |(p jk.2).2 i| ≤ ‖(p jk.2).2‖).trans (le_max_right _ _)).trans (hcoeff _ hk)
    rw [mul_assoc, hscale, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (pow_nonneg ht _), abs_of_pos hτ]
    calc
      _ ≤ t ^ (jk.1 + jk.2) * (τ * (M ^ jk.1 * M ^ jk.2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg hM _)) hτ.le) (pow_nonneg ht _)
      _ = τ * (M * t) ^ (jk.1 + jk.2) := by rw [mul_pow, pow_add M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (mul_nonneg hM ht) hMt (Nat.succ_le_of_lt hdeg)) hτ.le
  have hcard : F.card ≤ r ^ 2 := by
    calc
      _ ≤ (I ×ˢ I).card := card_filter_le _ _
      _ = _ := by simp [I, Nat.card_Icc, pow_two]
  change |∑ jk ∈ F, t ^ (jk.1 + jk.2) * (d jk.1).x i * (d jk.2).s i| ≤ _
  calc
    _ ≤ ∑ jk ∈ F, |t ^ (jk.1 + jk.2) * (d jk.1).x i * (d jk.2).s i| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _jk ∈ F, τ * (M * t) ^ (r + 1) := sum_le_sum hsingle
    _ = (F.card : ℝ) * (τ * (M * t) ^ (r + 1)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (r : ℝ) ^ 2 * (τ * (M * t) ^ (r + 1)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

end Ye
