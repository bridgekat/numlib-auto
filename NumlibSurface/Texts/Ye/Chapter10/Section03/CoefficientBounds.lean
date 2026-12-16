/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter10.Section03
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Ye, Section 10.3.2: Norm bounds for the higher-order predictor coefficients

This module bounds the coefficients of Algorithm 10.1 of [ye1997interior]. Scaled by the current
coordinate products and the neighborhood floor, each coefficient has norm at most that of its scaled
right-hand side, by orthogonality of the primal and slack components. The right-hand sides obey a
Catalan convolution, so the order-$j$ coefficient is at most $C_{j-1}B^j$ for the first-order bound
$B \le (1 + \gamma/\eta)\sqrt{n/\eta}$.
-/

namespace Ye

open Matrix Finset

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem norm_toLp_sq (v : n → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 = ∑ i, v i ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

private theorem norm_toLp_le_of_abs_le (u v : n → ℝ) (h : ∀ i, |u i| ≤ |v i|) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ n)‖ ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_toLp_sq, norm_toLp_sq]
  exact sum_le_sum fun i _ ↦ by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2

private theorem norm_toLp_div_mul_le (a b L : n → ℝ) (hL : ∀ i, 1 ≤ L i) :
    ‖(WithLp.toLp 2 (fun i ↦ a i * b i / L i) : EuclideanSpace ℝ n)‖ ≤
      ‖(WithLp.toLp 2 a : EuclideanSpace ℝ n)‖ * ‖(WithLp.toLp 2 b : EuclideanSpace ℝ n)‖ := by
  let B := ‖(WithLp.toLp 2 b : EuclideanSpace ℝ n)‖
  have hc (i : n) : |b i| ≤ B := by
    simpa only [Real.norm_eq_abs, WithLp.ofLp_toLp] using PiLp.norm_apply_le (WithLp.toLp 2 b) i
  calc
    _ ≤ ‖(WithLp.toLp 2 (B • a) : EuclideanSpace ℝ n)‖ := by
      apply norm_toLp_le_of_abs_le
      intro i
      have hpos : 0 < L i := zero_lt_one.trans_le (hL i)
      simp only [abs_div, abs_mul, Pi.smul_apply, smul_eq_mul,
        abs_of_pos hpos, abs_of_nonneg (show 0 ≤ B from norm_nonneg _)]
      calc
        (|a i| * |b i|) / L i ≤ |a i| * |b i| :=
          div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hL i)
        _ ≤ |a i| * B := mul_le_mul_of_nonneg_left (hc i) (abs_nonneg _)
        _ = B * |a i| := mul_comm _ _
    _ = _ := by
      rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_comm]

/-- The coefficient vectors scaled by the square roots of the normalized
coordinate products, expressed in relative primal and dual coordinates. -/
noncomputable def higherOrderScaledCoefficients (x s : n → ℝ) (τ : ℝ)
    (d : ℕ → HigherOrderLPDirection m n) (j : ℕ) : EuclideanSpace ℝ n × EuclideanSpace ℝ n :=
  (WithLp.toLp 2 (fun i ↦ Real.sqrt (x i * s i / τ) * ((d j).x i / x i)),
    WithLp.toLp 2 (fun i ↦ Real.sqrt (x i * s i / τ) * ((d j).s i / s i)))

/-- Each scaled direction has Euclidean norm bounded by its scaled
right-hand side, using the primal and dual orthogonality. -/
theorem higherOrderScaledCoefficients_norm_le {P : LinearProgram m n} {x s : n → ℝ}
    {τ : ℝ} (hτ : 0 < τ) (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    {r : ℕ} {γ : ℝ} {d : ℕ → HigherOrderLPDirection m n}
    (hd : higherOrderCoefficients P x s r γ d) {j : ℕ} (hj : j ∈ Icc 1 r) :
    let p := higherOrderScaledCoefficients x s τ d j
    max ‖p.1‖ ‖p.2‖ ≤ ‖p.1 + p.2‖ := by
  let L (i : n) := Real.sqrt (x i * s i / τ)
  let u (i : n) := L i * ((d j).x i / x i)
  let v (i : n) := L i * ((d j).s i / s i)
  have hmul (i : n) : u i * v i = ((d j).x i * (d j).s i) / τ := by
    change L i * ((d j).x i / x i) * (L i * ((d j).s i / s i)) = _
    rw [show L i * ((d j).x i / x i) * (L i * ((d j).s i / s i)) =
      L i ^ 2 * (((d j).x i / x i) * ((d j).s i / s i)) by ring,
      Real.sq_sqrt (div_nonneg (mul_nonneg (hx i).le (hs i).le) hτ.le)]
    field_simp [(hx i).ne', (hs i).ne']
  have horth : ∑ i, u i * v i = 0 := by
    simp_rw [hmul, ← Finset.sum_div]
    change (((d j).x ⬝ᵥ (d j).s) / τ) = 0
    rw [higherOrderCoefficients_cross hd hj hj, zero_div]
  change max ‖(WithLp.toLp 2 u : EuclideanSpace ℝ n)‖ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ ≤
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ n) + WithLp.toLp 2 v‖
  generalize hU : (WithLp.toLp 2 u : EuclideanSpace ℝ n) = U
  generalize hV : (WithLp.toLp 2 v : EuclideanSpace ℝ n) = V
  have hpyth : ‖U + V‖ ^ 2 = ‖U‖ ^ 2 + ‖V‖ ^ 2 := by
    rw [← hU, ← hV, ← WithLp.toLp_add, norm_toLp_sq, norm_toLp_sq, norm_toLp_sq]
    simp only [Pi.add_apply, add_sq, sum_add_distrib, mul_assoc, ← Finset.mul_sum, horth,
      mul_zero, add_zero]
  refine max_le ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
  · rw [hpyth]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [hpyth]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- At a fixed order the scaled right-hand side is the normalized Newton
residual or the negative convolution of the lower-order directions. -/
theorem higherOrderScaledCoefficients_add_apply {P : LinearProgram m n} {x s : n → ℝ}
    {τ : ℝ} (hτ : 0 < τ) (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    {r : ℕ} {γ : ℝ} {d : ℕ → HigherOrderLPDirection m n}
    (hd : higherOrderCoefficients P x s r γ d) {j : ℕ} (hj : j ∈ Icc 1 r) (i : n) :
    let p := higherOrderScaledCoefficients x s τ d
    let L := Real.sqrt (x i * s i / τ)
    (p j).1 i + (p j).2 i = if j = 1 then
      (γ * ((x ⬝ᵥ s) / Fintype.card n) - x i * s i) / (τ * L)
    else -∑ k ∈ Ico 1 j, (p k).1 i * (p (j - k)).2 i / L := by
  let L := Real.sqrt (x i * s i / τ)
  have hL : 0 < L := Real.sqrt_pos.mpr (div_pos (mul_pos (hx i) (hs i)) hτ)
  have hLsq : L ^ 2 = x i * s i / τ :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (hx i).le (hs i).le) hτ.le)
  have hden : τ * L ^ 2 = x i * s i := by rw [hLsq]; field_simp
  have hres : (higherOrderScaledCoefficients x s τ d j).1 i +
        (higherOrderScaledCoefficients x s τ d j).2 i =
      (s i * (d j).x i + x i * (d j).s i) / (τ * L) := by
    change L * ((d j).x i / x i) + L * ((d j).s i / s i) = _
    rw [eq_div_iff (mul_ne_zero hτ.ne' hL.ne')]
    calc
      _ = (τ * L ^ 2) * ((d j).x i / x i + (d j).s i / s i) := by ring
      _ = _ := by rw [hden]; field_simp [(hx i).ne', (hs i).ne']
  dsimp only
  rw [hres, (hd j hj).2.2 i]
  split_ifs
  · rfl
  · rw [neg_div, Finset.sum_div]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    change (d k).x i * (d (j - k)).s i / (τ * L) =
      L * ((d k).x i / x i) * (L * ((d (j - k)).s i / s i)) / L
    rw [show L * ((d k).x i / x i) * (L * ((d (j - k)).s i / s i)) =
      L ^ 2 * (((d k).x i / x i) * ((d (j - k)).s i / s i)) by ring,
      hLsq]
    field_simp [(hx i).ne', (hs i).ne', hτ.ne', hL.ne']

private theorem catalan_convolution_real (j : ℕ) (hj : 2 ≤ j) :
    (∑ k ∈ Ico 1 j, (catalan (k - 1) : ℝ) * catalan (j - k - 1)) =
      (catalan (j - 1) : ℝ) := by
  rw [show j - 1 = (j - 2) + 1 by omega, catalan_succ', Nat.cast_sum,
    Finset.sum_Ico_eq_sum_range]
  simp only [Nat.cast_mul]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (catalan a : ℝ) * catalan b) (j - 2)]
  apply sum_congr (by congr 1; omega)
  intro k hk
  rw [show 1 + k - 1 = k by omega, show j - (1 + k) - 1 = j - 2 - k by omega]

/-- If the scaled first-order residual has norm at most $B$, then each
order-$j$ scaled coefficient has norm at most $C_{j-1}B^j$, where $C_j$
is the $j$th Catalan number. The neighborhood floor is $τ$. -/
theorem higherOrderScaledCoefficients_le_catalan {P : LinearProgram m n} {x s : n → ℝ}
    {τ B : ℝ} (hτ : 0 < τ) (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hfloor : ∀ i, τ ≤ x i * s i) (hB : 0 ≤ B)
    {r : ℕ} {γ : ℝ} {d : ℕ → HigherOrderLPDirection m n}
    (hd : higherOrderCoefficients P x s r γ d)
    (hfirst : ‖(WithLp.toLp 2 (fun i ↦
      (γ * ((x ⬝ᵥ s) / Fintype.card n) - x i * s i) /
        (τ * Real.sqrt (x i * s i / τ))) : EuclideanSpace ℝ n)‖ ≤ B)
    {j : ℕ} (hj : j ∈ Icc 1 r) :
    let p := higherOrderScaledCoefficients x s τ d j
    max ‖p.1‖ ‖p.2‖ ≤ (catalan (j - 1) : ℝ) * B ^ j := by
  let L (i : n) := Real.sqrt (x i * s i / τ)
  have hL (i : n) : 1 ≤ L i := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hτ).mpr (by simpa using hfloor i))
  let p := higherOrderScaledCoefficients x s τ d
  change max ‖(p j).1‖ ‖(p j).2‖ ≤ (catalan (j - 1) : ℝ) * B ^ j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    apply (higherOrderScaledCoefficients_norm_le hτ hx hs hd hj).trans
    by_cases h1 : j = 1
    · subst j
      have he : (p 1).1 + (p 1).2 = WithLp.toLp 2 (fun i ↦
          (γ * ((x ⬝ᵥ s) / Fintype.card n) - x i * s i) / (τ * L i)) := by
        ext i
        simpa [L, p] using higherOrderScaledCoefficients_add_apply hτ hx hs hd hj i
      change ‖(p 1).1 + (p 1).2‖ ≤ _
      rw [he]
      simpa only [Nat.sub_self, catalan_zero, Nat.cast_one, one_mul, pow_one] using hfirst
    · have hjr := mem_Icc.mp hj
      have hj₂ : 2 ≤ j := by omega
      let F (k : ℕ) : EuclideanSpace ℝ n :=
        WithLp.toLp 2 (fun i ↦ (p k).1 i * (p (j - k)).2 i / L i)
      have he : (p j).1 + (p j).2 = -∑ k ∈ Ico 1 j, F k := by
        apply WithLp.ofLp_injective 2
        funext i
        simpa only [WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_sum, Pi.add_apply,
          Pi.neg_apply, Finset.sum_apply, F, WithLp.ofLp_toLp, p, L, ite_eq_right h1] using
            higherOrderScaledCoefficients_add_apply hτ hx hs hd hj i
      rw [he, norm_neg]
      calc
        ‖∑ k ∈ Ico 1 j, F k‖ ≤ ∑ k ∈ Ico 1 j, ‖F k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Ico 1 j, ((catalan (k - 1) : ℝ) * catalan (j - k - 1)) * B ^ j := by
          refine sum_le_sum fun k hk ↦ ?_
          have hk' := mem_Ico.mp hk
          have hkL : k ∈ Icc 1 r := mem_Icc.mpr (by omega)
          have hkR : j - k ∈ Icc 1 r := mem_Icc.mpr (by omega)
          have hleft := (le_max_left ‖(p k).1‖ ‖(p k).2‖).trans (ih k hk'.2 hkL)
          have hright := (le_max_right ‖(p (j - k)).1‖ ‖(p (j - k)).2‖).trans
            (ih (j - k) (by omega) hkR)
          calc
            ‖F k‖ ≤ ‖(p k).1‖ * ‖(p (j - k)).2‖ :=
              norm_toLp_div_mul_le ((p k).1.ofLp) ((p (j - k)).2.ofLp) L hL
            _ ≤ ((catalan (k - 1) : ℝ) * B ^ k) *
                ((catalan (j - k - 1) : ℝ) * B ^ (j - k)) :=
              mul_le_mul hleft hright (norm_nonneg _) (by positivity)
            _ = _ := by
              rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (le_of_lt hk'.2)]
        _ = _ := by rw [← sum_mul, catalan_convolution_real j hj₂]

/-- An exponential bound on the predictor coefficients follows from the
central binomial bound on the Catalan numbers. -/
theorem higherOrderScaledCoefficients_le_pow {P : LinearProgram m n} {x s : n → ℝ}
    {τ B : ℝ} (hτ : 0 < τ) (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hfloor : ∀ i, τ ≤ x i * s i) (hB : 0 ≤ B)
    {r : ℕ} {γ : ℝ} {d : ℕ → HigherOrderLPDirection m n}
    (hd : higherOrderCoefficients P x s r γ d)
    (hfirst : ‖(WithLp.toLp 2 (fun i ↦
      (γ * ((x ⬝ᵥ s) / Fintype.card n) - x i * s i) /
        (τ * Real.sqrt (x i * s i / τ))) : EuclideanSpace ℝ n)‖ ≤ B)
    {j : ℕ} (hj : j ∈ Icc 1 r) :
    let p := higherOrderScaledCoefficients x s τ d j
    max ‖p.1‖ ‖p.2‖ ≤ (4 * B) ^ j / 4 := by
  have hj₁ := (mem_Icc.mp hj).1
  apply (higherOrderScaledCoefficients_le_catalan hτ hx hs hfloor hB hd hfirst hj).trans
  have hnat : catalan (j - 1) ≤ 4 ^ (j - 1) := calc
    _ ≤ (j - 1).centralBinom := by rw [catalan_eq_centralBinom_div]; exact Nat.div_le_self _ _
    _ ≤ _ := Nat.centralBinom_le_four_pow _
  have hreal : (catalan (j - 1) : ℝ) ≤ 4 ^ (j - 1) := by exact_mod_cast hnat
  calc
    _ ≤ 4 ^ (j - 1) * B ^ j := mul_le_mul_of_nonneg_right hreal (pow_nonneg hB _)
    _ = _ := by
      have hj' : (4 : ℝ) ^ j = 4 ^ (j - 1) * 4 := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
      rw [mul_pow, hj']
      ring

/-- At a wide-neighborhood point, the first scaled residual has norm at
most $(1+γ/η)\sqrt{n/η}$ when the scaling floor is $ημ$. -/
theorem higherOrderFirstResidual_norm_le [Nonempty n] {P : LinearProgram m n}
    {q : HigherOrderLPDirection m n} {η γ : ℝ} (hη : 0 < η) (hγ : 0 ≤ γ)
    (hq : higherOrderWideNeighborhood P η q) :
    let μ := (q.x ⬝ᵥ q.s) / Fintype.card n
    let τ := η * μ
    ‖(WithLp.toLp 2 (fun i ↦ (γ * μ - q.x i * q.s i) /
      (τ * Real.sqrt (q.x i * q.s i / τ))) : EuclideanSpace ℝ n)‖ ≤
      (1 + γ / η) * Real.sqrt (Fintype.card n / η) := by
  let N : ℝ := Fintype.card n
  let μ := (q.x ⬝ᵥ q.s) / N
  let τ := η * μ
  let w (i : n) := q.x i * q.s i
  let L (i : n) := Real.sqrt (w i / τ)
  let c := 1 + γ / η
  let R (i : n) := (γ * μ - w i) / (τ * L i)
  have hx := (P.mem_primalInterior.mp hq.1).2
  have hs := (P.mem_dualInterior.mp hq.2.1).2
  have hμ : 0 < μ := by
    have hg : 0 < q.x ⬝ᵥ q.s := sum_pos (fun i _ ↦ mul_pos (hx i) (hs i)) univ_nonempty
    exact div_pos hg (by positivity)
  have hτ : 0 < τ := mul_pos hη hμ
  have hw (i : n) : 0 < w i := mul_pos (hx i) (hs i)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hL (i : n) : 0 < L i := Real.sqrt_pos.mpr (div_pos (hw i) hτ)
  have hLsq (i : n) : L i ^ 2 = w i / τ := Real.sq_sqrt (div_nonneg (hw i).le hτ.le)
  have hcoord (i : n) : |R i| ≤ c * L i := by
    have hden := mul_pos hτ (hL i)
    change |(γ * μ - w i) / (τ * L i)| ≤ c * L i
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have hw' : c * L i * (τ * L i) = c * w i := by
      calc
        _ = c * (τ * L i ^ 2) := by ring
        _ = _ := by rw [hLsq]; field_simp
    have hγw : γ * μ ≤ γ / η * w i := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hη).mpr
      simpa only [mul_assoc, mul_comm η μ] using
        (mul_le_mul_of_nonneg_left (hq.2.2 i) hγ : γ * (η * μ) ≤ γ * w i)
    rw [hw']
    calc
      _ ≤ |γ * μ| + |w i| := abs_sub _ _
      _ = γ * μ + w i := by rw [abs_of_nonneg (mul_nonneg hγ hμ.le), abs_of_pos (hw i)]
      _ ≤ γ / η * w i + w i := add_le_add_left hγw _
      _ = _ := by dsimp [c]; ring
  have hLnorm : ‖(WithLp.toLp 2 L : EuclideanSpace ℝ n)‖ = Real.sqrt (N / η) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [norm_toLp_sq, Real.sq_sqrt (by positivity)]
    simp_rw [hLsq, ← Finset.sum_div]
    change (q.x ⬝ᵥ q.s) / τ = N / η
    have hN : N ≠ 0 := by positivity
    have hsum : q.x ⬝ᵥ q.s = μ * N := (div_mul_cancel₀ _ hN).symm
    rw [hsum]
    change μ * N / (η * μ) = N / η
    field_simp [hμ.ne', hη.ne']
  change ‖(WithLp.toLp 2 R : EuclideanSpace ℝ n)‖ ≤ c * Real.sqrt (N / η)
  calc
    _ ≤ ‖(WithLp.toLp 2 (c • L) : EuclideanSpace ℝ n)‖ := by
      apply norm_toLp_le_of_abs_le
      intro i
      simpa only [Pi.smul_apply, smul_eq_mul, abs_of_nonneg (mul_nonneg hc (hL i).le)]
        using hcoord i
    _ = _ := by rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, hLnorm]

end Ye
