/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Numlib.Optimization.FischerBurmeister.Estimates

/-!
# Scalar estimates for the smoothed Fischer–Burmeister function
-/

open Numlib.Optimization

namespace FacchineiPang.Chapter11

/-- The square-root smoothing of the Fischer–Burmeister function in
§11.7 of [facchinei2003finite]. -/
noncomputable def smoothedFischerBurmeister (μ a b : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 + b ^ 2 + 2 * μ) - a - b

private theorem smoothedFischerBurmeister_zero (a b : ℝ) :
    smoothedFischerBurmeister 0 a b = fischerBurmeister a b := by
  simp [smoothedFischerBurmeister, fischerBurmeister]

/-- The smoothed Fischer–Burmeister equation gives nonnegative arguments
whose complementary product is the smoothing parameter. -/
theorem smoothedFischerBurmeister_eq_zero_iff {μ a b : ℝ} (hμ : 0 ≤ μ) :
    smoothedFischerBurmeister μ a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = μ := by
  unfold smoothedFischerBurmeister
  have hnon : 0 ≤ a ^ 2 + b ^ 2 + 2 * μ := by positivity
  constructor
  · intro h
    have hs : Real.sqrt (a ^ 2 + b ^ 2 + 2 * μ) = a + b := by linarith only [h]
    have hsum : 0 ≤ a + b := hs ▸ Real.sqrt_nonneg _
    have hsq := Real.sq_sqrt hnon
    rw [hs] at hsq
    have hab : a * b = μ := by nlinarith only [hsq]
    have hab' : 0 ≤ a * b := hab ▸ hμ
    refine ⟨?_, ?_, hab⟩
    · by_contra! ha
      have hb : 0 < b := by linarith only [ha, hsum]
      exact (mul_neg_of_neg_of_pos ha hb).not_ge hab'
    · by_contra! hb
      have ha : 0 < a := by linarith only [hb, hsum]
      exact (mul_neg_of_pos_of_neg ha hb).not_ge hab'
  · rintro ⟨ha, hb, hab⟩
    rw [← hab, show a ^ 2 + b ^ 2 + 2 * (a * b) = (a + b) ^ 2 by ring,
      Real.sqrt_sq (add_nonneg ha hb)]
    ring

/-- Lemma 11.7.1(a) of [facchinei2003finite]. The squared function is
continuously differentiable for every nonnegative parameter. -/
theorem lemma_11_7_1_a {μ : ℝ} (hμ : 0 ≤ μ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => smoothedFischerBurmeister μ p.1 p.2 ^ 2) := by
  rcases hμ.eq_or_lt with rfl | hμ
  · simpa only [smoothedFischerBurmeister_zero] using contDiff_fischerBurmeister_sq
  · have h : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 + 2 * μ) := by fun_prop
    have hroot := h.sqrt (fun p => (by positivity : 0 < p.1 ^ 2 + p.2 ^ 2 + 2 * μ).ne')
    exact ((hroot.sub contDiff_fst).sub contDiff_snd).pow 2

private theorem abs_add_le_sqrt_two_mul_root (a b : ℝ) :
    |a + b| ≤ Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  nlinarith only [sq_nonneg (a - b)]

/-- The Hessian quadratic form of the squared smoothed scalar
residual is bounded by a uniform constant times the squared direction. -/
theorem abs_deriv_deriv_smoothedFischerBurmeister_sq_le {μ : ℝ} (hμ : 0 ≤ μ) {a b u v : ℝ}
    (hpos : 0 < a ^ 2 + b ^ 2 + 2 * μ) :
    |deriv (deriv (fun t : ℝ => smoothedFischerBurmeister μ (a + t * u) (b + t * v) ^ 2))
      0| ≤ (2 * (9 + Real.sqrt 2)) * (u ^ 2 + v ^ 2) := by
  let L := u ^ 2 + v ^ 2
  have hL : 0 ≤ L := by positivity
  let X (t : ℝ) := a + t * u
  let Y (t : ℝ) := b + t * v
  let B (t : ℝ) := X t ^ 2 + Y t ^ 2 + 2 * μ
  let R (t : ℝ) := Real.sqrt (B t)
  let Q (t : ℝ) := X t * u + Y t * v
  let f (t : ℝ) := R t - X t - Y t
  change |deriv (deriv (fun t => f t ^ 2)) 0| ≤ _
  have hX (t : ℝ) : HasDerivAt X u t := by
    simpa only [id_eq, one_mul] using (((hasDerivAt_id t).mul_const u).const_add a)
  have hY (t : ℝ) : HasDerivAt Y v t := by
    simpa only [id_eq, one_mul] using (((hasDerivAt_id t).mul_const v).const_add b)
  have hB (t : ℝ) : HasDerivAt B (2 * Q t) t := by
    convert (((hX t).pow 2).add ((hY t).pow 2)).add_const (2 * μ) using 1
    simp only [Q, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by decide, pow_one]
    ring
  have hB₀ : 0 < B 0 := by simpa [B, X, Y] using hpos
  have hR (t : ℝ) (ht : 0 < B t) : HasDerivAt R (Q t / R t) t := by
    convert (hB t).sqrt ht.ne' using 1
    dsimp only [R]
    ring
  have hf (t : ℝ) (ht : 0 < B t) : HasDerivAt f (Q t / R t - (u + v)) t := by
    convert ((hR t ht).sub (hX t)).sub (hY t) using 1
    ring
  have hQ : HasDerivAt Q L 0 := by
    convert ((hX 0).mul_const u).add ((hY 0).mul_const v) using 1
    dsimp only [L]
    ring
  let r := R 0
  let c := Q 0 / r
  let w := c - (u + v)
  let z := (L - c ^ 2) / r
  have hr : 0 < r := Real.sqrt_pos.2 hB₀
  have hw : HasDerivAt (fun t => Q t / R t - (u + v)) z 0 := by
    convert (hQ.div (hR 0 hB₀) hr.ne').sub_const (u + v) using 1
    change (L - (Q 0 / r) ^ 2) / r = (L * r - Q 0 * (Q 0 / r)) / r ^ 2
    field_simp
  have hder : HasDerivAt (deriv (fun t => f t ^ 2)) (2 * w ^ 2 + 2 * f 0 * z) 0 := by
    have hbase : HasDerivAt (fun t => (2 * f t) * (Q t / R t - (u + v)))
        (2 * w ^ 2 + 2 * f 0 * z) 0 := by
      convert ((hf 0 hB₀).const_mul 2).mul hw using 1
      change 2 * w ^ 2 + 2 * f 0 * z = 2 * w * w + (2 * f 0) * z
      ring
    apply hbase.congr_of_eventuallyEq
    have hBc : ContinuousAt B 0 := (hB 0).continuousAt
    filter_upwards [hBc.eventually (lt_mem_nhds hB₀)] with t ht
    have he := ((hf t ht).pow 2).deriv
    change deriv (f ^ 2) t = _
    simpa only [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by decide, pow_one] using he
  rw [hder.deriv]
  have hrsq : r ^ 2 = a ^ 2 + b ^ 2 + 2 * μ := by
    simpa [r, R, B, X, Y] using Real.sq_sqrt hB₀.le
  have hq : Q 0 = a * u + b * v := by simp [Q, X, Y]
  have hqbound : (Q 0) ^ 2 ≤ L * r ^ 2 := by
    rw [hq, hrsq]
    have hid : (a * u + b * v) ^ 2 + (a * v - b * u) ^ 2 = (a ^ 2 + b ^ 2) * L := by
      dsimp only [L]
      ring
    nlinarith only [hid, sq_nonneg (a * v - b * u), mul_nonneg hμ hL]
  have hc : c ^ 2 ≤ L := by
    dsimp only [c]
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hr)]
    exact hqbound
  have huv' : (u + v) ^ 2 ≤ 2 * L := by
    dsimp only [L]
    nlinarith only [sq_nonneg (u - v)]
  let l := Real.sqrt L
  have hl : 0 ≤ l := Real.sqrt_nonneg _
  have hls : l ^ 2 = L := Real.sq_sqrt hL
  have hcu : |c| ≤ l := by
    apply (sq_le_sq₀ (abs_nonneg c) hl).mp
    rwa [sq_abs, hls]
  have hsum : |u + v| ≤ Real.sqrt 2 * l := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) hl)).mp
    simpa only [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hls] using huv'
  have hwbound : |w| ≤ (2 * Real.sqrt 2) * l := by
    have hs : 1 ≤ Real.sqrt (2 : ℝ) := by norm_num
    have hsl := mul_le_mul_of_nonneg_right hs hl
    exact (abs_sub_le _ (0 : ℝ) _).trans (by
      simp only [sub_zero, zero_sub, abs_neg]
      nlinarith only [hcu, hsum, hsl])
  have hwsq : w ^ 2 ≤ 8 * L := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hwbound 2
    norm_num [mul_pow, hls] at h
    exact h
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hc) hr.le
  have hz' : z ≤ L / r := by
    apply div_le_div_of_nonneg_right _ hr.le
    linarith only [sq_nonneg c]
  have hrbase : Real.sqrt (a ^ 2 + b ^ 2) ≤ r :=
    Real.sqrt_le_sqrt (by
      simp only [B, X, Y, zero_mul, add_zero]
      linarith only [hμ])
  have hfb : |f 0| ≤ (1 + Real.sqrt 2) * r := by
    have hb := mul_le_mul_of_nonneg_left hrbase (Real.sqrt_nonneg 2)
    have hf₀ : f 0 = r - (a + b) := by
      simp only [f, r, X, Y, zero_mul, add_zero]
      ring
    rw [hf₀]
    refine (abs_sub_le _ (0 : ℝ) _).trans ?_
    simp only [sub_zero, zero_sub, abs_neg]
    rw [abs_of_pos hr]
    linarith only [hb, abs_add_le_sqrt_two_mul_root a b]
  have hprod : |f 0| * z ≤ (1 + Real.sqrt 2) * L := by
    calc
      _ ≤ ((1 + Real.sqrt 2) * r) * z := mul_le_mul_of_nonneg_right hfb hz
      _ ≤ ((1 + Real.sqrt 2) * r) * (L / r) := mul_le_mul_of_nonneg_left hz' (by positivity)
      _ = _ := by field_simp
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * w ^ 2), abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hz]
  linarith only [hwsq, hprod, mul_assoc (2 : ℝ) |f 0| z]

/-- Lemma 11.7.1(b) of [facchinei2003finite]. The Hessian form along
a unit line is uniformly bounded wherever the radicand is positive. -/
theorem lemma_11_7_1_b {μ : ℝ} (hμ : 0 ≤ μ) {a b u v : ℝ}
    (hpos : 0 < a ^ 2 + b ^ 2 + 2 * μ) (huv : u ^ 2 + v ^ 2 = 1) :
    |deriv (deriv (fun t : ℝ => smoothedFischerBurmeister μ (a + t * u) (b + t * v) ^ 2))
      0| ≤ 2 * (9 + Real.sqrt 2) := by
  simpa only [huv, mul_one] using
    (abs_deriv_deriv_smoothedFischerBurmeister_sq_le (u := u) (v := v) hμ hpos)

/-- Corrected Lemma 11.7.1(c) of [facchinei2003finite]. The valid
uniform parameter coefficient is the one in the last line of the
printed proof. -/
theorem lemma_11_7_1_c_corrected {μ₁ μ₂ : ℝ} (h₁ : 0 ≤ μ₁) (h₂ : 0 ≤ μ₂) (a b : ℝ) :
    |smoothedFischerBurmeister μ₁ a b ^ 2 - smoothedFischerBurmeister μ₂ a b ^ 2| ≤
      (2 + 2 * Real.sqrt 2) * |μ₁ - μ₂| := by
  let r₁ := Real.sqrt (a ^ 2 + b ^ 2 + 2 * μ₁)
  let r₂ := Real.sqrt (a ^ 2 + b ^ 2 + 2 * μ₂)
  have hr₁ : r₁ ^ 2 = a ^ 2 + b ^ 2 + 2 * μ₁ := Real.sq_sqrt (by positivity)
  have hr₂ : r₂ ^ 2 = a ^ 2 + b ^ 2 + 2 * μ₂ := Real.sq_sqrt (by positivity)
  have hrnon : 0 ≤ r₁ + r₂ := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hprod : |r₁ - r₂| * (r₁ + r₂) = 2 * |μ₁ - μ₂| := by
    rw [← abs_of_nonneg hrnon, ← abs_mul, show (r₁ - r₂) * (r₁ + r₂) = r₁ ^ 2 - r₂ ^ 2 by ring,
      hr₁, hr₂, show a ^ 2 + b ^ 2 + 2 * μ₁ - (a ^ 2 + b ^ 2 + 2 * μ₂) =
        2 * (μ₁ - μ₂) by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hbase₁ : Real.sqrt (a ^ 2 + b ^ 2) ≤ r₁ := Real.sqrt_le_sqrt (by nlinarith only [h₁])
  have hbase₂ : Real.sqrt (a ^ 2 + b ^ 2) ≤ r₂ := Real.sqrt_le_sqrt (by nlinarith only [h₂])
  have hs : 2 * |a + b| ≤ Real.sqrt 2 * (r₁ + r₂) := by
    have h := mul_le_mul_of_nonneg_left (add_le_add hbase₁ hbase₂) (Real.sqrt_nonneg 2)
    nlinarith only [h, abs_add_le_sqrt_two_mul_root a b]
  have hb := mul_le_mul_of_nonneg_right hs (abs_nonneg (r₁ - r₂))
  have hsplit : (r₁ - a - b) ^ 2 - (r₂ - a - b) ^ 2 =
      2 * (μ₁ - μ₂) - 2 * (a + b) * (r₁ - r₂) := by
    nlinarith only [hr₁, hr₂]
  change |(r₁ - a - b) ^ 2 - (r₂ - a - b) ^ 2| ≤ _
  rw [hsplit]
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith only [hb, congrArg (fun c => Real.sqrt 2 * c) hprod]

/-- Corrected Lemma 11.7.1(d) of [facchinei2003finite]. The bounds
for the absolute value at zero parameter must be squared before
applying the squared-residual perturbation estimate. -/
theorem lemma_11_7_1_d_corrected {μ : ℝ} (hμ : 0 ≤ μ) (a b : ℝ) :
    (2 / (2 + Real.sqrt 2)) ^ 2 * (min a b) ^ 2 - (2 + 2 * Real.sqrt 2) * μ ≤
      smoothedFischerBurmeister μ a b ^ 2 ∧
    smoothedFischerBurmeister μ a b ^ 2 ≤
      (2 + Real.sqrt 2) ^ 2 * (min a b) ^ 2 + (2 + 2 * Real.sqrt 2) * μ := by
  obtain ⟨hl, hu⟩ := abs_fischerBurmeister_bounds_min a b
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ 2 / (2 + Real.sqrt 2) * |min a b|) hl 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hu 2
  simp only [mul_pow, sq_abs] at h₁ h₂
  have hh := abs_le.mp (lemma_11_7_1_c_corrected hμ le_rfl a b)
  rw [sub_zero, abs_of_nonneg hμ, smoothedFischerBurmeister_zero] at hh
  constructor <;> linarith only [h₁, h₂, hh.1, hh.2]

/-- The first partial derivative at a positive smoothing parameter. -/
theorem smoothedFischerBurmeister_deriv_first {μ : ℝ} (hμ : 0 < μ) (a b : ℝ) :
    deriv (fun x => smoothedFischerBurmeister μ x b) a =
      a / Real.sqrt (a ^ 2 + b ^ 2 + 2 * μ) - 1 := by
  have h₁ : HasDerivAt (fun x : ℝ => x ^ 2 + b ^ 2 + 2 * μ) (2 * a) a := by
    simpa only [pow_one, Nat.cast_ofNat, mul_one, id_eq, Pi.pow_apply,
      show (2 - 1 : ℕ) = 1 by decide] using
      (((hasDerivAt_id a).pow 2).add_const (b ^ 2)).add_const (2 * μ)
  have hpos : 0 < a ^ 2 + b ^ 2 + 2 * μ := by positivity
  have hd := (((h₁.sqrt hpos.ne').sub (hasDerivAt_id a)).sub_const b).deriv
  change deriv (fun x => smoothedFischerBurmeister μ x b) a =
    (2 * a) / (2 * Real.sqrt (a ^ 2 + b ^ 2 + 2 * μ)) - 1 at hd
  rw [hd]
  ring

/-- Lemma 11.7.1(e) of [facchinei2003finite], stated using the two
partial derivatives of the smoothed scalar function. -/
theorem lemma_11_7_1_e {μ : ℝ} (hμ : 0 < μ) (a b : ℝ) :
    let u := deriv (fun x => smoothedFischerBurmeister μ x b) a
    let v := deriv (fun y => smoothedFischerBurmeister μ a y) b
    u ∈ Set.Ioo (-2 : ℝ) 0 ∧ v ∈ Set.Ioo (-2 : ℝ) 0 ∧
      3 - 2 * Real.sqrt 2 ≤ u ^ 2 + v ^ 2 := by
  let r := Real.sqrt (a ^ 2 + b ^ 2 + 2 * μ)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hsq : r ^ 2 = a ^ 2 + b ^ 2 + 2 * μ := Real.sq_sqrt (by positivity)
  have ha : |a| < r := (abs_lt_of_sq_lt_sq (by nlinarith only [hsq, hμ, sq_nonneg b])
    hr.le)
  have hb : |b| < r := (abs_lt_of_sq_lt_sq (by nlinarith only [hsq, hμ, sq_nonneg a])
    hr.le)
  have hsym : (fun y => smoothedFischerBurmeister μ a y) =
      (fun y => smoothedFischerBurmeister μ y a) := by
    funext y
    unfold smoothedFischerBurmeister
    rw [add_comm (a ^ 2) (y ^ 2)]
    ring
  dsimp only
  rw [hsym, smoothedFischerBurmeister_deriv_first hμ, smoothedFischerBurmeister_deriv_first hμ,
    add_comm (b ^ 2) (a ^ 2)]
  change a / r - 1 ∈ Set.Ioo (-2 : ℝ) 0 ∧ b / r - 1 ∈ Set.Ioo (-2 : ℝ) 0 ∧ _
  have hlo (x : ℝ) (hx : |x| < r) : x / r - 1 ∈ Set.Ioo (-2 : ℝ) 0 := by
    have hm : -1 < x / r := (lt_div_iff₀ hr).mpr (by linarith only [(abs_lt.mp hx).1])
    have hM : x / r < 1 := (div_lt_one hr).mpr (abs_lt.mp hx).2
    exact ⟨by linarith only [hm], by linarith only [hM]⟩
  refine ⟨hlo a ha, hlo b hb, ?_⟩
  let t := Real.sqrt ((a / r) ^ 2 + (b / r) ^ 2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hts : t ^ 2 = (a / r) ^ 2 + (b / r) ^ 2 := Real.sq_sqrt (by positivity)
  have htle : t ≤ 1 := by
    apply (Real.sqrt_le_iff).mpr ⟨zero_le_one, ?_⟩
    rw [one_pow, div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hr)]
    nlinarith only [hsq, hμ]
  have hdot := (le_abs_self _).trans (abs_add_le_sqrt_two_mul_root (a / r) (b / r))
  have hl : 1 ≤ Real.sqrt 2 := by norm_num
  have hcomp : (Real.sqrt 2 - 1) ^ 2 ≤ (Real.sqrt 2 - t) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_left htle _) 2
  have htwo : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := by norm_num
  change 3 - 2 * Real.sqrt 2 ≤ (a / r - 1) ^ 2 + (b / r - 1) ^ 2
  nlinarith only [hcomp, hdot, hts, htwo]

/-- Concrete counterexamples to the printed constants in Lemma 11.7.1(c,d). -/
theorem counterexample_11_7_1_c_d_printed :
    2 + Real.sqrt 2 <
      |smoothedFischerBurmeister 1 (-1) (-1) ^ 2 - smoothedFischerBurmeister 0 (-1) (-1) ^ 2| ∧
    smoothedFischerBurmeister 0 1 1 ^ 2 < 2 / (2 + Real.sqrt 2) ∧
    2 + Real.sqrt 2 < smoothedFischerBurmeister 0 (-1) (-1) ^ 2 := by
  have h2 : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := by norm_num
  have h2pos : 0 < Real.sqrt (2 : ℝ) := by positivity
  have hlow : 4 / 3 < Real.sqrt (2 : ℝ) := by nlinarith only [h2, h2pos]
  have hup : Real.sqrt (2 : ℝ) < 3 / 2 := by nlinarith only [h2, h2pos]
  have he : 2 / (2 + Real.sqrt 2) = 2 - Real.sqrt 2 := by
    apply (div_eq_iff (by positivity : (2 + Real.sqrt (2 : ℝ)) ≠ 0)).mpr
    nlinarith only [h2]
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]
  norm_num [smoothedFischerBurmeister]
  rw [h4, he]
  refine ⟨?_, ?_, ?_⟩
  · exact (by nlinarith only [h2, hup] : 2 + Real.sqrt 2 <
      (2 + 1 + 1 : ℝ) ^ 2 - (Real.sqrt 2 + 1 + 1) ^ 2).trans_le (le_abs_self _)
  · nlinarith only [h2, hlow]
  · nlinarith only [h2, h2pos]

end FacchineiPang.Chapter11
