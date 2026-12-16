/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section04.ScaledLipschitz

/-!
# Ye, Theorem 8.25(iii): A global scaled Lipschitz modulus

A fixed scaled Lipschitz bound controls each step of a subdivision of a
relative line segment. Comparing a step with its reverse controls successive
derivative quadratic forms and bounds the total derivative remainder.

Applied to the local bound for the homogeneous field, this gives a monotone
modulus at every radius in $(0,1)$ [ye1997interior]. It replaces the
printed formula, which fails by `Ye.theorem_8_25_iii_printed_modulus_counterexample`.

## Deviations from the source

* **Theorem 8.25(iii)** (correction). The printed modulus is replaced by the subdivision
  modulus, valid at every radius in $(0,1)$; the printed one fails by
  `Ye.theorem_8_25_iii_printed_modulus_counterexample`. See `Ye.theorem_8_25_iii_global`.
-/

open Set Complementarity Complementarity.InteriorPoint
open scoped RealInnerProductSpace

namespace Ye

variable {n : Type*} [Fintype n]

local notation "V" => EuclideanSpace ℝ n
local notation "L" => scaledLipschitzRemainderNorm

private theorem remainderNorm_nonneg (x u : V) : 0 ≤ L x u :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem remainderNorm_zero (x : V) : L x 0 = 0 := by
  simp [scaledLipschitzRemainderNorm]

private theorem remainderNorm_add_le (x u w : V) : L x (u + w) ≤ L x u + L x w := by
  simp only [scaledLipschitzRemainderNorm, ← Finset.sum_add_distrib, PiLp.add_apply, mul_add]
  exact Finset.sum_le_sum fun _ _ => abs_add_le _ _

private theorem remainderNorm_le_of_coordinate_le {x z u : V} {c : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, 0 ≤ z i) (h : ∀ i, x i ≤ c * z i) :
    L x u ≤ c * L z u := by
  rw [scaledLipschitzRemainderNorm, scaledLipschitzRemainderNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (hx i), abs_of_nonneg (hz i), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

private theorem abs_inner_le_remainderNorm {x h u : V} {c : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hh : ∀ i, |h i| ≤ c * x i) :
    |⟪h, u⟫| ≤ c * L x u := by
  rw [inner_eq_sum_coordProduct, scaledLipschitzRemainderNorm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (hx i), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hh i) (abs_nonneg _)

private theorem relativeStep_derivative_comparison
    {f : V → V} {B : ℝ} (hB : 1 ≤ B) (hL : ScaledLipschitzAtRadius f (1 / 4) B)
    {x h : V} (hx : x ∈ interior (nonnegOrthant n))
    (hy : x + h ∈ interior (nonnegOrthant n))
    (h₀ : ∀ i, |h i| ≤ (4 * B)⁻¹ * x i)
    (h₁ : ∀ i, |h i| ≤ (4 * B)⁻¹ * (x + h) i) :
    let d₀ := fderiv ℝ f x h
    let d₁ := fderiv ℝ f (x + h) h
    let a := f (x + h) - f x - d₀
    let b := f x - f (x + h) + d₁
    L x a ≤ B * ⟪h, d₀⟫ ∧ L (x + h) b ≤ B * ⟪h, d₁⟫ ∧
      0 ≤ ⟪h, d₀⟫ ∧ ⟪h, d₁⟫ ≤ 2 * ⟪h, d₀⟫ := by
  let d₀ := fderiv ℝ f x h
  let d₁ := fderiv ℝ f (x + h) h
  let a := f (x + h) - f x - d₀
  let b := f x - f (x + h) + d₁
  let c := (4 * B)⁻¹
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have h4B : 0 < 4 * B := by positivity
  have hc : 0 ≤ c := (inv_pos.mpr h4B).le
  have hc₁ : c ≤ 1 / 4 := by
    dsimp only [c]
    rw [inv_eq_one_div, div_le_iff₀ h4B]
    linarith only [hB]
  have hcB : c * B = 1 / 4 := by dsimp only [c]; field_simp
  have hx₀ (i : n) : 0 ≤ x i := (mem_interior_nonnegOrthant_iff.mp hx i).le
  have hy₀ (i : n) : 0 ≤ (x + h) i := (mem_interior_nonnegOrthant_iff.mp hy i).le
  have ha : L x a ≤ B * ⟪h, d₀⟫ :=
    hL x hx h fun i => (h₀ i).trans (mul_le_mul_of_nonneg_right hc₁ (hx₀ i))
  have hb : L (x + h) b ≤ B * ⟪h, d₁⟫ := by
    have hh (i : n) : |(-h) i| ≤ (1 / 4) * (x + h) i := by
      rw [PiLp.neg_apply, abs_neg]
      exact (h₁ i).trans (mul_le_mul_of_nonneg_right hc₁ (hy₀ i))
    simpa only [add_neg_cancel_right, map_neg, sub_neg_eq_add, inner_neg_left, inner_neg_right,
      neg_neg] using hL (x + h) hy (-h) hh
  have hQ : 0 ≤ ⟪h, d₀⟫ :=
    nonneg_of_mul_nonneg_right ((remainderNorm_nonneg x a).trans ha) hB₀
  have hinner (z r : V) (hz : ∀ i, 0 ≤ z i)
      (hh : ∀ i, |h i| ≤ c * z i) {Q : ℝ} (hr : L z r ≤ B * Q) :
      ⟪h, r⟫ ≤ (1 / 4) * Q := calc
    _ ≤ |⟪h, r⟫| := le_abs_self _
    _ ≤ c * L z r := abs_inner_le_remainderNorm hz hh
    _ ≤ c * (B * Q) := mul_le_mul_of_nonneg_left hr hc
    _ = _ := by rw [← mul_assoc, hcB]
  have hforward := hinner x a hx₀ h₀ ha
  have hreverse := hinner (x + h) b hy₀ h₁ hb
  change L x a ≤ B * ⟪h, d₀⟫ ∧ L (x + h) b ≤ B * ⟪h, d₁⟫ ∧
    0 ≤ ⟪h, d₀⟫ ∧ ⟪h, d₁⟫ ≤ 2 * ⟪h, d₀⟫
  refine ⟨ha, hb, hQ, ?_⟩
  dsimp only [a] at hforward
  dsimp only [b] at hreverse
  simp only [inner_sub_right, inner_add_right] at hforward hreverse
  linarith only [hforward, hreverse, hQ]

/-- A subdivision count that makes each step at most $1/(4B)$ relative to
either endpoint of that step. -/
noncomputable def scaledLipschitzSubdivisionCount (B α : ℝ) : ℕ :=
  ⌈4 * B * α / (1 - α)⌉₊ + 1

/-- The global bound obtained by propagating and summing the derivative
remainders from the small relative steps. -/
noncomputable def scaledLipschitzSubdivisionModulus (B α : ℝ) : ℝ :=
  B * 2 ^ (scaledLipschitzSubdivisionCount B α) / (1 - α)


private theorem scaledLipschitzSubdivisionCount_pos (B α : ℝ) :
    0 < scaledLipschitzSubdivisionCount B α := by
  unfold scaledLipschitzSubdivisionCount
  exact Nat.succ_pos _

omit [Fintype n] in
private theorem relativeSubdivision_bounds {x d : V} {B α : ℝ}
    (hB : 1 ≤ B) (hα : α < 1) (hx : ∀ i, 0 < x i)
    (hd : ∀ i, |d i| ≤ α * x i) :
    let N := scaledLipschitzSubdivisionCount B α
    let h := (N : ℝ)⁻¹ • d
    ∀ j ≤ N, (∀ i, (1 - α) * x i ≤ (x + (j : ℝ) • h) i) ∧
      ∀ i, |h i| ≤ (4 * B)⁻¹ * (x + (j : ℝ) • h) i := by
  let N := scaledLipschitzSubdivisionCount B α
  let h := (N : ℝ)⁻¹ • d
  have hN : 0 < (N : ℝ) := by exact_mod_cast scaledLipschitzSubdivisionCount_pos B α
  have hm : 0 < 1 - α := sub_pos.mpr hα
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have h4B : 0 < 4 * B := by positivity
  have hh (i : n) : |h i| ≤ α * x i / (N : ℝ) := by
    change |(N : ℝ)⁻¹ * d i| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.mpr hN), ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hd i) hN.le
  have hcount : 4 * B * α / (1 - α) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by
      dsimp only [N, scaledLipschitzSubdivisionCount]
      exact_mod_cast Nat.le_succ _)
  have hsize : α / (N : ℝ) ≤ (1 - α) / (4 * B) := by
    have hcross := (div_le_iff₀ hm).1 hcount
    apply (div_le_iff₀ hN).2
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ h4B).2
    linarith only [hcross]
  change ∀ j ≤ N, (∀ i, (1 - α) * x i ≤ (x + (j : ℝ) • h) i) ∧
    ∀ i, |h i| ≤ (4 * B)⁻¹ * (x + (j : ℝ) • h) i
  intro j hj
  have hlo (i : n) : (1 - α) * x i ≤ (x + (j : ℝ) • h) i := by
    have hmul : |(j : ℝ) * h i| ≤ α * x i := calc
      _ = (j : ℝ) * |h i| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ (N : ℝ) * (α * x i / (N : ℝ)) :=
        mul_le_mul (by exact_mod_cast hj) (hh i) (abs_nonneg _) hN.le
      _ = _ := by field_simp
    change (1 - α) * x i ≤ x i + (j : ℝ) * h i
    linarith only [(abs_le.mp hmul).1]
  refine ⟨hlo, fun i => (hh i).trans ?_⟩
  calc
    _ = (α / (N : ℝ)) * x i := by rw [div_mul_eq_mul_div]
    _ ≤ ((1 - α) / (4 * B)) * x i := mul_le_mul_of_nonneg_right hsize (hx i).le
    _ = (4 * B)⁻¹ * ((1 - α) * x i) := by rw [div_eq_inv_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hlo i) (inv_pos.mpr h4B).le

private theorem remainderNorm_telescope {x : V} {M : ℝ} (F D : ℕ → V) {N : ℕ}
    (hF : ∀ j < N, L x (F (j + 1) - F j - D j) ≤ M)
    (hD : ∀ j < N, L x (D (j + 1) - D j) ≤ 2 * M) :
    ∀ j ≤ N, L x (F j - F 0 - (j : ℝ) • D 0) ≤ (j : ℝ) ^ 2 * M := by
  have hsumD (j : ℕ) : j ≤ N → L x (D j - D 0) ≤ 2 * (j : ℝ) * M := by
    induction j with
    | zero => simp [remainderNorm_zero]
    | succ j ih =>
      intro hj
      have hj' : j < N := by omega
      have hd : D (j + 1) - D 0 = (D j - D 0) + (D (j + 1) - D j) := by abel
      calc
        _ ≤ L x (D j - D 0) + L x (D (j + 1) - D j) := by
          rw [hd]
          exact remainderNorm_add_le _ _ _
        _ ≤ 2 * (j : ℝ) * M + 2 * M := add_le_add (ih hj'.le) (hD j hj')
        _ = _ := by rw [Nat.cast_succ]; ring
  let R (j : ℕ) := F j - F 0 - (j : ℝ) • D 0
  intro j
  change j ≤ N → L x (R j) ≤ (j : ℝ) ^ 2 * M
  induction j with
  | zero => simp [R, remainderNorm_zero]
  | succ j ih =>
    intro hj
    have hj' : j < N := by omega
    have he : R (j + 1) = R j + (F (j + 1) - F j - D j) + (D j - D 0) := by
      simp only [R, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
    rw [he]
    calc
      _ ≤ (L x (R j) + L x (F (j + 1) - F j - D j)) + L x (D j - D 0) :=
        (remainderNorm_add_le _ _ _).trans
          (add_le_add (remainderNorm_add_le _ _ _) le_rfl)
      _ ≤ ((j : ℝ) ^ 2 * M + M) + 2 * (j : ℝ) * M :=
        add_le_add (add_le_add (ih hj'.le) (hF j hj')) (hsumD j hj'.le)
      _ = _ := by rw [Nat.cast_succ]; ring

/-- A fixed scaled Lipschitz estimate at radius $1/4$ implies scaled
Lipschitz remainder bounds at every positive relative radius below one.
The proof subdivides the segment and compares forward and reverse
remainders on each substep. -/
theorem scaledLipschitzAtRadius_of_subdivision {f : V → V} {B : ℝ}
    (hB : 1 ≤ B) (hlocal : ScaledLipschitzAtRadius f (1 / 4) B)
    {α : ℝ} (hα : α < 1) :
    ScaledLipschitzAtRadius f α (scaledLipschitzSubdivisionModulus B α) := by
  intro y hy d hd
  let N := scaledLipschitzSubdivisionCount B α
  let h := (N : ℝ)⁻¹ • d
  let x (j : ℕ) := y + (j : ℝ) • h
  let F (j : ℕ) := f (x j)
  let D (j : ℕ) := fderiv ℝ f (x j) h
  let Q (j : ℕ) := ⟪h, D j⟫
  let U (j : ℕ) := F (j + 1) - F j - D j
  let Z (j : ℕ) := F j - F (j + 1) + D (j + 1)
  have hN₀ : 0 < N := scaledLipschitzSubdivisionCount_pos B α
  have hN : 0 < (N : ℝ) := by exact_mod_cast hN₀
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hm : 0 < 1 - α := sub_pos.mpr hα
  have hy' (i : n) : 0 < y i := mem_interior_nonnegOrthant_iff.mp hy i
  have hgeom (j : ℕ) (hj : j ≤ N) :
      (∀ i, (1 - α) * y i ≤ x j i) ∧ ∀ i, |h i| ≤ (4 * B)⁻¹ * x j i :=
    relativeSubdivision_bounds hB hα hy' hd j hj
  have hxpos (j : ℕ) (hj : j ≤ N) : x j ∈ interior (nonnegOrthant n) :=
    mem_interior_nonnegOrthant_iff.mpr fun i => (mul_pos hm (hy' i)).trans_le ((hgeom j hj).1 i)
  have hstep (j : ℕ) : x (j + 1) = x j + h := by
    simp only [x, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
  have hcomparison (j : ℕ) (hj : j < N) :
      L (x j) (U j) ≤ B * Q j ∧ L (x (j + 1)) (Z j) ≤ B * Q (j + 1) ∧
        0 ≤ Q j ∧ Q (j + 1) ≤ 2 * Q j := by
    have hj' : j + 1 ≤ N := by omega
    have hres := relativeStep_derivative_comparison hB hlocal
      (hxpos j hj.le) (hstep j ▸ hxpos (j + 1) hj')
      (hgeom j hj.le).2 (hstep j ▸ (hgeom (j + 1) hj').2)
    simpa only [F, D, Q, U, Z, hstep] using hres
  have hQ₀ : 0 ≤ Q 0 := (hcomparison 0 hN₀).2.2.1
  have hgeomQ (j : ℕ) : j ≤ N → Q j ≤ (2 : ℝ) ^ j * Q 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hlt : j < N := by omega
      calc
        _ ≤ 2 * Q j := (hcomparison j hlt).2.2.2
        _ ≤ 2 * ((2 : ℝ) ^ j * Q 0) := mul_le_mul_of_nonneg_left (ih hlt.le) (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hQbound (j : ℕ) (hj : j ≤ N) : Q j ≤ (2 : ℝ) ^ N * Q 0 :=
    (hgeomQ j hj).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hQ₀)
  let M := (1 - α)⁻¹ * (B * ((2 : ℝ) ^ N * Q 0))
  have hweight (j : ℕ) (hj : j ≤ N) (u : V) : L y u ≤ (1 - α)⁻¹ * L (x j) u := by
    refine remainderNorm_le_of_coordinate_le (fun i => (hy' i).le)
      (fun i => (mem_interior_nonnegOrthant_iff.mp (hxpos j hj) i).le) fun i => ?_
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hm).2 (by rw [mul_comm]; exact (hgeom j hj).1 i)
  have hcap (j : ℕ) (hj : j ≤ N) (u : V) (hu : L (x j) u ≤ B * Q j) : L y u ≤ M :=
    (hweight j hj u).trans (mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left (hQbound j hj) hB₀.le)) (inv_pos.mpr hm).le)
  have hU (j : ℕ) (hj : j < N) : L y (U j) ≤ M :=
    hcap j hj.le (U j) (hcomparison j hj).1
  have hZ (j : ℕ) (hj : j < N) : L y (Z j) ≤ M :=
    hcap (j + 1) (by omega) (Z j) (hcomparison j hj).2.1
  have hder (j : ℕ) (hj : j < N) : L y (D (j + 1) - D j) ≤ 2 * M := by
    have he : D (j + 1) - D j = U j + Z j := by
      dsimp only [U, Z]
      abel
    rw [he, two_mul]
    exact (remainderNorm_add_le _ _ _).trans (add_le_add (hU j hj) (hZ j hj))
  have hs : (N : ℝ) • h = d := by
    dsimp only [h]
    rw [smul_smul, mul_inv_cancel₀ hN.ne', one_smul]
  have hx₀ : x 0 = y := by simp [x]
  have hxN : x N = y + d := by dsimp only [x]; rw [hs]
  have hD₀ : (N : ℝ) • D 0 = fderiv ℝ f y d := by
    dsimp only [D]
    rw [hx₀, ← map_smul, hs]
  have hquad : ⟪d, fderiv ℝ f y d⟫ = (N : ℝ) ^ 2 * Q 0 := calc
    _ = ⟪(N : ℝ) • h, (N : ℝ) • D 0⟫ := by rw [hs, hD₀]
    _ = _ := by rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two]
  calc
    _ = L y (F N - F 0 - (N : ℝ) • D 0) := by rw [hD₀]; dsimp only [F]; rw [hx₀, hxN]
    _ ≤ (N : ℝ) ^ 2 * M := remainderNorm_telescope F D hU hder N le_rfl
    _ = _ := by
      rw [hquad]
      dsimp only [scaledLipschitzSubdivisionModulus, M, N]
      rw [div_eq_mul_inv]
      ring


/-- The subdivision modulus is monotone in the relative radius on $(0,1)$. -/
theorem scaledLipschitzSubdivisionModulus_monotoneOn {B : ℝ} (hB : 0 ≤ B) :
    MonotoneOn (scaledLipschitzSubdivisionModulus B) (Ioo (0 : ℝ) 1) := by
  intro α hα β hβ hab
  have ha : 0 < 1 - α := sub_pos.mpr hα.2
  have hb : 0 < 1 - β := sub_pos.mpr hβ.2
  have hn : scaledLipschitzSubdivisionCount B α ≤ scaledLipschitzSubdivisionCount B β := by
    apply Nat.succ_le_succ
    apply Nat.ceil_mono
    apply (div_le_div_iff₀ ha hb).2
    have hmul := mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ 4 * B)
    linarith only [hmul]
  have hp : (2 : ℝ) ^ (scaledLipschitzSubdivisionCount B α) ≤
      2 ^ (scaledLipschitzSubdivisionCount B β) := pow_le_pow_right₀ (by norm_num) hn
  unfold scaledLipschitzSubdivisionModulus
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hB) ha.le).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) hb (by linarith only [hab])

/-- The subdivision bound is greater than one at every positive radius. -/
theorem one_lt_scaledLipschitzSubdivisionModulus {B α : ℝ} (hB : 1 ≤ B)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    1 < scaledLipschitzSubdivisionModulus B α := by
  unfold scaledLipschitzSubdivisionModulus
  apply (lt_div_iff₀ (sub_pos.mpr hα.2)).2
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (scaledLipschitzSubdivisionCount B α) :=
    one_le_pow₀ (by norm_num)
  have hmul := mul_le_mul hB hp zero_le_one (zero_le_one.trans hB)
  nlinarith only [hα.1, hmul]

/-- A monotone admissible modulus for the homogeneous field on all relative
radii in $(0,1)$, obtained from its radius-$1/4$ estimate. -/
noncomputable def globalHomogeneousMcpModulus (v : ℝ → ℝ) (α : ℝ) : ℝ :=
  scaledLipschitzSubdivisionModulus (localHomogeneousMcpModulus v (1 / 4)) α

/-- **Theorem 8.25(iii)** of [ye1997interior], with a corrected global
modulus. The homogeneous extension of a scaled Lipschitz field is scaled
Lipschitz on the strictly positive orthant, with the modulus
`Ye.globalHomogeneousMcpModulus`.

**Correction.** The source prints the modulus
$(1+2v_f(2\alpha/(1+\alpha))/(1-\alpha))/(1-\alpha)$, which fails by
`Ye.theorem_8_25_iii_printed_modulus_counterexample`. The modulus here is obtained by
subdividing relative segments into steps controlled by the radius-$1/4$ estimate of
`Ye.theorem_8_25_iii_local`. -/
theorem theorem_8_25_iii_global {f : V → V} {v : ℝ → ℝ} (hf : IsScaledLipschitz f v) :
    IsScaledLipschitz (homogeneousMcpField f) (globalHomogeneousMcpModulus v) := by
  let B := localHomogeneousMcpModulus v (1 / 4)
  have hB : 1 ≤ B := by
    have hv := (hf.2.2 (2 / 3) (by constructor <;> norm_num)).1
    dsimp only [B, localHomogeneousMcpModulus]
    norm_num at hv ⊢
    linarith only [hv]
  have hlocal := theorem_8_25_iii_local hf (α := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨?_, scaledLipschitzSubdivisionModulus_monotoneOn (zero_le_one.trans hB),
    fun α hα => ⟨one_lt_scaledLipschitzSubdivisionModulus hB hα,
      scaledLipschitzAtRadius_of_subdivision hB hlocal hα.2⟩⟩
  intro p hp
  have ht := (mem_positiveOrthant_homogeneousMcpBlocks.mp hp).2
  exact (hasFDerivAt_homogeneousMcpField ht.ne'
    (hf.1 _ (normalize_mem_positiveOrthant hp)).hasFDerivAt).differentiableAt

end Ye
