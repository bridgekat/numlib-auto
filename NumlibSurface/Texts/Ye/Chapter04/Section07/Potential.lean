/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section04
import NumlibSurface.Texts.Ye.Chapter04.Section04.SymmetricStep
import NumlibSurface.Texts.Ye.Chapter04.Section07.Newton

/-!
# Ye, Section 4.7: Mixed complementarity potential decrease

In [ye1997interior], monotonicity makes the directional pairing nonnegative.
The relative Newton energy bounds both the log-barrier remainder and the
quadratic term in the mixed gap.

## Main results

* `Ye.IsMonotoneNewtonDirection.relativeEnergy_le` retains the cross term in the
  relative displacement estimate.
* `Ye.IsMonotoneNewtonDirection.potential_decrease` gives the log-linearization
  bound when the target absorbs the cross term.
* `Ye.IsMonotoneNewtonDirection.fixed_potential_decrease` gives a decrease of
  $1/6$ at $\rho=\sqrt n$ and radius $1/2$.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The complementarity gap on a mixed Newton ray is quadratic, with
quadratic coefficient $d_x^T d_s$. -/
theorem IsMonotoneNewtonDirection.damped_dotProduct {M : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    {x s : n → ℝ} {t : ℝ} {d : PrimalDualAnalyticNewtonDirections m n}
    (hd : IsMonotoneNewtonDirection M x s t d) (θ : ℝ) :
    (x + θ • d.primal) ⬝ᵥ (s + θ • d.slack) =
      x ⬝ᵥ s + θ * ((Fintype.card n : ℝ) * t - x ⬝ᵥ s) +
        θ ^ 2 * (d.primal ⬝ᵥ d.slack) := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hd.complementarity i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  change s ⬝ᵥ d.primal + x ⬝ᵥ d.slack = Fintype.card n * t - x ⬝ᵥ s at h
  rw [dotProduct_comm s d.primal] at h
  rw [dotProduct_add, add_dotProduct, add_dotProduct]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  nlinarith only [congrArg (θ * ·) h]

variable [Nonempty n]

omit [Fintype m] in
private theorem positivePair_gap_pos {x s : n → ℝ} (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) :
    0 < x ⬝ᵥ s :=
  Finset.sum_pos (fun i _ ↦ mul_pos (hx i) (hs i)) Finset.univ_nonempty

/-- The mixed Newton energy controls both relative displacements and the
quadratic gap term. The latter term is zero for LP. -/
theorem IsMonotoneNewtonDirection.relativeEnergy_le {M : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    {x s : n → ℝ} {d : PrimalDualAnalyticNewtonDirections m n}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) {ρ : ℝ} (hρ : 0 < ρ)
    (hd : IsMonotoneNewtonDirection M x s (symmetricPotentialTarget x s ρ) d) (α : ℝ) :
    let θ := symmetricPotentialStepSize x s ρ α
    let u : n → ℝ := fun i ↦ θ * d.primal i / x i
    let v : n → ℝ := fun i ↦ θ * d.slack i / s i
    ‖WithLp.toLp 2 u‖ ^ 2 + ‖WithLp.toLp 2 v‖ ^ 2 +
      2 * (θ ^ 2 * (d.primal ⬝ᵥ d.slack)) / primalDualAnalyticMinProduct x s ≤ α ^ 2 := by
  intro θ u v
  let z := fun i ↦ x i * s i
  let t := symmetricPotentialTarget x s ρ
  let a := primalDualAnalyticMinProduct x s
  let R := ‖WithLp.toLp 2 (symmetricPotentialResidual x s ρ)‖
  let U := ‖WithLp.toLp 2 u‖
  let V := ‖WithLp.toLp 2 v‖
  have hz (i : n) : 0 < z i := mul_pos (hx i) (hs i)
  have ha : 0 < a := primalDualAnalyticMinProduct_pos hx hs
  have hR : R ≠ 0 := norm_ne_zero_iff.mpr fun h ↦
    symmetricPotentialResidual_ne_zero hx hs hρ
      ((WithLp.toLp_injective 2) (by simpa only [WithLp.toLp_zero] using h))
  have hθ : θ * R = α * Real.sqrt a := div_mul_cancel₀ _ hR
  have hθ₂ : θ ^ 2 * R ^ 2 = α ^ 2 * a := by
    rw [← mul_pow, hθ, mul_pow, Real.sq_sqrt ha.le]
  have hr (i : n) : u i + v i = θ * (t - z i) / z i := by
    have hh := hd.complementarity i
    change θ * d.primal i / x i + θ * d.slack i / s i =
      θ * (t - x i * s i) / (x i * s i)
    field_simp [(hx i).ne', (hs i).ne']
    linear_combination θ * hh
  have hcoord (i : n) : z i * (u i ^ 2 + v i ^ 2) + 2 * θ ^ 2 * (d.primal i * d.slack i) =
      θ ^ 2 * ((t - z i) ^ 2 / z i) := by
    have hprod : z i * (u i * v i) = θ ^ 2 * (d.primal i * d.slack i) := by
      dsimp only [z, u, v]
      field_simp [(hx i).ne', (hs i).ne']
    calc
      _ = z i * (u i + v i) ^ 2 := by nlinarith only [hprod]
      _ = _ := by rw [hr]; field_simp [(hz i).ne']
  have hmin : a * (U ^ 2 + V ^ 2) ≤ ∑ i, z i * (u i ^ 2 + v i ^ 2) := by
    simp only [U, V, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (primalDualAnalyticMinProduct_le x s i)
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hcoord i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  change (∑ i, z i * (u i ^ 2 + v i ^ 2)) + 2 * θ ^ 2 * (d.primal ⬝ᵥ d.slack) =
    θ ^ 2 * (∑ i, (t - z i) ^ 2 / z i) at hsum
  have hR₂ : R ^ 2 = ∑ i, (t - z i) ^ 2 / z i :=
    InteriorPoint.scaledResidual_norm_sq t z (fun i ↦ (hz i).le)
  rw [← hR₂, hθ₂] at hsum
  have hb : a * (U ^ 2 + V ^ 2) + 2 * θ ^ 2 * (d.primal ⬝ᵥ d.slack) ≤ α ^ 2 * a := by
    linarith only [hsum, hmin]
  have he : (U ^ 2 + V ^ 2 + 2 * (θ ^ 2 * (d.primal ⬝ᵥ d.slack)) / a) * a =
      a * (U ^ 2 + V ^ 2) + 2 * θ ^ 2 * (d.primal ⬝ᵥ d.slack) := by
    field_simp [ha.ne']
  exact (le_of_mul_le_mul_right (he.trans_le hb) ha)

/-- The logarithmic linearization is the negative squared scaled residual,
regardless of the primal–slack direction dot product. -/
theorem IsMonotoneNewtonDirection.potential_linear_term {M : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    {x s : n → ℝ} {d : PrimalDualAnalyticNewtonDirections m n}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) {ρ : ℝ} (hρ : 0 < ρ)
    (hd : IsMonotoneNewtonDirection M x s (symmetricPotentialTarget x s ρ) d) (θ : ℝ) :
    let N : ℝ := Fintype.card n
    let g := x ⬝ᵥ s
    let t := symmetricPotentialTarget x s ρ
    (N + ρ) * (θ * (N * t - g) / g) -
      (∑ i, θ * d.primal i / x i) - (∑ i, θ * d.slack i / s i) =
        -(θ * ‖WithLp.toLp 2 (symmetricPotentialResidual x s ρ)‖ ^ 2 / t) := by
  let N : ℝ := Fintype.card n
  let g := x ⬝ᵥ s
  let t := symmetricPotentialTarget x s ρ
  let z : n → ℝ := fun i ↦ x i * s i
  have hg : 0 < g := positivePair_gap_pos hx hs
  have ht : 0 < t := div_pos hg (by positivity)
  have hz (i : n) : 0 < z i := mul_pos (hx i) (hs i)
  have hsum : ∑ i, (t - z i) = N * t - g := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
    rfl
  have hcoeff : (N + ρ) / g = t⁻¹ := (inv_div g (N + ρ)).symm
  have hcoord (i : n) :
      (θ / t) * (t - z i) - (θ * d.primal i / x i + θ * d.slack i / s i) =
        -(θ / t) * ((t - z i) ^ 2 / z i) := by
    have h := hd.complementarity i
    dsimp only [z]
    field_simp [(hx i).ne', (hs i).ne', ht.ne']
    linear_combination -θ * t * h
  change (N + ρ) * (θ * (N * t - g) / g) - (∑ i, θ * d.primal i / x i) -
    (∑ i, θ * d.slack i / s i) =
      -(θ * ‖WithLp.toLp 2 (InteriorPoint.scaledResidual t z)‖ ^ 2 / t)
  have hterm : (N + ρ) * (θ * (N * t - g) / g) = (θ / t) * (N * t - g) := by
    calc
      _ = θ * (((N + ρ) / g) * (N * t - g)) := by ring
      _ = _ := by rw [hcoeff]; ring
  rw [hterm, ← hsum, InteriorPoint.scaledResidual_norm_sq t z (fun i ↦ (hz i).le)]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hcoord i)
  rw [Finset.sum_sub_distrib] at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [show -(θ * (∑ i, (t - z i) ^ 2 / z i) / t) =
    -(θ / t) * (∑ i, (t - z i) ^ 2 / z i) by ring]
  linarith only [h]

/-- The damped mixed step has the potential bound of Lemma 4.11 when the target
satisfies $t\geq(1-\alpha)\min_i(x_i s_i)$. The extra quadratic gap term is
absorbed by the corresponding term in the mixed Newton energy estimate. -/
theorem IsMonotoneNewtonDirection.potential_decrease {M : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {x s : n → ℝ} {d : PrimalDualAnalyticNewtonDirections m n}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) {ρ α : ℝ}
    (hρ : 0 < ρ) (hα : 0 < α) (hα₁ : α < 1)
    (hcmp : (1 - α) * primalDualAnalyticMinProduct x s ≤ symmetricPotentialTarget x s ρ)
    (hd : IsMonotoneNewtonDirection M x s (symmetricPotentialTarget x s ρ) d) :
    let θ := symmetricPotentialStepSize x s ρ α
    let x' := x + θ • d.primal
    let s' := s + θ • d.slack
    (∀ i, 0 < x' i) ∧ (∀ i, 0 < s' i) ∧
      lpPrimalDualPotential ρ x' s' - lpPrimalDualPotential ρ x s ≤
        -α * Real.sqrt (primalDualAnalyticMinProduct x s) *
          ‖WithLp.toLp 2 (symmetricPotentialScaledGradient x s ρ)‖ +
          α ^ 2 / (2 * (1 - α)) := by
  intro θ x' s'
  let N : ℝ := Fintype.card n
  let g := x ⬝ᵥ s
  let g' := x' ⬝ᵥ s'
  let t := symmetricPotentialTarget x s ρ
  let a := primalDualAnalyticMinProduct x s
  let R := ‖WithLp.toLp 2 (symmetricPotentialResidual x s ρ)‖
  let D := θ ^ 2 * (d.primal ⬝ᵥ d.slack)
  let u := fun i ↦ θ * d.primal i / x i
  let v := fun i ↦ θ * d.slack i / s i
  let U := ‖WithLp.toLp 2 u‖
  let V := ‖WithLp.toLp 2 v‖
  have hg : 0 < g := positivePair_gap_pos hx hs
  have hβ : 0 < N + ρ := by positivity
  have ht : 0 < t := div_pos hg hβ
  have ha : 0 < a := primalDualAnalyticMinProduct_pos hx hs
  have hD : 0 ≤ D := mul_nonneg (sq_nonneg _) (monotoneNewtonDirection_dot_nonneg hM hd)
  have hE : U ^ 2 + V ^ 2 + 2 * D / a ≤ α ^ 2 := hd.relativeEnergy_le hx hs hρ α
  have hUV : U ^ 2 + V ^ 2 ≤ α ^ 2 := by
    have hnn : 0 ≤ 2 * D / a := div_nonneg (mul_nonneg two_pos.le hD) ha.le
    linarith only [hE, hnn]
  have hU : U ≤ α := (sq_le_sq₀ (norm_nonneg _) hα.le).mp
    (by linarith only [hUV, sq_nonneg V])
  have hV : V ≤ α := (sq_le_sq₀ (norm_nonneg _) hα.le).mp
    (by linarith only [hUV, sq_nonneg U])
  have hu (i : n) : |u i| ≤ α := (PiLp.norm_apply_le (WithLp.toLp 2 u) i).trans hU
  have hv (i : n) : |v i| ≤ α := (PiLp.norm_apply_le (WithLp.toLp 2 v) i).trans hV
  have huSup : ‖u‖ ≤ α := (pi_norm_le_iff_of_nonneg hα.le).2 hu
  have hvSup : ‖v‖ ≤ α := (pi_norm_le_iff_of_nonneg hα.le).2 hv
  have huPos (i : n) : 0 < 1 + u i := by linarith only [(abs_le.mp (hu i)).1, hα₁]
  have hvPos (i : n) : 0 < 1 + v i := by linarith only [(abs_le.mp (hv i)).1, hα₁]
  have hxu (i : n) : x' i = x i * (1 + u i) := by
    simp only [x', u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [(hx i).ne']
  have hsv (i : n) : s' i = s i * (1 + v i) := by
    simp only [s', v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [(hs i).ne']
  have hx' (i : n) : 0 < x' i := by rw [hxu]; exact mul_pos (hx i) (huPos i)
  have hs' (i : n) : 0 < s' i := by rw [hsv]; exact mul_pos (hs i) (hvPos i)
  have hg' : 0 < g' := positivePair_gap_pos hx' hs'
  have hgap : g' = g + θ * (N * t - g) + D := hd.damped_dotProduct θ
  have hlogGap : Real.log g' - Real.log g ≤ θ * (N * t - g) / g + D / g := by
    have h := Real.log_le_sub_one_of_pos (div_pos hg' hg)
    have he : g' / g - 1 = θ * (N * t - g) / g + D / g := by
      rw [hgap, add_div, add_div, div_self hg.ne']
      ring
    rw [Real.log_div hg'.ne' hg.ne', he] at h
    exact h
  have hlogGap' := mul_le_mul_of_nonneg_left hlogGap hβ.le
  have hlog (i : n) : Real.log (x' i * s' i) = Real.log (x i * s i) +
      (Real.log (1 + u i) + Real.log (1 + v i)) := by
    have he : x' i * s' i = (x i * s i) * ((1 + u i) * (1 + v i)) := by
      rw [hxu, hsv]
      ring
    rw [he, Real.log_mul (mul_pos (hx i) (hs i)).ne'
      (mul_pos (huPos i) (hvPos i)).ne', Real.log_mul (huPos i).ne' (hvPos i).ne']
  have hpot : lpPrimalDualPotential ρ x' s' - lpPrimalDualPotential ρ x s =
      (N + ρ) * (Real.log g' - Real.log g) -
        (∑ i, Real.log (1 + u i)) - ∑ i, Real.log (1 + v i) := by
    unfold lpPrimalDualPotential dualAnalyticPotential
    simp_rw [hlog, Finset.sum_add_distrib]
    change ((N + ρ) * Real.log g' - _) - ((N + ρ) * Real.log g - _) = _
    ring
  have hru : U ^ 2 / (2 * (1 - ‖u‖)) ≤ U ^ 2 / (2 * (1 - α)) :=
    div_le_div_of_nonneg_left (sq_nonneg U) (mul_pos two_pos (sub_pos.mpr hα₁))
      (by linarith only [huSup])
  have hrv : V ^ 2 / (2 * (1 - ‖v‖)) ≤ V ^ 2 / (2 * (1 - α)) :=
    div_le_div_of_nonneg_left (sq_nonneg V) (mul_pos two_pos (sub_pos.mpr hα₁))
      (by linarith only [hvSup])
  have hc : (1 - α) / t ≤ 1 / a :=
    (div_le_div_iff₀ ht ha).2 (by simpa only [one_mul] using hcmp)
  have hcross : (2 * (1 - α)) * (D / t) ≤ 2 * D / a := by
    calc
      _ = (2 * D) * ((1 - α) / t) := by ring
      _ ≤ (2 * D) * (1 / a) := mul_le_mul_of_nonneg_left hc (mul_nonneg two_pos.le hD)
      _ = _ := by ring
  have hden : 0 < 2 * (1 - α) := mul_pos two_pos (sub_pos.mpr hα₁)
  have hrem : D / t + U ^ 2 / (2 * (1 - α)) + V ^ 2 / (2 * (1 - α)) ≤
      α ^ 2 / (2 * (1 - α)) := by
    rw [add_assoc, ← add_div]
    apply (le_div_iff₀ hden).2
    rw [add_mul, div_mul_cancel₀ _ hden.ne']
    linarith only [hE, hcross]
  have hextra : (N + ρ) * (D / g) = D / t := by
    change (N + ρ) * (D / g) = D / (g / (N + ρ))
    rw [div_div_eq_mul_div]
    ring
  rw [mul_add, hextra] at hlogGap'
  have hlin : (N + ρ) * (θ * (N * t - g) / g) - (∑ i, u i) - (∑ i, v i) =
      -(θ * R ^ 2 / t) := hd.potential_linear_term hx hs hρ θ
  have hR : R ≠ 0 := norm_ne_zero_iff.mpr fun h ↦
    symmetricPotentialResidual_ne_zero hx hs hρ
      ((WithLp.toLp_injective 2) (by simpa only [WithLp.toLp_zero] using h))
  have hθ : θ * R = α * Real.sqrt a := div_mul_cancel₀ _ hR
  have hterm : θ * R ^ 2 / t = α * Real.sqrt a *
      ‖WithLp.toLp 2 (symmetricPotentialScaledGradient x s ρ)‖ := by
    rw [sq, ← mul_assoc, hθ, symmetricPotentialScaledGradient_norm hx hs hρ]
    ring
  rw [hterm] at hlin
  have hlu := (lemma_3_1 u (huSup.trans_lt hα₁)).1
  have hlv := (lemma_3_1 v (hvSup.trans_lt hα₁)).1
  refine ⟨hx', hs', ?_⟩
  rw [hpot]
  linarith only [hlogGap', hlu, hlv, hlin, hru, hrv, hrem]

/-- At $\rho=\sqrt n$, damping with radius $1/2$ decreases the mixed
primal–dual potential by at least $1/6$. -/
theorem IsMonotoneNewtonDirection.fixed_potential_decrease {M : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {x s : n → ℝ} {d : PrimalDualAnalyticNewtonDirections m n}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hd : IsMonotoneNewtonDirection M x s
      (symmetricPotentialTarget x s (Real.sqrt (Fintype.card n : ℝ))) d) :
    let ρ := Real.sqrt (Fintype.card n : ℝ)
    let θ := symmetricPotentialStepSize x s ρ (1 / 2)
    let x' := x + θ • d.primal
    let s' := s + θ • d.slack
    (∀ i, 0 < x' i) ∧ (∀ i, 0 < s' i) ∧
      lpPrimalDualPotential ρ x' s' ≤ lpPrimalDualPotential ρ x s - 1 / 6 := by
  intro ρ θ x' s'
  let N : ℝ := Fintype.card n
  let a := primalDualAnalyticMinProduct x s
  have hN : 1 ≤ N := by
    have hc : 1 ≤ Fintype.card n := Fintype.card_pos
    change (1 : ℝ) ≤ Fintype.card n
    exact_mod_cast hc
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (zero_lt_one.trans_le hN)
  have hρN : ρ ≤ N := by
    apply Real.sqrt_le_iff.mpr
    have hm := mul_nonneg (sub_nonneg.mpr hN) (zero_le_one.trans hN)
    exact ⟨zero_le_one.trans hN, by nlinarith only [hm]⟩
  have ha : 0 < a := primalDualAnalyticMinProduct_pos hx hs
  have haN : N * a ≤ x ⬝ᵥ s := by
    simpa only [dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N] using
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ primalDualAnalyticMinProduct_le x s i)
  have hcmp : (1 - 1 / 2) * a ≤ symmetricPotentialTarget x s ρ := by
    change (1 - 1 / 2) * a ≤ (x ⬝ᵥ s) / (N + ρ)
    apply (le_div_iff₀ (show 0 < N + ρ by positivity)).2
    have h := mul_le_mul_of_nonneg_right hρN ha.le
    nlinarith only [haN, h]
  have ⟨hx', hs', hstep⟩ := hd.potential_decrease hM hx hs hρ
    (by norm_num) (by norm_num) hcmp
  have hlin : Real.sqrt (3 / 4) ≤ Real.sqrt a *
      ‖WithLp.toLp 2 (symmetricPotentialScaledGradient x s ρ)‖ :=
    lemma_4_12 (fun i ↦ x i * s i) (fun i ↦ mul_pos (hx i) (hs i)) le_rfl
  have hroot : (5 / 6 : ℝ) ≤ Real.sqrt (3 / 4) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hbound := hroot.trans hlin
  refine ⟨hx', hs', ?_⟩
  change lpPrimalDualPotential ρ x' s' - lpPrimalDualPotential ρ x s ≤
    -(1 / 2) * Real.sqrt a * ‖WithLp.toLp 2 (symmetricPotentialScaledGradient x s ρ)‖ +
      (1 / 2) ^ 2 / (2 * (1 - 1 / 2)) at hstep
  norm_num at hstep
  linarith only [hstep, hbound]

end Ye
