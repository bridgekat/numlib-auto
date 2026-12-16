/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.NonsingularInverse
import NumlibSurface.Texts.Ye.Chapter02.Section04
import NumlibSurface.Texts.Ye.Chapter03.Section01
import NumlibSurface.Texts.Ye.Chapter04.Section03

/-!
# Ye, Section 4.3: Primal-dual potential reduction

The fixed primal and dual trials from Section 4.3 of [ye1997interior] yield a uniform decrease in
the primal-dual potential. A large projected gradient guarantees descent for the primal trial. A
small projected gradient gives a positive dual trial with a smaller complementarity gap and a
bounded analytic potential.

## Main results

* `Ye.lpPrimalPotential_primalPotentialStep_le` bounds the change in primal potential
  along the projected trial.
* Theorem 4.9, `Ye.theorem_4_9`, guarantees a strictly feasible trial with potential decrease
  at least $51/1000$.

## Deviations from the source

* **Theorem 4.9** (reading). The weighted Gram matrix $AX^2A^T$ is assumed nonsingular, as
  the inverses in Equations (4.11) and (4.13) require. See `Ye.theorem_4_9`.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The projected potential gradient lies in the scaled kernel of the primal constraint. -/
theorem primalPotentialProjectedGradient_mulVec_eq_zero (P : LinearProgram m n)
    {x : n → ℝ} {z ρ : ℝ} (hAx : P.A *ᵥ x = P.b)
    (hG : IsUnit (P.A * diagonal x * diagonal x * P.Aᵀ).det)
    (hg : P.primalObjective x - z ≠ 0) (hβ : (Fintype.card n : ℝ) + ρ ≠ 0) :
    P.A *ᵥ (diagonal x *ᵥ primalPotentialProjectedGradient P x z ρ) = 0 := by
  let X := diagonal x
  let C := P.A * X * X
  let G := C * P.Aᵀ
  let g := P.primalObjective x - z
  let β : ℝ := Fintype.card n + ρ
  let y := (dualPotentialTrial P x z ρ).1
  let p := primalPotentialProjectedGradient P x z ρ
  let e : n → ℝ := fun _ => 1
  have hGu : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr hG
  have hy : G *ᵥ y = C *ᵥ P.c - (g / β) • P.b := by
    change G *ᵥ (G⁻¹ *ᵥ (C *ᵥ P.c) - (g / β) • (G⁻¹ *ᵥ P.b)) = _
    rw [mulVec_sub, mulVec_smul, mulVec_nonsing_inv_mulVec hGu, mulVec_nonsing_inv_mulVec hGu]
  have hp : p = (β / g) • (X *ᵥ (P.c - P.Aᵀ *ᵥ y)) - e := by
    ext i
    simp only [p, primalPotentialProjectedGradient, X, mulVec_diagonal, Pi.smul_apply,
      smul_eq_mul, Pi.sub_apply, e]
    rfl
  have he : X *ᵥ e = x := by
    ext i
    simp [X, e, mulVec_diagonal]
  have hnormal : P.A *ᵥ (X *ᵥ (X *ᵥ (P.c - P.Aᵀ *ᵥ y))) = (g / β) • P.b := by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_sub, mulVec_mulVec]
    change C *ᵥ P.c - G *ᵥ y = _
    rw [hy, sub_sub_cancel]
  change P.A *ᵥ (X *ᵥ p) = 0
  rw [hp, mulVec_sub, mulVec_smul, mulVec_sub, mulVec_smul, he, hAx, hnormal, smul_smul]
  have hone : β / g * (g / β) = 1 := by
    have hg' : g ≠ 0 := hg
    have hβ' : β ≠ 0 := hβ
    field_simp [hg', hβ']
  rw [hone, one_smul, sub_self]

/-- A scaled projected primal trial preserves strict feasibility and obeys the primal
potential bound preceding Theorem 4.9. -/
theorem lpPrimalPotential_primalPotentialStep_le {P : LinearProgram m n} [Nonempty n]
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} {ρ α : ℝ}
    (hx : x ∈ P.primalInterior) (hy : ys ∈ P.dualInterior) (hρ : 0 ≤ ρ)
    (hα : 0 ≤ α) (hα₁ : α < 1)
    (hG : IsUnit (P.A * diagonal x * diagonal x * P.Aᵀ).det)
    (hp : primalPotentialProjectedGradient P x (P.dualObjective ys) ρ ≠ 0) :
    let z := P.dualObjective ys
    let p := primalPotentialProjectedGradient P x z ρ
    let u := primalPotentialStep P x z ρ α
    u ∈ P.primalInterior ∧
      lpPrimalPotential P ρ z u - lpPrimalPotential P ρ z x ≤
        -α * ‖(WithLp.toLp 2 p : EuclideanSpace ℝ n)‖ + α ^ 2 / (2 * (1 - α)) := by
  let z := P.dualObjective ys
  let p := primalPotentialProjectedGradient P x z ρ
  let u := primalPotentialStep P x z ρ α
  let β : ℝ := Fintype.card n + ρ
  let g := P.primalObjective x - z
  let r := ‖(WithLp.toLp 2 p : EuclideanSpace ℝ n)‖
  let t := -(α / r)
  let d : n → ℝ := t • p
  let trial := dualPotentialTrial P x z ρ
  have hN : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  have hβ : 0 < β := add_pos_of_pos_of_nonneg hN hρ
  have hgap_x : g = x ⬝ᵥ ys.2 := LinearProgram.dualityGap_eq_dotProduct hx.1 hy.1
  have hg : 0 < g := by
    rw [hgap_x, dotProduct]
    exact Finset.sum_pos (fun i _ => mul_pos (hx.2 i) (hy.2 i)) Finset.univ_nonempty
  have hr : 0 < r := norm_pos_iff.mpr fun hzero =>
    hp ((WithLp.toLp_injective 2) (by simpa only [WithLp.toLp_zero] using hzero))
  have hk : P.A *ᵥ (diagonal x *ᵥ p) = 0 :=
    primalPotentialProjectedGradient_mulVec_eq_zero P hx.1.1 hG hg.ne' hβ.ne'
  have hAu : P.A *ᵥ u = P.b := by
    change P.A *ᵥ (x - (α / r) • (diagonal x *ᵥ p)) = _
    rw [mulVec_sub, mulVec_smul, hx.1.1, hk, smul_zero, sub_zero]
  have hd2 : ‖(WithLp.toLp 2 d : EuclideanSpace ℝ n)‖ = α := by
    change ‖(WithLp.toLp 2 (t • p) : EuclideanSpace ℝ n)‖ = α
    rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
    change |-(α / r)| * r = α
    rw [abs_neg, abs_of_nonneg (div_nonneg hα hr.le), div_mul_cancel₀ _ hr.ne']
  have hd (i : n) : |d i| ≤ α := hd2 ▸ PiLp.norm_apply_le (WithLp.toLp 2 d) i
  have hdinf : ‖d‖ ≤ α := (pi_norm_le_iff_of_nonneg hα).mpr hd
  have hdx (i : n) : 0 < 1 + d i := by
    have hh := (neg_le_neg (hd i)).trans (neg_abs_le (d i))
    linarith
  have hu_eq : u = x + diagonal x *ᵥ d := by
    change x - (α / r) • (diagonal x *ᵥ p) = _
    rw [show d = (-(α / r)) • p from rfl, mulVec_smul, neg_smul, sub_eq_add_neg]
  have hu_i (i : n) : u i = x i * (1 + d i) := by
    rw [hu_eq, Pi.add_apply, mulVec_diagonal]
    ring
  have hu : u ∈ P.primalInterior := by
    refine P.mem_primalInterior.mpr ⟨hAu, fun i => ?_⟩
    rw [hu_i]
    exact mul_pos (hx.2 i) (hdx i)
  let gNext := P.primalObjective u - z
  have hgap_u : gNext = u ⬝ᵥ ys.2 := LinearProgram.dualityGap_eq_dotProduct hu.1 hy.1
  have hgNext : 0 < gNext := by
    rw [hgap_u, dotProduct]
    exact Finset.sum_pos (fun i _ => mul_pos (hu.2 i) (hy.2 i)) Finset.univ_nonempty
  have hlogGap : Real.log gNext - Real.log g ≤ (gNext - g) / g := by
    have h := Real.log_le_sub_one_of_pos (div_pos hgNext hg)
    rw [Real.log_div hgNext.ne' hg.ne'] at h
    rw [sub_div, div_self hg.ne']
    exact h
  have hlogs (i : n) : Real.log (u i) = Real.log (x i) + Real.log (1 + d i) := by
    rw [hu_i, Real.log_mul (hx.2 i).ne' (hdx i).ne']
  have hdiff : gNext - g = P.c ⬝ᵥ (diagonal x *ᵥ d) := by
    change (P.c ⬝ᵥ u - z) - (P.c ⬝ᵥ x - z) = _
    rw [hu_eq, dotProduct_add]
    ring
  have horth : (P.Aᵀ *ᵥ trial.1) ⬝ᵥ (diagonal x *ᵥ d) = 0 := by
    have hker : P.A *ᵥ (diagonal x *ᵥ d) = 0 := by
      change P.A *ᵥ (diagonal x *ᵥ (t • p)) = 0
      rw [mulVec_smul, mulVec_smul, hk, smul_zero]
    rw [dotProduct_comm, dotProduct_transpose_mulVec, hker, dotProduct_zero]
  have hPair : P.c ⬝ᵥ (diagonal x *ᵥ d) = trial.2 ⬝ᵥ (diagonal x *ᵥ d) := by
    change P.c ⬝ᵥ (diagonal x *ᵥ d) =
      (P.c - P.Aᵀ *ᵥ trial.1) ⬝ᵥ (diagonal x *ᵥ d)
    rw [sub_dotProduct, horth, sub_zero]
  have hlin : β * ((gNext - g) / g) - ∑ i, d i = p ⬝ᵥ d := by
    rw [hdiff, hPair]
    have he : β * ((trial.2 ⬝ᵥ (diagonal x *ᵥ d)) / g) =
      β / g * (trial.2 ⬝ᵥ (diagonal x *ᵥ d)) := by ring
    rw [he]
    simp only [dotProduct, mulVec_diagonal]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change β / g * (trial.2 i * (x i * d i)) - d i =
      (β / g * (x i * trial.2 i) - 1) * d i
    ring
  have hdesc : p ⬝ᵥ d = -α * r := by
    change p ⬝ᵥ (t • p) = _
    rw [dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq]
    change -(α / r) * r ^ 2 = _
    have he : α / r * r = α := div_mul_cancel₀ _ hr.ne'
    rw [sq, ← mul_assoc, neg_mul, he]
  have hlog := (lemma_3_1 d (hdinf.trans_lt hα₁)).1
  rw [hd2] at hlog
  have hrem : α ^ 2 / (2 * (1 - ‖d‖)) ≤ α ^ 2 / (2 * (1 - α)) :=
    div_le_div_of_nonneg_left (sq_nonneg α) (mul_pos (by norm_num) (sub_pos.mpr hα₁))
      (by linarith only [hdinf])
  have hlogGap' := mul_le_mul_of_nonneg_left hlogGap hβ.le
  refine ⟨hu, ?_⟩
  change (β * Real.log gNext - (∑ i, Real.log (u i))) -
    (β * Real.log g - (∑ i, Real.log (x i))) ≤ _
  simp_rw [hlogs, Finset.sum_add_distrib]
  rw [mul_sub] at hlogGap'
  linarith only [hlogGap', hlog, hrem, hlin, hdesc]


omit [DecidableEq m] [DecidableEq n] in
/-- On a strictly feasible pair the LP primal-dual potential is the primal potential at
the dual objective value minus the sum of logarithms of the fixed dual slacks. -/
theorem lpPrimalDualPotential_eq_lpPrimalPotential_sub {P : LinearProgram m n}
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (ρ : ℝ)
    (hx : x ∈ P.primalInterior) (hy : ys ∈ P.dualInterior) :
    lpPrimalDualPotential ρ x ys.2 =
      lpPrimalPotential P ρ (P.dualObjective ys) x - dualAnalyticPotential ys.2 := by
  have hgap : P.primalObjective x - P.dualObjective ys = x ⬝ᵥ ys.2 :=
    LinearProgram.dualityGap_eq_dotProduct hx.1 hy.1
  have hlogs (i : n) : Real.log (x i * ys.2 i) = Real.log (x i) + Real.log (ys.2 i) :=
    Real.log_mul (hx.2 i).ne' (hy.2 i).ne'
  simp only [lpPrimalDualPotential, lpPrimalPotential, hgap, dualAnalyticPotential, hlogs,
    Finset.sum_add_distrib]
  ring

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- An approximate center has an analytic potential at most the center value plus the
quadratic logarithm error determined by its relative Euclidean complementarity residual. -/
theorem analyticPrimalDualPotential_le_of_centerProximity [Nonempty n]
    {x s : n → ℝ} {η : ℝ} (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hη : 0 ≤ η) (hη₁ : η < 1)
    (hclose :
      let μ := (x ⬝ᵥ s) / (Fintype.card n : ℝ)
      ‖(WithLp.toLp 2 (fun i => x i * s i - μ) : EuclideanSpace ℝ n)‖ ≤ η * μ) :
    analyticPrimalDualPotential x s ≤
      (Fintype.card n : ℝ) * Real.log (Fintype.card n) + η ^ 2 / (2 * (1 - η)) := by
  let N : ℝ := Fintype.card n
  let g := x ⬝ᵥ s
  let μ := g / N
  let w : n → ℝ := fun i => x i * s i - μ
  let d : n → ℝ := μ⁻¹ • w
  have hN : 0 < N := by
    change 0 < (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hg : 0 < g := Finset.sum_pos (fun i _ => mul_pos (hx i) (hs i)) Finset.univ_nonempty
  have hμ : 0 < μ := div_pos hg hN
  have hμN : N * μ = g := mul_div_cancel₀ _ hN.ne'
  have hsum : (∑ i, d i) = 0 := by
    simp only [d, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, w,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    change μ⁻¹ * (g - N * μ) = 0
    rw [hμN, sub_self, mul_zero]
  have hnorm : ‖(WithLp.toLp 2 d : EuclideanSpace ℝ n)‖ ≤ η := by
    change ‖(WithLp.toLp 2 (μ⁻¹ • w) : EuclideanSpace ℝ n)‖ ≤ η
    rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ)]
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hμ]
    exact hclose
  have hsup : ‖d‖ ≤ η := (pi_norm_le_iff_of_nonneg hη).mpr fun i =>
    (PiLp.norm_apply_le (WithLp.toLp 2 d) i).trans hnorm
  have hnormsq : ‖(WithLp.toLp 2 d : EuclideanSpace ℝ n)‖ ^ 2 ≤ η ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hη).mpr hnorm
  have hrem : ‖(WithLp.toLp 2 d : EuclideanSpace ℝ n)‖ ^ 2 / (2 * (1 - ‖d‖)) ≤
      η ^ 2 / (2 * (1 - η)) := by
    calc
      _ ≤ η ^ 2 / (2 * (1 - ‖d‖)) :=
        div_le_div_of_nonneg_right hnormsq
          (mul_nonneg (by norm_num) (sub_nonneg.mpr (hsup.trans hη₁.le)))
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg η)
        (mul_pos (by norm_num) (sub_pos.mpr hη₁)) (by linarith only [hsup])
  have hlog := (lemma_3_1 d (hsup.trans_lt hη₁)).1
  rw [hsum, zero_sub] at hlog
  have hcoord (i : n) : x i * s i = μ * (1 + d i) := by
    change x i * s i = μ * (1 + μ⁻¹ * (x i * s i - μ))
    field_simp [hμ.ne']
    ring
  have hdi (i : n) : 0 < 1 + d i := by
    have hp := mul_pos (hx i) (hs i)
    rw [hcoord] at hp
    exact pos_of_mul_pos_right hp hμ.le
  have hlogs (i : n) : Real.log (x i * s i) = Real.log μ + Real.log (1 + d i) := by
    have he := congrArg Real.log (hcoord i)
    rwa [Real.log_mul hμ.ne' (hdi i).ne'] at he
  change N * Real.log g - (∑ i, Real.log (x i * s i)) ≤ _
  rw [← hμN, Real.log_mul hN.ne' hμ.ne']
  simp_rw [hlogs, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    show (Fintype.card n : ℝ) = N from rfl]
  rw [mul_add]
  linarith only [hlog, hrem]

/-- **Theorem 4.9** of [ye1997interior]. At a strictly feasible pair, the fixed primal
trial with fraction $3/10$ or the dual trial at the current dual objective value
preserves strict feasibility and decreases the primal-dual potential by a uniform
constant greater than $1/20$.

**Reading.** The theorem assumes that the weighted Gram matrix $AX^2A^T$ is nonsingular. The
source uses its inverse in the trial formulas (4.11) and (4.13) without stating the
assumption; it holds when $A$ has full row rank. -/
theorem theorem_4_9 [Nonempty n] :
    ∃ δ : ℝ, 1 / 20 < δ ∧
      ∀ (P : LinearProgram m n) (x : n → ℝ) (ys : (m → ℝ) × (n → ℝ)),
        x ∈ P.primalInterior → ys ∈ P.dualInterior →
        IsUnit (P.A * diagonal x * diagonal x * P.Aᵀ).det →
        let ρ := Real.sqrt (Fintype.card n : ℝ)
        let z := P.dualObjective ys
        let u := primalPotentialStep P x z ρ (3 / 10)
        let trial := dualPotentialTrial P x z ρ
        (u ∈ P.primalInterior ∧
          lpPrimalDualPotential ρ u ys.2 ≤ lpPrimalDualPotential ρ x ys.2 - δ) ∨
        (trial ∈ P.dualInterior ∧
          lpPrimalDualPotential ρ x trial.2 ≤ lpPrimalDualPotential ρ x ys.2 - δ) := by
  refine ⟨51 / 1000, by norm_num, ?_⟩
  intro P x ys hx hy hG
  let N : ℝ := Fintype.card n
  let ρ := Real.sqrt N
  let η : ℝ := 43 / 100
  let α : ℝ := 3 / 10
  let z := P.dualObjective ys
  let p := primalPotentialProjectedGradient P x z ρ
  let r := ‖(WithLp.toLp 2 p : EuclideanSpace ℝ n)‖
  let u := primalPotentialStep P x z ρ α
  let trial := dualPotentialTrial P x z ρ
  let aBound := min (η * Real.sqrt (N / (N + η ^ 2))) (1 - η)
  have hN₁ : 1 ≤ N := by
    change (1 : ℝ) ≤ (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hN
  have hη : 0 ≤ η := by norm_num [η]
  have hη₁ : η < 1 := by norm_num [η]
  by_cases hsmall : r < aBound
  · right
    obtain ⟨hs, hclose, hred⟩ := lemma_4_8 hx hy hsmall
    have htrial : trial ∈ P.dualInterior :=
      P.mem_dualInterior.mpr ⟨add_sub_cancel _ _, hs⟩
    refine ⟨htrial, ?_⟩
    let g := x ⬝ᵥ trial.2
    let g₀ := x ⬝ᵥ ys.2
    let μ := g / N
    let μ₀ := g₀ / N
    have hg : 0 < g := Finset.sum_pos (fun i _ => mul_pos (hx.2 i) (hs i)) Finset.univ_nonempty
    have hg₀ : 0 < g₀ := Finset.sum_pos (fun i _ => mul_pos (hx.2 i) (hy.2 i)) Finset.univ_nonempty
    have hup := analyticPrimalDualPotential_le_of_centerProximity hx.2 hs hη hη₁ hclose.le
    have hlo := (analyticPrimalDualPotential_min hx.2 hy.2).1
    have hred' : g / g₀ ≤ 1 - η / (2 * ρ) := by
      have hμ₀ : 0 < μ₀ := div_pos hg₀ hN
      have hb : μ / μ₀ < 1 - η / (2 * ρ) := (div_lt_iff₀ hμ₀).mpr hred
      have he : μ / μ₀ = g / g₀ := by
        change (g / N) / (g₀ / N) = g / g₀
        field_simp [hN.ne', hg₀.ne']
      exact (he ▸ hb).le
    have hlog : Real.log g - Real.log g₀ ≤ -η / (2 * ρ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hg hg₀)
      rw [Real.log_div hg.ne' hg₀.ne'] at h
      rw [neg_div]
      linarith only [h, hred']
    have hprod := mul_le_mul_of_nonneg_left hlog hρ.le
    have hcancel : ρ * (-η / (2 * ρ)) = -(η / 2) := by
      field_simp [hρ.ne']
    rw [mul_sub, hcancel] at hprod
    rw [lpPrimalDualPotential_eq, lpPrimalDualPotential_eq]
    change analyticPrimalDualPotential x trial.2 + ρ * Real.log g ≤
      analyticPrimalDualPotential x ys.2 + ρ * Real.log g₀ - 51 / 1000
    have hnum : -(η / 2) + η ^ 2 / (2 * (1 - η)) ≤ -(51 / 1000 : ℝ) := by norm_num [η]
    linarith only [hup, hlo, hprod, hnum]
  · left
    have hbound : (387 / 1000 : ℝ) ≤ aBound := by
      apply le_min
      · have hfrac : (9 / 10 : ℝ) ^ 2 ≤ N / (N + η ^ 2) :=
          (le_div_iff₀ (add_pos_of_pos_of_nonneg hN (sq_nonneg η))).mpr (by
            norm_num [η]
            nlinarith only [hN₁])
        have hroot : (9 / 10 : ℝ) ≤ Real.sqrt (N / (N + η ^ 2)) :=
          Real.le_sqrt_of_sq_le hfrac
        simpa only [η, show (43 / 100 : ℝ) * (9 / 10) = 387 / 1000 by norm_num] using
          (mul_le_mul_of_nonneg_left hroot hη)
      · norm_num [η]
    have hlarge : (387 / 1000 : ℝ) ≤ r := hbound.trans (le_of_not_gt hsmall)
    have hp : p ≠ 0 := by
      intro he
      have hr0 : r = 0 := by simp only [r, he, WithLp.toLp_zero, norm_zero]
      linarith only [hlarge, hr0]
    obtain ⟨hu, hdecrease⟩ := lpPrimalPotential_primalPotentialStep_le hx hy hρ.le
      (show 0 ≤ α by norm_num [α]) (show α < 1 by norm_num [α]) hG hp
    refine ⟨hu, ?_⟩
    rw [lpPrimalDualPotential_eq_lpPrimalPotential_sub ρ hu hy,
      lpPrimalDualPotential_eq_lpPrimalPotential_sub ρ hx hy]
    have hend : -α * r + α ^ 2 / (2 * (1 - α)) ≤ -(51 / 1000 : ℝ) := by
      norm_num [α]
      linarith only [hlarge]
    have htotal := hdecrease.trans hend
    linarith only [htotal]

end Ye
