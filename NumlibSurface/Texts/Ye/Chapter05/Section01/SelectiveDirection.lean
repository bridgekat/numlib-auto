/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section03.Algorithm
import NumlibSurface.Texts.Ye.Chapter05.Section01

/-!
# Ye, Section 5.1: Selectively scaled potential directions

The primal potential reduction algorithm of Section 4.3 of [ye1997interior], with the normal matrix
$AX^2A^T$ replaced by $AD^2A^T$ for a retained diagonal scale $D$. This module defines the dual
trial $(y(z), s(z))$ of Equation (5.2), computed from a cached inverse of $AD^2A^T$, the scaled
gradient $\hat p(z) = DX^{-1}p(z)$ of Equation (5.1), and the fixed primal step
$x^{k+1} = x^k - \alpha D\hat p / \|\hat p\|$, and proves that the step stays strictly feasible with
relative displacement at most $1.1\alpha$ in the current coordinates.

## Main definitions

* Equation (5.2), `Ye.selectivePotentialDualTrial`: the dual trial, affine in the lower bound $z$.
* Equation (5.1), `Ye.selectivePotentialGradient`: the selectively scaled potential gradient.
* `Ye.selectivePotentialPrimalStep`: the fixed selective primal step.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private abbrev l2 {ι : Type*} (u : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 u

/-- **Equation (5.2)** of [ye1997interior]. The dual trial uses the cached
inverse of $AD^2A^T$. Its dependence on the trial lower bound $z$ is affine. -/
noncomputable def selectivePotentialDualTrial (P : LinearProgram m n)
    (x d : n → ℝ) (K : Matrix m m ℝ) (z ρ : ℝ) : (m → ℝ) × (n → ℝ) :=
  let D := diagonal d
  let B := P.A * D * D
  let y := K *ᵥ (B *ᵥ P.c) -
    ((P.primalObjective x - z) / (Fintype.card n + ρ)) •
      (K *ᵥ (B *ᵥ fun i ↦ (x i)⁻¹))
  (y, P.c - P.Aᵀ *ᵥ y)

/-- The residual in the current primal coordinates, using the slack of
the selectively scaled dual trial. -/
noncomputable def selectivePotentialResidual (P : LinearProgram m n)
    (x d : n → ℝ) (K : Matrix m m ℝ) (z ρ : ℝ) : n → ℝ :=
  fun i ↦ ((Fintype.card n + ρ) / (P.primalObjective x - z)) *
      (x i * (selectivePotentialDualTrial P x d K z ρ).2 i) - 1

/-- **Equation (5.1)** of [ye1997interior]. Multiply the residual computed
with the selective slack by $DX^{-1}$. -/
noncomputable def selectivePotentialGradient (P : LinearProgram m n)
    (x d : n → ℝ) (K : Matrix m m ℝ) (z ρ : ℝ) : n → ℝ :=
  fun i ↦ (d i / x i) * selectivePotentialResidual P x d K z ρ i

/-- The fixed selective primal trial is computed from the cached inverse. -/
noncomputable def selectivePotentialPrimalStep (P : LinearProgram m n)
    (x d : n → ℝ) (K : Matrix m m ℝ) (z ρ α : ℝ) : n → ℝ :=
  let p := selectivePotentialGradient P x d K z ρ
  x - (α / ‖l2 p‖) • (diagonal d *ᵥ p)

omit [DecidableEq m] in
/-- The selectively scaled dual trial satisfies the affine dual equation. -/
theorem selectivePotentialDualTrial_affine (P : LinearProgram m n) (x d : n → ℝ)
    (K : Matrix m m ℝ) (z ρ : ℝ) :
    P.Aᵀ *ᵥ (selectivePotentialDualTrial P x d K z ρ).1 +
      (selectivePotentialDualTrial P x d K z ρ).2 = P.c :=
  add_sub_cancel _ _

/-- The relative radius condition is reciprocal for positive coordinates. -/
theorem retainScale_ratio_le {x d : ℝ} (hx : 0 < x) (hd : 0 < d)
    (h : InteriorPoint.retainScale (1 / 10) x d) :
    x / d ≤ 11 / 10 ∧ d / x ≤ 11 / 10 := by
  obtain ⟨hlo, hhi⟩ := h
  have hlo' : (10 / 11 : ℝ) ≤ x / d := by convert hlo using 1; norm_num
  refine ⟨by convert hhi using 1; norm_num, (div_le_iff₀ hx).mpr ?_⟩
  have h' := (le_div_iff₀ hd).mp hlo'
  linarith only [h']

/-- A coordinatewise norm comparison sums to the same Euclidean bound. -/
private theorem l2_le_of_abs_le_smul {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |u i| ≤ c * |v i|) : ‖l2 u‖ ≤ c * ‖l2 v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

omit [DecidableEq m] in
/-- The scaled trial gradient dominates the residual in the current
primal coordinates within the retained scale factor. -/
theorem selectivePotentialResidual_norm_le (P : LinearProgram m n)
    {x d : n → ℝ} (hx : ∀ i, 0 < x i) (hd : ∀ i, 0 < d i)
    (hret : ∀ i, InteriorPoint.retainScale (1 / 10) (x i) (d i))
    (K : Matrix m m ℝ) (z ρ : ℝ) :
    ‖l2 (selectivePotentialResidual P x d K z ρ)‖ ≤
      (11 / 10 : ℝ) * ‖l2 (selectivePotentialGradient P x d K z ρ)‖ := by
  apply l2_le_of_abs_le_smul (by norm_num)
  intro i
  have he : selectivePotentialResidual P x d K z ρ i =
      (x i / d i) * selectivePotentialGradient P x d K z ρ i := by
    unfold selectivePotentialGradient
    field_simp [(hx i).ne', (hd i).ne']
  rw [he, abs_mul, abs_of_nonneg (div_nonneg (hx i).le (hd i).le)]
  exact mul_le_mul_of_nonneg_right (retainScale_ratio_le (hx i) (hd i) (hret i)).1 (abs_nonneg _)

/-- The selectively scaled gradient maps to a feasible primal direction. -/
theorem selectivePotentialGradient_mulVec_eq_zero (P : LinearProgram m n)
    {x d : n → ℝ} (hx : ∀ i, 0 < x i) (K : Matrix m m ℝ) {z ρ : ℝ}
    (hK : K = (P.A * diagonal d * diagonal d * P.Aᵀ)⁻¹)
    (hG : IsUnit (P.A * diagonal d * diagonal d * P.Aᵀ).det)
    (hg : P.primalObjective x - z ≠ 0) (hβ : (Fintype.card n : ℝ) + ρ ≠ 0) :
    P.A *ᵥ (diagonal d *ᵥ selectivePotentialGradient P x d K z ρ) = 0 := by
  let D := diagonal d
  let B := P.A * D * D
  let G := B * P.Aᵀ
  let g := P.primalObjective x - z
  let β : ℝ := Fintype.card n + ρ
  let y := (selectivePotentialDualTrial P x d K z ρ).1
  let e : n → ℝ := fun i ↦ (x i)⁻¹
  have hGu : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr hG
  have hy : G *ᵥ y = B *ᵥ P.c - (g / β) • (B *ᵥ e) := by
    change G *ᵥ (K *ᵥ (B *ᵥ P.c) - (g / β) • (K *ᵥ (B *ᵥ e))) = _
    change K = G⁻¹ at hK
    rw [hK, mulVec_sub, mulVec_smul, mulVec_nonsing_inv_mulVec hGu,
      mulVec_nonsing_inv_mulVec hGu]
  have hp : selectivePotentialGradient P x d K z ρ =
      (β / g) • (D *ᵥ (P.c - P.Aᵀ *ᵥ y)) - D *ᵥ e := by
    funext i
    simp only [selectivePotentialGradient, selectivePotentialResidual, D, mulVec_diagonal,
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply, e]
    change (d i / x i) * (β / g * (x i * (P.c - P.Aᵀ *ᵥ y) i) - 1) = _
    rw [Pi.sub_apply]
    field_simp [(hx i).ne']
  have hnormal : P.A *ᵥ (D *ᵥ (D *ᵥ (P.c - P.Aᵀ *ᵥ y))) = (g / β) • (B *ᵥ e) := by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_sub, mulVec_mulVec]
    change B *ᵥ P.c - G *ᵥ y = _
    rw [hy, sub_sub_cancel]
  rw [hp, mulVec_sub, mulVec_smul, mulVec_sub, mulVec_smul, hnormal, smul_smul]
  have hone : β / g * (g / β) = 1 := by
    have hg' : g ≠ 0 := hg
    have hβ' : β ≠ 0 := hβ
    field_simp [hg', hβ']
  rw [hone, one_smul, mulVec_mulVec, mulVec_mulVec, sub_self]

/-- A normalized selective primal step remains strictly feasible and its
two relative displacements obey the prescribed scale and true-scale bounds. -/
theorem selectivePotentialPrimalStep_bounds {P : LinearProgram m n} [Nonempty n]
    {q : PrimalDualPotentialState P} {d : n → ℝ} {K : Matrix m m ℝ} {ρ α : ℝ}
    (hd : ∀ i, 0 < d i)
    (hret : ∀ i, InteriorPoint.retainScale (1 / 10) (q.x i) (d i)) (hρ : 0 ≤ ρ)
    (hα : 0 ≤ α) (hα₁ : (11 / 10 : ℝ) * α < 1)
    (hK : K = (P.A * diagonal d * diagonal d * P.Aᵀ)⁻¹)
    (hG : IsUnit (P.A * diagonal d * diagonal d * P.Aᵀ).det) :
    let z := P.dualObjective q.ys
    let u := selectivePotentialPrimalStep P q.x d K z ρ α
    u ∈ P.primalInterior ∧
      ‖l2 (fun i ↦ (u i - q.x i) / d i)‖ ≤ α ∧
      ‖l2 (fun i ↦ (u i - q.x i) / q.x i)‖ ≤ (11 / 10 : ℝ) * α := by
  intro z u
  let p := selectivePotentialGradient P q.x d K z ρ
  let r := ‖l2 p‖
  let t := α / r
  have hx : ∀ i, 0 < q.x i := q.primalInterior.2
  have hN : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  have hβ : 0 < (Fintype.card n : ℝ) + ρ := add_pos_of_pos_of_nonneg hN hρ
  have hg : 0 < P.primalObjective q.x - z := q.gap_pos
  have hk := selectivePotentialGradient_mulVec_eq_zero P hx K hK hG hg.ne' hβ.ne'
  have hAu : P.A *ᵥ u = P.b := by
    change P.A *ᵥ (q.x - t • (diagonal d *ᵥ p)) = P.b
    rw [mulVec_sub, mulVec_smul, q.primalInterior.1.1, hk, smul_zero, sub_zero]
  have he (i : n) : u i - q.x i = (-(t * p i)) * d i := by
    change (q.x - t • (diagonal d *ᵥ p)) i - q.x i = _
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal]
    ring
  have hrel (i : n) : (u i - q.x i) / d i = -t * p i := by
    rw [he, mul_div_cancel_right₀ _ (hd i).ne', neg_mul]
  have hnorm : ‖l2 (fun i ↦ (u i - q.x i) / d i)‖ ≤ α := by
    have hp' : (fun i ↦ (u i - q.x i) / d i) = (-t) • p := funext hrel
    rw [hp']
    unfold l2
    rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg hα (norm_nonneg _))]
    change α / r * r ≤ α
    by_cases hr : r = 0
    · simp [hr, hα]
    · rw [div_mul_cancel₀ _ hr]
  have htrue : ‖l2 (fun i ↦ (u i - q.x i) / q.x i)‖ ≤ (11 / 10 : ℝ) * α := by
    refine (l2_le_of_abs_le_smul (by norm_num : (0 : ℝ) ≤ 11 / 10)
      (u := fun i ↦ (u i - q.x i) / q.x i) (v := fun i ↦ (u i - q.x i) / d i)
      (fun i ↦ ?_)).trans (mul_le_mul_of_nonneg_left hnorm (by norm_num))
    have hi : (u i - q.x i) / q.x i = (d i / q.x i) * ((u i - q.x i) / d i) := by
      field_simp [(hx i).ne', (hd i).ne']
    rw [hi, abs_mul, abs_of_nonneg (div_nonneg (hd i).le (hx i).le)]
    exact mul_le_mul_of_nonneg_right (retainScale_ratio_le (hx i) (hd i) (hret i)).2 (abs_nonneg _)
  refine ⟨P.mem_primalInterior.mpr ⟨hAu, fun i ↦ ?_⟩, hnorm, htrue⟩
  have hcoord : |(u i - q.x i) / q.x i| ≤ (11 / 10 : ℝ) * α :=
    (PiLp.norm_apply_le (l2 (fun i ↦ (u i - q.x i) / q.x i)) i).trans htrue
  have hi : -(1 : ℝ) < (u i - q.x i) / q.x i :=
    (neg_lt_neg hα₁).trans_le ((abs_le.mp hcoord).1)
  have he' := (lt_div_iff₀ (hx i)).mp hi
  linarith only [he']

end Ye
