/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section04.Iteration
import Mathlib.LinearAlgebra.Matrix.PosDef
import Numlib.LinearAlgebra.Matrix.LeastSquares.Weighted
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Ye, Section 5.4: Lemma 5.16

Lemma 5.16 of [ye1997interior] expresses the Newton direction of Algorithm 5.2 through the scaling
$D = X^{1/2}S^{-1/2}$ and the projection $P = DA^T(AD^2A^T)^{-1}AD$: $D^{-1}d_x$, $d_y$ and $Dd_s$
are combinations of $\theta$ times the scaled differences between the start and an affine reference
point $(u^0, v^0, w^0)$, and of the scaled centering residual.

## Main definitions

* `Ye.infeasibleNewtonRowProjection`: the projection onto the row space of a scaled matrix.
* `Ye.infeasibleNewtonScale`: the diagonal scale $D$.

## Main results

* Lemma 5.16, `Ye.lemma_5_16`: the projected direction formulas.

## Deviations from the source

* **Lemma 5.16** (generalization). The formulas hold for every affine reference point, not only the
  minimizer of (5.17). See `Ye.lemma_5_16`.
-/

namespace Ye

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Orthogonal projection onto the row space of a scaled constraint matrix. -/
noncomputable def infeasibleNewtonRowProjection (B : Matrix m n ℝ) : Matrix n n ℝ :=
  Bᵀ * (B * Bᵀ)⁻¹ * B

/-- The scaled linear equations of the infeasible Newton direction give the
multiplier and projected primal and slack formulas of Lemma 5.16. -/
theorem infeasibleNewton_projection_of_scaled_equations (B : Matrix m n ℝ)
    (hB : IsUnit (B * Bᵀ)) (θ : ℝ) (rX rS r dx ds : n → ℝ) (rY dy : m → ℝ)
    (hX : B *ᵥ dx = -(θ • (B *ᵥ rX)))
    (hS : Bᵀ *ᵥ dy + ds = -(θ • (Bᵀ *ᵥ rY + rS)))
    (hR : dx + ds = -r) :
    let K := infeasibleNewtonRowProjection B
    let G := B * Bᵀ
    dx = -(θ • (K *ᵥ rX)) + θ • ((1 - K) *ᵥ rS) - (1 - K) *ᵥ r ∧
      dy = -(θ • rY) - G⁻¹ *ᵥ (B *ᵥ (θ • rX + θ • rS - r)) ∧
      ds = θ • (K *ᵥ rX) - θ • ((1 - K) *ᵥ rS) - K *ᵥ r := by
  let G := B * Bᵀ
  let K := infeasibleNewtonRowProjection B
  let v := θ • rX + θ • rS - r
  have hS' : ds = -(Bᵀ *ᵥ (dy + θ • rY)) - θ • rS := by
    have he := (eq_sub_iff_add_eq).mpr (add_comm ds _ ▸ hS)
    rw [he, mulVec_add, mulVec_smul, smul_add]
    abel
  have hX' : dx = Bᵀ *ᵥ (dy + θ • rY) + θ • rS - r := by
    rw [hS'] at hR
    rw [eq_sub_of_add_eq hR]
    abel
  have hnormal : G *ᵥ (dy + θ • rY) = -(B *ᵥ v) := by
    rw [hX', mulVec_sub, mulVec_add, mulVec_mulVec, mulVec_smul] at hX
    change (B * Bᵀ) *ᵥ (dy + θ • rY) = -(B *ᵥ v)
    calc
      _ = ((B * Bᵀ) *ᵥ (dy + θ • rY) + θ • (B *ᵥ rS) - B *ᵥ r) -
          θ • (B *ᵥ rS) + B *ᵥ r := by abel
      _ = -(θ • (B *ᵥ rX)) - θ • (B *ᵥ rS) + B *ᵥ r :=
        congrArg (fun z ↦ z - θ • (B *ᵥ rS) + B *ᵥ r) hX
      _ = _ := by simp only [v, mulVec_sub, mulVec_add, mulVec_smul]; abel
  have hdy : dy + θ • rY = -(G⁻¹ *ᵥ (B *ᵥ v)) := by
    apply (mulVec_injective_iff_isUnit.mpr hB)
    rw [hnormal, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hB),
      one_mulVec]
  have hDy : dy = -(θ • rY) - G⁻¹ *ᵥ (B *ᵥ v) := by
    rw [eq_sub_of_add_eq hdy]
    abel
  have hproject : Bᵀ *ᵥ (dy + θ • rY) = -(K *ᵥ v) := by
    rw [hdy, mulVec_neg, mulVec_mulVec, mulVec_mulVec]
    rfl
  have hKv : K *ᵥ v = θ • (K *ᵥ rX) + θ • (K *ᵥ rS) - K *ᵥ r := by
    unfold v
    rw [mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul]
  refine ⟨?_, hDy, ?_⟩
  · change dx = -(θ • (K *ᵥ rX)) + θ • ((1 - K) *ᵥ rS) - (1 - K) *ᵥ r
    rw [hX', hproject, hKv, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, smul_sub]
    abel
  · change ds = θ • (K *ᵥ rX) - θ • ((1 - K) *ᵥ rS) - K *ᵥ r
    rw [hS', hproject, neg_neg, hKv, sub_mulVec, one_mulVec, smul_sub]
    abel


/-- The positive diagonal Newton scale in §5.4. -/
noncomputable def infeasibleNewtonScale (q : InfeasibleInteriorState m n) (j : n) : ℝ :=
  Real.sqrt (q.x j / q.s j)

/-- The diagonal scaling of the infeasible Newton system. -/
noncomputable def infeasibleNewtonDiagonal (q : InfeasibleInteriorState m n) : Matrix n n ℝ :=
  diagonal (infeasibleNewtonScale q)

/-- The residual of the complementarity equation in balanced coordinates. -/
noncomputable def infeasibleNewtonScaledResidual (q : InfeasibleInteriorState m n)
    (γ : ℝ) (j : n) : ℝ :=
  (q.x j * q.s j - γ * ((q.x ⬝ᵥ q.s) / Fintype.card n)) / Real.sqrt (q.x j * q.s j)

/-- **Lemma 5.16** of [ye1997interior], the projected direction formulas.
The reference pair satisfies the original affine equations. The original
constraint matrix scaled by the positive Newton diagonal has an invertible
Gram matrix when the constraint rows are independent.

**Generalization.** The source takes $(u^0, v^0, w^0)$ to be the minimizer of (5.17). The
formulas hold for every solution of $Au = b$, $A^Tv + w = c$, and the iterate need only
satisfy the residual relations (5.18) with a common factor $\theta$. -/
theorem lemma_5_16 (P : LinearProgram m n) (q q₀ : InfeasibleInteriorState m n)
    (hqx : ∀ j, 0 < q.x j) (hqs : ∀ j, 0 < q.s j)
    {xRef : n → ℝ} {ysRef : (m → ℝ) × (n → ℝ)}
    (hxRef : P.A *ᵥ xRef = P.b) (hyRef : P.Aᵀ *ᵥ ysRef.1 + ysRef.2 = P.c)
    (hxray : P.A *ᵥ q.x - P.b = q.theta • (P.A *ᵥ q₀.x - P.b))
    (hyray : P.Aᵀ *ᵥ q.y + q.s - P.c =
      q.theta • (P.Aᵀ *ᵥ q₀.y + q₀.s - P.c))
    {γ : ℝ} {d : (n → ℝ) × ((m → ℝ) × (n → ℝ))}
    (hd : infeasibleInteriorNewtonSystem P q γ d)
    (hG : IsUnit ((P.A * infeasibleNewtonDiagonal q) * (P.A * infeasibleNewtonDiagonal q)ᵀ)) :
    let D := infeasibleNewtonDiagonal q
    let B := P.A * D
    let G := B * Bᵀ
    let K := infeasibleNewtonRowProjection B
    let r := infeasibleNewtonScaledResidual q γ
    let rX (j : n) := (q₀.x j - xRef j) / infeasibleNewtonScale q j
    let rY := q₀.y - ysRef.1
    let rS := D *ᵥ (q₀.s - ysRef.2)
    (fun j ↦ d.1 j / infeasibleNewtonScale q j) =
      -(q.theta • (K *ᵥ rX)) + q.theta • ((1 - K) *ᵥ rS) - (1 - K) *ᵥ r ∧
    d.2.1 = -(q.theta • rY) - G⁻¹ *ᵥ (B *ᵥ (q.theta • rX + q.theta • rS - r)) ∧
    D *ᵥ d.2.2 = q.theta • (K *ᵥ rX) - q.theta • ((1 - K) *ᵥ rS) - K *ᵥ r := by
  let D := infeasibleNewtonDiagonal q
  let B := P.A * D
  let xHat (j : n) := d.1 j / infeasibleNewtonScale q j
  let rX (j : n) := (q₀.x j - xRef j) / infeasibleNewtonScale q j
  let rY := q₀.y - ysRef.1
  let rS := D *ᵥ (q₀.s - ysRef.2)
  let r := infeasibleNewtonScaledResidual q γ
  have hscale (j : n) : 0 < infeasibleNewtonScale q j :=
    Real.sqrt_pos.mpr (div_pos (hqx j) (hqs j))
  have hD (u : n → ℝ) : D *ᵥ (fun j ↦ u j / infeasibleNewtonScale q j) = u := by
    ext j
    rw [show D = diagonal (infeasibleNewtonScale q) by rfl, mulVec_diagonal]
    exact mul_div_cancel₀ _ (hscale j).ne'
  have hD₁ : D *ᵥ xHat = d.1 := hD d.1
  have hD₂ : D *ᵥ rX = q₀.x - xRef := hD (q₀.x - xRef)
  have hX : B *ᵥ xHat = -(q.theta • (B *ᵥ rX)) := by
    unfold B
    rw [← mulVec_mulVec, ← mulVec_mulVec, hD₁, hD₂, hd.1, mulVec_sub, hxRef, ← hxray, neg_sub]
  have he : P.Aᵀ *ᵥ d.2.1 + d.2.2 =
      -(q.theta • (P.Aᵀ *ᵥ rY + (q₀.s - ysRef.2))) := by
    unfold rY
    rw [hd.2.1, mulVec_sub, sub_add_sub_comm, hyRef, ← hyray, neg_sub]
  have hS : Bᵀ *ᵥ d.2.1 + D *ᵥ d.2.2 = -(q.theta • (Bᵀ *ᵥ rY + rS)) := by
    have he' := congrArg (D *ᵥ ·) he
    simp only [mulVec_add, mulVec_neg, mulVec_smul, mulVec_mulVec] at he'
    simpa only [B, transpose_mul, show Dᵀ = D from diagonal_transpose _] using he'
  have hR : xHat + D *ᵥ d.2.2 = -r := by
    ext j
    let v := Real.sqrt (q.x j * q.s j)
    let a := infeasibleNewtonScale q j
    have hv : 0 < v := Real.sqrt_pos.mpr (mul_pos (hqx j) (hqs j))
    have ha : 0 < a := hscale j
    have hex : v * a = q.x j := by
      change Real.sqrt (q.x j * q.s j) * Real.sqrt (q.x j / q.s j) = q.x j
      rw [← Real.sqrt_mul (mul_nonneg (hqx j).le (hqs j).le)]
      rw [show q.x j * q.s j * (q.x j / q.s j) = q.x j ^ 2 by
        field_simp [(hqs j).ne']]
      exact Real.sqrt_sq (hqx j).le
    have hv₂ : v * v = q.x j * q.s j :=
      Real.mul_self_sqrt (mul_nonneg (hqx j).le (hqs j).le)
    have hes : v / a = q.s j := by
      apply (div_eq_iff ha.ne').mpr
      apply mul_left_cancel₀ hv.ne'
      rw [hv₂, mul_left_comm v, hex, mul_comm]
    rw [show D = diagonal (infeasibleNewtonScale q) by rfl]
    change d.1 j / a + _ = -((q.x j * q.s j - γ * ((q.x ⬝ᵥ q.s) / Fintype.card n)) / v)
    rw [mulVec_diagonal]
    apply mul_left_cancel₀ hv.ne'
    rw [mul_add, mul_neg, mul_div_cancel₀ _ hv.ne',
      show v * (d.1 j / a) = (v / a) * d.1 j by ring,
      hes, ← mul_assoc, hex]
    linear_combination hd.2.2 j
  exact infeasibleNewton_projection_of_scaled_equations B hG q.theta rX rS r xHat
    (D *ᵥ d.2.2) rY d.2.1 hX hS hR


/-- Positive primal and slack coordinates preserve the Gram invertibility
required by Lemma 5.16 when the original constraint rows are independent. -/
theorem infeasibleNewtonScaledGram_isUnit (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    (q : InfeasibleInteriorState m n) (hx : ∀ j, 0 < q.x j) (hs : ∀ j, 0 < q.s j) :
    IsUnit ((P.A * infeasibleNewtonDiagonal q) * (P.A * infeasibleNewtonDiagonal q)ᵀ) := by
  let d := infeasibleNewtonScale q
  let D := infeasibleNewtonDiagonal q
  have hd (j : n) : 0 < d j := Real.sqrt_pos.mpr (div_pos (hx j) (hs j))
  have hA' : LinearIndependent ℝ P.Aᵀᵀ := by simpa only [transpose_transpose] using hA
  have hpd := Matrix.posDef_conjTranspose_mul_diagonal_mul hA'
    (fun j ↦ pow_pos (hd j) 2)
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at hpd
  have hD : diagonal (fun j ↦ d j ^ 2) = D * D := by
    change diagonal (fun j ↦ d j ^ 2) = diagonal d * diagonal d
    simp only [diagonal_mul_diagonal, pow_two]
  have he : P.A * diagonal (fun j ↦ d j ^ 2) * P.Aᵀ = (P.A * D) * (P.A * D)ᵀ := by
    rw [hD, transpose_mul, show Dᵀ = D from diagonal_transpose _,
      ← Matrix.mul_assoc P.A, Matrix.mul_assoc (P.A * D)]
  rw [← he]
  exact hpd.isUnit

end Ye
