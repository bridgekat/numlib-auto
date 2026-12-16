/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section04.Projection

/-!
# Ye, Section 5.4: The Newton step from the normal equations

The Newton direction of Algorithm 5.2 of [ye1997interior] computed from the scaled normal equations:
with independent rows of $A$ and a positive iterate it solves the Newton equations with the original
affine residuals.

## Main definitions

* `Ye.infeasibleNewtonDirection`: the Newton direction.

## Main results

* `Ye.infeasibleNewtonDirection_system`: the direction solves the Newton equations.
-/

open Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- The balanced coordinate multiplied or divided by the positive Newton
scale gives the corresponding original coordinate. -/
theorem infeasibleNewtonScale_mul_div (q : InfeasibleInteriorState m n) (j : n)
    (hx : 0 < q.x j) (hs : 0 < q.s j) :
    let v := Real.sqrt (q.x j * q.s j)
    v * infeasibleNewtonScale q j = q.x j ∧ v / infeasibleNewtonScale q j = q.s j := by
  let v := Real.sqrt (q.x j * q.s j)
  let a := infeasibleNewtonScale q j
  have hv : 0 < v := Real.sqrt_pos.mpr (mul_pos hx hs)
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hx hs)
  have hex : v * a = q.x j := by
    change Real.sqrt (q.x j * q.s j) * Real.sqrt (q.x j / q.s j) = q.x j
    rw [← Real.sqrt_mul (mul_nonneg hx.le hs.le)]
    rw [show q.x j * q.s j * (q.x j / q.s j) = q.x j ^ 2 by field_simp [hs.ne']]
    exact Real.sqrt_sq hx.le
  have hv₂ : v * v = q.x j * q.s j := Real.mul_self_sqrt (mul_nonneg hx.le hs.le)
  refine ⟨hex, (div_eq_iff ha.ne').mpr ?_⟩
  apply mul_left_cancel₀ hv.ne'
  rw [hv₂, mul_left_comm v, hex, mul_comm]

/-- The direction of Algorithm 5.2 computed from the scaled normal
equations. The original affine residuals determine its right-hand sides. -/
noncomputable def infeasibleNewtonDirection (P : LinearProgram m n)
    (q : InfeasibleInteriorState m n) (γ : ℝ) : (n → ℝ) × ((m → ℝ) × (n → ℝ)) :=
  let D := infeasibleNewtonDiagonal q
  let B := P.A * D
  let r := infeasibleNewtonScaledResidual q γ
  let u := P.b - P.A *ᵥ q.x
  let v := D *ᵥ (P.c - (P.Aᵀ *ᵥ q.y + q.s))
  let dy := (B * Bᵀ)⁻¹ *ᵥ (u + B *ᵥ (r + v))
  let shat := v - Bᵀ *ᵥ dy
  (D *ᵥ (-r - shat), (dy, fun j ↦ shat j / infeasibleNewtonScale q j))

/-- Independent constraint rows and positive coordinates give an explicit
solution of the unscaled Newton equations. -/
theorem infeasibleNewtonDirection_system (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    (q : InfeasibleInteriorState m n) (hx : ∀ j, 0 < q.x j) (hs : ∀ j, 0 < q.s j) (γ : ℝ) :
    infeasibleInteriorNewtonSystem P q γ (infeasibleNewtonDirection P q γ) := by
  let D := infeasibleNewtonDiagonal q
  let B := P.A * D
  let r := infeasibleNewtonScaledResidual q γ
  let u := P.b - P.A *ᵥ q.x
  let v := D *ᵥ (P.c - (P.Aᵀ *ᵥ q.y + q.s))
  let dy := (B * Bᵀ)⁻¹ *ᵥ (u + B *ᵥ (r + v))
  let shat := v - Bᵀ *ᵥ dy
  let xhat := -r - shat
  let ds (j : n) := shat j / infeasibleNewtonScale q j
  have hG : IsUnit (B * Bᵀ) := infeasibleNewtonScaledGram_isUnit P hA q hx hs
  have ha (j : n) : 0 < infeasibleNewtonScale q j :=
    Real.sqrt_pos.mpr (div_pos (hx j) (hs j))
  have hD : D = diagonal (infeasibleNewtonScale q) := rfl
  have hDds : D *ᵥ ds = shat := by
    ext j
    rw [hD, mulVec_diagonal]
    exact mul_div_cancel₀ _ (ha j).ne'
  have hnormal : (B * Bᵀ) *ᵥ dy = u + B *ᵥ (r + v) := by
    unfold dy
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hG), one_mulVec]
  have hB : B *ᵥ xhat = u := by
    unfold xhat shat
    rw [mulVec_sub, mulVec_neg, mulVec_sub]
    change -(B *ᵥ r) - (B *ᵥ v - B *ᵥ (Bᵀ *ᵥ dy)) = u
    have he : B *ᵥ (Bᵀ *ᵥ dy) = u + B *ᵥ r + B *ᵥ v := by
      calc
        _ = (B * Bᵀ) *ᵥ dy := mulVec_mulVec _ _ _
        _ = _ := by rw [hnormal, mulVec_add, add_assoc]
    rw [he]
    abel
  have hS : Bᵀ *ᵥ dy + shat = v := by
    unfold shat
    abel
  refine ⟨?_, ?_, ?_⟩
  · change P.A *ᵥ (D *ᵥ xhat) = u
    rw [mulVec_mulVec]
    exact hB
  · change P.Aᵀ *ᵥ dy + ds = _
    have hS' : D *ᵥ (P.Aᵀ *ᵥ dy + ds) = v := by
      rw [mulVec_add, hDds, mulVec_mulVec, ← show Bᵀ = D * P.Aᵀ by
        rw [show B = P.A * D by rfl, transpose_mul, show Dᵀ = D from diagonal_transpose _]]
      exact hS
    apply funext
    intro j
    have he := congrFun hS' j
    unfold v at he
    rw [hD, mulVec_diagonal, mulVec_diagonal] at he
    exact mul_left_cancel₀ (ha j).ne' he
  · intro j
    let V := Real.sqrt (q.x j * q.s j)
    let a := infeasibleNewtonScale q j
    obtain ⟨hx', hs'⟩ := infeasibleNewtonScale_mul_div q j (hx j) (hs j)
    have hV : 0 < V := Real.sqrt_pos.mpr (mul_pos (hx j) (hs j))
    change q.x j * (shat j / a) + q.s j * ((D *ᵥ xhat) j) = _
    rw [hD, mulVec_diagonal]
    conv_lhs =>
      rw [show q.s j = V / a from hs'.symm, show q.x j = V * a from hx'.symm]
    change (V * a) * (shat j / a) + (V / a) * (a * xhat j) = _
    calc
      _ = V * (shat j + xhat j) := by field_simp [show a ≠ 0 from (ha j).ne']
      _ = -(V * r j) := by
        have he : shat j + xhat j = -(r j) := by
          change shat j + (-r j - shat j) = -(r j)
          ring
        rw [he, mul_neg]
      _ = _ := by
        change -(V * ((q.x j * q.s j - γ * ((q.x ⬝ᵥ q.s) / Fintype.card n)) / V)) = _
        rw [mul_div_cancel₀ _ hV.ne', neg_sub]

end Ye
