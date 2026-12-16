/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03

/-!
# Ye, Section 10.4: Homogeneous and self-dual method

This module formalizes the linear algebra of a Newton step of the homogeneous self-dual algorithm in
Section 10.4 of [ye1997interior]. Eliminating the slack increments and the artificial increment
leaves three equations in the primal, dual and homogenizing directions. Their bordered matrix is
solved by two solves with the same primal–dual block followed by a scalar substitution, and the
scalar Schur complement is positive at a strictly feasible point.

## Main results

* `Ye.homogeneousSelfDualSystemElimination`: the full Newton system is equivalent to the reduced
  equations together with explicit slack and artificial increments.
* `Ye.homogeneousSelfDualNewton_of_block_solves`: two block solves give a direction satisfying
  (5.14)–(5.15).

## Deviations from the source

* **§10.4, artificial increment** (typo). The source prints $d_\theta = \gamma - 1$, missing the
  factor $\theta$; the equations use $(\gamma - 1)\theta$, as Exercise 10.4 gives. See
  `Ye.homogeneousSelfDualReducedNewton` and `Ye.homogeneousSelfDualNewton_theta_eq`.
-/

namespace Ye

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **§10.4** of [ye1997interior]. After the slack increments $d_s$, $d_\kappa$ and the artificial
increment $d_\theta = (\gamma - 1)\theta$ are eliminated, a Newton direction $(d_x, d_y, d_\tau)$
of the homogeneous self-dual system with centering $\gamma$ satisfies the three reduced equations:
the scaled complementarity rows, $A d_x - d_\tau b = -d_\theta \bar b$, and the homogenizing row.

**Typo.** The source prints $d_\theta = \gamma - 1$ (Exercise 10.4), missing the factor $\theta$;
the two agree at the initial point, where $\theta = 1$. The equations use the increment
$(\gamma - 1)\theta$, which `Ye.homogeneousSelfDualNewton_theta_eq` derives. -/
def homogeneousSelfDualReducedNewton (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (q : HomogeneousSelfDualPoint m n) (γ : ℝ)
    (dx : n → ℝ) (dy : m → ℝ) (dτ : ℝ) : Prop :=
  let dθ := (γ - 1) * q.theta
  let target := γ * homogeneousSelfDualMean q
  (∀ i, q.s i * dx i - q.x i * (P.Aᵀ *ᵥ dy) i + q.x i * P.c i * dτ =
    target - q.x i * q.s i + q.x i * o.c i * dθ) ∧
  P.A *ᵥ dx - dτ • P.b = (-dθ) • o.b ∧
  q.tau * (P.b ⬝ᵥ dy - P.c ⬝ᵥ dx) + q.kappa * dτ =
    target - q.tau * q.kappa - q.tau * o.z * dθ

/-- Recover the slack directions from the linear feasibility equations after a
solve in the original primal, dual and homogenizing directions. -/
def homogeneousSelfDualLiftDirection (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (q : HomogeneousSelfDualPoint m n) (γ : ℝ)
    (dx : n → ℝ) (dy : m → ℝ) (dτ : ℝ) : HomogeneousSelfDualPoint m n :=
  let dθ := (γ - 1) * q.theta
  ⟨dy, dx, dτ, dθ, -(P.Aᵀ *ᵥ dy) + dτ • P.c - dθ • o.c,
    P.b ⬝ᵥ dy - P.c ⬝ᵥ dx + o.z * dθ⟩

/-- **§10.4** of [ye1997interior]. The full Newton system is equivalent to the
three reduced equations and the explicit slack and artificial increments.
The omitted normalizing equation follows from the skew pairing. -/
theorem homogeneousSelfDualSystemElimination {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q d : HomogeneousSelfDualPoint m n} {γ : ℝ}
    (hq : q ∈ homogeneousSelfDualInterior P o) (ho : 0 < o.gap) :
    homogeneousSelfDualNewtonSystem P o q γ (homogeneousSelfDualMean q) d ↔
      homogeneousSelfDualReducedNewton P o q γ d.x d.y d.tau ∧
        d = homogeneousSelfDualLiftDirection P o q γ d.x d.y d.tau := by
  let δ := (γ - 1) * q.theta
  let F := homogeneousSelfDualLiftDirection P o q γ d.x d.y d.tau
  have hθ : 0 < q.theta := by
    have he := homogeneousSelfDual_gap hq.1
    have hG : 0 < q.x ⬝ᵥ q.s + q.tau * q.kappa := add_pos_of_nonneg_of_pos
      (dotProduct_nonneg_of_nonneg (fun i ↦ (hq.2.1 i).le) (fun i ↦ (hq.2.2.2.1 i).le))
      (mul_pos hq.2.2.1 hq.2.2.2.2)
    change q.x ⬝ᵥ q.s + q.tau * q.kappa = o.gap * q.theta at he
    rw [he] at hG
    exact pos_of_mul_pos_right hG ho.le
  have hfeas (r : ℝ) (hA : P.A *ᵥ d.x - d.tau • P.b = (-δ) • o.b)
      (hr : -(o.b ⬝ᵥ d.y) + o.c ⬝ᵥ d.x - o.z * d.tau = r) :
      homogeneousSelfDualAffine P o F r := by
    refine ⟨?_, rfl, rfl, hr⟩
    change P.A *ᵥ d.x - d.tau • P.b + δ • o.b = 0
    rw [hA, neg_smul, neg_add_cancel]
  have hx (i : n) : F.s i = -(P.Aᵀ *ᵥ d.y) i + d.tau * P.c i - δ * o.c i := rfl
  have hk : F.kappa = P.b ⬝ᵥ d.y - P.c ⬝ᵥ d.x + o.z * δ := rfl
  have hv :
      (∀ i, q.x i * F.s i + q.s i * F.x i =
        γ * homogeneousSelfDualMean q - q.x i * q.s i) ↔
      (∀ i, q.s i * d.x i - q.x i * (P.Aᵀ *ᵥ d.y) i + q.x i * P.c i * d.tau =
        γ * homogeneousSelfDualMean q - q.x i * q.s i + q.x i * o.c i * δ) := by
    simp only [hx, show F.x = d.x from rfl]
    exact forall_congr' fun i ↦ ⟨fun h ↦ by linear_combination h,
      fun h ↦ by linear_combination h⟩
  have ht :
      q.tau * F.kappa + q.kappa * F.tau =
        γ * homogeneousSelfDualMean q - q.tau * q.kappa ↔
      q.tau * (P.b ⬝ᵥ d.y - P.c ⬝ᵥ d.x) + q.kappa * d.tau =
        γ * homogeneousSelfDualMean q - q.tau * q.kappa - q.tau * o.z * δ := by
    rw [hk, show F.tau = d.tau from rfl]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  constructor
  · intro hd
    have h := homogeneousSelfDualNewton_theta_eq hq.1 ho.ne' hd
    obtain ⟨⟨hA, hS, hK, _⟩, hcomp, hscalar⟩ := hd
    change d.theta = δ at h
    have hF : d = F := by
      obtain ⟨dy, dx, dτ, dθ, ds, dκ⟩ := d
      simp only [F, homogeneousSelfDualLiftDirection, HomogeneousSelfDualPoint.mk.injEq,
        true_and]
      change dθ = (γ - 1) * q.theta at h
      exact ⟨h, by rw [← h]; exact hS.symm, by rw [← h]; exact hK.symm⟩
    refine ⟨⟨hv.mp ?_, ?_, ht.mp ?_⟩, hF⟩
    · simpa only [← hF] using hcomp
    · have hA' := (eq_neg_of_add_eq_zero_left hA)
      simpa only [h, neg_smul] using hA'
    · simpa only [← hF] using hscalar
  · rintro ⟨⟨hV, hA, hT⟩, hF⟩
    have hcomp := hv.mpr hV
    have hscalar := ht.mpr hT
    let r := -(o.b ⬝ᵥ d.y) + o.c ⬝ᵥ d.x - o.z * d.tau
    have hp := homogeneousSelfDualAffine_pairing hq.1 (hfeas r hA rfl)
    have hsum := homogeneousSelfDualNewton_sum hcomp hscalar
    rw [homogeneousSelfDual_gap hq.1, homogeneousSelfDualObjective] at hsum
    have hr : r = 0 := by
      apply (mul_eq_zero.mp (show q.theta * r = 0 by
        change q.x ⬝ᵥ F.s + F.x ⬝ᵥ q.s + q.tau * F.kappa + F.tau * q.kappa +
          q.theta * r + δ * -o.gap = 0 at hp
        unfold δ at hp
        linear_combination hp - hsum)).resolve_left hθ.ne'
    have hsys : homogeneousSelfDualNewtonSystem P o q γ (homogeneousSelfDualMean q) F :=
      ⟨hr ▸ hfeas r hA rfl, hcomp, hscalar⟩
    exact hF ▸ hsys

section Bordered

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The one-dimensional border can be solved by two right-hand sides with the
same block followed by scalar substitution. -/
theorem homogeneousSelfDualBordered_solve (A : E →ₗ[ℝ] F) (row : E →ₗ[ℝ] ℝ)
    (col b : F) (diag β : ℝ) {x₀ x₁ : E} (h₀ : A x₀ = b) (h₁ : A x₁ = col)
    (hdiag : diag - row x₁ ≠ 0) :
    let t := (β - row x₀) / (diag - row x₁)
    let x := x₀ - t • x₁
    A x + t • col = b ∧ row x + diag * t = β := by
  dsimp only
  set t := (β - row x₀) / (diag - row x₁) with ht
  constructor
  · rw [map_sub, map_smul, h₀, h₁]
    abel
  · rw [map_sub, map_smul, smul_eq_mul]
    have h := (eq_div_iff hdiag).mp ht
    linear_combination h

end Bordered


/-- The unbordered primal-dual block of the reduced Newton equations.
Its first row block has been divided by the positive primal coordinates. -/
noncomputable def homogeneousSelfDualNewtonBlock (P : LinearProgram m n)
    (q : HomogeneousSelfDualPoint m n) :
    ((n → ℝ) × (m → ℝ)) →ₗ[ℝ] ((n → ℝ) × (m → ℝ)) where
  toFun z := (fun i ↦ q.s i / q.x i * z.1 i - (P.Aᵀ *ᵥ z.2) i, P.A *ᵥ z.1)
  map_add' z w := by
    ext i
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mulVec_add]
      ring
    · simp [mulVec_add]
  map_smul' a z := by
    ext i
    · change q.s i / q.x i * (a • z.1) i - (P.Aᵀ *ᵥ (a • z.2)) i =
        a * (q.s i / q.x i * z.1 i - (P.Aᵀ *ᵥ z.2) i)
      simp only [Pi.smul_apply, mulVec_smul, smul_eq_mul]
      ring
    · simp [mulVec_smul]

/-- The scalar row coupling the homogenizing coordinate to the Newton block. -/
def homogeneousSelfDualNewtonBorderRow (P : LinearProgram m n) (q : HomogeneousSelfDualPoint m n) :
    ((n → ℝ) × (m → ℝ)) →ₗ[ℝ] ℝ where
  toFun z := q.tau * (P.b ⬝ᵥ z.2 - P.c ⬝ᵥ z.1)
  map_add' z w := by simp only [Prod.snd_add, Prod.fst_add, dotProduct_add]; ring
  map_smul' a z := by
    change q.tau * (P.b ⬝ᵥ (a • z.2) - P.c ⬝ᵥ (a • z.1)) =
      a * (q.tau * (P.b ⬝ᵥ z.2 - P.c ⬝ᵥ z.1))
    simp only [dotProduct_smul, smul_eq_mul]
    ring

/-- With strict feasibility the scalar Schur complement in the bordered solve
is positive whenever the unbordered solve for the border column is available. -/
theorem homogeneousSelfDualNewton_schur_pos {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualInterior P o)
    {z : (n → ℝ) × (m → ℝ)} (hz : homogeneousSelfDualNewtonBlock P q z = (P.c, -P.b)) :
    0 < q.kappa - homogeneousSelfDualNewtonBorderRow P q z := by
  let w : n → ℝ := fun i ↦ q.s i / q.x i * z.1 i
  have hz₁ : w - P.Aᵀ *ᵥ z.2 = P.c := congrArg Prod.fst hz
  have hz₂ : P.A *ᵥ z.1 = -P.b := congrArg Prod.snd hz
  have hd : z.1 ⬝ᵥ P.c = z.1 ⬝ᵥ w + P.b ⬝ᵥ z.2 := by
    rw [← hz₁, dotProduct_sub, dotProduct_transpose_mulVec, hz₂, dotProduct_neg,
      dotProduct_comm z.2 P.b, sub_neg_eq_add]
  have hw : 0 ≤ z.1 ⬝ᵥ w := by
    apply Finset.sum_nonneg
    intro i _
    change 0 ≤ z.1 i * (q.s i / q.x i * z.1 i)
    rw [show z.1 i * (q.s i / q.x i * z.1 i) = (q.s i / q.x i) * (z.1 i) ^ 2 by ring]
    exact mul_nonneg (div_nonneg (hq.2.2.2.1 i).le (hq.2.1 i).le) (sq_nonneg _)
  have hrow : homogeneousSelfDualNewtonBorderRow P q z ≤ 0 := by
    change q.tau * (P.b ⬝ᵥ z.2 - P.c ⬝ᵥ z.1) ≤ 0
    rw [dotProduct_comm P.c z.1, hd]
    exact mul_nonpos_of_nonneg_of_nonpos hq.2.2.1.le (by linarith only [hw])
  exact sub_pos.mpr (hrow.trans_lt hq.2.2.2.2)

/-- The two unbordered solves reconstruct a direction satisfying all of
(5.14)–(5.15), with one explicit scalar substitution. -/
theorem homogeneousSelfDualNewton_of_block_solves {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualInterior P o) (ho : 0 < o.gap) (γ : ℝ)
    {z₀ z₁ : (n → ℝ) × (m → ℝ)}
    (h₀ : let δ := (γ - 1) * q.theta
      homogeneousSelfDualNewtonBlock P q z₀ =
        (fun i ↦ (γ * homogeneousSelfDualMean q - q.x i * q.s i) / q.x i + o.c i * δ,
          (-δ) • o.b))
    (h₁ : homogeneousSelfDualNewtonBlock P q z₁ = (P.c, -P.b)) :
    let δ := (γ - 1) * q.theta
    let β := γ * homogeneousSelfDualMean q - q.tau * q.kappa - q.tau * o.z * δ
    let row := homogeneousSelfDualNewtonBorderRow P q
    let dτ := (β - row z₀) / (q.kappa - row z₁)
    let z := z₀ - dτ • z₁
    homogeneousSelfDualNewtonSystem P o q γ (homogeneousSelfDualMean q)
      (homogeneousSelfDualLiftDirection P o q γ z.1 z.2 dτ) := by
  dsimp only
  let δ := (γ - 1) * q.theta
  let β := γ * homogeneousSelfDualMean q - q.tau * q.kappa - q.tau * o.z * δ
  let row := homogeneousSelfDualNewtonBorderRow P q
  let t := (β - row z₀) / (q.kappa - row z₁)
  let z := z₀ - t • z₁
  have hs := homogeneousSelfDualBordered_solve (homogeneousSelfDualNewtonBlock P q)
    row (P.c, -P.b) _ q.kappa β h₀ h₁ (homogeneousSelfDualNewton_schur_pos hq h₁).ne'
  change homogeneousSelfDualNewtonBlock P q z + t • (P.c, -P.b) = _ ∧
    row z + q.kappa * t = β at hs
  apply (homogeneousSelfDualSystemElimination hq ho).mpr
  refine ⟨⟨fun i ↦ ?_, ?_, hs.2⟩, rfl⟩
  · have hi := congrFun (congrArg Prod.fst hs.1) i
    change q.s i / q.x i * z.1 i - (P.Aᵀ *ᵥ z.2) i + t * P.c i =
      (γ * homogeneousSelfDualMean q - q.x i * q.s i) / q.x i + o.c i * δ at hi
    have hxi := (hq.2.1 i).ne'
    field_simp [hxi] at hi
    change q.s i * z.1 i - q.x i * (P.Aᵀ *ᵥ z.2) i + q.x i * P.c i * t =
      γ * homogeneousSelfDualMean q - q.x i * q.s i + q.x i * o.c i * δ
    linear_combination hi
  · have h := congrArg Prod.snd hs.1
    change P.A *ᵥ z.1 + t • -P.b = (-δ) • o.b at h
    rwa [smul_neg, ← sub_eq_add_neg] at h

end Ye
