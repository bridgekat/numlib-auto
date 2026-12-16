/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter03.Section01.Proximity

/-!
# Ye, Section 3.3.1: Primal analytic Newton steps

The weighted least-squares residual gives a primal Newton direction in the
constraint kernel. At proximity below one, the full Newton step remains
strictly feasible and at most squares the proximity.
This is §3.3.1 of [ye1997interior].

## Main results

* `Ye.primalAnalyticNewtonDirection_eq_projection` and
  `Ye.primalAnalyticNewtonDirection_eq_projection_slack` give the two projected
  expressions of Equation (3.13).
* `Ye.corollary_3_8` gives strict feasibility and the quadratic proximity bound.

## Deviations from the source

* **Corollary 3.8** (reading). The rows of $A$ are assumed linearly independent, for the inverse in
  Equation (3.13). See `Ye.corollary_3_8`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The direction $-Xp(x)$ of **Equation (3.13)** of [ye1997interior]. -/
noncomputable def primalAnalyticNewtonDirection (A : Matrix m n ℝ) (c x : n → ℝ) : n → ℝ :=
  -(diagonal x *ᵥ (fun i => x i * primalSlackProjection A c x i - 1))

/-- The full primal Newton update $x^+=x-Xp(x)$ of [ye1997interior], Section 3.3.1. -/
noncomputable def primalAnalyticNewtonStep (A : Matrix m n ℝ) (c x : n → ℝ) : n → ℝ :=
  x + primalAnalyticNewtonDirection A c x

/-- The primal Newton direction is the projected direction from $Xc-e$ in
**Equation (3.13)** of [ye1997interior]. -/
theorem primalAnalyticNewtonDirection_eq_projection (A : Matrix m n ℝ) {c x : n → ℝ}
    (hx : A *ᵥ x = 0) :
    let X := diagonal x
    let X₂ : Matrix n n ℝ := diagonal (fun i => x i ^ 2)
    let G := A * X₂ * Aᵀ
    let e : n → ℝ := fun _ => 1
    primalAnalyticNewtonDirection A c x =
      -(X *ᵥ ((1 - X * Aᵀ * G⁻¹ * A * X) *ᵥ (X *ᵥ c - e))) := by
  let X := diagonal x
  let X₂ : Matrix n n ℝ := diagonal (fun i => x i ^ 2)
  let G := A * X₂ * Aᵀ
  let e : n → ℝ := fun _ => 1
  have hX : X * X = X₂ := by simp [X, X₂, diagonal_mul_diagonal, pow_two]
  have hXe : X *ᵥ e = x := by
    ext i
    simp [X, e, mulVec_diagonal]
  have hd : A *ᵥ (X *ᵥ (X *ᵥ c - e)) = (A * X₂) *ᵥ c := by
    rw [mulVec_sub, mulVec_mulVec, hX, hXe, mulVec_sub, hx, sub_zero, mulVec_mulVec]
  change -(X *ᵥ (fun i => x i * primalSlackProjection A c x i - 1)) =
    -(X *ᵥ ((1 - X * Aᵀ * G⁻¹ * A * X) *ᵥ (X *ᵥ c - e)))
  congr 2
  rw [sub_mulVec, one_mulVec]
  simp only [← mulVec_mulVec, hd]
  ext i
  simp only [X, e, primalSlackProjection_eq_polytopeSlack, polytopeSlack, mulVec_diagonal,
    Pi.sub_apply]
  change x i * (c i - (Aᵀ *ᵥ (G⁻¹ *ᵥ ((A * X₂) *ᵥ c))) i) - 1 = _
  rw [← mulVec_mulVec c A X₂]
  ring

/-- The projected direction in **Equation (3.13)** of [ye1997interior] may be
computed using any slack satisfying the dual affine equations. -/
theorem primalAnalyticNewtonDirection_eq_projection_slack (A : Matrix m n ℝ)
    {c x : n → ℝ} (hx : A *ᵥ x = 0) (y : m → ℝ) :
    let X := diagonal x
    let G := A * diagonal (fun i => x i ^ 2) * Aᵀ
    let e : n → ℝ := fun _ => 1
    IsUnit G →
      primalAnalyticNewtonDirection A c x =
        -(X *ᵥ ((1 - X * Aᵀ * G⁻¹ * A * X) *ᵥ (X *ᵥ polytopeSlack A c y - e))) := by
  let X := diagonal x
  let G := A * diagonal (fun i => x i ^ 2) * Aᵀ
  let P : Matrix n n ℝ := 1 - X * Aᵀ * G⁻¹ * A * X
  let e : n → ℝ := fun _ => 1
  change IsUnit G → primalAnalyticNewtonDirection A c x =
    -(X *ᵥ (P *ᵥ (X *ᵥ polytopeSlack A c y - e)))
  intro hG
  have hX : X * X = diagonal (fun i => x i ^ 2) := by
    simp [X, diagonal_mul_diagonal, pow_two]
  have hP : P * (X * Aᵀ) = 0 := by
    have hPG : (X * Aᵀ * G⁻¹ * A * X) * (X * Aᵀ) = X * Aᵀ * (G⁻¹ * G) := by
      rw [← Matrix.mul_assoc (X * Aᵀ * G⁻¹ * A * X) X Aᵀ,
        Matrix.mul_assoc (X * Aᵀ * G⁻¹ * A) X X, hX]
      simp only [G, Matrix.mul_assoc]
    change (1 - X * Aᵀ * G⁻¹ * A * X) * (X * Aᵀ) = 0
    rw [Matrix.sub_mul, Matrix.one_mul, hPG,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hG), Matrix.mul_one, sub_self]
  have hPy : P *ᵥ (X *ᵥ (Aᵀ *ᵥ y)) = 0 := by
    rw [mulVec_mulVec y X Aᵀ, mulVec_mulVec y P (X * Aᵀ), hP, zero_mulVec]
  have hpeq : P *ᵥ (X *ᵥ polytopeSlack A c y - e) = P *ᵥ (X *ᵥ c - e) := by
    rw [polytopeSlack, mulVec_sub, mulVec_sub, mulVec_sub, hPy, sub_zero, mulVec_sub]
  rw [hpeq]
  exact primalAnalyticNewtonDirection_eq_projection A hx

/-- The weighted least-squares residual of the primal fit is orthogonal to
each column of $XA^\top$. -/
theorem primalSlackProjection_residual_mulVec_eq_zero (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {c x : n → ℝ} (hx : x ∈ primalAnalyticCone A) :
    A *ᵥ (diagonal x *ᵥ (fun i => x i * primalSlackProjection A c x i - 1)) = 0 := by
  let X := diagonal x
  let B := X * Aᵀ
  let e : n → ℝ := fun _ => 1
  let d := X *ᵥ c - e
  let ybar := primalCenterDualFit A c x
  have hres (u : m → ℝ) :
      B *ᵥ u - d = -(fun i => x i * polytopeSlack A c u i - 1) := by
    ext i
    simp only [B, d, X, e, polytopeSlack, ← mulVec_mulVec, mulVec_diagonal,
      Pi.sub_apply, Pi.neg_apply]
    ring
  have hLS : Matrix.IsLeastSquaresSolution B (WithLp.toLp 2 d) (WithLp.toLp 2 ybar) := by
    intro u
    rw [← WithLp.toLp_ofLp 2 u]
    simp only [toEuclideanLin_toLp, ← WithLp.toLp_sub, hres, WithLp.toLp_neg, norm_neg]
    simpa only [ybar, primalCenterProximity, primalSlackProjection_eq_polytopeSlack,
      primalDualCenterProximity] using
      primalCenterProximity_le_primalDualCenterProximity A hA hx (WithLp.ofLp u)
  have hnormal := Matrix.isLeastSquaresSolution_iff_normalEquations.mp hLS
  simp only [toEuclideanLin_toLp, (WithLp.toLp_injective 2).eq_iff] at hnormal
  have hzero : Bᴴ *ᵥ (B *ᵥ ybar - d) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, hnormal, sub_self]
  have hB : Bᴴ = A * X := by simp [B, X, conjTranspose_eq_transpose_of_trivial, transpose_mul]
  rw [hres, mulVec_neg, neg_eq_zero, hB, ← mulVec_mulVec] at hzero
  simpa only [X, ybar, primalSlackProjection_eq_polytopeSlack] using hzero

/-- The primal Newton direction preserves the homogeneous constraints. -/
theorem primalAnalyticNewtonDirection_mulVec_eq_zero (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {c x : n → ℝ} (hx : x ∈ primalAnalyticCone A) :
    A *ᵥ primalAnalyticNewtonDirection A c x = 0 := by
  rw [primalAnalyticNewtonDirection, mulVec_neg,
    primalSlackProjection_residual_mulVec_eq_zero A hA hx, neg_zero]

/-- The full primal Newton step preserves the homogeneous constraints. -/
theorem primalAnalyticNewtonStep_mulVec_eq_zero (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {c x : n → ℝ} (hx : x ∈ primalAnalyticCone A) :
    A *ᵥ primalAnalyticNewtonStep A c x = 0 := by
  rw [primalAnalyticNewtonStep, mulVec_add, hx.1,
    primalAnalyticNewtonDirection_mulVec_eq_zero A hA hx, add_zero]

/-- Each primal coordinate is multiplied by one minus its scaled residual. -/
theorem primalAnalyticNewtonStep_apply (A : Matrix m n ℝ) (c x : n → ℝ) (i : n) :
    primalAnalyticNewtonStep A c x i = x i * (1 - (x i * primalSlackProjection A c x i - 1)) := by
  simp only [primalAnalyticNewtonStep, primalAnalyticNewtonDirection, Pi.add_apply, Pi.neg_apply,
    mulVec_diagonal]
  ring

/-- **Corollary 3.8** of [ye1997interior]. At primal proximity below one,
the full Newton update preserves strict feasibility and at most squares the
primal proximity.

**Reading.** The source uses the inverse in Equation (3.13) without stating a rank assumption.
The statement assumes that the rows of $A$ are linearly independent. -/
theorem corollary_3_8 (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A)
    {c x : n → ℝ} (hx : x ∈ primalAnalyticCone A) (hη : primalCenterProximity A c x < 1) :
    let xNext := primalAnalyticNewtonStep A c x
    xNext ∈ primalAnalyticCone A ∧
      primalCenterProximity A c xNext ≤ primalCenterProximity A c x ^ 2 := by
  let s := primalSlackProjection A c x
  let r : n → ℝ := fun i => x i * s i - 1
  let xNext := primalAnalyticNewtonStep A c x
  have hη' : ‖(WithLp.toLp 2 r : EuclideanSpace ℝ n)‖ < 1 := hη
  have hupdate (i : n) : xNext i = x i * (1 - r i) := primalAnalyticNewtonStep_apply A c x i
  have hxNext : xNext ∈ primalAnalyticCone A := by
    refine ⟨primalAnalyticNewtonStep_mulVec_eq_zero A hA hx, fun i => ?_⟩
    rw [hupdate]
    have hb : |r i| < 1 := (PiLp.norm_apply_le (WithLp.toLp 2 r) i).trans_lt hη'
    exact mul_pos (hx.2 i) (sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) hb))
  refine ⟨hxNext, ?_⟩
  have hfit := primalCenterProximity_le_primalDualCenterProximity A hA (c := c) hxNext
    (primalCenterDualFit A c x)
  rw [← primalSlackProjection_eq_polytopeSlack] at hfit
  apply hfit.trans
  have hrNext (i : n) : xNext i * s i - 1 = -(r i ^ 2) := by
    rw [hupdate]
    dsimp only [r]
    ring
  have hnorm (v : n → ℝ) : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 = ∑ i, v i ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  change ‖(WithLp.toLp 2 (fun i => xNext i * s i - 1) : EuclideanSpace ℝ n)‖ ≤
    ‖(WithLp.toLp 2 r : EuclideanSpace ℝ n)‖ ^ 2
  apply (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
  rw [hnorm _, hnorm r]
  simp only [hrNext, neg_sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => sq_nonneg (r i))

/-- The full primal Newton step has objective value $n-\eta_p(x)^2$. -/
theorem primalAnalyticNewtonStep_objective (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A)
    {c x : n → ℝ} (hx : x ∈ primalAnalyticCone A) :
    c ⬝ᵥ primalAnalyticNewtonStep A c x =
      (Fintype.card n : ℝ) - primalCenterProximity A c x ^ 2 := by
  let xNext := primalAnalyticNewtonStep A c x
  let s := primalSlackProjection A c x
  let r : n → ℝ := fun i => x i * s i - 1
  have hgap : c ⬝ᵥ xNext = xNext ⬝ᵥ s := by
    rw [dotProduct_comm c]
    change xNext ⬝ᵥ c = xNext ⬝ᵥ (c - Aᵀ *ᵥ primalCenterDualFit A c x)
    rw [dotProduct_sub, dotProduct_transpose_mulVec,
      primalAnalyticNewtonStep_mulVec_eq_zero A hA hx, dotProduct_zero, sub_zero]
  change c ⬝ᵥ xNext = _ - ‖(WithLp.toLp 2 r : EuclideanSpace ℝ n)‖ ^ 2
  rw [hgap, dotProduct, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  calc
    _ = ∑ i, (1 - r i ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [xNext]
      rw [primalAnalyticNewtonStep_apply]
      dsimp only [r, s]
      ring
    _ = _ := by simp

end Ye
