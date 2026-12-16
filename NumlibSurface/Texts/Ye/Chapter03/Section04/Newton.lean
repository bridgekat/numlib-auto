/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.LeastSquares.Weighted
import Numlib.Optimization.InteriorPoint.DirectionBounds
import NumlibSurface.Texts.Ye.Chapter03.Section01

/-!
# Ye, Section 3.4.1: Symmetric primal-dual Newton steps

The symmetric Newton system of [ye1997interior] uses reciprocal scalings of
the primal and slack directions. Their orthogonality controls the new
complementarity residual. Strict positivity follows if the squared
balanced residual is less than four.

## Main definitions

* Equation (3.15), `Ye.IsPrimalDualAnalyticNewtonDirection`. The
  primal, multiplier, and slack directions satisfy the linearized equations.
* `Ye.primalDualAnalyticNewtonDirection` is the explicit solution
  from the weighted Gram matrix.

## Main results

* Theorem 3.11, `Ye.theorem_3_11_residual`. Under the printed proximity
  threshold $\eta<1$, the new residual is bounded by
  $\sqrt 2\,\eta^2/(4(1-\eta))$.
* Theorem 3.11, `Ye.theorem_3_11`. Under $\eta^2<4(1-\eta)$,
  the same estimate holds and the updated pair is strictly feasible.

## Deviations from the source

* **Theorem 3.11** (correction). Under $\eta < 1$ the new slack can be negative; strict
  positivity is proved under $\eta^2 < 4(1-\eta)$. See `Ye.theorem_3_11_counterexample` and
  `Ye.theorem_3_11`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Equation (3.15)** of [ye1997interior]. The complementarity equation
couples the primal and slack directions, while the affine equations preserve
the primal constraint and dual slack relation. -/
structure IsPrimalDualAnalyticNewtonDirection (A : Matrix m n ℝ)
    (x s dx : n → ℝ) (dy : m → ℝ) (ds : n → ℝ) : Prop where
  /-- The linearized coordinate complementarity equations. -/
  complementarity : ∀ i, s i * dx i + x i * ds i = 1 - x i * s i
  /-- The primal direction belongs to the homogeneous constraint kernel. -/
  primal : A *ᵥ dx = 0
  /-- The dual direction preserves the affine slack equation. -/
  dual : ds = -(Aᵀ *ᵥ dy)

/-- The three components of a symmetric primal-dual Newton direction. -/
structure PrimalDualAnalyticNewtonDirections (m n : Type*) where
  /-- Direction in the primal vector. -/
  primal : n → ℝ
  /-- Direction in the dual multiplier. -/
  multiplier : m → ℝ
  /-- Direction in the dual slack vector. -/
  slack : n → ℝ

/-- The explicit solution of **Equation (3.15)** of [ye1997interior].
The multiplier is obtained by inverting $AXS^{-1}A^\top$. The slack comes
from the affine dual equation and the primal direction is then determined
coordinatewise by complementarity. -/
noncomputable def primalDualAnalyticNewtonDirection [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (x s : n → ℝ) : PrimalDualAnalyticNewtonDirections m n :=
  let D := diagonal (fun i => x i / s i)
  let G := A * D * Aᵀ
  let b := A *ᵥ (fun i => (s i)⁻¹)
  let dy := -(G⁻¹ *ᵥ b)
  let ds := -(Aᵀ *ᵥ dy)
  ⟨(fun i => (1 - x i * s i - x i * ds i) / s i), dy, ds⟩

/-- The explicit symmetric Newton direction solves the linearized equations
when the constraint rows are independent and the primal and slack vectors
are positive. -/
theorem primalDualAnalyticNewtonDirection_spec [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A) {x s : n → ℝ}
    (hx : x ∈ primalAnalyticCone A) (hs : ∀ i, 0 < s i) :
    let d := primalDualAnalyticNewtonDirection A x s
    IsPrimalDualAnalyticNewtonDirection A x s d.primal d.multiplier d.slack := by
  let D := diagonal (fun i => x i / s i)
  let G := A * D * Aᵀ
  let b := A *ᵥ (fun i => (s i)⁻¹)
  let dy := -(G⁻¹ *ᵥ b)
  let ds := -(Aᵀ *ᵥ dy)
  let dx : n → ℝ := fun i => (1 - x i * s i - x i * ds i) / s i
  have hG : IsUnit G := by
    have hA' : LinearIndependent ℝ Aᵀᵀ := by simpa only [transpose_transpose] using hA
    have hpd := Matrix.posDef_conjTranspose_mul_diagonal_mul hA'
      (fun i => div_pos (hx.2 i) (hs i))
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at hpd
    exact hpd.isUnit
  have hprimal : dx = (fun i => (s i)⁻¹) - x - D *ᵥ ds := by
    ext i
    simp only [dx, D, Pi.sub_apply, mulVec_diagonal]
    field_simp [(hs i).ne']
  have hsolve : A *ᵥ (D *ᵥ ds) = b := by
    rw [show ds = -(Aᵀ *ᵥ dy) from rfl, mulVec_neg, mulVec_neg,
      mulVec_mulVec, mulVec_mulVec]
    change -(G *ᵥ dy) = b
    rw [show dy = -(G⁻¹ *ᵥ b) from rfl, mulVec_neg, mulVec_nonsing_inv_mulVec hG, neg_neg]
  change IsPrimalDualAnalyticNewtonDirection A x s dx dy ds
  refine ⟨fun i => ?_, ?_, rfl⟩
  · dsimp only [dx]
    field_simp [(hs i).ne']
    ring
  · rw [hprimal, mulVec_sub, mulVec_sub, hx.1, sub_zero, hsolve]
    exact sub_self b

/-- The primal component of the explicit symmetric Newton direction has the
projected form following **Equation (3.15)** of [ye1997interior]. -/
theorem primalDualAnalyticNewtonDirection_primal_eq_projection [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) {x s : n → ℝ} (hx : A *ᵥ x = 0) (hs : ∀ i, 0 < s i) :
    let X := diagonal x
    let Sinv := diagonal (fun i => (s i)⁻¹)
    let G := A * diagonal (fun i => x i / s i) * Aᵀ
    let e : n → ℝ := fun _ => 1
    (primalDualAnalyticNewtonDirection A x s).primal =
      -(Sinv *ᵥ ((1 - X * Aᵀ * G⁻¹ * A * Sinv) *ᵥ (X *ᵥ s - e))) := by
  let X := diagonal x
  let Sinv := diagonal (fun i => (s i)⁻¹)
  let G := A * diagonal (fun i => x i / s i) * Aᵀ
  let e : n → ℝ := fun _ => 1
  let v : n → ℝ := fun i => (s i)⁻¹
  let b := A *ᵥ v
  let ds := Aᵀ *ᵥ (G⁻¹ *ᵥ b)
  have hvec : Sinv *ᵥ (X *ᵥ s - e) = x - v := by
    ext i
    simp only [Sinv, X, e, v, mulVec_diagonal, Pi.sub_apply]
    field_simp [(hs i).ne']
  have hr : A *ᵥ (Sinv *ᵥ (X *ᵥ s - e)) = -b := by
    rw [hvec, mulVec_sub, hx, zero_sub]
  have hproj : (X * Aᵀ * G⁻¹ * A * Sinv) *ᵥ (X *ᵥ s - e) = -(X *ᵥ ds) := by
    simp only [← mulVec_mulVec, hr, mulVec_neg, ds]
  have hds : (primalDualAnalyticNewtonDirection A x s).slack = ds := by
    change -(Aᵀ *ᵥ (-(G⁻¹ *ᵥ b))) = ds
    rw [mulVec_neg, neg_neg]
  change
    (fun i => (1 - x i * s i - x i * (primalDualAnalyticNewtonDirection A x s).slack i) / s i) =
      -(Sinv *ᵥ ((1 - X * Aᵀ * G⁻¹ * A * Sinv) *ᵥ (X *ᵥ s - e)))
  rw [hds, sub_mulVec, one_mulVec, hproj, sub_neg_eq_add]
  ext i
  simp only [Sinv, X, e, mulVec_diagonal, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    div_eq_mul_inv]
  ring

/-- The primal and slack components of a symmetric Newton direction are
orthogonal. -/
theorem IsPrimalDualAnalyticNewtonDirection.dotProduct_eq_zero {A : Matrix m n ℝ}
    {x s dx ds : n → ℝ} {dy : m → ℝ}
    (hd : IsPrimalDualAnalyticNewtonDirection A x s dx dy ds) : dx ⬝ᵥ ds = 0 := by
  rw [hd.dual, dotProduct_neg, dotProduct_transpose_mulVec, hd.primal, dotProduct_zero, neg_zero]

/-- The full Newton update preserves the affine primal and dual equations. -/
theorem IsPrimalDualAnalyticNewtonDirection.affine_update {A : Matrix m n ℝ}
    {c x s dx ds : n → ℝ} {y dy : m → ℝ} (hx : A *ᵥ x = 0)
    (hs : s = polytopeSlack A c y)
    (hd : IsPrimalDualAnalyticNewtonDirection A x s dx dy ds) :
    A *ᵥ (x + dx) = 0 ∧ s + ds = polytopeSlack A c (y + dy) := by
  refine ⟨by rw [mulVec_add, hx, hd.primal, add_zero], ?_⟩
  rw [hs, hd.dual, polytopeSlack, polytopeSlack, mulVec_add]
  abel

omit [Fintype m] in
/-- The balanced complementarity residual $(XS)^{-1/2}(e-Xs)$ of the
symmetric Newton system. -/
noncomputable def primalDualAnalyticScaledResidual (x s : n → ℝ) : n → ℝ :=
  InteriorPoint.scaledResidual 1 (fun i => x i * s i)

/-- The new complementarity residual consists of the products of the
primal and slack directions. -/
theorem IsPrimalDualAnalyticNewtonDirection.update_residual {A : Matrix m n ℝ}
    {x s dx ds : n → ℝ} {dy : m → ℝ}
    (hd : IsPrimalDualAnalyticNewtonDirection A x s dx dy ds) (i : n) :
    (x i + dx i) * (s i + ds i) - 1 = dx i * ds i := by
  nlinarith only [hd.complementarity i]

/-- The orthogonal product estimate for a symmetric Newton direction
controls the new residual and bounds each coordinate product below. -/
theorem IsPrimalDualAnalyticNewtonDirection.product_bounds {A : Matrix m n ℝ}
    {x s dx ds : n → ℝ} {dy : m → ℝ}
    (hd : IsPrimalDualAnalyticNewtonDirection A x s dx dy ds)
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) :
    let r := primalDualAnalyticScaledResidual x s
    primalDualCenterProximity (x + dx) (s + ds) ≤ Real.sqrt 2 / 4 * ‖WithLp.toLp 2 r‖ ^ 2 ∧
      ∀ i, -(‖WithLp.toLp 2 r‖ ^ 2 / 4) ≤ dx i * ds i := by
  let w : n → ℝ := fun i => Real.sqrt (x i * s i)
  let p : n → ℝ := fun i => (s i * dx i) / w i
  let q : n → ℝ := fun i => (x i * ds i) / w i
  let r := primalDualAnalyticScaledResidual x s
  have hsum (i : n) : p i + q i = r i := by
    change (s i * dx i) / w i + (x i * ds i) / w i = (1 - x i * s i) / w i
    rw [← add_div, hd.complementarity]
  have hprod (i : n) : p i * q i = dx i * ds i := by
    have hw : w i ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (hx i) (hs i))).ne'
    have hsquare : w i ^ 2 = x i * s i := Real.sq_sqrt (mul_nonneg (hx i).le (hs i).le)
    change (s i * dx i) / w i * ((x i * ds i) / w i) = _
    rw [div_mul_div_comm, ← pow_two, hsquare]
    field_simp [(hx i).ne', (hs i).ne']
  have horth : ∑ i, p i * q i = 0 := by
    simp only [hprod]
    exact hd.dotProduct_eq_zero
  obtain ⟨hbound, hlower⟩ := InteriorPoint.orthogonal_mul_bounds p q r hsum horth
  simp only [hprod] at hbound hlower
  refine ⟨?_, fun i => (hlower i).1⟩
  simpa only [primalDualCenterProximity, Pi.add_apply, hd.update_residual] using hbound

omit [Fintype m] in
/-- The squared norm of the balanced Newton residual is bounded by
$\eta^2/(1-\eta)$ when the paired proximity $\eta$ is below one. -/
theorem primalDualAnalyticScaledResidual_norm_sq_le {x s : n → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (hη : primalDualCenterProximity x s < 1) :
    let η := primalDualCenterProximity x s
    ‖WithLp.toLp 2 (primalDualAnalyticScaledResidual x s)‖ ^ 2 ≤ η ^ 2 / (1 - η) := by
  let η := primalDualCenterProximity x s
  let v : n → ℝ := fun i => x i * s i
  let r : n → ℝ := fun i => v i - 1
  have hv (i : n) : 0 < v i := mul_pos (hx i) (hs i)
  have hvlo (i : n) : 1 - η ≤ v i := by
    have hi : |r i| ≤ η := PiLp.norm_apply_le (WithLp.toLp 2 r) i
    have h := (abs_le.mp hi).1
    dsimp only [r] at h
    linarith only [h]
  have hsq : η ^ 2 = ∑ i, r i ^ 2 := by
    change ‖WithLp.toLp 2 r‖ ^ 2 = _
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  change ‖WithLp.toLp 2 (InteriorPoint.scaledResidual 1 v)‖ ^ 2 ≤ η ^ 2 / (1 - η)
  rw [InteriorPoint.scaledResidual_norm_sq 1 v (fun i => (hv i).le), hsq, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : (1 - v i) ^ 2 = r i ^ 2 := by dsimp only [r]; ring
  rw [he]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hη) (hvlo i)

/-- The quadratic residual bound of **Theorem 3.11** of [ye1997interior]
holds under the printed proximity threshold $\eta<1$. It applies to the
algebraic complementarity residual of the updated vectors. -/
theorem theorem_3_11_residual {A : Matrix m n ℝ}
    {x s dx ds : n → ℝ} {dy : m → ℝ} (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hd : IsPrimalDualAnalyticNewtonDirection A x s dx dy ds)
    (hη : primalDualCenterProximity x s < 1) :
    let η := primalDualCenterProximity x s
    primalDualCenterProximity (x + dx) (s + ds) ≤ Real.sqrt 2 * η ^ 2 / (4 * (1 - η)) := by
  let η := primalDualCenterProximity x s
  have hbound := hd.product_bounds hx hs
  calc
    _ ≤ Real.sqrt 2 / 4 * ‖WithLp.toLp 2 (primalDualAnalyticScaledResidual x s)‖ ^ 2 := hbound.1
    _ ≤ Real.sqrt 2 / 4 * (η ^ 2 / (1 - η)) :=
      mul_le_mul_of_nonneg_left
        (primalDualAnalyticScaledResidual_norm_sq_le hx hs hη) (by positivity)
    _ = _ := by rw [div_mul_div_comm]

/-- The full symmetric Newton update is strictly positive if the squared
balanced residual is below four. -/
theorem IsPrimalDualAnalyticNewtonDirection.update_pos {A : Matrix m n ℝ}
    {x s dx ds : n → ℝ} {dy : m → ℝ} (hd : IsPrimalDualAnalyticNewtonDirection A x s dx dy ds)
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hr : ‖WithLp.toLp 2 (primalDualAnalyticScaledResidual x s)‖ ^ 2 < 4) :
    ∀ i, 0 < x i + dx i ∧ 0 < s i + ds i := by
  have hprod := hd.product_bounds hx hs
  intro i
  have hlocal := hprod.2 i
  have hp : 0 < (x i + dx i) * (s i + ds i) := by
    have h := hd.update_residual i
    linarith only [h, hlocal, hr]
  have hsum : 0 < s i * (x i + dx i) + x i * (s i + ds i) := by
    have h := hd.complementarity i
    have hxs : 0 < x i * s i := mul_pos (hx i) (hs i)
    nlinarith only [h, hxs]
  have hprimal : 0 < x i + dx i := by
    by_contra! hnp
    have hns := (neg_of_mul_pos_right hp hnp).le
    have hnonpos := add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hs i).le hnp)
      (mul_nonpos_of_nonneg_of_nonpos (hx i).le hns)
    exact hsum.not_ge hnonpos
  exact ⟨hprimal, pos_of_mul_pos_right hp hprimal.le⟩

/-- **Theorem 3.11** of [ye1997interior], with a sufficient threshold for
strict positivity. The condition $\eta^2<4(1-\eta)$ implies the printed
condition $\eta<1$, which suffices for the residual estimate alone.

**Correction.** The source claims $s^+ > 0$ under $\eta(x,s) < 1$. The new slack can be
negative, as `Ye.theorem_3_11_counterexample` shows. The statement assumes the sufficient
condition $\eta^2 < 4(1-\eta)$ for strict positivity; the residual estimate holds under
$\eta < 1$ (`Ye.theorem_3_11_residual`). -/
theorem theorem_3_11 {A : Matrix m n ℝ} {c x s dx ds : n → ℝ} {y dy : m → ℝ}
    (hx : x ∈ primalAnalyticCone A) (hs : ∀ i, 0 < s i) (hslack : s = polytopeSlack A c y)
    (hd : IsPrimalDualAnalyticNewtonDirection A x s dx dy ds)
    (hη : primalDualCenterProximity x s ^ 2 < 4 * (1 - primalDualCenterProximity x s)) :
    let η := primalDualCenterProximity x s
    x + dx ∈ primalAnalyticCone A ∧ y + dy ∈ strictAnalyticPolytope A c ∧
      s + ds = polytopeSlack A c (y + dy) ∧
      primalDualCenterProximity (x + dx) (s + ds) ≤ Real.sqrt 2 * η ^ 2 / (4 * (1 - η)) := by
  let η := primalDualCenterProximity x s
  have hη₁ : η < 1 := by linarith only [hη, sq_nonneg η]
  have hr : ‖WithLp.toLp 2 (primalDualAnalyticScaledResidual x s)‖ ^ 2 < 4 :=
    (primalDualAnalyticScaledResidual_norm_sq_le hx.2 hs hη₁).trans_lt
      ((div_lt_iff₀ (sub_pos.mpr hη₁)).2 hη)
  have hpos := hd.update_pos hx.2 hs hr
  have haffine := hd.affine_update hx.1 hslack
  refine ⟨⟨haffine.1, fun i => (hpos i).1⟩, ?_, haffine.2,
    theorem_3_11_residual hx.2 hs hd hη₁⟩
  rw [mem_strictAnalyticPolytope, ← haffine.2]
  exact fun i => (hpos i).2

omit [Fintype m] in
/-- In particular, the symmetric Newton neighborhood of **Equation (3.16)**
of [ye1997interior] satisfies the sufficient positivity condition. -/
theorem primalDualAnalyticNewton_positivityCondition_of_proximity_le_two_thirds
    {x s : n → ℝ} (hη : primalDualCenterProximity x s ≤ 2 / 3) :
    primalDualCenterProximity x s ^ 2 < 4 * (1 - primalDualCenterProximity x s) := by
  let η := primalDualCenterProximity x s
  have hsquare : η ^ 2 ≤ (2 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hη 2
  linarith only [hη, hsquare]

/-- Strict slack positivity in the printed **Theorem 3.11** of
[ye1997interior] fails for $A=(1,-1)$, $x=(1,1)$, and $s=c=(3/25,3/5)$.
At the zero multiplier the squared proximity is $584/625$, but the second
slack coordinate becomes $-1/15$ after the full symmetric Newton step. -/
theorem theorem_3_11_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
    let c : Fin 2 → ℝ := ![3 / 25, 3 / 5]
    let x : Fin 2 → ℝ := fun _ => 1
    let y : Fin 1 → ℝ := 0
    let s := polytopeSlack A c y
    let d := primalDualAnalyticNewtonDirection A x s
    LinearIndependent ℝ A ∧ x ∈ primalAnalyticCone A ∧ y ∈ strictAnalyticPolytope A c ∧
      primalDualCenterProximity x s < 1 ∧ (s + d.slack) 1 = -(1 / 15) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
  let c : Fin 2 → ℝ := ![3 / 25, 3 / 5]
  let x : Fin 2 → ℝ := fun _ => 1
  let y : Fin 1 → ℝ := 0
  let s := polytopeSlack A c y
  let d := primalDualAnalyticNewtonDirection A x s
  have hA : LinearIndependent ℝ A := by
    apply (linearIndependent_unique_iff (R := ℝ) (v := fun i => A i)).2
    intro hz
    have h := congrFun hz (0 : Fin 2)
    norm_num [A] at h
  have hx : x ∈ primalAnalyticCone A := by
    refine ⟨?_, fun _ => by norm_num [x]⟩
    ext i
    fin_cases i
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, x]
  have hsc : s = c := by simp [s, polytopeSlack, y]
  have hs (i : Fin 2) : 0 < s i := by rw [hsc]; fin_cases i <;> norm_num [c]
  have hy : y ∈ strictAnalyticPolytope A c := hs
  have hηSq : primalDualCenterProximity x s ^ 2 = 584 / 625 := by
    unfold primalDualCenterProximity
    rw [PiLp.norm_sq_eq_of_L2, hsc]
    norm_num [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, x, c]
  have hη : primalDualCenterProximity x s < 1 := by
    apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
    change primalDualCenterProximity x s ^ 2 < (1 : ℝ) ^ 2
    rw [hηSq]
    norm_num
  refine ⟨hA, hx, hy, hη, ?_⟩
  have hd : IsPrimalDualAnalyticNewtonDirection A x s d.primal d.multiplier d.slack :=
    primalDualAnalyticNewtonDirection_spec A hA hx hs
  have hdx : d.primal 0 = d.primal 1 := by
    have h := congrFun hd.primal (0 : Fin 1)
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A] at h
    linarith only [h]
  have hds₀ : d.slack 0 = -d.multiplier 0 := by
    have h := congrFun hd.dual (0 : Fin 2)
    simpa [Matrix.mulVec, dotProduct, A, Matrix.transpose_apply] using h
  have hds₁ : d.slack 1 = d.multiplier 0 := by
    have h := congrFun hd.dual (1 : Fin 2)
    simpa [Matrix.mulVec, dotProduct, A, Matrix.transpose_apply] using h
  have hl₀ := hd.complementarity (0 : Fin 2)
  have hl₁ := hd.complementarity (1 : Fin 2)
  norm_num [x, hsc, c] at hl₀ hl₁
  change s 1 + d.slack 1 = _
  rw [hsc]
  norm_num [c]
  linarith only [hdx, hds₀, hds₁, hl₀, hl₁]

end Ye
