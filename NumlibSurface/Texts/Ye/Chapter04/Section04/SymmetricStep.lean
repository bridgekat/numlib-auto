/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section04
import NumlibSurface.Texts.Ye.Chapter03.Section04.Potential

/-!
# Ye, Section 4.4: The damped symmetric LP step

The symmetric Newton equation of [ye1997interior] uses a complementarity
target below the current mean. Damping controls the relative primal and
slack displacements while the two affine feasibility equations are preserved.

## Main definitions

* Equation (4.17), `Ye.IsSymmetricNewtonDirection` and
  `Ye.symmetricNewtonDirection` specify and solve the symmetric Newton system.
* Equation (4.18), `Ye.symmetricPotentialStepSize` uses the unnormalized
  balanced residual to compute the damping.

## Main results

* Lemma 4.11, `Ye.lemma_4_11`. The damped step preserves strict feasibility,
  and the normalized scaled gradient controls the potential change.

## Deviations from the source

* **Lemma 4.11** (reading). The choice $\gamma=n/(n+\rho)<1$ is read as $\rho>0$, which also
  makes the step-size denominator nonzero. See `Ye.lemma_4_11`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Equation (4.17)** of [ye1997interior]. The target is $\gamma\mu$.
The primal and dual direction equations preserve their affine constraints. -/
structure IsSymmetricNewtonDirection (A : Matrix m n ℝ) (x s : n → ℝ) (target : ℝ)
    (d : PrimalDualAnalyticNewtonDirections m n) : Prop where
  /-- The linearized complementarity equations at the prescribed target. -/
  complementarity : ∀ i, s i * d.primal i + x i * d.slack i = target - x i * s i
  /-- The primal direction stays in the kernel of the constraint matrix. -/
  primal : A *ᵥ d.primal = 0
  /-- The slack direction is determined by the multiplier direction. -/
  slack : d.slack = -(Aᵀ *ᵥ d.multiplier)

/-- The symmetric Newton direction of [ye1997interior], Equation (4.17),
with prescribed target $\gamma\mu$. The weighted Gram system gives the dual
direction, and the primal component solves complementarity coordinatewise. -/
noncomputable def symmetricNewtonDirection [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (x s : n → ℝ) (target : ℝ) : PrimalDualAnalyticNewtonDirections m n :=
  let D := diagonal (fun i => x i / s i)
  let G := A * D * Aᵀ
  let b := A *ᵥ (fun i => target / s i) - A *ᵥ x
  let dy := -(G⁻¹ *ᵥ b)
  let ds := -(Aᵀ *ᵥ dy)
  ⟨(fun i => (target - x i * s i - x i * ds i) / s i), dy, ds⟩

/-- For the unit target and homogeneous primal equations, the symmetric
Newton formula specializes to the analytic Newton direction of Chapter 3. -/
theorem symmetricNewtonDirection_one [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) {x s : n → ℝ} (hx : A *ᵥ x = 0) :
    symmetricNewtonDirection A x s 1 = primalDualAnalyticNewtonDirection A x s := by
  simp only [symmetricNewtonDirection, primalDualAnalyticNewtonDirection, one_div, hx, sub_zero]

/-- For independent rows and positive iterates, the explicit symmetric
Newton direction solves Equation (4.17). -/
theorem symmetricNewtonDirection_spec [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A) {x s : n → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (target : ℝ) :
    IsSymmetricNewtonDirection A x s target (symmetricNewtonDirection A x s target) := by
  let D := diagonal (fun i => x i / s i)
  let G := A * D * Aᵀ
  let b := A *ᵥ (fun i => target / s i) - A *ᵥ x
  let dy := -(G⁻¹ *ᵥ b)
  let ds := -(Aᵀ *ᵥ dy)
  let dx : n → ℝ := fun i => (target - x i * s i - x i * ds i) / s i
  have hG : IsUnit G := by
    have hA' : LinearIndependent ℝ Aᵀᵀ := by simpa only [transpose_transpose] using hA
    have hpd := Matrix.posDef_conjTranspose_mul_diagonal_mul hA'
      (fun i => div_pos (hx i) (hs i))
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at hpd
    exact hpd.isUnit
  have hprimal : dx = (fun i => target / s i) - x - D *ᵥ ds := by
    ext i
    simp only [dx, D, Pi.sub_apply, mulVec_diagonal]
    field_simp [(hs i).ne']
  have hsolve : A *ᵥ (D *ᵥ ds) = b := by
    rw [show ds = -(Aᵀ *ᵥ dy) from rfl, mulVec_neg, mulVec_neg,
      mulVec_mulVec, mulVec_mulVec]
    change -(G *ᵥ dy) = b
    rw [show dy = -(G⁻¹ *ᵥ b) from rfl, mulVec_neg, mulVec_nonsing_inv_mulVec hG, neg_neg]
  change IsSymmetricNewtonDirection A x s target ⟨dx, dy, ds⟩
  refine ⟨fun i => ?_, ?_, rfl⟩
  · dsimp only [dx]
    field_simp [(hs i).ne']
    ring
  · change A *ᵥ dx = 0
    rw [hprimal, mulVec_sub, mulVec_sub, hsolve]
    exact sub_self b

/-- The symmetric Newton equation with a positive target becomes the unit
target system of Equation (3.15) after scaling the primal variables. -/
theorem IsSymmetricNewtonDirection.scale_to_unit_target {A : Matrix m n ℝ}
    {x s : n → ℝ} {target : ℝ} {d : PrimalDualAnalyticNewtonDirections m n}
    (hd : IsSymmetricNewtonDirection A x s target d) (ht : 0 < target) :
    IsPrimalDualAnalyticNewtonDirection A (target⁻¹ • x) s
      (target⁻¹ • d.primal) d.multiplier d.slack := by
  refine ⟨fun i => ?_, by rw [mulVec_smul, hd.primal, smul_zero], hd.slack⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  have hi := hd.complementarity i
  field_simp [ht.ne']
  linarith only [hi]

/-- Orthogonality of the primal and slack directions in Equation (4.17). -/
theorem IsSymmetricNewtonDirection.dotProduct_eq_zero {A : Matrix m n ℝ}
    {x s : n → ℝ} {target : ℝ} {d : PrimalDualAnalyticNewtonDirections m n}
    (hd : IsSymmetricNewtonDirection A x s target d) : d.primal ⬝ᵥ d.slack = 0 := by
  rw [hd.slack, dotProduct_neg, dotProduct_transpose_mulVec, hd.primal, dotProduct_zero, neg_zero]

/-- The gap along the symmetric Newton ray varies affinely with the step
size and the target gap $n\gamma\mu$. -/
theorem IsSymmetricNewtonDirection.damped_dotProduct {A : Matrix m n ℝ}
    {x s : n → ℝ} {target : ℝ} {d : PrimalDualAnalyticNewtonDirections m n}
    (hd : IsSymmetricNewtonDirection A x s target d) (θ : ℝ) :
    (x + θ • d.primal) ⬝ᵥ (s + θ • d.slack) =
      x ⬝ᵥ s + θ * ((Fintype.card n : ℝ) * target - x ⬝ᵥ s) := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hd.complementarity i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  change s ⬝ᵥ d.primal + x ⬝ᵥ d.slack = (Fintype.card n : ℝ) * target - x ⬝ᵥ s at h
  rw [dotProduct_comm s d.primal] at h
  rw [dotProduct_add, add_dotProduct, add_dotProduct]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hd.dotProduct_eq_zero, mul_zero]
  linarith only [congrArg (fun z : ℝ => θ * z) h]

variable [Nonempty n]

omit [Fintype m] [Nonempty n] in
/-- The target complementarity for the symmetric potential algorithm is
$x^\top s/(n+\rho)$, the value of $\gamma\mu$ at $\gamma=n/(n+\rho)$. -/
noncomputable def symmetricPotentialTarget (x s : n → ℝ) (ρ : ℝ) : ℝ :=
  (x ⬝ᵥ s) / ((Fintype.card n : ℝ) + ρ)

omit [Fintype m] in
/-- The potential target is exactly $\\gamma\\mu$ for $\\gamma=n/(n+\\rho)$
and $\\mu=x^\\top s/n$. -/
theorem symmetricPotentialTarget_eq_centering_mean (x s : n → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    let N : ℝ := Fintype.card n
    symmetricPotentialTarget x s ρ = (N / (N + ρ)) * ((x ⬝ᵥ s) / N) := by
  let N : ℝ := Fintype.card n
  have hN : 0 < N := by positivity
  have hβ : 0 < N + ρ := by positivity
  change (x ⬝ᵥ s) / (N + ρ) = (N / (N + ρ)) * ((x ⬝ᵥ s) / N)
  field_simp [hN.ne', hβ.ne']

omit [Fintype m] [Nonempty n] in
/-- The balanced residual of Equation (4.18) with the unnormalized
complementarity target. -/
noncomputable def symmetricPotentialResidual (x s : n → ℝ) (ρ : ℝ) : n → ℝ :=
  InteriorPoint.scaledResidual (symmetricPotentialTarget x s ρ) (fun i => x i * s i)

omit [Fintype m] [Nonempty n] in
/-- The scaled potential gradient in the decrease bound of Lemma 4.11. -/
noncomputable def symmetricPotentialScaledGradient (x s : n → ℝ) (ρ : ℝ) : n → ℝ :=
  fun i => (1 - (((Fintype.card n : ℝ) + ρ) / (x ⬝ᵥ s)) * (x i * s i)) /
    Real.sqrt (x i * s i)

omit [Fintype m] in
/-- **Equation (4.18)** of [ye1997interior]. The damping divides by the norm
of the unnormalized balanced residual. -/
noncomputable def symmetricPotentialStepSize (x s : n → ℝ) (ρ α : ℝ) : ℝ :=
  α * Real.sqrt (primalDualAnalyticMinProduct x s) /
    ‖WithLp.toLp 2 (symmetricPotentialResidual x s ρ)‖

omit [Fintype m] in
private theorem symmetricPair_gap_pos {x s : n → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) : 0 < x ⬝ᵥ s :=
  Finset.sum_pos (fun i _ => mul_pos (hx i) (hs i)) Finset.univ_nonempty

omit [Fintype m] in
/-- The unnormalized balanced residual cannot be zero at a positive pair
when $\rho>0$. Equal products at the prescribed target would sum to less
than the current gap. -/
theorem symmetricPotentialResidual_ne_zero {x s : n → ℝ} (hx : ∀ i, 0 < x i)
    (hs : ∀ i, 0 < s i) {ρ : ℝ} (hρ : 0 < ρ) :
    symmetricPotentialResidual x s ρ ≠ 0 := by
  let g := x ⬝ᵥ s
  let N : ℝ := Fintype.card n
  let t := symmetricPotentialTarget x s ρ
  have hg : 0 < g := symmetricPair_gap_pos hx hs
  have hβ : 0 < N + ρ := by positivity
  intro hr
  have hconst (i : n) : x i * s i = t := by
    have hi := congrFun hr i
    change (t - x i * s i) / Real.sqrt (x i * s i) = 0 at hi
    have hb := (div_eq_zero_iff.mp hi).resolve_right
      (Real.sqrt_pos.mpr (mul_pos (hx i) (hs i))).ne'
    exact (sub_eq_zero.mp hb).symm
  have hsum : g = N * t := by
    change (∑ i, x i * s i) = _
    simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
  change g = N * (g / (N + ρ)) at hsum
  have he : g * (N + ρ) = N * g := by
    rw [← mul_div_assoc] at hsum
    exact (eq_div_iff hβ.ne').mp hsum
  nlinarith only [he, mul_pos hg hρ]

omit [Fintype m] in
/-- The norm in the potential derivative is the residual norm divided by
the positive target complementarity. -/
theorem symmetricPotentialScaledGradient_norm {x s : n → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖WithLp.toLp 2 (symmetricPotentialScaledGradient x s ρ)‖ =
      ‖WithLp.toLp 2 (symmetricPotentialResidual x s ρ)‖ / symmetricPotentialTarget x s ρ := by
  let g := x ⬝ᵥ s
  let N : ℝ := Fintype.card n
  let t := symmetricPotentialTarget x s ρ
  have hg : 0 < g := symmetricPair_gap_pos hx hs
  have hβ : 0 < N + ρ := by positivity
  have ht : 0 < t := div_pos hg hβ
  have hvec : symmetricPotentialScaledGradient x s ρ =
      t⁻¹ • symmetricPotentialResidual x s ρ := by
    ext i
    change (1 - ((N + ρ) / g) * (x i * s i)) / Real.sqrt (x i * s i) =
      t⁻¹ * ((t - x i * s i) / Real.sqrt (x i * s i))
    have htinv : t⁻¹ = (N + ρ) / g := inv_div g (N + ρ)
    rw [htinv]
    change _ = (N + ρ) / g * (((g / (N + ρ)) - x i * s i) / Real.sqrt (x i * s i))
    field_simp [hg.ne', hβ.ne', (Real.sqrt_pos.mpr (mul_pos (hx i) (hs i))).ne']
  rw [hvec, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  rw [div_eq_inv_mul]

/-- With the damping from Equation (4.18), the sum of the squared relative
displacements is at most $\alpha^2$. Rescaling the primal variables to unit
target gives the energy bound from Equation (3.18). -/
theorem IsSymmetricNewtonDirection.relative_damped_norm_sq_le {A : Matrix m n ℝ}
    {x s : n → ℝ} {d : PrimalDualAnalyticNewtonDirections m n}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) {ρ : ℝ} (hρ : 0 < ρ)
    (hd : IsSymmetricNewtonDirection A x s (symmetricPotentialTarget x s ρ) d) (α : ℝ) :
    let θ := symmetricPotentialStepSize x s ρ α
    let u : n → ℝ := fun i => θ * d.primal i / x i
    let v : n → ℝ := fun i => θ * d.slack i / s i
    ‖WithLp.toLp 2 u‖ ^ 2 + ‖WithLp.toLp 2 v‖ ^ 2 ≤ α ^ 2 := by
  let t := symmetricPotentialTarget x s ρ
  let a := t⁻¹
  let w := Real.sqrt a
  let xhat : n → ℝ := a • x
  let dxhat : n → ℝ := a • d.primal
  let r := symmetricPotentialResidual x s ρ
  let θ := symmetricPotentialStepSize x s ρ α
  let θhat := primalDualAnalyticStepSize xhat s α
  have ht : 0 < t := div_pos (symmetricPair_gap_pos hx hs) (by positivity)
  have ha : 0 < a := inv_pos.mpr ht
  have hw : 0 < w := Real.sqrt_pos.mpr ha
  have hxhat (i : n) : 0 < xhat i := mul_pos ha (hx i)
  have hdhat : IsPrimalDualAnalyticNewtonDirection A xhat s dxhat d.multiplier d.slack :=
    hd.scale_to_unit_target ht
  have hr : r ≠ 0 := symmetricPotentialResidual_ne_zero hx hs hρ
  have hz (i : n) : xhat i * s i = a * (x i * s i) := by
    change a * x i * s i = _
    rw [mul_assoc]
  have hmin : primalDualAnalyticMinProduct xhat s = a * primalDualAnalyticMinProduct x s := by
    simp only [primalDualAnalyticMinProduct, hz]
    exact (map_finset_inf' (OrderIso.mulLeft₀ a ha) Finset.univ_nonempty
      (fun i => x i * s i)).symm
  have hrvec : primalDualAnalyticScaledResidual xhat s = w • r := by
    ext i
    change (1 - xhat i * s i) / Real.sqrt (xhat i * s i) =
      w * ((t - x i * s i) / Real.sqrt (x i * s i))
    have hnum : 1 - a * (x i * s i) = a * (t - x i * s i) := by
      rw [mul_sub, show a * t = 1 from inv_mul_cancel₀ ht.ne']
    have hsq : w ^ 2 = a := Real.sq_sqrt ha.le
    rw [hz, hnum, Real.sqrt_mul ha.le, ← hsq, Real.sqrt_sq hw.le]
    change (w ^ 2 * (t - x i * s i)) / (w * Real.sqrt (x i * s i)) = _
    field_simp [hw.ne', (Real.sqrt_pos.mpr (mul_pos (hx i) (hs i))).ne']
  have hrhat : primalDualAnalyticScaledResidual xhat s ≠ 0 := hrvec ▸ smul_ne_zero hw.ne' hr
  have hrnorm : ‖WithLp.toLp 2 (primalDualAnalyticScaledResidual xhat s)‖ =
      w * ‖WithLp.toLp 2 r‖ := by
    rw [hrvec, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hw.le]
  have hθ : θhat = θ := by
    change (α * Real.sqrt (primalDualAnalyticMinProduct xhat s)) /
      ‖WithLp.toLp 2 (primalDualAnalyticScaledResidual xhat s)‖ =
        (α * Real.sqrt (primalDualAnalyticMinProduct x s)) / ‖WithLp.toLp 2 r‖
    rw [hmin, Real.sqrt_mul ha.le, hrnorm, ← mul_left_comm, mul_div_mul_left _ _ hw.ne']
  have hprimal : (fun i => θhat * dxhat i / xhat i) = fun i => θ * d.primal i / x i := by
    ext i
    rw [hθ]
    change θ * (a * d.primal i) / (a * x i) = _
    rw [mul_left_comm, mul_div_mul_left _ _ ha.ne']
  have hslack : (fun i => θhat * d.slack i / s i) = fun i => θ * d.slack i / s i := by
    rw [hθ]
  have h := hdhat.relative_damped_norm_sq_le hxhat hs hrhat α
  change ‖WithLp.toLp 2 (fun i => θhat * dxhat i / xhat i)‖ ^ 2 +
    ‖WithLp.toLp 2 (fun i => θhat * d.slack i / s i)‖ ^ 2 ≤ α ^ 2 at h
  rw [hprimal, hslack] at h
  exact h

/-- At the potential target, combining the log-gap linearization with the
two logarithmic barriers gives the negative weighted squared residual. -/
theorem IsSymmetricNewtonDirection.potential_linear_term {A : Matrix m n ℝ}
    {x s : n → ℝ} {d : PrimalDualAnalyticNewtonDirections m n}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) {ρ : ℝ} (hρ : 0 < ρ)
    (hd : IsSymmetricNewtonDirection A x s (symmetricPotentialTarget x s ρ) d) (θ : ℝ) :
    let N : ℝ := Fintype.card n
    let g := x ⬝ᵥ s
    let t := symmetricPotentialTarget x s ρ
    (N + ρ) * (θ * (N * t - g) / g) -
      (∑ i, θ * d.primal i / x i) - (∑ i, θ * d.slack i / s i) =
        -(θ * ‖WithLp.toLp 2 (symmetricPotentialResidual x s ρ)‖ ^ 2 / t) := by
  let N : ℝ := Fintype.card n
  let g := x ⬝ᵥ s
  let t := symmetricPotentialTarget x s ρ
  let z : n → ℝ := fun i => x i * s i
  have hg : 0 < g := symmetricPair_gap_pos hx hs
  have hβ : 0 < N + ρ := by positivity
  have ht : 0 < t := div_pos hg hβ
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
    (∑ i, θ * d.slack i / s i) = -(θ * ‖WithLp.toLp 2 (InteriorPoint.scaledResidual t z)‖ ^ 2 / t)
  have hterm : (N + ρ) * (θ * (N * t - g) / g) = (θ / t) * (N * t - g) := by
    calc
      _ = θ * (((N + ρ) / g) * (N * t - g)) := by ring
      _ = _ := by rw [hcoeff]; ring
  rw [hterm, ← hsum, InteriorPoint.scaledResidual_norm_sq t z (fun i => (hz i).le)]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hcoord i)
  rw [Finset.sum_sub_distrib] at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [show -(θ * (∑ i, (t - z i) ^ 2 / z i) / t) =
    -(θ / t) * (∑ i, (t - z i) ^ 2 / z i) by ring]
  linarith only [h]

/-- **Lemma 4.11** of [ye1997interior]. Damping the symmetric Newton direction
with Equation (4.18) preserves strict LP feasibility. The potential drops by
the scaled linear term up to the quadratic barrier remainder.

**Reading.** The lemma assumes $\rho>0$. The source fixes $\gamma=n/(n+\rho)<1$ before the
lemma without stating a range for $\rho$; $\gamma<1$ means $\rho>0$, and then the denominator of
the step size (4.18) is nonzero at a positive pair. -/
theorem lemma_4_11 {P : LinearProgram m n} {x : n → ℝ}
    {ys : (m → ℝ) × (n → ℝ)} {d : PrimalDualAnalyticNewtonDirections m n}
    (hx : x ∈ P.primalInterior) (hy : ys ∈ P.dualInterior)
    {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α) (hα₁ : α < 1)
    (hd : IsSymmetricNewtonDirection P.A x ys.2 (symmetricPotentialTarget x ys.2 ρ) d) :
    let s := ys.2
    let θ := symmetricPotentialStepSize x s ρ α
    let xNext := x + θ • d.primal
    let ysNext := (ys.1 + θ • d.multiplier, s + θ • d.slack)
    xNext ∈ P.primalInterior ∧ ysNext ∈ P.dualInterior ∧
      lpPrimalDualPotential ρ xNext ysNext.2 - lpPrimalDualPotential ρ x s ≤
        -α * Real.sqrt (primalDualAnalyticMinProduct x s) *
            ‖WithLp.toLp 2 (symmetricPotentialScaledGradient x s ρ)‖ + α ^ 2 / (2 * (1 - α)) := by
  let s := ys.2
  let N : ℝ := Fintype.card n
  let β := N + ρ
  let g := x ⬝ᵥ s
  let t := symmetricPotentialTarget x s ρ
  let θ := symmetricPotentialStepSize x s ρ α
  let xNext := x + θ • d.primal
  let yNext := ys.1 + θ • d.multiplier
  let sNext := s + θ • d.slack
  let gNext := xNext ⬝ᵥ sNext
  let M := primalDualAnalyticMinProduct x s
  let R := ‖WithLp.toLp 2 (symmetricPotentialResidual x s ρ)‖
  let G := ‖WithLp.toLp 2 (symmetricPotentialScaledGradient x s ρ)‖
  let u : n → ℝ := fun i => θ * d.primal i / x i
  let v : n → ℝ := fun i => θ * d.slack i / s i
  let U := ‖WithLp.toLp 2 u‖
  let V := ‖WithLp.toLp 2 v‖
  obtain ⟨hAx, hxpos⟩ := P.mem_primalInterior.mp hx
  obtain ⟨hys, hspos⟩ := P.mem_dualInterior.mp hy
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hg : 0 < g := symmetricPair_gap_pos hxpos hspos
  have hr := symmetricPotentialResidual_ne_zero hxpos hspos hρ
  have hR : R ≠ 0 := norm_ne_zero_iff.mpr fun h =>
    hr ((WithLp.toLp_injective 2) (by simpa only [WithLp.toLp_zero] using h))
  have henergy : U ^ 2 + V ^ 2 ≤ α ^ 2 := hd.relative_damped_norm_sq_le hxpos hspos hρ α
  have hU : U ≤ α := (sq_le_sq₀ (norm_nonneg _) hα.le).mp
    (by linarith only [henergy, sq_nonneg V])
  have hV : V ≤ α := (sq_le_sq₀ (norm_nonneg _) hα.le).mp
    (by linarith only [henergy, sq_nonneg U])
  have hu (i : n) : |u i| ≤ α := (PiLp.norm_apply_le (WithLp.toLp 2 u) i).trans hU
  have hv (i : n) : |v i| ≤ α := (PiLp.norm_apply_le (WithLp.toLp 2 v) i).trans hV
  have huSup : ‖u‖ ≤ α := (pi_norm_le_iff_of_nonneg hα.le).2 hu
  have hvSup : ‖v‖ ≤ α := (pi_norm_le_iff_of_nonneg hα.le).2 hv
  have huPos (i : n) : 0 < 1 + u i := by linarith only [(abs_le.mp (hu i)).1, hα₁]
  have hvPos (i : n) : 0 < 1 + v i := by linarith only [(abs_le.mp (hv i)).1, hα₁]
  have hxu (i : n) : xNext i = x i * (1 + u i) := by
    simp only [xNext, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [(hxpos i).ne']
  have hsv (i : n) : sNext i = s i * (1 + v i) := by
    simp only [sNext, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsi : s i ≠ 0 := (hspos i).ne'
    field_simp [hsi]
  have hxNext (i : n) : 0 < xNext i := by rw [hxu]; exact mul_pos (hxpos i) (huPos i)
  have hsNext (i : n) : 0 < sNext i := by rw [hsv]; exact mul_pos (hspos i) (hvPos i)
  have hprimal : P.A *ᵥ xNext = P.b := by
    change P.A *ᵥ (x + θ • d.primal) = _
    rw [mulVec_add, mulVec_smul, hd.primal, hAx, smul_zero, add_zero]
  have hdual : P.Aᵀ *ᵥ yNext + sNext = P.c := by
    calc
      _ = P.Aᵀ *ᵥ ys.1 + ys.2 := by
        change P.Aᵀ *ᵥ (ys.1 + θ • d.multiplier) + (ys.2 + θ • d.slack) = _
        rw [mulVec_add, mulVec_smul, hd.slack, smul_neg]
        abel
      _ = _ := hys
  refine ⟨P.mem_primalInterior.mpr ⟨hprimal, hxNext⟩, ?_, ?_⟩
  · exact P.mem_dualInterior.mpr ⟨hdual, hsNext⟩
  have hgNext : 0 < gNext := symmetricPair_gap_pos hxNext hsNext
  have hgap : gNext = g + θ * (N * t - g) := hd.damped_dotProduct θ
  have hlogGap : Real.log gNext - Real.log g ≤ θ * (N * t - g) / g := by
    have h := Real.log_le_sub_one_of_pos (div_pos hgNext hg)
    have he : gNext / g - 1 = θ * (N * t - g) / g := by
      rw [hgap, add_div, div_self hg.ne']
      ring
    rw [Real.log_div hgNext.ne' hg.ne', he] at h
    exact h
  have hlogGap' := mul_le_mul_of_nonneg_left hlogGap hβ.le
  have hlog (i : n) : Real.log (xNext i * sNext i) = Real.log (x i * s i) +
      (Real.log (1 + u i) + Real.log (1 + v i)) := by
    have he : xNext i * sNext i = (x i * s i) * ((1 + u i) * (1 + v i)) := by
      rw [hxu, hsv]
      ring
    rw [he, Real.log_mul (mul_pos (hxpos i) (hspos i)).ne'
      (mul_pos (huPos i) (hvPos i)).ne', Real.log_mul (huPos i).ne' (hvPos i).ne']
  have hpot : lpPrimalDualPotential ρ xNext sNext - lpPrimalDualPotential ρ x s =
      β * (Real.log gNext - Real.log g) - (∑ i, Real.log (1 + u i)) - ∑ i, Real.log (1 + v i) := by
    unfold lpPrimalDualPotential dualAnalyticPotential
    simp_rw [hlog, Finset.sum_add_distrib]
    change (β * Real.log gNext - _) - (β * Real.log g - _) = _
    ring
  have hru : U ^ 2 / (2 * (1 - ‖u‖)) ≤ U ^ 2 / (2 * (1 - α)) :=
    div_le_div_of_nonneg_left (sq_nonneg U) (mul_pos (by norm_num) (sub_pos.mpr hα₁))
      (by linarith only [huSup])
  have hrv : V ^ 2 / (2 * (1 - ‖v‖)) ≤ V ^ 2 / (2 * (1 - α)) :=
    div_le_div_of_nonneg_left (sq_nonneg V) (mul_pos (by norm_num) (sub_pos.mpr hα₁))
      (by linarith only [hvSup])
  have hrem : U ^ 2 / (2 * (1 - α)) + V ^ 2 / (2 * (1 - α)) ≤ α ^ 2 / (2 * (1 - α)) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right henergy (by positivity)
  have hlin : β * (θ * (N * t - g) / g) - (∑ i, u i) - (∑ i, v i) = -(θ * R ^ 2 / t) :=
    hd.potential_linear_term hxpos hspos hρ θ
  have hG : G = R / t := symmetricPotentialScaledGradient_norm hxpos hspos hρ
  have hθ : θ * R = α * Real.sqrt M := div_mul_cancel₀ _ hR
  have hterm : θ * R ^ 2 / t = α * Real.sqrt M * G := by
    rw [sq, ← mul_assoc, hθ, hG]
    ring
  rw [hterm] at hlin
  have hlu := (lemma_3_1 u (huSup.trans_lt hα₁)).1
  have hlv := (lemma_3_1 v (hvSup.trans_lt hα₁)).1
  change lpPrimalDualPotential ρ xNext sNext - lpPrimalDualPotential ρ x s ≤
    -α * Real.sqrt M * G + α ^ 2 / (2 * (1 - α))
  rw [hpot]
  linarith only [hlogGap', hlu, hlv, hlin, hru, hrv, hrem]

/-- The canonical damped symmetric LP update in Lemma 4.11. -/
noncomputable def symmetricPotentialStep [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) (x : n → ℝ) (ys : (m → ℝ) × (n → ℝ)) (ρ α : ℝ) :
    (n → ℝ) × ((m → ℝ) × (n → ℝ)) :=
  let s := ys.2
  let t := symmetricPotentialTarget x s ρ
  let d := symmetricNewtonDirection P.A x s t
  let θ := symmetricPotentialStepSize x s ρ α
  (x + θ • d.primal, ys.1 + θ • d.multiplier, s + θ • d.slack)

/-- The explicit symmetric LP step satisfies Lemma 4.11 for a full-row-rank
constraint matrix. -/
theorem symmetricPotentialStep_spec [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A) {x : n → ℝ}
    {ys : (m → ℝ) × (n → ℝ)} (hx : x ∈ P.primalInterior) (hy : ys ∈ P.dualInterior)
    {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α) (hα₁ : α < 1) :
    let u := symmetricPotentialStep P x ys ρ α
    u.1 ∈ P.primalInterior ∧ u.2 ∈ P.dualInterior ∧
      lpPrimalDualPotential ρ u.1 u.2.2 - lpPrimalDualPotential ρ x ys.2 ≤
        -α * Real.sqrt (primalDualAnalyticMinProduct x ys.2) *
            ‖WithLp.toLp 2 (symmetricPotentialScaledGradient x ys.2 ρ)‖ + α ^ 2 / (2 * (1 - α)) :=
  lemma_4_11 hx hy hρ hα hα₁
    (symmetricNewtonDirection_spec P.A hA hx.2 hy.2 (symmetricPotentialTarget x ys.2 ρ))

end Ye
