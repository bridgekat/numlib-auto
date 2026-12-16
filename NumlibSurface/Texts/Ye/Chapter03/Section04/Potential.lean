/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter03.Section04.Newton

/-!
# Ye, Section 3.4.2: Symmetric primal-dual potential decrease

The damping of [ye1997interior] scales both relative directions using the
smallest complementarity product. Their squared Euclidean norms control
the logarithmic remainder. The normalization $x^\top s=n$ is preserved at
each step.

## Main definitions

* Equation (3.17), `Ye.primalDualAnalyticStepSize`. The damping uses a
  radius $\alpha$ and the norm of the balanced residual.
* `Ye.primalDualAnalyticDampedStep` updates the primal, multiplier, and
  slack vectors using that damping.

## Main results

* Lemma 3.12, `Ye.lemma_3_12`. The full damped update is positive and its
  potential change satisfies the logarithmic bound.
* Theorem 3.13, `Ye.theorem_3_13`. Before a fixed threshold $\eta_0$
  the choice $\alpha=\eta_0/4$ gives a decrease of at least $\eta_0^2/12$.

## Deviations from the source

* **Equation (3.17)** (reading). The step size assumes a nonzero balanced residual. See
  `Ye.primalDualAnalyticStepSize`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {n : Type*} [Fintype n] [Nonempty n]

/-- The smallest coordinatewise complementarity product at a primal-dual pair. -/
noncomputable def primalDualAnalyticMinProduct (x s : n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => x i * s i)

/-- The smallest complementarity product is bounded above by every product. -/
theorem primalDualAnalyticMinProduct_le (x s : n → ℝ) (i : n) :
    primalDualAnalyticMinProduct x s ≤ x i * s i :=
  Finset.inf'_le (fun j => x j * s j) (Finset.mem_univ i)

/-- Strictly positive vectors have a strictly positive smallest product. -/
theorem primalDualAnalyticMinProduct_pos {x s : n → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) : 0 < primalDualAnalyticMinProduct x s := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => x j * s j)
  rw [primalDualAnalyticMinProduct, hi]
  exact mul_pos (hx i) (hs i)

/-- **Equation (3.17)** of [ye1997interior]. For a nonzero balanced residual,
the step size is $\alpha\sqrt{\min_i x_i s_i}/\|r\|_2$.

**Reading.** The source does not treat a zero residual. In Lean the quotient is $0$ there;
the results assume a nonzero residual, which Theorem 3.13 supplies through its proximity
threshold. -/
noncomputable def primalDualAnalyticStepSize (x s : n → ℝ) (α : ℝ) : ℝ :=
  α * Real.sqrt (primalDualAnalyticMinProduct x s) /
    ‖WithLp.toLp 2 (primalDualAnalyticScaledResidual x s)‖

variable {m : Type*} [Fintype m]

/-- The damped symmetric step of [ye1997interior], Section 3.4.2, uses the
same damping for the primal vector, multiplier, and slack. -/
noncomputable def primalDualAnalyticDampedStep [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (c x : n → ℝ) (y : m → ℝ) (α : ℝ) :
    (n → ℝ) × ((m → ℝ) × (n → ℝ)) :=
  let s := polytopeSlack A c y
  let d := primalDualAnalyticNewtonDirection A x s
  let θ := primalDualAnalyticStepSize x s α
  (x + θ • d.primal, y + θ • d.multiplier, s + θ • d.slack)

omit [Nonempty n] in
/-- For any damping, the complementarity sum of the updated pair is the
affine interpolation between the current sum and $n$. -/
theorem IsPrimalDualAnalyticNewtonDirection.damped_dotProduct {A : Matrix m n ℝ}
    {x s dx ds : n → ℝ} {dy : m → ℝ}
    (hd : IsPrimalDualAnalyticNewtonDirection A x s dx dy ds) (θ : ℝ) :
    (x + θ • dx) ⬝ᵥ (s + θ • ds) =
      x ⬝ᵥ s + θ * ((Fintype.card n : ℝ) - x ⬝ᵥ s) := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hd.complementarity i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at h
  change s ⬝ᵥ dx + x ⬝ᵥ ds = (Fintype.card n : ℝ) - x ⬝ᵥ s at h
  rw [dotProduct_comm s dx] at h
  rw [dotProduct_add, add_dotProduct, add_dotProduct]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hd.dotProduct_eq_zero, mul_zero]
  linarith only [congrArg (fun z : ℝ => θ * z) h]

omit [Fintype m] [Nonempty n] in
/-- Positive paired proximity gives a nonzero balanced residual at a
strictly positive pair. -/
theorem primalDualAnalyticScaledResidual_ne_zero_of_proximity_pos {x s : n → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (hη : 0 < primalDualCenterProximity x s) :
    primalDualAnalyticScaledResidual x s ≠ 0 := by
  intro hr
  have hz : (fun i => x i * s i - 1) = (0 : n → ℝ) := by
    ext i
    have hi := congrFun hr i
    change (1 - x i * s i) / Real.sqrt (x i * s i) = 0 at hi
    have h := (div_eq_zero_iff.mp hi).resolve_right
      (Real.sqrt_pos.mpr (mul_pos (hx i) (hs i))).ne'
    change x i * s i - 1 = 0
    linarith only [h]
  change 0 < ‖(WithLp.toLp 2 (fun i => x i * s i - 1) : EuclideanSpace ℝ n)‖ at hη
  rw [hz, WithLp.toLp_zero, norm_zero] at hη
  exact (lt_irrefl 0) hη

/-- The sum of the squared relative displacements in **Equation (3.18)** of
[ye1997interior] is bounded by $\alpha^2$. -/
theorem IsPrimalDualAnalyticNewtonDirection.relative_damped_norm_sq_le {A : Matrix m n ℝ}
    {x s dx ds : n → ℝ} {dy : m → ℝ}
    (hd : IsPrimalDualAnalyticNewtonDirection A x s dx dy ds) (hx : ∀ i, 0 < x i)
    (hs : ∀ i, 0 < s i) (hr : primalDualAnalyticScaledResidual x s ≠ 0) (α : ℝ) :
    let θ := primalDualAnalyticStepSize x s α
    let u : n → ℝ := fun i => θ * dx i / x i
    let v : n → ℝ := fun i => θ * ds i / s i
    ‖WithLp.toLp 2 u‖ ^ 2 + ‖WithLp.toLp 2 v‖ ^ 2 ≤ α ^ 2 := by
  let θ := primalDualAnalyticStepSize x s α
  let u : n → ℝ := fun i => θ * dx i / x i
  let v : n → ℝ := fun i => θ * ds i / s i
  let z : n → ℝ := fun i => x i * s i
  let M := primalDualAnalyticMinProduct x s
  let R := ‖WithLp.toLp 2 (primalDualAnalyticScaledResidual x s)‖
  have hm : 0 < M := primalDualAnalyticMinProduct_pos hx hs
  have hz (i : n) : 0 < z i := mul_pos (hx i) (hs i)
  have hR : R ≠ 0 := norm_ne_zero_iff.mpr fun h =>
    hr ((WithLp.toLp_injective 2) (by simpa only [WithLp.toLp_zero] using h))
  have hθ : θ * R = α * Real.sqrt M := div_mul_cancel₀ _ hR
  have hθ₂ : θ ^ 2 * R ^ 2 = α ^ 2 * M := by
    rw [← mul_pow, hθ, mul_pow, Real.sq_sqrt hm.le]
  have hcoord (i : n) :
      z i * (u i ^ 2 + v i ^ 2) + 2 * θ ^ 2 * (dx i * ds i) =
        θ ^ 2 * ((1 - z i) ^ 2 / z i) := by
    have h := congrArg (fun a : ℝ => a ^ 2) (hd.complementarity i)
    dsimp only [z, u, v]
    field_simp [(hx i).ne', (hs i).ne']
    linear_combination θ ^ 2 * h
  have hR₂ : R ^ 2 = ∑ i, (1 - z i) ^ 2 / z i :=
    InteriorPoint.scaledResidual_norm_sq 1 z fun i => (hz i).le
  have henergy : ∑ i, z i * (u i ^ 2 + v i ^ 2) = θ ^ 2 * R ^ 2 := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hcoord i)
    have horth : ∑ i, dx i * ds i = 0 := hd.dotProduct_eq_zero
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero, ← hR₂] at h
    exact h
  have hweight : M * ((∑ i, u i ^ 2) + ∑ i, v i ^ 2) ≤ θ ^ 2 * R ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← henergy]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (primalDualAnalyticMinProduct_le x s i) (by positivity)
  change ‖WithLp.toLp 2 u‖ ^ 2 + ‖WithLp.toLp 2 v‖ ^ 2 ≤ α ^ 2
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rw [hθ₂, mul_comm (α ^ 2) M] at hweight
  exact le_of_mul_le_mul_left hweight hm

omit [Nonempty n] in
/-- The linear term in **Equation (3.19)** of [ye1997interior] is the negative
of the damping times the squared balanced residual. At a normalized pair the
first-order change of the complementarity sum is zero. -/
theorem IsPrimalDualAnalyticNewtonDirection.sum_relative_damped {A : Matrix m n ℝ}
    {x s dx ds : n → ℝ} {dy : m → ℝ}
    (hd : IsPrimalDualAnalyticNewtonDirection A x s dx dy ds) (hx : ∀ i, 0 < x i)
    (hs : ∀ i, 0 < s i) (hnorm : x ⬝ᵥ s = (Fintype.card n : ℝ)) (θ : ℝ) :
    (∑ i, θ * dx i / x i) + (∑ i, θ * ds i / s i) =
      θ * ‖WithLp.toLp 2 (primalDualAnalyticScaledResidual x s)‖ ^ 2 := by
  let z : n → ℝ := fun i => x i * s i
  have hz (i : n) : 0 < z i := mul_pos (hx i) (hs i)
  have hzsum : ∑ i, z i = (Fintype.card n : ℝ) := hnorm
  have hzero : ∑ i, (1 - z i) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one,
      hzsum, sub_self]
  have hcoord (i : n) : θ * dx i / x i + θ * ds i / s i =
      θ * ((1 - z i) ^ 2 / z i) + θ * (1 - z i) := by
    have h := hd.complementarity i
    dsimp only [z]
    field_simp [(hx i).ne', (hs i).ne']
    linear_combination θ * h
  change _ = θ * ‖WithLp.toLp 2 (InteriorPoint.scaledResidual 1 z)‖ ^ 2
  rw [InteriorPoint.scaledResidual_norm_sq 1 z (fun i => (hz i).le), ← Finset.sum_add_distrib]
  simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero]

/-- **Lemma 3.12** of [ye1997interior]. At a positive pair with
complementarity sum $n$, the damped symmetric Newton step preserves
positivity and that sum. With the nonzero residual $r$ and step size from
Equation (3.17), the potential change is bounded by
$-\alpha\sqrt{\min_i x_i s_i}\|r\|_2+\alpha^2/(2(1-\alpha))$. -/
theorem lemma_3_12 {A : Matrix m n ℝ} {x s dx ds : n → ℝ} {dy : m → ℝ}
    (hd : IsPrimalDualAnalyticNewtonDirection A x s dx dy ds)
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (hnorm : x ⬝ᵥ s = (Fintype.card n : ℝ))
    (hr : primalDualAnalyticScaledResidual x s ≠ 0) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    let θ := primalDualAnalyticStepSize x s α
    let xNext := x + θ • dx
    let sNext := s + θ • ds
    (∀ i, 0 < xNext i) ∧ (∀ i, 0 < sNext i) ∧ xNext ⬝ᵥ sNext = (Fintype.card n : ℝ) ∧
      analyticPrimalDualPotential xNext sNext - analyticPrimalDualPotential x s ≤
        -α * Real.sqrt (primalDualAnalyticMinProduct x s) *
            ‖WithLp.toLp 2 (primalDualAnalyticScaledResidual x s)‖ + α ^ 2 / (2 * (1 - α)) := by
  let θ := primalDualAnalyticStepSize x s α
  let xNext := x + θ • dx
  let sNext := s + θ • ds
  let M := primalDualAnalyticMinProduct x s
  let R := ‖WithLp.toLp 2 (primalDualAnalyticScaledResidual x s)‖
  let u : n → ℝ := fun i => θ * dx i / x i
  let v : n → ℝ := fun i => θ * ds i / s i
  let U := ‖WithLp.toLp 2 u‖
  let V := ‖WithLp.toLp 2 v‖
  have henergy : U ^ 2 + V ^ 2 ≤ α ^ 2 := hd.relative_damped_norm_sq_le hx hs hr α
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
    field_simp [(hx i).ne']
  have hsv (i : n) : sNext i = s i * (1 + v i) := by
    simp only [sNext, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [(hs i).ne']
  have hxNext (i : n) : 0 < xNext i := by rw [hxu]; exact mul_pos (hx i) (huPos i)
  have hsNext (i : n) : 0 < sNext i := by rw [hsv]; exact mul_pos (hs i) (hvPos i)
  have hgap : xNext ⬝ᵥ sNext = (Fintype.card n : ℝ) := by
    change (x + θ • dx) ⬝ᵥ (s + θ • ds) = _
    rw [hd.damped_dotProduct, hnorm, sub_self, mul_zero, add_zero]
  refine ⟨hxNext, hsNext, hgap, ?_⟩
  have hlog (i : n) : Real.log (xNext i * sNext i) = Real.log (x i * s i) +
      (Real.log (1 + u i) + Real.log (1 + v i)) := by
    have he : xNext i * sNext i = (x i * s i) * ((1 + u i) * (1 + v i)) := by
      rw [hxu, hsv]
      ring
    rw [he, Real.log_mul (mul_pos (hx i) (hs i)).ne'
      (mul_pos (huPos i) (hvPos i)).ne', Real.log_mul (huPos i).ne' (hvPos i).ne']
  have hpot : analyticPrimalDualPotential xNext sNext - analyticPrimalDualPotential x s =
      -(∑ i, Real.log (1 + u i)) - ∑ i, Real.log (1 + v i) := by
    unfold analyticPrimalDualPotential dualAnalyticPotential
    rw [hgap, hnorm]
    simp_rw [hlog, Finset.sum_add_distrib]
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
  have hR : R ≠ 0 := norm_ne_zero_iff.mpr fun h =>
    hr ((WithLp.toLp_injective 2) (by simpa only [WithLp.toLp_zero] using h))
  have hθ : θ * R ^ 2 = α * Real.sqrt M * R := by
    rw [sq, ← mul_assoc]
    rw [show θ * R = α * Real.sqrt M from div_mul_cancel₀ _ hR]
  have hlin : (∑ i, u i) + (∑ i, v i) = θ * R ^ 2 :=
    hd.sum_relative_damped hx hs hnorm θ
  rw [hθ] at hlin
  have hlu := (lemma_3_1 u (huSup.trans_lt hα₁)).1
  have hlv := (lemma_3_1 v (hvSup.trans_lt hα₁)).1
  change analyticPrimalDualPotential xNext sNext - analyticPrimalDualPotential x s ≤
    -α * Real.sqrt M * R + α ^ 2 / (2 * (1 - α))
  rw [hpot]
  linarith only [hlu, hlv, hlin, hru, hrv, hrem]

/-- The canonical damped step preserves feasibility and normalization and
obeys the potential estimate of Lemma 3.12. -/
theorem primalDualAnalyticDampedStep_spec [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A) {c x : n → ℝ} {y : m → ℝ}
    (hx : x ∈ primalAnalyticCone A) (hy : y ∈ strictAnalyticPolytope A c)
    (hnorm : x ⬝ᵥ polytopeSlack A c y = (Fintype.card n : ℝ))
    (hr : primalDualAnalyticScaledResidual x (polytopeSlack A c y) ≠ 0)
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    let s := polytopeSlack A c y
    let q := primalDualAnalyticDampedStep A c x y α
    q.1 ∈ primalAnalyticCone A ∧ q.2.1 ∈ strictAnalyticPolytope A c ∧
      q.2.2 = polytopeSlack A c q.2.1 ∧ q.1 ⬝ᵥ q.2.2 = (Fintype.card n : ℝ) ∧
      analyticPrimalDualPotential q.1 q.2.2 - analyticPrimalDualPotential x s ≤
        -α * Real.sqrt (primalDualAnalyticMinProduct x s) *
            ‖WithLp.toLp 2 (primalDualAnalyticScaledResidual x s)‖ + α ^ 2 / (2 * (1 - α)) := by
  let s := polytopeSlack A c y
  let d := primalDualAnalyticNewtonDirection A x s
  let θ := primalDualAnalyticStepSize x s α
  let xNext := x + θ • d.primal
  let yNext := y + θ • d.multiplier
  let sNext := s + θ • d.slack
  have hs : ∀ i, 0 < s i := hy
  have hd : IsPrimalDualAnalyticNewtonDirection A x s d.primal d.multiplier d.slack :=
    primalDualAnalyticNewtonDirection_spec A hA hx hs
  obtain ⟨hxNext, hsNext, hgap, hdec⟩ := lemma_3_12 hd hx.2 hs hnorm hr hα hα₁
  have hprimal : A *ᵥ xNext = 0 := by
    change A *ᵥ (x + θ • d.primal) = 0
    rw [mulVec_add, mulVec_smul, hx.1, hd.primal, smul_zero, add_zero]
  have hslack : sNext = polytopeSlack A c yNext := by
    change s + θ • d.slack = c - Aᵀ *ᵥ (y + θ • d.multiplier)
    rw [mulVec_add, mulVec_smul, hd.dual, smul_neg]
    change (c - Aᵀ *ᵥ y) + -(θ • (Aᵀ *ᵥ d.multiplier)) = _
    abel
  refine ⟨⟨hprimal, hxNext⟩, ?_, hslack, hgap, hdec⟩
  change yNext ∈ strictAnalyticPolytope A c
  rw [mem_strictAnalyticPolytope, ← hslack]
  exact hsNext

omit [Fintype m] in
/-- The coefficient of the first-order potential decrease is at least half
of a proximity threshold in $[0,1]$. This is the three-case estimate used
in the proof of **Theorem 3.13** of [ye1997interior]. -/
theorem primalDualAnalyticScaledResidual_uniform_lower {x s : n → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (hη₁ : η₀ ≤ 1)
    (hprox : η₀ ≤ primalDualCenterProximity x s) :
    η₀ / 2 ≤ Real.sqrt (primalDualAnalyticMinProduct x s) *
      ‖WithLp.toLp 2 (primalDualAnalyticScaledResidual x s)‖ := by
  let z : n → ℝ := fun i => x i * s i
  let M := primalDualAnalyticMinProduct x s
  let g : n → ℝ := fun i => (1 - z i) ^ 2 / z i
  let W := Real.sqrt M * ‖WithLp.toLp 2 (primalDualAnalyticScaledResidual x s)‖
  have hM : 0 < M := primalDualAnalyticMinProduct_pos hx hs
  have hz (i : n) : 0 < z i := mul_pos (hx i) (hs i)
  have hW : 0 ≤ W := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hWsq : W ^ 2 = ∑ i, M * g i := by
    change (Real.sqrt M * ‖WithLp.toLp 2 (InteriorPoint.scaledResidual 1 z)‖) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt hM.le, InteriorPoint.scaledResidual_norm_sq 1 z
      (fun i => (hz i).le), Finset.mul_sum]
  have hg (i : n) : 0 ≤ g i := div_nonneg (sq_nonneg _) (hz i).le
  have hcoord (i : n) : M * g i ≤ W ^ 2 := by
    rw [hWsq]
    exact Finset.single_le_sum (fun j _ => mul_nonneg hM.le (hg j)) (Finset.mem_univ i)
  have hηhalf : 0 ≤ η₀ / 2 := by positivity
  have hηsq : (η₀ / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hηhalf (by linarith only [hη₁]) 2
  apply (sq_le_sq₀ hηhalf hW).mp
  by_cases hsmall : M ≤ 1 / 2
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty z
    change M = z i at hi
    have he : M * g i = (1 - M) ^ 2 := by
      rw [hi]
      dsimp only [g]
      field_simp [(hz i).ne']
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (1 - M) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hsmall]) 2
    rw [← he] at hsq
    exact hηsq.trans (hsq.trans (hcoord i))
  · have hhalf : 1 / 2 ≤ M := le_of_lt (lt_of_not_ge hsmall)
    by_cases hlarge : ∃ i, 2 ≤ z i
    · obtain ⟨i, hi⟩ := hlarge
      have hiBound : 1 / 2 ≤ g i := by
        apply (le_div_iff₀ (hz i)).2
        have hp := mul_nonneg (sub_nonneg.mpr hi)
          (sub_nonneg.mpr (show 1 / 2 ≤ z i by linarith only [hi]))
        nlinarith only [hp]
      have he : (1 / 2 : ℝ) ^ 2 ≤ M * g i := by
        rw [sq]
        exact mul_le_mul hhalf hiBound (by norm_num) hM.le
      exact hηsq.trans (he.trans (hcoord i))
    · have hz₂ (i : n) : z i ≤ 2 := le_of_not_ge fun hi => hlarge ⟨i, hi⟩
      have hbound (i : n) : (z i - 1) ^ 2 / 4 ≤ M * g i := by
        have hratio : 1 / 4 ≤ M / z i := (le_div_iff₀ (hz i)).2
          (by linarith only [hz₂ i, hhalf])
        calc
          _ = (1 / 4 : ℝ) * (1 - z i) ^ 2 := by ring
          _ ≤ (M / z i) * (1 - z i) ^ 2 :=
            mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
          _ = _ := by dsimp only [g]; ring
      have hproxSq : primalDualCenterProximity x s ^ 2 = ∑ i, (z i - 1) ^ 2 := by
        simp only [primalDualCenterProximity, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs,
          sq_abs, z]
      calc
        _ ≤ (primalDualCenterProximity x s / 2) ^ 2 :=
          pow_le_pow_left₀ hηhalf (div_le_div_of_nonneg_right hprox (by norm_num)) 2
        _ = ∑ i, (z i - 1) ^ 2 / 4 := by rw [div_pow, hproxSq, Finset.sum_div]; norm_num
        _ ≤ ∑ i, M * g i := Finset.sum_le_sum fun i _ => hbound i
        _ = W ^ 2 := hWsq.symm

/-- **Theorem 3.13** of [ye1997interior]. At a normalized positive pair whose
proximity is at least a fixed $\eta_0\in(0,1)$, the canonical damped symmetric
step with $\alpha=\eta_0/4$ decreases the potential by at least
$\delta=\eta_0^2/12$. These constants depend only on the threshold. -/
theorem theorem_3_13 [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {η₀ : ℝ} (hη₀ : 0 < η₀) (hη₁ : η₀ < 1)
    {c x : n → ℝ} {y : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hy : y ∈ strictAnalyticPolytope A c)
    (hnorm : x ⬝ᵥ polytopeSlack A c y = (Fintype.card n : ℝ))
    (hprox : η₀ ≤ primalDualCenterProximity x (polytopeSlack A c y)) :
    let α := η₀ / 4
    let δ := η₀ ^ 2 / 12
    let s := polytopeSlack A c y
    let q := primalDualAnalyticDampedStep A c x y α
    0 < α ∧ α < 1 ∧ 0 < δ ∧
      q.1 ∈ primalAnalyticCone A ∧ q.2.1 ∈ strictAnalyticPolytope A c ∧
      q.2.2 = polytopeSlack A c q.2.1 ∧ q.1 ⬝ᵥ q.2.2 = (Fintype.card n : ℝ) ∧
      analyticPrimalDualPotential q.1 q.2.2 - analyticPrimalDualPotential x s ≤ -δ := by
  let α := η₀ / 4
  let δ := η₀ ^ 2 / 12
  let s := polytopeSlack A c y
  let q := primalDualAnalyticDampedStep A c x y α
  let M := primalDualAnalyticMinProduct x s
  let R := ‖WithLp.toLp 2 (primalDualAnalyticScaledResidual x s)‖
  have hα : 0 < α := by dsimp only [α]; positivity
  have hα₁ : α < 1 := by dsimp only [α]; linarith only [hη₁]
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hs : ∀ i, 0 < s i := hy
  have hr := primalDualAnalyticScaledResidual_ne_zero_of_proximity_pos hx.2 hs
    (hη₀.trans_le hprox)
  obtain ⟨hprimal, hdual, hslack, hgap, hdec⟩ :=
    primalDualAnalyticDampedStep_spec A hA hx hy hnorm hr hα hα₁
  refine ⟨hα, hα₁, hδ, hprimal, hdual, hslack, hgap, ?_⟩
  have hlower : η₀ / 2 ≤ Real.sqrt M * R :=
    primalDualAnalyticScaledResidual_uniform_lower hx.2 hs hη₀.le hη₁.le hprox
  have hlinear : η₀ ^ 2 / 8 ≤ α * Real.sqrt M * R := by
    have h := mul_le_mul_of_nonneg_left hlower hα.le
    rw [← mul_assoc] at h
    have he : α * (η₀ / 2) = η₀ ^ 2 / 8 := by dsimp only [α]; ring
    rwa [he] at h
  have hrem : α ^ 2 / (2 * (1 - α)) ≤ η₀ ^ 2 / 24 := by
    calc
      _ ≤ α ^ 2 / (3 / 2) := div_le_div_of_nonneg_left (sq_nonneg α) (by norm_num)
        (by dsimp only [α]; linarith only [hη₁])
      _ = _ := by dsimp only [α]; ring
  change analyticPrimalDualPotential q.1 q.2.2 - analyticPrimalDualPotential x s ≤ -δ
  change analyticPrimalDualPotential q.1 q.2.2 - analyticPrimalDualPotential x s ≤
    -α * Real.sqrt M * R + α ^ 2 / (2 * (1 - α)) at hdec
  dsimp only [δ]
  linarith only [hdec, hlinear, hrem]

end Ye
