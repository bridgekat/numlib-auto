/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.SpecialFunctions.Log.CenteredPotential
import NumlibSurface.Texts.Ye.Chapter03.Section03.PotentialSteps

/-!
# Ye, Section 3.3.3: Affine scaling for the primal potential

The affine scaling update of [ye1997interior] uses the largest coordinate of
the scaled fitted slack to choose its fraction to the boundary. A one-sided
logarithm bound controls its potential change even when some fitted slack
coordinates are negative.

## Main definitions

* `Ye.affineScalingPotentialDirection` is the affine scaling direction $X^2s(x)$.
* `Ye.affineScalingPotentialStep` is the corresponding fraction-to-boundary step.

## Main results

* `Ye.affineScalingPotentialStep_decrease` bounds the potential change in terms of
  the step fraction, the proximity, and the largest scaled slack.
* Theorem 3.10, `Ye.theorem_3_10`. The two printed constants hold under
  the sufficient nontermination threshold $\eta_p(x)\geq\sqrt 2$.

## Deviations from the source

* **Theorem 3.10** (Correction). At zero proximity the step preserves the
  potential. The first printed constant can also fail above proximity one,
  as shown by `Ye.theorem_3_10_counterexample`. The formal statement
  adds the sufficient threshold $\eta_p(x)\geq\sqrt 2$ for the two constants.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The affine scaling direction $X^2s(x)$ in [ye1997interior], Section 3.3.3. -/
noncomputable def affineScalingPotentialDirection (A : Matrix m n ℝ) (c x : n → ℝ) : n → ℝ :=
  fun i => x i * (x i * primalSlackProjection A c x i)

/-- The largest coordinate of the scaled fitted slack $Xs(x)$. -/
noncomputable def affineScalingPotentialSlackMax [Nonempty n] (A : Matrix m n ℝ)
    (c x : n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => x i * primalSlackProjection A c x i)

/-- The affine scaling potential step of [ye1997interior], Section 3.3.3.
It subtracts $\lambda/\max_i (Xs(x))_i$ times the affine scaling direction. -/
noncomputable def affineScalingPotentialStep [Nonempty n] (A : Matrix m n ℝ)
    (c x : n → ℝ) (fraction : ℝ) : n → ℝ :=
  x - (fraction / affineScalingPotentialSlackMax A c x) • affineScalingPotentialDirection A c x

/-- At a normalized point the scaled fitted slack has mean one. -/
theorem sum_affineScalingPotential_scaledSlack (A : Matrix m n ℝ)
    {c x : n → ℝ} (hx : A *ᵥ x = 0) (hnorm : c ⬝ᵥ x = (Fintype.card n : ℝ)) :
    ∑ i, x i * primalSlackProjection A c x i = (Fintype.card n : ℝ) := by
  change x ⬝ᵥ primalSlackProjection A c x = _
  rw [dotProduct_comm, primalSlackProjection_dotProduct A hx, hnorm]

/-- The positive scale in the affine scaling potential update is at least
the mean of the scaled fitted slack. -/
theorem one_le_affineScalingPotentialSlackMax [Nonempty n] (A : Matrix m n ℝ)
    {c x : n → ℝ} (hx : A *ᵥ x = 0) (hnorm : c ⬝ᵥ x = (Fintype.card n : ℝ)) :
    1 ≤ affineScalingPotentialSlackMax A c x := by
  let v : n → ℝ := fun i => x i * primalSlackProjection A c x i
  let M := affineScalingPotentialSlackMax A c x
  let N : ℝ := Fintype.card n
  have hN : 0 < N := by positivity
  have hsum : ∑ i, v i = N := sum_affineScalingPotential_scaledSlack A hx hnorm
  have hmax : ∀ i, v i ≤ M := fun i => Finset.le_sup' v (Finset.mem_univ i)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hmax i
  rw [hsum] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (le_mul_iff_one_le_right hN).mp h

/-- The affine scaling direction is the source vector minus the primal
Newton direction. -/
theorem affineScalingPotentialDirection_eq_sub (A : Matrix m n ℝ) (c x : n → ℝ) :
    affineScalingPotentialDirection A c x = x - primalAnalyticNewtonDirection A c x := by
  ext i
  simp only [affineScalingPotentialDirection, primalAnalyticNewtonDirection, Pi.sub_apply,
    Pi.neg_apply, mulVec_diagonal]
  ring

/-- The affine scaling direction lies in the homogeneous constraint kernel. -/
theorem affineScalingPotentialDirection_mulVec_eq_zero (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {c x : n → ℝ} (hx : x ∈ primalAnalyticCone A) :
    A *ᵥ affineScalingPotentialDirection A c x = 0 := by
  rw [affineScalingPotentialDirection_eq_sub, mulVec_sub, hx.1,
    primalAnalyticNewtonDirection_mulVec_eq_zero A hA hx, sub_self]

/-- The objective pairing of the affine scaling direction is the dimension
plus the square of the primal proximity at a normalized point. -/
theorem affineScalingPotentialDirection_objective (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {c x : n → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hnorm : c ⬝ᵥ x = (Fintype.card n : ℝ)) :
    c ⬝ᵥ affineScalingPotentialDirection A c x =
      (Fintype.card n : ℝ) + primalCenterProximity A c x ^ 2 := by
  have h := primalAnalyticNewtonStep_objective A hA (c := c) hx
  rw [primalAnalyticNewtonStep, dotProduct_add, hnorm] at h
  rw [affineScalingPotentialDirection_eq_sub, dotProduct_sub, hnorm]
  linarith only [h]

/-- The affine scaling update multiplies coordinate $i$ by
$1-\lambda (Xs(x))_i/\max (Xs(x))$. -/
theorem affineScalingPotentialStep_apply [Nonempty n] (A : Matrix m n ℝ) (c x : n → ℝ)
    (fraction : ℝ) (i : n) :
    affineScalingPotentialStep A c x fraction i =
      x i * (1 - (fraction / affineScalingPotentialSlackMax A c x) *
        (x i * primalSlackProjection A c x i)) := by
  simp only [affineScalingPotentialStep, affineScalingPotentialDirection, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- At a normalized strictly feasible iterate, any fraction to the
boundary in $[0,1)$ preserves the strict primal cone. -/
theorem affineScalingPotentialStep_mem [Nonempty n] (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {c x : n → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hnorm : c ⬝ᵥ x = (Fintype.card n : ℝ)) {fraction : ℝ}
    (hfraction : 0 ≤ fraction) (hfraction₁ : fraction < 1) :
    affineScalingPotentialStep A c x fraction ∈ primalAnalyticCone A := by
  let v : n → ℝ := fun i => x i * primalSlackProjection A c x i
  let M := affineScalingPotentialSlackMax A c x
  have hM : 0 < M := zero_lt_one.trans_le (one_le_affineScalingPotentialSlackMax A hx.1 hnorm)
  refine ⟨?_, fun i => ?_⟩
  · rw [affineScalingPotentialStep, mulVec_sub, mulVec_smul, hx.1,
      affineScalingPotentialDirection_mulVec_eq_zero A hA hx, smul_zero, sub_self]
  · rw [affineScalingPotentialStep_apply]
    have hi : v i ≤ M := Finset.le_sup' v (Finset.mem_univ i)
    have hle := mul_le_mul_of_nonneg_left hi (div_nonneg hfraction hM.le)
    rw [div_mul_cancel₀ _ hM.ne'] at hle
    exact mul_pos (hx.2 i) (sub_pos.mpr (hle.trans_lt hfraction₁))

/-- At objective value $n$, the affine scaling update is a positive
rescaling of the damped primal Newton update. The damping parameter is
$\theta=\lambda/(M-\lambda)$, so $\theta/(1+\theta)=\lambda/M$. -/
theorem affineScalingPotentialStep_eq_dampedNewton [Nonempty n] (A : Matrix m n ℝ) {c x : n → ℝ}
    (hx : A *ᵥ x = 0) (hnorm : c ⬝ᵥ x = (Fintype.card n : ℝ))
    {fraction : ℝ} (hfraction : 0 ≤ fraction) (hfraction₁ : fraction < 1) :
    let M := affineScalingPotentialSlackMax A c x
    let θ := fraction / (M - fraction)
    θ / (1 + θ) = fraction / M ∧
      (1 + θ) • affineScalingPotentialStep A c x fraction =
        x + θ • primalAnalyticNewtonDirection A c x := by
  let M := affineScalingPotentialSlackMax A c x
  let θ := fraction / (M - fraction)
  have hM : 1 ≤ M := one_le_affineScalingPotentialSlackMax A hx hnorm
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hMf : 0 < M - fraction := sub_pos.mpr (hfraction₁.trans_le hM)
  have hθ : 0 ≤ θ := div_nonneg hfraction hMf.le
  have hstep : (1 + θ) * (fraction / M) = θ := by
    dsimp only [θ]
    field_simp [hM₀.ne', hMf.ne']
    ring
  refine ⟨(div_eq_iff (by positivity : (1 + θ : ℝ) ≠ 0)).2 (by rw [mul_comm, hstep]), ?_⟩
  change (1 + θ) • (x - (fraction / M) • affineScalingPotentialDirection A c x) = _
  rw [smul_sub, smul_smul, hstep, affineScalingPotentialDirection_eq_sub, smul_sub]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The exact decrease estimate before replacing the current proximity and
largest scaled slack by uniform bounds. -/
theorem affineScalingPotentialStep_decrease [Nonempty n] (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {c x : n → ℝ} {y : m → ℝ}
    (hx : x ∈ primalAnalyticCone A) (hy : y ∈ strictAnalyticPolytope A c)
    (hnorm : c ⬝ᵥ x = (Fintype.card n : ℝ)) {fraction : ℝ}
    (hfraction : 0 ≤ fraction) (hfraction₁ : fraction < 1) :
    let M := affineScalingPotentialSlackMax A c x
    let η := primalCenterProximity A c x
    primalAnalyticPotential c (affineScalingPotentialStep A c x fraction) -
      primalAnalyticPotential c x ≤
        -(fraction * η ^ 2 / (M - fraction)) * (1 - fraction / (2 * (1 - fraction) * M)) := by
  let v : n → ℝ := fun i => x i * primalSlackProjection A c x i
  let M := affineScalingPotentialSlackMax A c x
  let η := primalCenterProximity A c x
  let N : ℝ := Fintype.card n
  let a := fraction / M
  let b := a * (1 + η ^ 2 / N)
  let t : n → ℝ := fun i => a * v i
  let u := affineScalingPotentialStep A c x fraction
  have hM₁ : 1 ≤ M := one_le_affineScalingPotentialSlackMax A hx.1 hnorm
  have hM : 0 < M := zero_lt_one.trans_le hM₁
  have hN : 0 < N := by positivity
  have ha : 0 ≤ a := div_nonneg hfraction hM.le
  have haFraction : a ≤ fraction := (div_le_self hfraction hM₁)
  have ha₁ : a < 1 := haFraction.trans_lt hfraction₁
  have ht (i : n) : t i ≤ fraction := by
    have hi : v i ≤ M := Finset.le_sup' v (Finset.mem_univ i)
    change a * v i ≤ fraction
    exact (mul_le_mul_of_nonneg_left hi ha).trans_eq (div_mul_cancel₀ _ hM.ne')
  have hmean : ∑ i, t i = N * a := by
    have hvsum : ∑ i, v i = N := sum_affineScalingPotential_scaledSlack A hx.1 hnorm
    simp only [t, ← Finset.mul_sum, hvsum, mul_comm]
  have hu := affineScalingPotentialStep_mem A hA hx hnorm hfraction hfraction₁
  have hg : c ⬝ᵥ u = N * (1 - b) := by
    change c ⬝ᵥ (x - a • affineScalingPotentialDirection A c x) = _
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hnorm,
      affineScalingPotentialDirection_objective A hA hx hnorm]
    change N - a * (N + η ^ 2) = N * (1 - a * (1 + η ^ 2 / N))
    field_simp [hN.ne']
  have hb : b < 1 := sub_pos.mp (pos_of_mul_pos_right
    (hg ▸ primalAnalyticCone_objective_pos hu hy) hN.le)
  have hlogG : Real.log (c ⬝ᵥ u) = Real.log N + Real.log (1 - b) := by
    rw [hg, Real.log_mul hN.ne' (sub_pos.mpr hb).ne']
  have hlogu (i : n) : Real.log (u i) = Real.log (x i) + Real.log (1 - t i) := by
    change Real.log (affineScalingPotentialStep A c x fraction i) = _
    rw [affineScalingPotentialStep_apply]
    exact Real.log_mul (hx.2 i).ne' (sub_pos.mpr ((ht i).trans_lt hfraction₁)).ne'
  have hvariance : ∑ i, (t i - a) ^ 2 = a ^ 2 * η ^ 2 := by
    change _ = a ^ 2 * ‖(WithLp.toLp 2 (fun i => v i - 1) : EuclideanSpace ℝ n)‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [t]
    ring
  have hl := Real.logPotential_step_le_centered t haFraction ht hfraction₁ hb hmean
  rw [hvariance] at hl
  have hvalue : primalAnalyticPotential c u - primalAnalyticPotential c x =
      N * Real.log (1 - b) - ∑ i, Real.log (1 - t i) := by
    change (N * Real.log (c ⬝ᵥ u) - ∑ i, Real.log (u i)) -
      (N * Real.log (c ⬝ᵥ x) - ∑ i, Real.log (x i)) = _
    rw [hlogG, hnorm]
    simp_rw [hlogu, Finset.sum_add_distrib]
    ring
  change primalAnalyticPotential c u - primalAnalyticPotential c x ≤ _
  rw [hvalue]
  refine hl.trans_eq ?_
  have hMfraction : M - fraction ≠ 0 := (sub_pos.mpr (hfraction₁.trans_le hM₁)).ne'
  change -N * ((b - a) / (1 - a)) + a ^ 2 * η ^ 2 / (2 * (1 - fraction) * (1 - a)) =
    -(fraction * η ^ 2 / (M - fraction)) * (1 - fraction / (2 * (1 - fraction) * M))
  dsimp only [a, b]
  field_simp [hN.ne', hM.ne', hMfraction, (sub_pos.mpr ha₁).ne', (sub_pos.mpr hfraction₁).ne']
  ring

/-- At zero primal proximity the affine scaling step rescales the ray and
preserves the primal potential. -/
theorem affineScalingPotentialStep_potential_eq_of_proximity_eq_zero [Nonempty n]
    (A : Matrix m n ℝ) {c x : n → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hnorm : c ⬝ᵥ x = (Fintype.card n : ℝ)) (hη : primalCenterProximity A c x = 0)
    {fraction : ℝ} (hfraction : fraction < 1) :
    primalAnalyticPotential c (affineScalingPotentialStep A c x fraction) =
      primalAnalyticPotential c x := by
  let v : n → ℝ := fun i => x i * primalSlackProjection A c x i
  let r : n → ℝ := fun i => v i - 1
  have hr : r = 0 := by
    apply WithLp.toLp_injective 2
    rw [WithLp.toLp_zero]
    exact norm_eq_zero.mp hη
  have hv (i : n) : x i * primalSlackProjection A c x i = 1 :=
    sub_eq_zero.mp (congrFun hr i)
  have hM : affineScalingPotentialSlackMax A c x = 1 := by
    refine le_antisymm ?_ (one_le_affineScalingPotentialSlackMax A hx.1 hnorm)
    exact (Finset.sup'_le_iff _ _).2 fun i _ => (hv i).le
  have hu : affineScalingPotentialStep A c x fraction = (1 - fraction) • x := by
    ext i
    rw [affineScalingPotentialStep_apply, hM, div_one, hv i, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hu]
  exact primalAnalyticPotential_smul hx.2 (by rw [hnorm]; positivity) (sub_pos.mpr hfraction)

/-- The excess of the largest scaled fitted slack over one is nonnegative,
bounded by the proximity, and controls its square through the zero-mean
identity for the residual. -/
theorem affineScalingPotentialSlackMax_residual_bounds [Nonempty n] (A : Matrix m n ℝ)
    {c x : n → ℝ} (hx : A *ᵥ x = 0) (hnorm : c ⬝ᵥ x = (Fintype.card n : ℝ)) :
    let N : ℝ := Fintype.card n
    let η := primalCenterProximity A c x
    let t := affineScalingPotentialSlackMax A c x - 1
    0 ≤ t ∧ t ≤ η ∧ η ^ 2 ≤ (N * t) ^ 2 - N * t ^ 2 := by
  let v : n → ℝ := fun i => x i * primalSlackProjection A c x i
  let r : n → ℝ := fun i => v i - 1
  let η := primalCenterProximity A c x
  let M := affineScalingPotentialSlackMax A c x
  let t := M - 1
  let N : ℝ := Fintype.card n
  let q : n → ℝ := fun i => M - v i
  have ht : 0 ≤ t := sub_nonneg.mpr (one_le_affineScalingPotentialSlackMax A hx hnorm)
  have hη : t ≤ η := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
    change M = v i at hi
    have himax : t = r i := by change M - 1 = v i - 1; rw [hi]
    rw [himax]
    exact (le_abs_self (r i)).trans (PiLp.norm_apply_le (WithLp.toLp 2 r) i)
  have hsum : ∑ i, v i = N := sum_affineScalingPotential_scaledSlack A hx hnorm
  have hq (i : n) : 0 ≤ q i := sub_nonneg.mpr (Finset.le_sup' v (Finset.mem_univ i))
  have hqsum : ∑ i, q i = N * t := by
    simp only [q, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum]
    change N * M - N = N * (M - 1)
    ring
  have hrel (i : n) : r i ^ 2 = q i ^ 2 - 2 * t * q i + t ^ 2 := by
    dsimp only [r, q, t]
    ring
  have hnormSq : η ^ 2 = (∑ i, q i ^ 2) - N * t ^ 2 := by
    change ‖(WithLp.toLp 2 r : EuclideanSpace ℝ n)‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, hrel, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hqsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change _ - 2 * t * (N * t) + N * t ^ 2 = _
    ring
  have hqbound := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun i _ => hq i)
  rw [hqsum] at hqbound
  exact ⟨ht, hη, by rw [hnormSq]; exact sub_le_sub_right hqbound _⟩

private theorem affineScaling_decrease_first_constant {M η fraction : ℝ}
    (hM : 1 ≤ M) (hmr : M - 1 ≤ η) (hη : Real.sqrt 2 ≤ η)
    (hfraction : 0 ≤ fraction) (hfraction₂ : fraction < 2 / 3) :
    -(fraction * η ^ 2 / (M - fraction)) * (1 - fraction / (2 * (1 - fraction) * M)) ≤
      -(fraction * (2 - 3 * fraction) / (2 * Real.sqrt 2 * (1 - fraction))) := by
  have hfraction₁ : fraction < 1 := by linarith
  have hfraction₀ : 0 < 1 - fraction := sub_pos.mpr hfraction₁
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hMfraction : 0 < M - fraction := sub_pos.mpr (hfraction₁.trans_le hM)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs₁ : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hη₁ : 1 ≤ η := hs₁.trans hη
  have hη₀ : 0 ≤ η := (zero_le_one.trans hη₁)
  have hMbound : M - fraction ≤ 2 * η := by linarith only [hmr, hη₁, hfraction]
  have hscale : fraction * (Real.sqrt 2 / 2) ≤ fraction * η ^ 2 / (M - fraction) := by
    apply (le_div_iff₀ hMfraction).2
    calc
      _ ≤ fraction * (Real.sqrt 2 / 2) * (2 * η) :=
        mul_le_mul_of_nonneg_left hMbound (by positivity)
      _ = fraction * (Real.sqrt 2 * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hη hη₀).trans_eq (by ring)) hfraction
  have hden : 0 < 2 * (1 - fraction) := by positivity
  have hfrac : fraction / (2 * (1 - fraction) * M) ≤ fraction / (2 * (1 - fraction)) :=
    div_le_div_of_nonneg_left hfraction hden
      ((le_mul_iff_one_le_right hden).2 hM)
  have hcoef : (2 - 3 * fraction) / (2 * (1 - fraction)) ≤
      1 - fraction / (2 * (1 - fraction) * M) := by
    calc
      _ = 1 - fraction / (2 * (1 - fraction)) := by field_simp [hfraction₀.ne']; ring
      _ ≤ _ := sub_le_sub_left hfrac _
  have hprod := mul_le_mul hscale hcoef
    (div_nonneg (by linarith only [hfraction₂]) hden.le)
    (div_nonneg (mul_nonneg hfraction (sq_nonneg η)) hMfraction.le)
  have hs₂ : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have he : (fraction * (Real.sqrt 2 / 2)) * ((2 - 3 * fraction) / (2 * (1 - fraction))) =
      fraction * (2 - 3 * fraction) / (2 * Real.sqrt 2 * (1 - fraction)) := by
    field_simp [hfraction₀.ne', hs.ne']
    nlinarith only [congrArg (fun w : ℝ => fraction * (2 - 3 * fraction) * w) hs₂]
  rw [he] at hprod
  simpa only [neg_mul] using neg_le_neg hprod

private theorem affineScaling_decrease_endpoint {N t η : ℝ}
    (hN : 2 ≤ N) (ht : 0 < t) (htr : t ≤ η) (hrt : η ≤ N * t) (hη : Real.sqrt 2 ≤ η) :
    -((2 / 3 : ℝ) * η ^ 2 / ((1 + t) - 2 / 3)) *
        (1 - (2 / 3) / (2 * (1 - 2 / 3) * (1 + t))) ≤ -(Real.sqrt 2 / (3 * N)) := by
  have hs₁ : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hη₁ : 1 ≤ η := hs₁.trans hη
  have hη₀ : 0 ≤ η := zero_le_one.trans hη₁
  have hN₀ : 0 < N := by linarith
  have hmul₁ : 1 + t ≤ 2 * η := by linarith
  have hmul₂ : 1 + 3 * t ≤ 3 * N * t := by
    have ha : 1 ≤ N * t := hη₁.trans hrt
    have hb : 3 * t ≤ (2 * N) * t :=
      mul_le_mul_of_nonneg_right (by linarith only [hN]) ht.le
    linarith only [ha, hb]
  have hprod := mul_le_mul hmul₁ hmul₂ (by positivity : 0 ≤ 1 + 3 * t)
    (by positivity : 0 ≤ 2 * η)
  have hb : η / (3 * N) ≤ 2 * η ^ 2 * t / ((1 + t) * (1 + 3 * t)) := by
    apply (le_div_iff₀ (by positivity : 0 < (1 + t) * (1 + 3 * t))).2
    calc
      _ ≤ (η / (3 * N)) * ((2 * η) * (3 * N * t)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by field_simp [hN₀.ne']
  have hbound := (div_le_div_of_nonneg_right hη (by positivity : 0 ≤ 3 * N)).trans hb
  have h1 : (1 + t : ℝ) ≠ 0 := by positivity
  have h2 : (1 + t - 2 / 3 : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have h3 : (1 + 3 * t : ℝ) ≠ 0 := by positivity
  have h3' : (1 + t * 3 : ℝ) ≠ 0 := by positivity
  have he : -((2 / 3 : ℝ) * η ^ 2 / ((1 + t) - 2 / 3)) *
      (1 - (2 / 3) / (2 * (1 - 2 / 3) * (1 + t))) =
      -(2 * η ^ 2 * t / ((1 + t) * (1 + 3 * t))) := by
    field_simp [h1, h2, h3, h3']
    ring_nf
    calc
      _ = -(t * ((1 + t * 3) * (1 + t * 3)⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ h3', mul_one]
  rw [he]
  exact neg_le_neg hbound

/-- **Theorem 3.10** of [ye1997interior], under the sufficient proximity
threshold $\eta_p(x)\geq\sqrt 2$. At an exact center, the printed strict
decreases fail because the step only rescales the current iterate. The
proximity threshold also excludes instances that satisfy $\eta_p(x)\geq 1$
but violate the first printed bound, as in `Ye.theorem_3_10_counterexample`. -/
theorem theorem_3_10 [Nonempty n] (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {c x : n → ℝ} {y : m → ℝ}
    (hx : x ∈ primalAnalyticCone A) (hy : y ∈ strictAnalyticPolytope A c)
    (hnorm : c ⬝ᵥ x = (Fintype.card n : ℝ))
    (hη : Real.sqrt 2 ≤ primalCenterProximity A c x) {fraction : ℝ}
    (hfraction : 0 < fraction) (hfraction₂ : fraction ≤ 2 / 3) :
    let u := affineScalingPotentialStep A c x fraction
    let Δ := primalAnalyticPotential c u - primalAnalyticPotential c x
    u ∈ primalAnalyticCone A ∧
      (fraction < 2 / 3 →
        Δ ≤ -(fraction * (2 - 3 * fraction) / (2 * Real.sqrt 2 * (1 - fraction)))) ∧
      (fraction = 2 / 3 → Δ ≤ -(Real.sqrt 2 / (3 * (Fintype.card n : ℝ)))) := by
  let η := primalCenterProximity A c x
  let M := affineScalingPotentialSlackMax A c x
  let t := M - 1
  let N : ℝ := Fintype.card n
  have hfraction₁ : fraction < 1 := by linarith
  have hdec := affineScalingPotentialStep_decrease A hA hx hy hnorm hfraction.le hfraction₁
  have hM : 1 ≤ M := one_le_affineScalingPotentialSlackMax A hx.1 hnorm
  obtain ⟨ht, htr, hsq⟩ := affineScalingPotentialSlackMax_residual_bounds A hx.1 hnorm
  refine ⟨affineScalingPotentialStep_mem A hA hx hnorm hfraction.le hfraction₁, ?_, ?_⟩
  · intro hf
    exact hdec.trans (affineScaling_decrease_first_constant hM htr hη hfraction.le hf)
  · intro hf
    have hN : 0 < N := by positivity
    have hη₀ : 0 < η := (Real.sqrt_pos.2 (by norm_num)).trans_le hη
    have hsqpos : 0 < η ^ 2 := by positivity
    have hN₁ : 1 < N := by
      by_contra! hle
      have hprod := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t)
        (mul_nonpos_of_nonneg_of_nonpos hN.le (sub_nonpos.mpr hle))
      change η ^ 2 ≤ (N * t) ^ 2 - N * t ^ 2 at hsq
      nlinarith only [hsq, hsqpos, hprod]
    have hN₂ : 2 ≤ N := by
      change (2 : ℝ) ≤ (Fintype.card n : ℝ)
      change (1 : ℝ) < (Fintype.card n : ℝ) at hN₁
      have hn : (1 : ℕ) < Fintype.card n := by exact_mod_cast hN₁
      exact_mod_cast hn
    have hrt : η ≤ N * t := by
      apply (sq_le_sq₀ hη₀.le (mul_nonneg hN.le ht)).mp
      exact hsq.trans (sub_le_self _ (mul_nonneg hN.le (sq_nonneg t)))
    have ht₀ : 0 < t := pos_of_mul_pos_right (hη₀.trans_le hrt) hN.le
    have he := affineScaling_decrease_endpoint hN₂ ht₀ htr hrt hη
    have hMt : 1 + t = M := by dsimp only [t]; ring
    rw [hMt] at he
    dsimp only at hdec ⊢
    rw [hf] at hdec ⊢
    exact hdec.trans he

/-- The first printed bound of **Theorem 3.10** of [ye1997interior] can fail
at proximity above one. With no homogeneous equations, take $x=(1,1)$,
$c=(7/4,1/4)$, and $\lambda=1/100$. Then $\eta_p(x)^2=9/8$, the objective is
normalized, and the potential decreases by less than the printed amount. -/
theorem theorem_3_10_counterexample :
    let A : Matrix Empty (Fin 2) ℝ := 0
    let c : Fin 2 → ℝ := ![7 / 4, 1 / 4]
    let x : Fin 2 → ℝ := fun _ => 1
    LinearIndependent ℝ A ∧
      x ∈ primalAnalyticCone A ∧
      (0 : Empty → ℝ) ∈ strictAnalyticPolytope A c ∧
      c ⬝ᵥ x = (Fintype.card (Fin 2) : ℝ) ∧
      1 ≤ primalCenterProximity A c x ∧
      -((1 / 100 : ℝ) * (2 - 3 * (1 / 100)) /
        (2 * Real.sqrt 2 * (1 - 1 / 100))) <
          primalAnalyticPotential c (affineScalingPotentialStep A c x (1 / 100)) -
            primalAnalyticPotential c x := by
  let A : Matrix Empty (Fin 2) ℝ := 0
  let c : Fin 2 → ℝ := ![7 / 4, 1 / 4]
  let x : Fin 2 → ℝ := fun _ => 1
  let u := affineScalingPotentialStep A c x (1 / 100)
  have hx : x ∈ primalAnalyticCone A := ⟨by simp [A], fun _ => by norm_num [x]⟩
  have hy : (0 : Empty → ℝ) ∈ strictAnalyticPolytope A c := by
    intro i
    fin_cases i <;> norm_num [polytopeSlack, c]
  have hc : c ⬝ᵥ x = 2 := by norm_num [dotProduct, Fin.sum_univ_two, c, x]
  have hs : primalSlackProjection A c x = c := by
    rw [primalSlackProjection_eq_polytopeSlack]
    simp [polytopeSlack, A]
  have hetaSq : primalCenterProximity A c x ^ 2 = 9 / 8 := by
    change ‖(WithLp.toLp 2 (fun i => x i * primalSlackProjection A c x i - 1) :
      EuclideanSpace ℝ (Fin 2))‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2, hs]
    norm_num [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, c, x]
  have heta : 1 ≤ primalCenterProximity A c x := by
    apply (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
    change (1 : ℝ) ^ 2 ≤ primalCenterProximity A c x ^ 2
    rw [hetaSq]
    norm_num
  have hcn : c ⬝ᵥ x = (Fintype.card (Fin 2) : ℝ) := hc.trans (by norm_num)
  refine ⟨linearIndependent_empty_type, hx, hy, hcn, heta, ?_⟩
  have hM : affineScalingPotentialSlackMax A c x = 7 / 4 := by
    let v : Fin 2 → ℝ := fun i => x i * primalSlackProjection A c x i
    change Finset.univ.sup' Finset.univ_nonempty v = _
    apply le_antisymm
    · apply (Finset.sup'_le_iff _ _).2
      intro i _
      fin_cases i <;> norm_num [v, hs, c, x]
    · calc
        _ = v 0 := by norm_num [v, hs, c, x]
        _ ≤ _ := Finset.le_sup' v (Finset.mem_univ (0 : Fin 2))
  have hu₀ : u 0 = 1 - 1 / 100 := by
    dsimp only [u]
    rw [affineScalingPotentialStep_apply, hM, hs]
    norm_num [x, c]
  have hu₁ : u 1 = 1 - 1 / 700 := by
    dsimp only [u]
    rw [affineScalingPotentialStep_apply, hM, hs]
    norm_num [x, c]
  have hcu : c ⬝ᵥ u = 2 * (1 - 1 / 112) := by
    norm_num [dotProduct, Fin.sum_univ_two, hu₀, hu₁, c]
  have hpot : primalAnalyticPotential c u - primalAnalyticPotential c x =
      2 * Real.log (1 - 1 / 112) - (Real.log (1 - 1 / 100) + Real.log (1 - 1 / 700)) := by
    simp only [primalAnalyticPotential, dualAnalyticPotential, hc, hcu, Fintype.card_fin,
      Nat.cast_ofNat, Fin.sum_univ_two, hu₀, hu₁, x, Real.log_one, add_zero, sub_zero]
    rw [Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hlog₁ := Real.sub_sq_div_le_log_one_add_of_neg_le
    (by norm_num : (0 : ℝ) ≤ 1 / 100) (x := -(1 / 112)) (by norm_num) (by norm_num)
  rw [← sub_eq_add_neg] at hlog₁
  have hlog₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 100)
  have hlog₃ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 700)
  have hsqrt : Real.sqrt 2 ≤ 10 / 7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hden : 2 * Real.sqrt 2 * (1 - 1 / 100) ≤ 2 * (10 / 7 : ℝ) * (1 - 1 / 100) := by
    gcongr
  have hratio := div_le_div_of_nonneg_left
    (by norm_num : (0 : ℝ) ≤ (1 / 100) * (2 - 3 * (1 / 100)))
    (by positivity : 0 < 2 * Real.sqrt 2 * (1 - 1 / 100)) hden
  apply (neg_le_neg hratio).trans_lt
  change _ < primalAnalyticPotential c u - primalAnalyticPotential c x
  rw [hpot]
  linarith only [hlog₁, hlog₂, hlog₃]

end Ye
