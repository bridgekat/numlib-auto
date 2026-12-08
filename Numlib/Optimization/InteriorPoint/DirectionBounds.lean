/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bounds on scaled interior-point directions

The primal-dual Newton scaling decomposes a residual into two vectors. Orthogonality in the
linear-programming case gives bounds on the coordinatewise product, which determines the
second-order complementarity error. Nonnegative inner product suffices for the basic norm
bound on monotone complementarity directions.
-/

namespace InteriorPoint

variable {ι : Type*} [Fintype ι]

private theorem sum_sq_le_sq_sum_of_nonneg (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∑ i, v i ^ 2 ≤ (∑ i, v i) ^ 2 := by
  rw [pow_two, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i _
  simpa only [pow_two] using mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)) (hv i)

/-- For an orthogonal decomposition $r=p+q$, the Euclidean norm of the coordinatewise
product is at most $\sqrt 2\|r\|_2^2/4$. Each product lies between $-\|r\|_2^2/4$
and the local upper bound $r_i^2/4$. -/
theorem orthogonal_mul_bounds (p q r : ι → ℝ)
    (hr : ∀ i, p i + q i = r i) (hortho : ∑ i, p i * q i = 0) :
    ‖WithLp.toLp 2 (fun i => p i * q i)‖ ≤ Real.sqrt 2 / 4 * ‖WithLp.toLp 2 r‖ ^ 2 ∧
      ∀ i, -(‖WithLp.toLp 2 r‖ ^ 2 / 4) ≤ p i * q i ∧ p i * q i ≤ r i ^ 2 / 4 := by
  let pos : ι → ℝ := fun i => max (p i * q i) 0
  let neg : ι → ℝ := fun i => max (-(p i * q i)) 0
  have hpos (i : ι) : 0 ≤ pos i := le_max_right _ _
  have hneg (i : ι) : 0 ≤ neg i := le_max_right _ _
  have hlocal (i : ι) : p i * q i ≤ r i ^ 2 / 4 := by
    rw [← hr]
    nlinarith [sq_nonneg (p i - q i)]
  have hsum : ∑ i, pos i = ∑ i, neg i := by
    have hsplit (i : ι) : p i * q i = pos i - neg i := by
      dsimp [pos, neg]
      by_cases hi : 0 ≤ p i * q i
      · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
      · rw [max_eq_right (le_of_not_ge hi), max_eq_left (neg_nonneg.mpr (le_of_not_ge hi)),
          zero_sub, neg_neg]
    simp_rw [hsplit, Finset.sum_sub_distrib, sub_eq_zero] at hortho
    exact hortho
  have hposSum : ∑ i, pos i ≤ (∑ i, r i ^ 2) / 4 := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => max_le (hlocal i) (by positivity)
  have hnegSum : ∑ i, neg i ≤ (∑ i, r i ^ 2) / 4 := hsum ▸ hposSum
  have hsq (i : ι) : (p i * q i) ^ 2 = pos i ^ 2 + neg i ^ 2 := by
    dsimp [pos, neg]
    by_cases hi : 0 ≤ p i * q i
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
      ring
    · rw [max_eq_right (le_of_not_ge hi), max_eq_left (neg_nonneg.mpr (le_of_not_ge hi))]
      ring
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  refine ⟨?_, fun i => ⟨?_, hlocal i⟩⟩
  · have hposSq : ∑ i, pos i ^ 2 ≤ ((∑ i, r i ^ 2) / 4) ^ 2 :=
      (sum_sq_le_sq_sum_of_nonneg pos hpos).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => hpos i)) hposSum _)
    have hnegSq : ∑ i, neg i ^ 2 ≤ ((∑ i, r i ^ 2) / 4) ^ 2 :=
      (sum_sq_le_sq_sum_of_nonneg neg hneg).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => hneg i)) hnegSum _)
    have hbound : (∑ i, (p i * q i) ^ 2) ≤ 2 * ((∑ i, r i ^ 2) / 4) ^ 2 := by
      simp_rw [hsq, Finset.sum_add_distrib]
      linarith
    have hsqbound : (Real.sqrt 2 / 4 * ∑ i, r i ^ 2) ^ 2 =
        2 * ((∑ i, r i ^ 2) / 4) ^ 2 := by
      rw [show Real.sqrt 2 / 4 * ∑ i, r i ^ 2 =
          Real.sqrt 2 * ((∑ i, r i ^ 2) / 4) by ring, mul_pow, Real.sq_sqrt (by norm_num)]
    have hnonneg : 0 ≤ Real.sqrt 2 / 4 * ∑ i, r i ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) hnonneg two_ne_zero).1
    rw [hsqbound]
    simpa only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using hbound
  · have hi : neg i ≤ ∑ j, neg j :=
      Finset.single_le_sum (fun j _ => hneg j) (Finset.mem_univ i)
    exact neg_le.mp ((le_max_left _ _).trans (hi.trans hnegSum))

/-- If the directional complementarity equation is $x_i d_{s,i} + s_i d_{x,i}=-x_i s_i$
with $x_i,s_i>0$ and a nonnegative primal-slack direction dot product, the sum of the
squared Euclidean norms of the reciprocally scaled directions is at most $x^T s$. -/
theorem scaled_affine_direction_norm_sq_le (x s dx ds : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hdir : ∀ i, x i * ds i + s i * dx i = -(x i * s i))
    (hmono : 0 ≤ ∑ i, dx i * ds i) :
    ‖WithLp.toLp 2 (fun i => Real.sqrt (s i / x i) * dx i)‖ ^ 2 +
        ‖WithLp.toLp 2 (fun i => Real.sqrt (x i / s i) * ds i)‖ ^ 2 ≤ ∑ i, x i * s i := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, mul_pow]
  simp_rw [Real.sq_sqrt (div_nonneg (hs _).le (hx _).le),
    Real.sq_sqrt (div_nonneg (hx _).le (hs _).le), ← Finset.sum_add_distrib]
  have hcoord (i : ι) :
      s i / x i * dx i ^ 2 + x i / s i * ds i ^ 2 + 2 * (dx i * ds i) = x i * s i := by
    have hi := congrArg (fun a : ℝ => a ^ 2) (hdir i)
    field_simp [(hx i).ne', (hs i).ne']
    linear_combination hi
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hcoord i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linarith

/-- The residual $(t-v_i)/\sqrt{v_i}$ is the target complementarity error divided by the
square root of the coordinate product. -/
noncomputable def scaledResidual (t : ℝ) (v : ι → ℝ) : ι → ℝ :=
  fun i => (t - v i) / Real.sqrt (v i)

/-- The squared norm of the scaled residual is the sum of squared errors weighted by
the reciprocal coordinate products. -/
theorem scaledResidual_norm_sq (t : ℝ) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ‖WithLp.toLp 2 (scaledResidual t v)‖ ^ 2 = ∑ i, (t - v i) ^ 2 / v i := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, scaledResidual,
    div_pow]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.sq_sqrt (hv i)]

/-- A relative Euclidean proximity bound on the diagonal products gives a squared centering
residual bound of $\eta^2\mu/(1-\eta)$. -/
theorem scaledResidual_narrow (v : ι → ℝ) {η μ : ℝ}
    (hη : 0 < η) (hη₁ : η < 1) (hμ : 0 < μ) (hv : ∀ i, 0 < v i)
    (hn : ‖WithLp.toLp 2 (fun i => v i - μ)‖ ≤ η * μ) :
    ‖WithLp.toLp 2 (InteriorPoint.scaledResidual μ v)‖ ^ 2 ≤ η ^ 2 * μ / (1 - η) := by
  have hδ : 0 < (1 - η) * μ := mul_pos (sub_pos.mpr hη₁) hμ
  have hsq : (∑ i, (v i - μ) ^ 2) ≤ (η * μ) ^ 2 := by
    simpa only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hvLower (i : ι) : (1 - η) * μ ≤ v i := by
    have hi : (v i - μ) ^ 2 ≤ ∑ j, (v j - μ) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (v j - μ)) (Finset.mem_univ i)
    have ha := (sq_le_sq₀ (abs_nonneg (v i - μ)) (mul_nonneg hη.le hμ.le)).mp
      (by simpa only [sq_abs] using hi.trans hsq)
    linarith [(abs_le.mp ha).1]
  rw [InteriorPoint.scaledResidual_norm_sq _ _ (fun i => (hv i).le)]
  calc
    ∑ i, (μ - v i) ^ 2 / v i ≤ ∑ i, (v i - μ) ^ 2 / ((1 - η) * μ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [show (μ - v i) ^ 2 = (v i - μ) ^ 2 by ring]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hδ (hvLower i)
    _ ≤ (η * μ) ^ 2 / ((1 - η) * μ) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hsq hδ.le
    _ = η ^ 2 * μ / (1 - η) := by
      field_simp [hμ.ne', (sub_pos.mpr hη₁).ne']

/-- A coordinatewise lower bound on the positive diagonal products bounds the squared
residual by the sum of those products when $\gamma\le 2(1-\eta)$. -/
theorem scaledResidual_wide (v : ι → ℝ) {η γ μ : ℝ}
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 2 * (1 - η)) (hμ : 0 < μ) (hv : ∀ i, 0 < v i)
    (hvl : ∀ i, (1 - η) * μ ≤ v i) :
    ‖WithLp.toLp 2 (InteriorPoint.scaledResidual (γ * μ) v)‖ ^ 2 ≤ ∑ i, v i := by
  rw [InteriorPoint.scaledResidual_norm_sq _ _ (fun i => (hv i).le)]
  refine Finset.sum_le_sum fun i _ => (div_le_iff₀ (hv i)).2 ?_
  have hγv : γ * μ ≤ 2 * v i := by
    nlinarith [mul_le_mul_of_nonneg_right hγ₁ hμ.le, hvl i]
  have ha : |γ * μ - v i| ≤ v i :=
    abs_le.mpr ⟨by linarith [mul_nonneg hγ hμ.le], by linarith⟩
  rw [← pow_two]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2

/-- If the normalized coordinate product lies in $[1-\eta,1+\eta]$, its scaled residual
normalized by $\sqrt\mu$ lies between $-\sqrt{1+\eta}$ and $\sqrt{1-\eta}$. -/
theorem scaledResidual_coordinate {η γ μ v : ℝ} (hη₁ : η < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 2 * (1 - η)) (hμ : 0 < μ) (hv : 0 < v)
    (hvl : (1 - η) * μ ≤ v) (hvu : v ≤ (1 + η) * μ) :
    -Real.sqrt (1 + η) ≤ (γ * μ - v) / Real.sqrt v / Real.sqrt μ ∧
      (γ * μ - v) / Real.sqrt v / Real.sqrt μ ≤ Real.sqrt (1 - η) := by
  let u := v / μ
  have hu : 0 < u := div_pos hv hμ
  have huL : 1 - η ≤ u := (le_div_iff₀ hμ).2 hvl
  have huU : u ≤ 1 + η := (div_le_iff₀ hμ).2 hvu
  have hsqrtμ := Real.sqrt_pos.2 hμ
  have hsqrtu := Real.sqrt_pos.2 hu
  have hμu : μ * u = v := by dsimp [u]; field_simp
  have hsqrtv : Real.sqrt v = Real.sqrt μ * Real.sqrt u := by
    rw [← Real.sqrt_mul hμ.le, hμu]
  have hrepl : (γ * μ - v) / Real.sqrt v / Real.sqrt μ =
      γ / Real.sqrt u - Real.sqrt u := by
    rw [hsqrtv, ← hμu]
    field_simp [hsqrtμ.ne', hsqrtu.ne']
    rw [Real.sq_sqrt hμ.le, Real.sq_sqrt hu.le]
  rw [hrepl]
  constructor
  · have hsu := Real.sqrt_le_sqrt huU
    have hquot : 0 ≤ γ / Real.sqrt u := div_nonneg hγ hsqrtu.le
    linarith
  · have hsL : 0 < Real.sqrt (1 - η) := Real.sqrt_pos.2 (sub_pos.mpr hη₁)
    have hsu := Real.sqrt_le_sqrt huL
    have hquot := div_le_div_of_nonneg_left hγ hsL hsu
    have hupper : γ / Real.sqrt (1 - η) ≤ 2 * Real.sqrt (1 - η) := by
      apply (div_le_iff₀ hsL).2
      rw [mul_assoc, ← pow_two, Real.sq_sqrt (sub_nonneg.mpr hη₁.le)]
      exact hγ₁
    linarith

end InteriorPoint
