/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Numlib.Analysis.ODE.DiscreteGronwall
import NumlibSurface.ElmanSilvesterWathen.Chapter09.NavierStokesFractionalStep

/-! # Velocity error propagation for the implicit-diffusion fractional step -/

namespace ElmanSilvesterWathen.Chapter09

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The discrete mass projection used by the pressure correction. -/
def navierStokesFractionalStepProjection (Q : Matrix n n ℝ) (B : Matrix m n ℝ) :
    Matrix n n ℝ :=
  1 - Q⁻¹ * Bᵀ * (B * Q⁻¹ * Bᵀ)⁻¹ * B

/-- The mass projection fixes every velocity with zero discrete divergence. -/
theorem navierStokesFractionalStepProjection_mulVec_of_divergence_zero
    (Q : Matrix n n ℝ) (B : Matrix m n ℝ) (u : n → ℝ) (hu : B *ᵥ u = 0) :
    navierStokesFractionalStepProjection Q B *ᵥ u = u := by
  rw [navierStokesFractionalStepProjection, sub_mulVec, one_mulVec,
    ← mulVec_mulVec, hu, mulVec_zero, sub_zero]

/-- The mass projection annihilates the pressure correction. -/
theorem navierStokesFractionalStepProjection_mul_massInverse_transpose
    (Q : Matrix n n ℝ) (B : Matrix m n ℝ) (hS : IsUnit (B * Q⁻¹ * Bᵀ)) :
    navierStokesFractionalStepProjection Q B * (Q⁻¹ * Bᵀ) = 0 := by
  rw [navierStokesFractionalStepProjection, Matrix.sub_mul, Matrix.one_mul]
  let H := Q⁻¹ * Bᵀ
  let S := B * Q⁻¹ * Bᵀ
  have h : H * S⁻¹ * B * H = H := by
    calc
      _ = H * (S⁻¹ * S) := by simp only [H, S, Matrix.mul_assoc]
      _ = H := by
        rw [Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).1 hS), Matrix.mul_one]
  exact sub_eq_zero.mpr h.symm

set_option maxHeartbeats 1300000 in
-- The two signed momentum loads are projected in the fixed velocity coefficient space.
/-- The exact projected difference of the split and comparison momentum
rows. The pressure discrepancy cancels and the old divergence-free error
is retained with coefficient one. -/
theorem navierStokesFractionalStep_projected_error_difference
    (Q A : Matrix n n ℝ) (B : Matrix m n ℝ) (ν k : ℝ)
    (hk : k ≠ 0) (hQ : IsUnit Q) (hS : IsUnit (B * Q⁻¹ * Bᵀ))
    (e₀ e₁ c d : n → ℝ) (p : m → ℝ)
    (h₀ : B *ᵥ e₀ = 0) (h₁ : B *ᵥ e₁ = 0)
    (he : navierStokesImplicitDiffusionBlock Q A ν k *ᵥ e₁ + Bᵀ *ᵥ p =
      k⁻¹ • (Q *ᵥ e₀) - c - d) :
    let W := navierStokesFractionalStepProjection Q B * Q⁻¹
    e₁ - e₀ = k • (W *ᵥ (-(ν • (A *ᵥ e₁)) - c - d)) := by
  intro W
  let P := navierStokesFractionalStepProjection Q B
  have hB : B *ᵥ (e₁ - e₀) = 0 := by rw [mulVec_sub, h₁, h₀, sub_self]
  have hP : P *ᵥ (e₁ - e₀) = e₁ - e₀ :=
    navierStokesFractionalStepProjection_mulVec_of_divergence_zero Q B _ hB
  have hQW : W * Q = P := by
    dsimp only [W, P]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).1 hQ),
      Matrix.mul_one]
  have hBW : W * Bᵀ = 0 := by
    dsimp only [W]
    rw [Matrix.mul_assoc]
    exact navierStokesFractionalStepProjection_mul_massInverse_transpose Q B hS
  have hm :
      k⁻¹ • (Q *ᵥ (e₁ - e₀)) = -(ν • (A *ᵥ e₁)) - c - d - Bᵀ *ᵥ p := by
    calc
      _ = (navierStokesImplicitDiffusionBlock Q A ν k *ᵥ e₁ + Bᵀ *ᵥ p) -
          k⁻¹ • (Q *ᵥ e₀) - ν • (A *ᵥ e₁) - Bᵀ *ᵥ p := by
        simp only [navierStokesImplicitDiffusionBlock, add_mulVec, smul_mulVec,
          mulVec_sub, smul_sub]
        abel
      _ = _ := by rw [he]; abel
  have hs := congrArg (fun x : n → ℝ => k • (W *ᵥ x)) hm
  rw [mulVec_smul, smul_smul, mul_inv_cancel₀ hk, one_smul,
    mulVec_mulVec, hQW, hP, mulVec_sub, mulVec_mulVec, hBW, zero_mulVec, sub_zero] at hs
  exact hs

set_option maxHeartbeats 1500000 in
-- Take Euclidean norms after applying the exact fixed mass projection.
/-- For (k ν ‖W A‖ ≤ 1/2), a Lipschitz bound on the projected
convection discrepancy and an order-(k) load defect give a first-order
stability recurrence and a quadratic local velocity error. -/
theorem navierStokesFractionalStep_projected_error_bound
    (W A : Matrix n n ℝ) {ν k L D : ℝ}
    (hν : 0 ≤ ν) (hk : 0 ≤ k) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hsmall : k * (ν * ‖W * A‖) ≤ 1 / 2)
    (e₀ e₁ c d : n → ℝ)
    (he : e₁ - e₀ = k • (W *ᵥ (-(ν • (A *ᵥ e₁)) - c - d)))
    (hc : ‖toLp 2 (W *ᵥ c)‖ ≤ L * ‖toLp 2 e₀‖)
    (hd : ‖toLp 2 (W *ᵥ d)‖ ≤ k * D) :
    ‖toLp 2 e₁‖ ≤ (1 + 2 * k * (ν * ‖W * A‖ + L)) * ‖toLp 2 e₀‖ +
      2 * k ^ 2 * D := by
  let a := ν * ‖W * A‖
  let x := ‖toLp 2 e₀‖
  let y := ‖toLp 2 e₁‖
  have ha : 0 ≤ a := mul_nonneg hν (norm_nonneg _)
  have hx : 0 ≤ x := norm_nonneg _
  have hA : ‖toLp 2 ((W * A) *ᵥ e₁)‖ ≤ ‖W * A‖ * y :=
    l2_opNorm_mulVec (W * A) (toLp 2 e₁)
  have hkbound : ‖toLp 2 (e₁ - e₀)‖ ≤ k * (a * y + L * x + k * D) := by
    rw [he, mulVec_sub, mulVec_sub, mulVec_neg, mulVec_smul, mulVec_mulVec, ← neg_smul]
    change ‖k • (-ν • toLp 2 ((W * A) *ᵥ e₁) -
      toLp 2 (W *ᵥ c) - toLp 2 (W *ᵥ d))‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
    apply mul_le_mul_of_nonneg_left _ hk
    calc
      _ ≤ ‖-ν • toLp 2 ((W * A) *ᵥ e₁)‖ +
          ‖toLp 2 (W *ᵥ c)‖ + ‖toLp 2 (W *ᵥ d)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hν]
        exact add_le_add
          (add_le_add ((mul_le_mul_of_nonneg_left hA hν).trans_eq (mul_assoc _ _ _).symm) hc) hd
  have ht : y ≤ x + k * (a * y + L * x + k * D) := by
    have htri := norm_le_norm_sub_add (toLp 2 e₁) (toLp 2 e₀)
    exact htri.trans (calc
      _ = x + ‖toLp 2 (e₁ - e₀)‖ := add_comm _ _
      _ ≤ _ := add_le_add_right hkbound x)
  change y ≤ (1 + 2 * k * (a + L)) * x + 2 * k ^ 2 * D
  by_cases hxy : y ≤ x
  · refine hxy.trans ?_
    calc
      _ ≤ (1 + 2 * k * (a + L)) * x := by
        nth_rw 1 [← one_mul x]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hx
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hδ : 0 ≤ y - x := (sub_pos.mpr (lt_of_not_ge hxy)).le
    have hhalf : 0 ≤ 1 / 2 - k * a := sub_nonneg.mpr hsmall
    nlinarith only [ht, mul_nonneg hhalf hδ]

private theorem split_error_recurrence_bound {g : ℕ → ℝ} {N : ℕ} {k L D : ℝ}
    (h₀ : 0 ≤ g 0) (hk : 0 ≤ k) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hstep : ∀ j < N, g (j + 1) ≤ (1 + k * L) * g j + k ^ 2 * D)
    {m : ℕ} (hm : m ≤ N) :
    g m ≤ (g 0 + m * k ^ 2 * D) * Real.exp (m * k * L) := by
  have hsum : ∀ j ≤ N, g j ≤ g 0 + j * k * (k * D) + k * L * ∑ s ∈ Finset.range j, g s := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hstep j (by omega)
      have hi := ih (by omega)
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [h, hi]
  have h := Gronwall.discrete_sum_const_of_le h₀ hk (mul_nonneg hk hD) hL hsum hm
  convert h using 2
  ring


set_option maxHeartbeats 4500000 in
-- Combine the fixed-grid pressure estimate and the projected recurrence at every step.
/-- With fixed divergence data and bounded physical coefficient loads, the
split trajectory has a global first-order velocity error at a fixed
spatial discretization. The comparison momentum row can have an
order-`k` consistency defect and the two explicit convection loads must
satisfy the stated Lipschitz comparison. -/
theorem navierStokesFractionalStep_fixedGrid_globalTimeError
    (Q A : Matrix n n ℝ) (B : Matrix m n ℝ)
    {ν k q₀ : ℝ} (hν : 0 ≤ ν) (hk : 0 < k) (hq₀ : 0 < q₀)
    (hQu : IsUnit Q) (hS : IsUnit (B * Q⁻¹ * Bᵀ))
    (hQ : ∀ x : n → ℝ, q₀ * ‖toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ (Q *ᵥ x))
    (hA : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x))
    (g : m → ℝ) (N : ℕ)
    (splitWind refWind : ℕ → Matrix n n ℝ)
    (force splitVel refVel intermediate defect : ℕ → n → ℝ)
    (splitPressure refPressure : ℕ → m → ℝ)
    (hinit : B *ᵥ splitVel 0 = g)
    (hdiv : ∀ j ≤ N, B *ᵥ refVel j = g)
    (hinter : ∀ j < N, navierStokesImplicitDiffusionBlock Q A ν k *ᵥ intermediate j =
      navierStokesExplicitConvectionLoad Q (splitWind j) k (splitVel j) (force j))
    (hpressure : ∀ j < N, (k • (B * Q⁻¹ * Bᵀ)) *ᵥ splitPressure j = B *ᵥ intermediate j - g)
    (hsplit : ∀ j < N, splitVel (j + 1) = intermediate j - (k • Q⁻¹) *ᵥ (Bᵀ *ᵥ splitPressure j))
    (href : ∀ j < N, navierStokesImplicitDiffusionBlock Q A ν k *ᵥ refVel (j + 1) +
      Bᵀ *ᵥ refPressure j =
      navierStokesExplicitConvectionLoad Q (refWind j) k (refVel j) (force j) + defect j)
    {L D R : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hconv : ∀ j < N, ‖toLp 2 (splitWind j *ᵥ splitVel j - refWind j *ᵥ refVel j)‖ ≤
      L * ‖toLp 2 (splitVel j - refVel j)‖)
    (hdefect : ∀ j < N, ‖toLp 2 (defect j)‖ ≤ k * D)
    (hr : ∀ j < N, ‖toLp 2 (force j - splitWind j *ᵥ splitVel j - ν • (A *ᵥ splitVel j))‖ ≤ R)
    (hsmall : k * (ν * ‖(navierStokesFractionalStepProjection Q B * Q⁻¹) * A‖) ≤ 1 / 2) :
    let W := navierStokesFractionalStepProjection Q B * Q⁻¹
    let C := ν * ‖W * (A * Q⁻¹ * Bᵀ)‖ * (‖(B * Q⁻¹ * Bᵀ)⁻¹ * B‖ / q₀ * R) + ‖W‖ * D
    let Λ := ν * ‖W * A‖ + ‖W‖ * L
    ∀ m ≤ N,
      ‖toLp 2 (splitVel m - refVel m)‖ ≤
        (‖toLp 2 (splitVel 0 - refVel 0)‖ + m * k ^ 2 * (2 * C)) *
          Real.exp (m * k * (2 * Λ)) := by
  intro W C Λ m hm
  let F := navierStokesImplicitDiffusionBlock Q A ν k
  let S := B * Q⁻¹ * Bᵀ
  let J := A * Q⁻¹ * Bᵀ
  let P := ‖S⁻¹ * B‖ / q₀ * R
  let e (j : ℕ) := splitVel j - refVel j
  have hsplitRows (j : ℕ) (hj : j < N) :
      B *ᵥ splitVel (j + 1) = g ∧ F *ᵥ splitVel (j + 1) + Bᵀ *ᵥ splitPressure j =
        navierStokesExplicitConvectionLoad Q (splitWind j) k (splitVel j) (force j) -
          (k * ν) • (J *ᵥ splitPressure j) := by
    rw [hsplit j hj]
    exact navierStokesFractionalStep_implicitDiffusion Q A B ν k hk.ne' hQu
      (splitWind j) (splitVel j) (force j) (intermediate j) g (splitPressure j)
      (hinter j hj) (hpressure j hj)
  have hds (j : ℕ) (hj : j ≤ N) : B *ᵥ splitVel j = g := by
    cases j with
    | zero => exact hinit
    | succ j => exact (hsplitRows j (by omega)).1
  have hde (j : ℕ) (hj : j ≤ N) : B *ᵥ e j = 0 := by
    change B *ᵥ (splitVel j - refVel j) = 0
    rw [mulVec_sub, hds j hj, hdiv j hj, sub_self]
  have hcb : 0 ≤ C := by dsimp only [C]; positivity
  have hΛb : 0 ≤ Λ := by dsimp only [Λ]; positivity
  have hstep (j : ℕ) (hj : j < N) :
      ‖toLp 2 (e (j + 1))‖ ≤ (1 + k * (2 * Λ)) * ‖toLp 2 (e j)‖ + k ^ 2 * (2 * C) := by
    let c := splitWind j *ᵥ splitVel j - refWind j *ᵥ refVel j
    let d := (k * ν) • (J *ᵥ splitPressure j) + defect j
    have hrows := (hsplitRows j hj).2
    have hrow : F *ᵥ e (j + 1) + Bᵀ *ᵥ (splitPressure j - refPressure j) =
        k⁻¹ • (Q *ᵥ e j) - c - d := by
      have hsub : F *ᵥ e (j + 1) + Bᵀ *ᵥ (splitPressure j - refPressure j) =
          (F *ᵥ splitVel (j + 1) + Bᵀ *ᵥ splitPressure j) -
            (F *ᵥ refVel (j + 1) + Bᵀ *ᵥ refPressure j) := by
        simp only [e, mulVec_sub]
        abel
      rw [hsub, hrows, show F *ᵥ refVel (j + 1) + Bᵀ *ᵥ refPressure j = _ from href j hj]
      simp only [navierStokesExplicitConvectionLoad, e, c, d, mulVec_sub, smul_sub]
      abel
    have hpc : ‖toLp 2 (splitPressure j)‖ ≤ P := by
      have hp := navierStokesFractionalStep_pressure_le Q A (splitWind j) B hν hk hq₀
        hQ hA hS (splitVel j) (force j) (intermediate j) g (splitPressure j)
        (hds j (by omega)) (hinter j hj) (hpressure j hj)
      exact hp.trans (mul_le_mul_of_nonneg_left (hr j hj) (by positivity))
    have hc : ‖toLp 2 (W *ᵥ c)‖ ≤ (‖W‖ * L) * ‖toLp 2 (e j)‖ := by
      calc
        _ ≤ ‖W‖ * ‖toLp 2 c‖ := l2_opNorm_mulVec W (toLp 2 c)
        _ ≤ ‖W‖ * (L * ‖toLp 2 (e j)‖) :=
          mul_le_mul_of_nonneg_left (hconv j hj) (norm_nonneg _)
        _ = _ := (mul_assoc _ _ _).symm
    have hd : ‖toLp 2 (W *ᵥ d)‖ ≤ k * C := by
      simp only [d, mulVec_add, mulVec_smul, mulVec_mulVec]
      change ‖(k * ν) • toLp 2 ((W * J) *ᵥ splitPressure j) +
        toLp 2 (W *ᵥ defect j)‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk.le hν)]
      have hJ := (l2_opNorm_mulVec (W * J) (toLp 2 (splitPressure j))).trans
        (mul_le_mul_of_nonneg_left hpc (norm_nonneg _))
      have hd := (l2_opNorm_mulVec W (toLp 2 (defect j))).trans
        (mul_le_mul_of_nonneg_left (hdefect j hj) (norm_nonneg _))
      calc
        _ ≤ (k * ν) * (‖W * J‖ * P) + ‖W‖ * (k * D) :=
          add_le_add (mul_le_mul_of_nonneg_left hJ (mul_nonneg hk.le hν)) hd
        _ = _ := by dsimp only [C, J, P, S]; ring
    have he := navierStokesFractionalStep_projected_error_difference Q A B ν k hk.ne' hQu hS
      (e j) (e (j + 1)) c d (splitPressure j - refPressure j)
      (hde j (by omega)) (hde (j + 1) (by omega)) hrow
    have hb := navierStokesFractionalStep_projected_error_bound W A hν hk.le
      (mul_nonneg (norm_nonneg _) hL) hcb hsmall (e j) (e (j + 1)) c d he hc hd
    convert hb using 1
    dsimp only [Λ]
    ring
  exact split_error_recurrence_bound (g := fun j => ‖toLp 2 (e j)‖)
    (L := 2 * Λ) (D := 2 * C) (norm_nonneg _) hk.le
    (mul_nonneg (by norm_num) hΛb) (mul_nonneg (by norm_num) hcb) hstep hm


set_option maxHeartbeats 2200000 in
-- Use the one-dimensional mean value estimate in the velocity coefficient Hilbert space.
omit [DecidableEq m] in
/-- An exact semidiscrete momentum trajectory supplies an order-`k`
defect for the coupled implicit-diffusion comparison row. The bound
requires a Lipschitz time derivative and a Lipschitz convection load
over the time step. -/
theorem navierStokesFractionalStep_comparisonDefect_of_semidiscrete
    (Q A : Matrix n n ℝ) (B : Matrix m n ℝ) (ν t : ℝ) {k Lv Lc : ℝ}
    (hk : 0 < k) (hLv : 0 ≤ Lv)
    (u du : ℝ → EuclideanSpace ℝ n)
    (c : ℝ → n → ℝ) (p : m → ℝ) (f : n → ℝ)
    (hu : ∀ s ∈ Set.Icc t (t + k), HasDerivWithinAt u (du s) (Set.Icc t (t + k)) s)
    (hLip : ∀ s ∈ Set.Icc t (t + k), ‖du s - du (t + k)‖ ≤ Lv * |s - (t + k)|)
    (hc : ‖toLp 2 (c (t + k) - c t)‖ ≤ k * Lc)
    (hrow : Q *ᵥ ofLp (du (t + k)) + ν • (A *ᵥ ofLp (u (t + k))) +
      Bᵀ *ᵥ p + c (t + k) = f) :
    ∃ d : n → ℝ, ‖toLp 2 d‖ ≤ k * (‖Q‖ * Lv + Lc) ∧
      navierStokesImplicitDiffusionBlock Q A ν k *ᵥ ofLp (u (t + k)) + Bᵀ *ᵥ p =
        k⁻¹ • (Q *ᵥ ofLp (u t)) + f - c t + d := by
  let I := Set.Icc t (t + k)
  let v (s : ℝ) := u s - (s - t) • du (t + k)
  let δ := u (t + k) - u t - k • du (t + k)
  have hv (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt v (du s - du (t + k)) I s := by
    have hslope : HasDerivWithinAt (fun x : ℝ => x - t) 1 I s :=
      (hasDerivWithinAt_id s I).sub_const t
    change HasDerivWithinAt (u - fun y => (y - t) • du (t + k))
      (du s - du (t + k)) I s
    simpa only [one_smul] using (hu s hs).sub (hslope.smul_const (du (t + k)))
  have hbound (s : ℝ) (hs : s ∈ I) : ‖du s - du (t + k)‖ ≤ k * Lv := by
    have hspan : |s - (t + k)| ≤ k := by
      rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
      linarith only [hs.1]
    exact (hLip s hs).trans ((mul_le_mul_of_nonneg_left hspan hLv).trans_eq (mul_comm _ _))
  have hδ : ‖δ‖ ≤ k ^ 2 * Lv := by
    have ht : t ≤ t + k := le_add_of_nonneg_right hk.le
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hv hbound (convex_Icc _ _)
      (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
    have htime : t + k - t = k := by ring
    dsimp only [v] at h
    rw [sub_self, zero_smul, sub_zero, htime, Real.norm_eq_abs, abs_of_nonneg hk.le] at h
    have he : u (t + k) - k • du (t + k) - u t = δ := by dsimp only [δ]; abel
    calc
      ‖δ‖ ≤ k * Lv * k := by simpa only [he] using h
      _ = k ^ 2 * Lv := by ring
  let d := k⁻¹ • (Q *ᵥ ofLp δ) + (c t - c (t + k))
  refine ⟨d, ?_, ?_⟩
  · change ‖k⁻¹ • toLp 2 (Q *ᵥ ofLp δ) + toLp 2 (c t - c (t + k))‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hk.le)]
    have hQ := (l2_opNorm_mulVec Q δ).trans
      (mul_le_mul_of_nonneg_left hδ (norm_nonneg _))
    have hc' : ‖toLp 2 (c t - c (t + k))‖ ≤ k * Lc := by
      change ‖toLp 2 (c t) - toLp 2 (c (t + k))‖ ≤ _
      rw [norm_sub_rev]
      exact hc
    calc
      _ ≤ k⁻¹ * (‖Q‖ * (k ^ 2 * Lv)) + k * Lc :=
        add_le_add (mul_le_mul_of_nonneg_left hQ (inv_nonneg.mpr hk.le)) hc'
      _ = _ := by field_simp
  · rw [← hrow, navierStokesImplicitDiffusionBlock, add_mulVec, smul_mulVec, smul_mulVec]
    have hδ' : ofLp δ = ofLp (u (t + k)) - ofLp (u t) - k • ofLp (du (t + k)) := rfl
    simp only [d, hδ', mulVec_sub, mulVec_smul, smul_sub, smul_smul,
      inv_mul_cancel₀ hk.ne', one_smul]
    abel


end
end ElmanSilvesterWathen.Chapter09
