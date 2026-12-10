/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.Deriv.Taylor
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.Section02

/-!
# Elman, Silvester and Wathen, Chapter 10: Accuracy of the endpoint trapezoidal discretization

The wind in (10.31) has a quantitative error bound for unequal adjacent steps. The
endpoint-to-midpoint convection correction is the product of two endpoint changes. The trapezoidal
residual of a smooth exact trajectory is cubic in the step length. The extrapolated weak momentum
residual includes both errors. A dissipative linear semidiscretization gives a cumulative
second-order error bound on a finite time interval. This material accompanies Chapter 10 of
[elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter10

open Set TopologicalSpace
open scoped InnerProductSpace

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Equation (10.31)** of [elman2014finite]. The error of the extrapolated
endpoint wind is at most $M k_{\rm new}(k_{\rm old}+k_{\rm new})/2$ when $M$
bounds the second time derivative on the two slabs. -/
theorem endpoint_tr_extrapolation_error {a b c M : ℝ} (hab : a < b) (hbc : b ≤ c)
    {u u' u'' : ℝ → E}
    (hu : ∀ s ∈ Icc a c, HasDerivWithinAt u (u' s) (Icc a c) s)
    (hu' : ∀ s ∈ Icc a c, HasDerivWithinAt u' (u'' s) (Icc a c) s)
    (hM : ∀ s ∈ Icc a c, ‖u'' s‖ ≤ M) :
    ‖equation_10_31 (b - a) (c - b) (u a) (u b) - u c‖ ≤ M * (c - b) * (c - a) / 2 := by
  have hleft : Icc a b ⊆ Icc a c := Icc_subset_Icc_right hbc
  have hright : Icc b c ⊆ Icc a c := Icc_subset_Icc_left hab.le
  let r₀ := u a - u b - (a - b) • u' b
  let r₁ := u c - u b - (c - b) • u' b
  have h₀ : ‖r₀‖ ≤ M * (b - a) ^ 2 / 2 :=
    norm_sub_sub_smul_le_mul_sq_div_two' hab.le
      (fun s hs => (hu s (hleft hs)).mono hleft)
      (fun s hs => (hu' s (hleft hs)).mono hleft) (fun s hs => hM s (hleft hs))
  have h₁ : ‖r₁‖ ≤ M * (c - b) ^ 2 / 2 :=
    norm_sub_sub_smul_le_mul_sq_div_two hbc
      (fun s hs => (hu s (hright hs)).mono hright)
      (fun s hs => (hu' s (hright hs)).mono hright) (fun s hs => hM s (hright hs))
  let q := (c - b) / (b - a)
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hbc) (sub_pos.mpr hab).le
  have hqk : q * (a - b) = -(c - b) := by
    dsimp [q]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  have he : equation_10_31 (b - a) (c - b) (u a) (u b) - u c = (-q) • r₀ + -r₁ := by
    change (1 + q) • u b - q • u a - u c = (-q) • r₀ + -r₁
    simp only [r₀, r₁, smul_sub, smul_smul, neg_mul, hqk, neg_neg]
    module
  rw [he]
  calc
    _ ≤ ‖(-q) • r₀‖ + ‖-r₁‖ := norm_add_le _ _
    _ = q * ‖r₀‖ + ‖r₁‖ := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg hq, norm_neg]
    _ ≤ q * (M * (b - a) ^ 2 / 2) + M * (c - b) ^ 2 / 2 :=
      add_le_add (mul_le_mul_of_nonneg_left h₀ hq) h₁
    _ = M * (c - b) * (c - a) / 2 := by
      dsimp [q]
      field_simp [sub_ne_zero.mpr hab.ne']
      ring

/-- The unscaled one-step defect for endpoint trapezoidal integration. -/
noncomputable def trapezoidStepDefect (k : ℝ) (old next oldRate nextRate : E) : E :=
  next - old - (k / 2) • (oldRate + nextRate)

/-- **Section 10.2.3** of [elman2014finite]. The exact trajectory has a
trapezoidal step defect bounded by $M k^3/12$ if its third derivative has norm
at most $M$ on the time slab. -/
theorem trapezoidStepDefect_le {a b M : ℝ} (hab : a ≤ b)
    {u u' u'' u''' : ℝ → E}
    (hu : ∀ s ∈ Icc a b, HasDerivWithinAt u (u' s) (Icc a b) s)
    (hu' : ∀ s ∈ Icc a b, HasDerivWithinAt u' (u'' s) (Icc a b) s)
    (hu'' : ∀ s ∈ Icc a b, HasDerivWithinAt u'' (u''' s) (Icc a b) s)
    (hM : ∀ s ∈ Icc a b, ‖u''' s‖ ≤ M) :
    ‖trapezoidStepDefect (b - a) (u a) (u b) (u' a) (u' b)‖ ≤ M * (b - a) ^ 3 / 12 :=
  norm_sub_sub_smul_add_le_mul_pow_three_div_twelve hab hu hu' hu'' hM

/-- In the endpoint rate equation (10.32), dividing the step defect by half
the step gives a second-order residual. -/
theorem trapezoidRateDefect_le {a b M : ℝ} (hab : a < b)
    {u u' u'' u''' : ℝ → E}
    (hu : ∀ s ∈ Icc a b, HasDerivWithinAt u (u' s) (Icc a b) s)
    (hu' : ∀ s ∈ Icc a b, HasDerivWithinAt u' (u'' s) (Icc a b) s)
    (hu'' : ∀ s ∈ Icc a b, HasDerivWithinAt u'' (u''' s) (Icc a b) s)
    (hM : ∀ s ∈ Icc a b, ‖u''' s‖ ≤ M) :
    ‖(2 / (b - a)) • trapezoidStepDefect (b - a) (u a) (u b) (u' a) (u' b)‖ ≤
      M * (b - a) ^ 2 / 6 := by
  have hk : 0 < b - a := sub_pos.mpr hab
  have hq : 0 ≤ 2 / (b - a) := div_nonneg (by norm_num) hk.le
  rw [norm_smul, Real.norm_of_nonneg hq]
  refine (mul_le_mul_of_nonneg_left (trapezoidStepDefect_le hab.le hu hu' hu'' hM) hq).trans_eq ?_
  field_simp [hk.ne']
  ring

private theorem convection_norm_product (C : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (w u v : E) : ‖C w u v‖ ≤ ‖C‖ * ‖w‖ * ‖u‖ * ‖v‖ := by
  calc
    _ ≤ ‖C w u‖ * ‖v‖ := (C w u).le_opNorm v
    _ ≤ (‖C w‖ * ‖u‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right ((C w).le_opNorm u) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (C.le_opNorm w) (norm_nonneg _)) (norm_nonneg _)

end NormedSpace

section Convection

open Chapter03 Chapter08

variable {d : ℕ} {Ω : Opens (FlowSpace d)}


set_option maxHeartbeats 600000 in
-- The Sobolev velocity and the three nested operator norms elaborate together.
/-- **Section 10.2.3** of [elman2014finite]. First-order changes in the wind
and velocity give a second-order difference between endpoint convection
averaging and midpoint convection, as compared after (10.33). -/
theorem endpoint_tr_midpoint_convection_error (E : NavierStokesL4Embedding Ω)
    (oldWind newWind old next v : StokesVelocity Ω)
    {k Lw Lu : ℝ}
    (hw : ‖newWind - oldWind‖ ≤ Lw * k) (hu : ‖next - old‖ ≤ Lu * k) :
    |(navierStokesConvection Ω E oldWind old v + navierStokesConvection Ω E newWind next v) / 2 -
      navierStokesConvection Ω E (thetaInterpolant (1 / 2) oldWind newWind)
        (thetaInterpolant (1 / 2) old next) v| ≤
      (‖navierStokesConvection Ω E‖ / 4) * Lw * Lu * ‖v‖ * k ^ 2 := by
  let C := navierStokesConvection Ω E
  let dw := newWind - oldWind
  let du := next - old
  have hprod : ‖C dw du v‖ ≤ ‖C‖ * ‖dw‖ * ‖du‖ * ‖v‖ :=
    convection_norm_product C dw du v
  have hprod' : ‖C‖ * ‖dw‖ * ‖du‖ * ‖v‖ ≤ ‖C‖ * (Lw * k) * (Lu * k) * ‖v‖ := by
    have hw₀ : 0 ≤ Lw * k := (norm_nonneg _).trans hw
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (norm_nonneg C))
      (norm_nonneg du)).trans (mul_le_mul_of_nonneg_left hu (mul_nonneg (norm_nonneg C) hw₀))
  rw [endpoint_tr_midpoint_convection, add_sub_cancel_left, abs_mul, abs_of_nonneg (by norm_num)]
  change (1 / 4 : ℝ) * ‖C dw du v‖ ≤ _
  calc
    _ ≤ (1 / 4 : ℝ) * (‖C‖ * (Lw * k) * (Lu * k) * ‖v‖) :=
      mul_le_mul_of_nonneg_left (hprod.trans hprod') (by norm_num)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
-- Elaborate the two velocity norms, the mass pairing and the trilinear map together.
/-- **Equations (10.31)–(10.32)** of [elman2014finite]. Inserting a smooth
velocity trajectory and a pressure satisfying the exact momentum balance at
the new endpoint gives a rate defect of second order in the largest adjacent step.
The bound separates the
trapezoidal integration and wind extrapolation errors. -/
theorem endpoint_tr_extrapolated_momentum_defect (E : NavierStokesL4Embedding Ω)
    {a b c M₂ M₃ : ℝ} (hab : a < b) (hbc : b < c)
    {u u' u'' u''' : ℝ → StokesVelocity Ω}
    (hu : ∀ s ∈ Icc a c, HasDerivWithinAt u (u' s) (Icc a c) s)
    (hu' : ∀ s ∈ Icc a c, HasDerivWithinAt u' (u'' s) (Icc a c) s)
    (hu'' : ∀ s ∈ Icc b c, HasDerivWithinAt u'' (u''' s) (Icc b c) s)
    (hM₂ : ∀ s ∈ Icc a c, ‖u'' s‖ ≤ M₂)
    (hM₃ : ∀ s ∈ Icc b c, ‖u''' s‖ ≤ M₃)
    (ν : ℝ) (p : StokesPressure Ω) (v : StokesVelocity Ω)
    (hnew : velocityMassPairing Ω (u' c) v + ν * stokesVelocityForm Ω (u c) v +
      navierStokesConvection Ω E (u c) (u c) v - stokesPressureForm Ω p v = 0) :
    let k := c - b
    let w := equation_10_31 (b - a) k (u a) (u b)
    |(2 / k) * (velocityMassPairing Ω (u c) v - velocityMassPairing Ω (u b) v) +
      ν * stokesVelocityForm Ω (u c) v + navierStokesConvection Ω E w (u c) v -
      stokesPressureForm Ω p v - velocityMassPairing Ω (u' b) v| ≤
        (‖velocityToL2 Ω‖ * (M₃ * k ^ 2 / 6)) * ‖velocityToL2 Ω v‖ +
        ‖navierStokesConvection Ω E‖ * (M₂ * k * (c - a) / 2) * ‖u c‖ * ‖v‖ := by
  intro k w
  let r := (2 / k) • trapezoidStepDefect k (u b) (u c) (u' b) (u' c)
  let C := navierStokesConvection Ω E
  let L := velocityToL2 Ω
  have hk : 0 < k := sub_pos.mpr hbc
  have hsub : Icc b c ⊆ Icc a c := Icc_subset_Icc_left hab.le
  have hr : ‖r‖ ≤ M₃ * k ^ 2 / 6 :=
    trapezoidRateDefect_le hbc (fun s hs => (hu s (hsub hs)).mono hsub)
      (fun s hs => (hu' s (hsub hs)).mono hsub) hu'' hM₃
  have hw : ‖w - u c‖ ≤ M₂ * k * (c - a) / 2 :=
    endpoint_tr_extrapolation_error hab hbc.le hu hu' hM₂
  have hmass : velocityMassPairing Ω r v =
      (2 / k) * (velocityMassPairing Ω (u c) v - velocityMassPairing Ω (u b) v) -
        velocityMassPairing Ω (u' b) v - velocityMassPairing Ω (u' c) v := by
    simp only [r, trapezoidStepDefect, velocityMassPairing, map_smul, map_sub, map_add,
      real_inner_smul_left, inner_sub_left, inner_add_left]
    field_simp [hk.ne']
    ring
  have hconv : C (w - u c) (u c) v = C w (u c) v - C (u c) (u c) v := by
    simp only [map_sub, sub_apply]
  have hid : (2 / k) * (velocityMassPairing Ω (u c) v - velocityMassPairing Ω (u b) v) +
      ν * stokesVelocityForm Ω (u c) v + C w (u c) v - stokesPressureForm Ω p v -
      velocityMassPairing Ω (u' b) v = velocityMassPairing Ω r v + C (w - u c) (u c) v := by
    rw [hmass, hconv]
    change velocityMassPairing Ω (u' c) v + ν * stokesVelocityForm Ω (u c) v +
      C (u c) (u c) v - stokesPressureForm Ω p v = 0 at hnew
    linarith only [hnew]
  change |(2 / k) * (velocityMassPairing Ω (u c) v - velocityMassPairing Ω (u b) v) +
    ν * stokesVelocityForm Ω (u c) v + C w (u c) v - stokesPressureForm Ω p v -
    velocityMassPairing Ω (u' b) v| ≤ (‖L‖ * (M₃ * k ^ 2 / 6)) * ‖L v‖ +
       ‖C‖ * (M₂ * k * (c - a) / 2) * ‖u c‖ * ‖v‖
  rw [hid]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · change |⟪L r, L v⟫_ℝ| ≤ _
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (L.le_opNorm r).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  · rw [← Real.norm_eq_abs]
    refine (convection_norm_product C _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (norm_nonneg _)) (norm_nonneg _))
      (norm_nonneg _)

end Convection

section DissipativeLinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem trapezoid_error_step (A : E →L[ℝ] E) (hA : ∀ z, 0 ≤ ⟪A z, z⟫_ℝ)
    {k : ℝ} (hk : 0 ≤ k) {e₀ e₁ r : E}
    (he : e₁ - e₀ + (k / 2) • A (e₁ + e₀) = r) :
    ‖e₁‖ ≤ ‖e₀‖ + ‖r‖ := by
  have hpair : ⟪e₁ - e₀, e₁ + e₀⟫_ℝ = ‖e₁‖ ^ 2 - ‖e₀‖ ^ 2 := by
    simp only [inner_sub_left, inner_add_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm e₀ e₁]
    ring
  have h := congrArg (fun z => ⟪z, e₁ + e₀⟫_ℝ) he
  simp only [inner_add_left, real_inner_smul_left, hpair] at h
  have hdiss := mul_nonneg (div_nonneg hk (by norm_num : (0 : ℝ) ≤ 2)) (hA (e₁ + e₀))
  have hb : ⟪r, e₁ + e₀⟫_ℝ ≤ ‖r‖ * (‖e₁‖ + ‖e₀‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
  have hs : 0 ≤ ‖e₁‖ + ‖e₀‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rcases hs.eq_or_lt with hz | hp
  · linarith [norm_nonneg e₀, norm_nonneg e₁, norm_nonneg r]
  · have hdiff : (‖e₁‖ - ‖e₀‖) * (‖e₁‖ + ‖e₀‖) ≤ ‖r‖ * (‖e₁‖ + ‖e₀‖) := by
      calc
        _ = ‖e₁‖ ^ 2 - ‖e₀‖ ^ 2 := by ring
        _ ≤ ⟪r, e₁ + e₀⟫_ℝ := by linarith only [h, hdiss]
        _ ≤ _ := hb
    linarith only [le_of_mul_le_mul_right hdiff hp]

/-- Accumulated error of endpoint trapezoidal time stepping for a fixed
dissipative linear semidiscretization $u'+Au=f$. The steps may vary, with
maximum length bounded by $h$. The bound includes the initial error and the
sum of the local defects bounded by $M h^2(t_n-t_0)/12$. -/
theorem trapezoidLinear_accumulated_error (A : E →L[ℝ] E)
    (hA : ∀ z, 0 ≤ ⟪A z, z⟫_ℝ)
    (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ) {h M : ℝ} (hM₀ : 0 ≤ M)
    (hstep : ∀ i < n, t (i + 1) - t i ≤ h)
    (u u' u'' u''' f : ℝ → E) (U : ℕ → E)
    (hu : ∀ s ∈ Icc (t 0) (t n), HasDerivWithinAt u (u' s) (Icc (t 0) (t n)) s)
    (hu' : ∀ s ∈ Icc (t 0) (t n), HasDerivWithinAt u' (u'' s) (Icc (t 0) (t n)) s)
    (hu'' : ∀ s ∈ Icc (t 0) (t n), HasDerivWithinAt u'' (u''' s) (Icc (t 0) (t n)) s)
    (hM : ∀ s ∈ Icc (t 0) (t n), ‖u''' s‖ ≤ M)
    (hODE : ∀ s ∈ Icc (t 0) (t n), u' s = f s - A (u s))
    (hTR : ∀ i < n, trapezoidStepDefect (t (i + 1) - t i) (U i) (U (i + 1))
      (f (t i) - A (U i)) (f (t (i + 1)) - A (U (i + 1))) = 0) :
    ‖u (t n) - U n‖ ≤ ‖u (t 0) - U 0‖ + (M * h ^ 2 / 12) * (t n - t 0) := by
  let e (i : ℕ) := u (t i) - U i
  have hnode (i : ℕ) (hi : i ≤ n) : t i ∈ Icc (t 0) (t n) :=
    ⟨ht (Nat.zero_le _), ht hi⟩
  have hone (i : ℕ) (hi : i < n) :
      ‖e (i + 1)‖ ≤ ‖e i‖ + (M * h ^ 2 / 12) * (t (i + 1) - t i) := by
    let a := t i
    let b := t (i + 1)
    let k := b - a
    let r := trapezoidStepDefect k (u a) (u b) (u' a) (u' b)
    have hab : a ≤ b := ht (Nat.le_succ _)
    have hk : 0 ≤ k := sub_nonneg.mpr hab
    have hsub : Icc a b ⊆ Icc (t 0) (t n) :=
      Icc_subset_Icc (hnode i hi.le).1 (hnode (i + 1) hi).2
    have hr : ‖r‖ ≤ M * k ^ 3 / 12 :=
      trapezoidStepDefect_le hab (fun s hs => (hu s (hsub hs)).mono hsub)
        (fun s hs => (hu' s (hsub hs)).mono hsub)
        (fun s hs => (hu'' s (hsub hs)).mono hsub) (fun s hs => hM s (hsub hs))
    have hlin : e (i + 1) - e i + (k / 2) • A (e (i + 1) + e i) = r := by
      have hnum := hTR i hi
      change trapezoidStepDefect k (U i) (U (i + 1))
        (f a - A (U i)) (f b - A (U (i + 1))) = 0 at hnum
      rw [← sub_zero r, ← hnum]
      dsimp only [r, e, trapezoidStepDefect]
      rw [hODE a (hnode i hi.le), hODE b (hnode (i + 1) hi)]
      simp only [map_add, map_sub]
      module
    have hpow : k ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hk (hstep i hi) 2
    have hlocal : M * k ^ 3 / 12 ≤ (M * h ^ 2 / 12) * k := by
      calc
        _ = (M * k ^ 2 / 12) * k := by ring
        _ ≤ _ := by gcongr
    exact (trapezoid_error_step A hA hk hlin).trans (add_le_add_right (hr.trans hlocal) _)
  have hall (i : ℕ) (hi : i ≤ n) :
      ‖e i‖ ≤ ‖e 0‖ + (M * h ^ 2 / 12) * (t i - t 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hlt : i < n := hi
      calc
        _ ≤ ‖e i‖ + (M * h ^ 2 / 12) * (t (i + 1) - t i) := hone i hlt
        _ ≤ (‖e 0‖ + (M * h ^ 2 / 12) * (t i - t 0)) +
              (M * h ^ 2 / 12) * (t (i + 1) - t i) := add_le_add_left (ih hlt.le) _
        _ = _ := by ring
  exact hall n le_rfl

end DissipativeLinear

end ElmanSilvesterWathen.Chapter10
