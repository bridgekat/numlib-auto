/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.MetricSpace.Fejer
import Numlib.Topology.MetricSpace.LinearRate

/-!
# Linear convergence from residual decrease and a local bound

Sufficient decrease forces successive displacements to vanish. A
local estimate for the next residual gives a geometric residual bound.
The geometric bound on successive displacements gives convergence and
a geometric bound on the distance to the limit.
-/

open Filter Metric Set
open scoped Topology

variable {X : Type*} [MetricSpace X]

/-- R-linear convergence of a shifted tail implies R-linear convergence of the original sequence. -/
theorem IsRLinearConvergence.of_tail {x : ℕ → X} {a : X} {N : ℕ}
    (h : IsRLinearConvergence (fun k ↦ x (N + k)) a) : IsRLinearConvergence x a := by
  obtain ⟨C, hC, q, hq, hout⟩ := h
  obtain ⟨j, hj⟩ := eventually_atTop.mp hout
  refine ⟨C / q ^ N, div_pos hC (pow_pos hq.1 _), q, hq, ?_⟩
  apply eventually_atTop.mpr
  refine ⟨N + j, fun k hk ↦ ?_⟩
  have hkn : N ≤ k := by omega
  have hkj : j ≤ k - N := by omega
  have hi := hj (k - N) hkj
  have he : N + (k - N + 1) = k + 1 := by omega
  change dist (x (N + (k - N + 1))) a ≤ _ at hi
  rw [he] at hi
  refine hi.trans_eq ?_
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (pow_ne_zero _ hq.1.ne')).mpr
  calc
    C * q ^ (k - N) * q ^ N = C * (q ^ (k - N) * q ^ N) := by ring
    _ = C * q ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]

/-- Sufficient residual decrease and an upper estimate by the squared displacement
give an R-linear residual rate and an R-linear rate to a fixed point in a
closed invariant domain. -/
theorem rLinear_of_residual_decrease [CompleteSpace X]
    {D : Set X} {Φ : X → X} {ψ : X → ℝ} {x : ℕ → X}
    (hD : IsClosed D) (hΦ : ContinuousOn Φ D) (hψ : ∀ z ∈ D, 0 ≤ ψ z)
    (hx : ∀ k, x k ∈ D) (hstep : ∀ k, x (k + 1) = Φ (x k))
    {η₁ η₂ δ : ℝ} (h₁ : 0 < η₁) (h₂ : 0 < η₂) (hδ : 0 < δ)
    (hdecrease : ∀ z ∈ D, ψ (Φ z) ≤ ψ z - η₁ * dist z (Φ z) ^ 2)
    (hlocal : ∀ z ∈ D, dist z (Φ z) ≤ δ →
      min (ψ z) (ψ (Φ z)) ≤ η₂ * dist z (Φ z) ^ 2) :
    IsRLinearConvergence (fun k ↦ ψ (x k)) 0 ∧
      ∃ a ∈ D, Φ a = a ∧ IsRLinearConvergence x a := by
  let v (k : ℕ) := ψ (x k)
  let u (k : ℕ) := dist (x k) (x (k + 1))
  have hv (k : ℕ) : 0 ≤ v k := hψ _ (hx k)
  have hdec (k : ℕ) : v (k + 1) ≤ v k - η₁ * u k ^ 2 := by
    simpa only [v, u, hstep] using hdecrease (x k) (hx k)
  have hlim := tendsto_zero_of_le_sub_sq h₁
    (⟨0, by rintro _ ⟨k, rfl⟩; exact hv k⟩ : BddBelow (range v))
    (fun k ↦ dist_nonneg) hdec
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (ge_mem_nhds hδ))
  let q := η₂ / (η₁ + η₂)
  have hden : 0 < η₁ + η₂ := add_pos h₁ h₂
  have hq : q ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos h₂ hden, (div_lt_one hden).mpr (lt_add_of_pos_left _ h₁)⟩
  have hqEq : q * (η₁ + η₂) = η₂ := div_mul_cancel₀ _ hden.ne'
  have hlinear (k : ℕ) (hk : N ≤ k) : v (k + 1) ≤ q * v k := by
    have ha := hlocal (x k) (hx k) (by
      rw [← hstep k]
      exact hN k hk)
    change min (v k) (ψ (Φ (x k))) ≤ _ at ha
    rw [← hstep k] at ha
    change min (v k) (v (k + 1)) ≤ η₂ * u k ^ 2 at ha
    have hle : v (k + 1) ≤ v k :=
      (hdec k).trans (sub_le_self _ (mul_nonneg h₁.le (sq_nonneg _)))
    rw [min_eq_right hle] at ha
    have hm : (η₁ + η₂) * v (k + 1) ≤ η₂ * v k := by
      linarith only [mul_le_mul_of_nonneg_left ha h₁.le,
        mul_le_mul_of_nonneg_left (hdec k) h₂.le]
    apply (mul_le_mul_iff_right₀ hden).mp
    linarith only [hm, congrArg (fun w : ℝ ↦ w * v k) hqEq]
  let C := v N + 1
  have hC : 0 < C := by dsimp [C]; linarith only [hv N]
  have hpow (k : ℕ) : v (N + k) ≤ C * q ^ k := by
    induction k with
    | zero =>
      simp only [add_zero, pow_zero, mul_one, C]
      linarith
    | succ k hk =>
      have hh := (hlinear (N + k) (Nat.le_add_right _ _)).trans
        (mul_le_mul_of_nonneg_left hk hq.1.le)
      rw [pow_succ]
      convert hh using 1
      ring
  let r := Real.sqrt q
  have hr : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hq.1,
      (Real.sqrt_lt hq.1.le (by norm_num : 0 ≤ (1 : ℝ))).mpr (by simpa using hq.2)⟩
  have hr2 : r ^ 2 = q := Real.sq_sqrt hq.1.le
  let A := Real.sqrt (C / η₁)
  have hA : 0 < A := Real.sqrt_pos.mpr (div_pos hC h₁)
  have hAsq : A ^ 2 = C / η₁ := Real.sq_sqrt (div_nonneg hC.le h₁.le)
  have hu (k : ℕ) : u (N + k) ≤ A * r ^ k := by
    apply (sq_le_sq₀ dist_nonneg (mul_nonneg hA.le (pow_nonneg hr.1.le _))).mp
    rw [mul_pow, hAsq, ← pow_mul, mul_comm k 2, pow_mul, hr2, div_mul_eq_mul_div,
      le_div_iff₀ h₁]
    have hh := hdec (N + k)
    linarith only [hh, hv (N + k + 1), hpow k]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric r A hr.2 (f := fun k ↦ x (N + k)) hu)
  have htailV : IsRLinearConvergence (fun k ↦ v (N + k)) 0 := by
    refine ⟨C, hC, q, hq, Eventually.of_forall fun k ↦ ?_⟩
    rw [dist_zero_right, Real.norm_of_nonneg (hv _)]
    exact (hpow (k + 1)).trans (by
      rw [pow_succ, ← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg hC.le (pow_nonneg hq.1.le _)) hq.2.le)
  have htailX : IsRLinearConvergence (fun k ↦ x (N + k)) a := by
    refine ⟨A / (1 - r), div_pos hA (sub_pos.mpr hr.2), r, hr,
      Eventually.of_forall fun k ↦ ?_⟩
    have hh := dist_le_of_le_geometric_of_tendsto r A hr.2
      (f := fun k ↦ x (N + k)) hu ha (k + 1)
    refine hh.trans ?_
    rw [pow_succ, ← mul_assoc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (mul_nonneg hA.le (pow_nonneg hr.1.le k)) hr.2.le)
      (sub_nonneg.mpr hr.2.le)
  have hxlim := htailX.of_tail.tendsto
  have haD := hD.mem_of_tendsto hxlim (Eventually.of_forall hx)
  have hlimΦ : Tendsto (Φ ∘ x) atTop (𝓝 (Φ a)) := by
    have hΦa : Tendsto Φ (𝓝[D] a) (𝓝 (Φ a)) := hΦ a haD
    exact hΦa.comp (tendsto_nhdsWithin_iff.mpr ⟨hxlim, Eventually.of_forall hx⟩)
  have hsame : Φ ∘ x = fun k ↦ x (k + 1) := funext fun k ↦ (hstep k).symm
  rw [hsame] at hlimΦ
  exact ⟨htailV.of_tail, a, haD, tendsto_nhds_unique hlimΦ
    (hxlim.comp (tendsto_add_atTop_nat 1)), htailX.of_tail⟩
