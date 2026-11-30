/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Forms.LaxMilgram
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Picard convergence at the Oseen small-data threshold
-/

open Filter
open scoped Topology

namespace SesqForm

private theorem picard_energy_bound {ν F t : ℝ} (hν : 0 < ν) (hF : 0 ≤ F)
    (ht : 0 ≤ t) (h : ν * t ^ 2 ≤ F * t) : t ≤ F / ν := by
  rcases ht.eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact div_nonneg hF hν.le
  · apply (le_div_iff₀ hν).2
    apply le_of_mul_le_mul_right _ hpos
    nlinarith only [h]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Picard iteration for a coercive symmetric diffusion form and a skew
convection term converges through the non-strict small-data threshold.
When the steady solution saturates the energy bound, the normalized force
is its energy Riesz functional. The error is then orthogonal to the new
iterate in the energy inner product. This yields a squared-error recurrence
with a strictly positive decrease whenever the current error is positive. -/
theorem oseen_picard_tendsto_of_smallData
    (A : SesqForm ℝ V) (C : V → SesqForm ℝ V) (L : V →L[ℝ] ℝ)
    {ν F Γ α : ℝ} (hν : 0 < ν) (hF : 0 ≤ F) (hΓ : 0 ≤ Γ) (hα : 0 < α)
    (hsmall : Γ * F ≤ ν ^ 2) (hA : A.IsCoerciveWith α) (hsym : A.IsHermitian)
    (hsub : ∀ x y w v, C (x - y) w v = C x w v - C y w v)
    (hcancel : ∀ z v, C z v v = 0)
    (hload : ∀ v, |L v| ≤ F * Real.sqrt (A v v))
    (hconv : ∀ z w v, |C z w v| ≤
      Γ * Real.sqrt (A z z) * Real.sqrt (A w w) * Real.sqrt (A v v))
    (u : V) (hu : ∀ v, ν * A u v + C u u v = L v)
    (U : ℕ → V) (hU : ∀ k v, ν * A (U (k + 1)) v + C (U k) (U (k + 1)) v = L v) :
    Tendsto U atTop (𝓝 u) := by
  let G (v : V) : ℝ := Real.sqrt (A v v)
  have hcoerc := (A.isCoerciveWith_real_iff α).1 hA
  have hnon (v : V) : 0 ≤ G v := Real.sqrt_nonneg _
  have hsq (v : V) : G v ^ 2 = A v v :=
    Real.sq_sqrt ((mul_nonneg hα.le (sq_nonneg ‖v‖)).trans (hcoerc v))
  have hbound (z y : V) (hy : ∀ v, ν * A y v + C z y v = L v) : G y ≤ F / ν := by
    apply picard_energy_bound hν hF (hnon y)
    rw [hsq, ← add_zero (ν * A y y), ← hcancel z y, hy]
    exact (le_abs_self _).trans (hload y)
  have hsteady := hbound u u hu
  have hrate : Γ * G u ≤ ν := by
    calc
      _ ≤ Γ * (F / ν) := mul_le_mul_of_nonneg_left hsteady hΓ
      _ = (Γ * F) / ν := by ring
      _ ≤ ν := by apply (div_le_iff₀ hν).2; simpa only [pow_two] using hsmall
  have herr (z y : V) (hy : ∀ v, ν * A y v + C z y v = L v) :
      ν * A (y - u) (y - u) = -C (z - u) u (y - u) := by
    let e := y - u
    have h₁ := hy e
    have h₂ := hu e
    have h₃ : C z y e - C z u e = 0 := by
      rw [← sub_apply, ← map_sub]
      exact hcancel z e
    change ν * A (y - u) e = -C (z - u) u e
    rw [map_sub A, sub_apply, hsub]
    linarith only [h₁, h₂, h₃]
  let Err (k : ℕ) : ℝ := G (U k - u)
  have hstep (k : ℕ) : Err (k + 1) ≤ (Γ * G u / ν) * Err k := by
    let e := U (k + 1) - u
    let d := U k - u
    have hF' := mul_nonneg (mul_nonneg hΓ (hnon d)) (hnon u)
    have hb := picard_energy_bound hν hF' (hnon e) (show
        ν * G e ^ 2 ≤ Γ * G d * G u * G e by
      rw [hsq, herr (U k) (U (k + 1)) (hU k)]
      exact (neg_le_abs _).trans (hconv d u e))
    exact hb.trans_eq (by change _ = (Γ * G u / ν) * G d; ring)
  have hErr : Tendsto Err atTop (𝓝 0) := by
    rcases hrate.lt_or_eq with hlt | heq
    · let ρ := Γ * G u / ν
      have hρ₀ : 0 ≤ ρ := div_nonneg (mul_nonneg hΓ (hnon u)) hν.le
      have hρ₁ : ρ < 1 := (div_lt_one hν).2 hlt
      have hg (k : ℕ) : Err k ≤ ρ ^ k * Err 0 := by
        induction k with
        | zero => simp
        | succ k ih =>
          calc
            _ ≤ ρ * Err k := hstep k
            _ ≤ ρ * (ρ ^ k * Err 0) := mul_le_mul_of_nonneg_left ih hρ₀
            _ = _ := by rw [pow_succ]; ring
      have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).mul_const (Err 0)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [zero_mul] using hlim) (fun k => hnon (U k - u)) hg
    · have hΓpos : 0 < Γ := by
        by_contra! h
        have hz := h.antisymm hΓ
        rw [hz, zero_mul] at heq
        exact hν.ne' heq.symm
      have hsat : G u = F / ν := by
        refine hsteady.antisymm ((div_le_iff₀ hν).2 ?_)
        have hb : Γ * F ≤ Γ * (G u * ν) := by
          rw [← mul_assoc, heq]
          simpa only [pow_two] using hsmall
        exact le_of_mul_le_mul_left hb hΓpos
      have hνA : (ν • A).IsCoerciveWith (ν * α) := by
        apply ((ν • A).isCoerciveWith_real_iff _).2
        intro v
        change (ν * α) * ‖v‖ ^ 2 ≤ ν * A v v
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hcoerc v) hν.le
      obtain ⟨r, hr, _⟩ := (ν • A).laxMilgram L (mul_pos hν hα) hνA
      have hr' (v : V) : ν * A r v = L v := hr v
      have hAr : A r u = A u u := by
        have hs := hu u
        rw [hcancel, add_zero, ← hr'] at hs
        exact mul_left_cancel₀ hν.ne' hs.symm
      have hGr : G r ≤ G u := by
        rw [hsat]
        apply picard_energy_bound hν hF (hnon r)
        rw [hsq, hr']
        exact (le_abs_self _).trans (hload r)
      have hsymm (x y : V) := (A.isHermitian_real_iff.1 hsym) x y
      have hru : r = u := by
        have hh : A (r - u) (r - u) ≤ 0 := by
          simp only [map_sub A, sub_apply, map_sub, hsymm u r, hAr, sub_self, sub_zero]
          rw [← hsq, ← hsq]
          exact sub_nonpos.mpr (pow_le_pow_left₀ (hnon r) hGr 2)
        have hz := (hcoerc (r - u)).trans hh
        have hz' : ‖r - u‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hz hα
        exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (r - u)]))
      have hforce (v : V) : ν * A u v = L v := hru ▸ hr' v
      let W (k : ℕ) := Err k ^ 2
      have hW₀ (k : ℕ) : 0 ≤ W k := sq_nonneg _
      have hW_succ (k : ℕ) : G u ^ 2 * W (k + 1) ≤ W k * (G u ^ 2 - W (k + 1)) := by
        let z := U k
        let y := U (k + 1)
        let e := y - u
        let d := z - u
        have hy := hU k y
        rw [hcancel, add_zero, ← hforce] at hy
        have hoy : A y y = A u y := mul_left_cancel₀ hν.ne' hy
        have hpy : G y ^ 2 = G u ^ 2 - G e ^ 2 := by
          rw [hsq, hsq, hsq]
          change A y y = A u u - A (y - u) (y - u)
          simp only [map_sub A, sub_apply, map_sub, hsymm y u, hoy]
          ring
        have hc : C d y e = C d u e := by
          have hh := hcancel d e
          change C d (y - u) e = 0 at hh
          exact sub_eq_zero.mp (by simpa only [map_sub (C d), sub_apply] using hh)
        have hrb := picard_energy_bound hν (mul_nonneg (mul_nonneg hΓ (hnon d)) (hnon y))
          (hnon e) (show ν * G e ^ 2 ≤ Γ * G d * G y * G e by
            rw [hsq, herr z y (hU k), ← hc]
            exact (neg_le_abs _).trans (hconv d y e))
        have hrb' : G u * G e ≤ G d * G y := by
          have hb := (le_div_iff₀ hν).1 hrb
          rw [← heq] at hb
          apply le_of_mul_le_mul_left _ hΓpos
          calc
            _ = G e * (Γ * G u) := by ring
            _ ≤ Γ * G d * G y := hb
            _ = _ := by ring
        have hsquared := pow_le_pow_left₀ (mul_nonneg (hnon u) (hnon e)) hrb' 2
        rw [mul_pow, mul_pow, hpy] at hsquared
        exact hsquared
      have hW_anti : Antitone W := antitone_nat_of_succ_le fun k => by
        have h := hstep k
        rw [heq, div_self hν.ne', one_mul] at h
        exact pow_le_pow_left₀ (hnon (U (k + 1) - u)) h 2
      have hWlim := tendsto_atTop_ciInf hW_anti (show BddBelow (Set.range W) from
        ⟨0, by rintro _ ⟨k, rfl⟩; exact hW₀ k⟩)
      let δ := ⨅ k, W k
      have hnext : Tendsto (fun k => W (k + 1)) atTop (𝓝 δ) :=
        (tendsto_add_atTop_iff_nat 1).2 hWlim
      have hδ : G u ^ 2 * δ ≤ δ * (G u ^ 2 - δ) :=
        le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul hnext)
          (hWlim.mul (tendsto_const_nhds.sub hnext)) hW_succ
      have hδzero : δ = 0 := by nlinarith [sq_nonneg δ]
      have hs := (Real.continuous_sqrt.tendsto δ).comp hWlim
      rw [hδzero, Real.sqrt_zero] at hs
      refine hs.congr (fun k => ?_)
      exact Real.sqrt_sq (hnon (U k - u))
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hb (k : ℕ) : ‖U k - u‖ ≤ Err k / Real.sqrt α := by
    have hh := Real.sqrt_le_sqrt (hcoerc (U k - u))
    rw [Real.sqrt_mul hα.le, Real.sqrt_sq (norm_nonneg _)] at hh
    exact (le_div_iff₀ (Real.sqrt_pos.2 hα)).2 (by simpa only [mul_comm] using hh)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_div] using hErr.div_const (Real.sqrt α)) (fun _ => norm_nonneg _) hb

end SesqForm
