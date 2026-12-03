/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Exact penalization from a distance bound

A Lipschitz objective cannot improve faster than its Lipschitz constant
times the distance to feasibility.
-/

open Metric Set
open scoped NNReal

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- A distance error bound makes the penalty exact for every coefficient
strictly larger than the product of the error bound and Lipschitz constants. -/
theorem setOf_isMinOn_add_exactPenalty_eq {D S : Set X} {θ ψ : X → ℝ} {L : ℝ≥0}
    (hS : IsClosed S) (hne : S.Nonempty) (hSD : S ⊆ D)
    (hθ : LipschitzOnWith L θ D)
    (hzero : ∀ x ∈ S, ψ x = 0) {c η : ℝ} (hc : 0 < c)
    (hbound : ∀ x ∈ D, infDist x S ≤ c * ψ x) (hη : c * (L : ℝ) < η) :
    {x ∈ S | IsMinOn θ S x} = {x ∈ D | IsMinOn (fun y ↦ θ y + η * ψ y) D x} := by
  have hpos : 0 < η := (mul_nonneg hc.le L.coe_nonneg).trans_lt hη
  have hcoef : (L : ℝ) < η / c := (lt_div_iff₀ hc).mpr (by rwa [mul_comm])
  have hcomp (x : X) (hx : x ∈ D) (z : X) (hz : z ∈ S) (hd : infDist x S = dist x z) :
      θ z + (η / c - (L : ℝ)) * dist x z ≤ θ x + η * ψ x := by
    have hh : dist x z / c ≤ ψ x := (div_le_iff₀ hc).mpr (by
      rw [← hd, mul_comm]
      exact hbound x hx)
    have hh' : (η / c) * dist x z ≤ η * ψ x := by
      calc
        _ = η * (dist x z / c) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh hpos.le
    have hL := hθ.dist_le_mul x hx z (hSD hz)
    rw [Real.dist_eq] at hL
    have hθ' := (neg_le_abs (θ x - θ z)).trans hL
    nlinarith only [hh', hθ']
  ext x
  constructor
  · rintro ⟨hx, hxmin⟩
    refine ⟨hSD hx, isMinOn_iff.mpr fun y hy ↦ ?_⟩
    obtain ⟨z, hz, hd⟩ := hS.exists_infDist_eq_dist hne y
    have h := hcomp y hy z hz hd
    have hd₀ := mul_nonneg (sub_nonneg.mpr hcoef.le) (dist_nonneg (x := y) (y := z))
    simp only [hzero x hx, mul_zero, add_zero]
    exact ((isMinOn_iff.mp hxmin) z hz).trans (by linarith only [h, hd₀])
  · rintro ⟨hx, hxmin⟩
    obtain ⟨z, hz, hd⟩ := hS.exists_infDist_eq_dist hne x
    have h := hcomp x hx z hz hd
    have hmin := (isMinOn_iff.mp hxmin) z (hSD hz)
    simp only [hzero z hz, mul_zero, add_zero] at hmin
    have hdx : dist x z ≤ 0 := by
      apply nonpos_of_mul_nonpos_left _ (sub_pos.mpr hcoef)
      linarith only [h, hmin]
    have he : x = z := dist_eq_zero.mp (le_antisymm hdx dist_nonneg)
    have hxS : x ∈ S := he ▸ hz
    refine ⟨hxS, isMinOn_iff.mpr fun y hy ↦ ?_⟩
    have hm := (isMinOn_iff.mp hxmin) y (hSD hy)
    simpa only [hzero x hxS, hzero y hy, mul_zero, add_zero] using hm
