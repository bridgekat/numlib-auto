/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepCartesian

/-!
# Elman, Silvester and Wathen, Chapter 3: Physical Sobolev lift for the backward-facing-step inlet profile

This module accompanies Chapter 3 of [elman2014finite]. The physical inlet lift for **Example
3.1.2** vanishes at and to the right of the line $x_0=-3/4$.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "Ω" => stokesStepOpenDomain
local notation "B" => stokesStepBoundaryData
local notation "T" => stokesStepTraceFamily
local notation "Γ[" A "]" => StokesReferenceData.essentialBoundary (example_3_1_2 A)
local notation "U" => StokesVelocity Ω

private theorem step_frontier_left_height {x : V} (hx : x ∈ frontier stepDomain)
    (hleft : x 0 < 0) : x 0 ∈ Icc (-1 : ℝ) 5 ∧ x 1 ∈ Icc (0 : ℝ) 1 := by
  have hclosed : IsClosed {y : V | y 0 ∈ Icc (-1 : ℝ) 5 ∧
      y 1 ≤ 1 ∧ 0 ≤ max (y 0) (y 1)} :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      ((isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).inter
        (isClosed_le continuous_const ((EuclideanSpace.proj (0 : Fin 2)).continuous.max
          (EuclideanSpace.proj 1).continuous)))
  have hsub : stepDomain ⊆ {y : V | y 0 ∈ Icc (-1 : ℝ) 5 ∧
      y 1 ≤ 1 ∧ 0 ≤ max (y 0) (y 1)} := by
    intro y hy
    refine ⟨Ioo_subset_Icc_self hy.1.1, hy.1.2.2.le, ?_⟩
    by_contra! hn
    exact hy.2 ⟨((le_max_left _ _).trans_lt hn).le, ((le_max_right _ _).trans_lt hn).le⟩
  have hs := closure_minimal hsub hclosed (frontier_subset_closure hx)
  refine ⟨hs.1, ?_, hs.2.1⟩
  have hn : 0 ≤ max (x 0) (x 1) := hs.2.2
  by_contra! hn₁
  exact (max_lt hleft hn₁).not_ge hn

private def inletCutoff : ContDiffBump (-1 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private def stepInletLiftComponent (A : ℝ) (x : V) : ℝ :=
  inletCutoff (x 0) * (4 * A * x 1 * (1 - x 1))

private theorem stepInletLiftComponent_smooth (A : ℝ) :
    ContDiff ℝ ∞ (stepInletLiftComponent A) := by
  have h : ContDiff ℝ ∞ inletCutoff := inletCutoff.contDiff
  apply ContDiff.mul (h.comp (EuclideanSpace.proj (0 : Fin 2)).contDiff)
  fun_prop

private theorem stepInletLiftComponent_eq_boundary (A : ℝ) :
    EqOn (stepInletLiftComponent A) (fun x => (example_3_1_2 A).wallVelocity x 0)
      Γ[A] := by
  intro x hx
  have hF : x ∈ frontier stepDomain := hx.1
  by_cases hball : x 0 ∈ Metric.ball (-1 : ℝ) (1 / 4)
  · have hleft : x 0 < 0 := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
      linarith only [hball.2]
    obtain ⟨hx₀, hx₁⟩ := step_frontier_left_height hF hleft
    by_cases hIn : x 0 = -1
    · have hb : inletCutoff (x 0) = 1 :=
        inletCutoff.one_of_mem_closedBall (by
          rw [hIn]
          exact Metric.mem_closedBall_self inletCutoff.rIn_pos.le)
      rw [stepInletLiftComponent, hb, one_mul]
      change 4 * A * x 1 * (1 - x 1) =
        ((if x 0 = -1 ∧ x 1 ∈ Icc (0 : ℝ) 1 then
          planeVector (4 * A * x 1 * (1 - x 1)) 0 else 0) : V) 0
      rw [ite_eq_left ⟨hIn, hx₁⟩, planeVector_zero_coord]
    · have hwall : x 1 = 0 ∨ x 1 = 1 := by
        by_contra! hn
        have hi : x ∈ stepDomain :=
          ⟨⟨⟨lt_of_le_of_ne hx₀.1 (Ne.symm hIn), by linarith⟩,
            lt_of_lt_of_le (by norm_num) (hx₁.1 : 0 ≤ x 1),
            lt_of_le_of_ne hx₁.2 hn.2⟩,
            fun hn' => (lt_of_le_of_ne hx₁.1 (Ne.symm hn.1)).not_ge hn'.2⟩
        exact (isOpen_stepDomain.frontier_eq ▸ hF).2 hi
      rcases hwall with hw | hw <;>
        simp [stepInletLiftComponent, hw, example_3_1_2, hIn, PiLp.zero_apply]
  · have hz : inletCutoff (x 0) = 0 := by
      change x 0 ∉ Metric.ball (-1 : ℝ) inletCutoff.rOut at hball
      rw [← inletCutoff.support_eq] at hball
      exact Function.notMem_support.mp hball
    have hIn : x 0 ≠ -1 := fun he => hball (he ▸ Metric.mem_ball_self (by norm_num))
    simp [stepInletLiftComponent, hz, example_3_1_2, hIn, PiLp.zero_apply]

set_option maxHeartbeats 4100000 in
-- The horizontal component is the given inlet polynomial and the vertical one is zero.
/-- The physical inlet lift for **Example 3.1.2** vanishes at and to the
right of the line $x_0=-3/4$. -/
theorem exists_stokesStep_localInletLift (A : ℝ) :
    ∃ w : U,
      (∀ i : Fin 2, ((stokesBoundaryTrace Ω T Γ[A] w) i : V → ℝ) =ᵐ[(B).σ.restrict Γ[A]]
        fun x => (example_3_1_2 A).wallVelocity x i) ∧
      ∀ i : Fin 2, fn (w i) =ᵐ[(volume.restrict (Ω : Set V)).restrict
        {x : V | -(3 / 4 : ℝ) ≤ x 0}] 0 := by
  obtain ⟨u, hu⟩ : ∃ u : SobolevEuclidean 2 1 2 Ω,
      fn u =ᵐ[volume.restrict (Ω : Set V)] stepInletLiftComponent A :=
    SobolevEuclidean.exists_fn_ae_eq_of_contDiff stokesStepDomain_bounded
      (stepInletLiftComponent_smooth A)
  let w : U := PiLp.single 2 0 u
  refine ⟨w, ?_, ?_⟩
  swap
  · let S : Set V := {x : V | -(3 / 4 : ℝ) ≤ x 0}
    have hS : MeasurableSet S :=
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet
    intro i
    fin_cases i
    · change fn (w 0) =ᵐ[(volume.restrict (Ω : Set V)).restrict S] 0
      rw [show w 0 = u by simp [w]]
      filter_upwards [ae_restrict_of_ae hu, ae_restrict_mem hS] with x hx hxS
      have hxnb : x 0 ∉ Metric.ball (-1 : ℝ) inletCutoff.rOut := by
        intro h
        change -(3 / 4 : ℝ) ≤ x 0 at hxS
        change dist (x 0) (-1 : ℝ) < 1 / 4 at h
        rw [Real.dist_eq, abs_lt] at h
        linarith only [hxS, h.2]
      rw [← inletCutoff.support_eq] at hxnb
      rw [hx, stepInletLiftComponent, Function.notMem_support.mp hxnb, zero_mul, Pi.zero_apply]
    · change fn (w 1) =ᵐ[(volume.restrict (Ω : Set V)).restrict S] 0
      rw [show w 1 = 0 by simp [w]]
      exact ae_restrict_of_ae SobolevMultiIndex.fn_zero
  intro i
  rw [stokesBoundaryTrace_apply]
  fin_cases i
  · change (poissonBoundaryTrace T Γ[A] (w 0) : V → ℝ) =ᵐ[(B).σ.restrict Γ[A]]
      fun x => (example_3_1_2 A).wallVelocity x 0
    rw [show w 0 = u by simp [w]]
    refine (poissonBoundaryTrace_ae_eq T Γ[A] u).trans ?_
    have htrace := (T).traceL_ae_eq 2 ENNReal.ofNat_ne_top u (stepInletLiftComponent A)
      hu (stepInletLiftComponent_smooth A).continuous.continuousOn
    have htraceD : ((T).traceL 2 ENNReal.ofNat_ne_top u : V → ℝ) =ᵐ[(B).σ.restrict Γ[A]]
        stepInletLiftComponent A := ae_restrict_of_ae htrace
    refine htraceD.trans ?_
    filter_upwards [ae_restrict_mem (measurableSet_stokesStepEssential A)] with x hx
    exact stepInletLiftComponent_eq_boundary A hx
  · change (poissonBoundaryTrace T Γ[A] (w 1) : V → ℝ) =ᵐ[(B).σ.restrict Γ[A]]
      fun x => (example_3_1_2 A).wallVelocity x 1
    rw [show w 1 = 0 by simp [w], map_zero]
    refine (Lp.coeFn_zero ℝ 2 ((B).σ.restrict Γ[A])).trans ?_
    exact Eventually.of_forall fun x => by
      change 0 = ((if x 0 = -1 ∧ x 1 ∈ Icc (0 : ℝ) 1 then
        planeVector (4 * A * x 1 * (1 - x 1)) 0 else 0) : V) 1
      split
      · exact (planeVector_one_coord _ _).symm
      · rfl

/-- The prescribed inlet and wall velocity in **Example 3.1.2** is the
essential trace of a physical Sobolev velocity on the actual step. -/
theorem exists_stokesStep_inletLift (A : ℝ) :
    ∃ w : U, ∀ i : Fin 2,
      ((stokesBoundaryTrace Ω T Γ[A] w) i : V → ℝ) =ᵐ[(B).σ.restrict Γ[A]]
        fun x => (example_3_1_2 A).wallVelocity x i := by
  obtain ⟨w, hw, _⟩ := exists_stokesStep_localInletLift A
  exact ⟨w, hw⟩

end

end ElmanSilvesterWathen.Chapter03
