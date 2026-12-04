/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Order.Compact
import Numlib.Analysis.Analytic.SemianalyticClosure

/-!
# Analytic boundary barriers

An analytic boundary barrier is positive on a set and vanishes on its
closure outside the set. Products give barriers on intersections and
Cartesian products. Invertible affine coordinate changes transport them.
-/

open Metric Set Topology

namespace RealAnalyticGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An analytic boundary barrier is analytic near the closure, positive on
the set, and zero on the closure outside the set. -/
def HasAnalyticBoundaryBarrier (S : Set E) : Prop :=
  ∃ g : E → ℝ, AnalyticOnNhd ℝ g (closure S) ∧
    (∀ x ∈ S, 0 < g x) ∧ (∀ x ∈ closure S \ S, g x = 0)

/-- A positive constant is a boundary barrier for a closed set. -/
theorem HasAnalyticBoundaryBarrier.of_isClosed {S : Set E} (hS : IsClosed S) :
    HasAnalyticBoundaryBarrier S := by
  refine ⟨fun _ => 1, analyticOnNhd_const, fun _ _ => zero_lt_one, ?_⟩
  rintro x ⟨hx, hnot⟩
  exact (hnot (hS.closure_eq ▸ hx)).elim

/-- The empty set has an analytic boundary barrier. -/
theorem HasAnalyticBoundaryBarrier.empty : HasAnalyticBoundaryBarrier (∅ : Set E) :=
  .of_isClosed isClosed_empty

/-- Multiplication gives an analytic boundary barrier for an intersection. -/
theorem HasAnalyticBoundaryBarrier.inter {S T : Set E}
    (hS : HasAnalyticBoundaryBarrier S) (hT : HasAnalyticBoundaryBarrier T) :
    HasAnalyticBoundaryBarrier (S ∩ T) := by
  obtain ⟨f, hf, hfpos, hfzero⟩ := hS
  obtain ⟨g, hg, hgpos, hgzero⟩ := hT
  have hScl := closure_mono (inter_subset_left : S ∩ T ⊆ S)
  have hTcl := closure_mono (inter_subset_right : S ∩ T ⊆ T)
  refine ⟨fun x => f x * g x, (hf.mono hScl).mul (hg.mono hTcl),
    fun x hx => mul_pos (hfpos x hx.1) (hgpos x hx.2), ?_⟩
  rintro x ⟨hx, hnot⟩
  change f x * g x = 0
  by_cases hxS : x ∈ S
  · rw [hgzero x ⟨hTcl hx, fun ht => hnot ⟨hxS, ht⟩⟩, mul_zero]
  · rw [hfzero x ⟨hScl hx, hxS⟩, zero_mul]

/-- The product of two analytic boundary barriers gives one for the
Cartesian product of their sets. -/
theorem HasAnalyticBoundaryBarrier.prod {S : Set E} {T : Set F}
    (hS : HasAnalyticBoundaryBarrier S) (hT : HasAnalyticBoundaryBarrier T) :
    HasAnalyticBoundaryBarrier (S ×ˢ T) := by
  obtain ⟨f, hf, hfpos, hfzero⟩ := hS
  obtain ⟨g, hg, hgpos, hgzero⟩ := hT
  have hcl : closure (S ×ˢ T) = closure S ×ˢ closure T := closure_prod_eq
  have hf' : AnalyticOnNhd ℝ (fun z : E × F => f z.1) (closure (S ×ˢ T)) :=
    hf.comp analyticOnNhd_fst fun _ hz => (hcl ▸ hz).1
  have hg' : AnalyticOnNhd ℝ (fun z : E × F => g z.2) (closure (S ×ˢ T)) :=
    hg.comp analyticOnNhd_snd fun _ hz => (hcl ▸ hz).2
  refine ⟨fun z => f z.1 * g z.2, hf'.mul hg',
    fun z hz => mul_pos (hfpos z.1 hz.1) (hgpos z.2 hz.2), ?_⟩
  rintro z ⟨hz, hnot⟩
  change f z.1 * g z.2 = 0
  rw [hcl] at hz
  by_cases hzS : z.1 ∈ S
  · rw [hgzero z.2 ⟨hz.2, fun ht => hnot ⟨hzS, ht⟩⟩, mul_zero]
  · rw [hfzero z.1 ⟨hz.1, hzS⟩, zero_mul]

/-- An ambient homeomorphism with analytic inverse near the image closure
transports analytic boundary barriers. -/
theorem HasAnalyticBoundaryBarrier.image_homeomorph {S : Set E}
    (hS : HasAnalyticBoundaryBarrier S) (e : E ≃ₜ F)
    (he : AnalyticOnNhd ℝ e.symm (closure (e '' S))) :
    HasAnalyticBoundaryBarrier (e '' S) := by
  obtain ⟨g, hg, hpos, hzero⟩ := hS
  have hmaps : MapsTo e.symm (closure (e '' S)) (closure S) := by
    rw [← e.image_closure]
    rintro _ ⟨x, hx, rfl⟩
    simpa only [e.symm_apply_apply] using hx
  refine ⟨fun y => g (e.symm y), hg.comp he hmaps, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa only [e.symm_apply_apply] using hpos x hx
  · rintro y ⟨hy, hnot⟩
    exact hzero (e.symm y) ⟨hmaps hy, fun hx => hnot ⟨e.symm y, hx, e.apply_symm_apply y⟩⟩

/-- Invertible affine coordinate changes preserve analytic boundary barriers. -/
theorem HasAnalyticBoundaryBarrier.image_affine {S : Set E}
    (hS : HasAnalyticBoundaryBarrier S) (e : E ≃L[ℝ] F) (c : F) :
    HasAnalyticBoundaryBarrier ((fun x => e x + c) '' S) := by
  let e' : E ≃ₜ F :=
    { toFun := fun x => e x + c
      invFun := fun y => e.symm (y - c)
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      continuous_toFun := e.continuous.add continuous_const
      continuous_invFun := e.symm.continuous.comp (continuous_id.sub continuous_const) }
  apply hS.image_homeomorph e'
  exact (e.symm.toContinuousLinearMap.analyticOnNhd univ).comp
    (analyticOnNhd_id.sub analyticOnNhd_const) (mapsTo_univ _ _)

/-- An open ball in a real inner product space has an analytic boundary barrier. -/
theorem hasAnalyticBoundaryBarrier_ball {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : H) (r : ℝ) : HasAnalyticBoundaryBarrier (ball a r) := by
  have hnorm : AnalyticOnNhd ℝ (fun x : H => ‖x - a‖ ^ 2) univ :=
    analyticOnNhd_norm_sq.comp (analyticOnNhd_id.sub analyticOnNhd_const) (mapsTo_univ _ _)
  refine ⟨fun x => r ^ 2 - ‖x - a‖ ^ 2,
    (analyticOnNhd_const.sub hnorm).mono (subset_univ _), ?_, ?_⟩
  · intro x hx
    have hxr : ‖x - a‖ < r := by simpa only [mem_ball, dist_eq_norm] using hx
    exact sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hxr.le)).mpr hxr)
  · rintro x ⟨hx, hnot⟩
    have hl : dist x a ≤ r := mem_closedBall.mp (closure_ball_subset_closedBall hx)
    have hr : r ≤ dist x a := le_of_not_gt fun h => hnot (mem_ball.mpr h)
    change r ^ 2 - ‖x - a‖ ^ 2 = 0
    rw [← dist_eq_norm, le_antisymm hl hr, sub_self]

/-- An open bounded interval in the real line has an analytic boundary barrier. -/
theorem hasAnalyticBoundaryBarrier_Ioo (l u : ℝ) :
    HasAnalyticBoundaryBarrier (Ioo l u) := by
  have ha : AnalyticOnNhd ℝ (fun x : ℝ => (x - l) * (u - x)) univ :=
    (analyticOnNhd_id.sub analyticOnNhd_const).mul (analyticOnNhd_const.sub analyticOnNhd_id)
  refine ⟨_, ha.mono (subset_univ _), fun x hx =>
    mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2), ?_⟩
  rintro x ⟨hx, hnot⟩
  have hx' : x ∈ Icc l u := closure_minimal Ioo_subset_Icc_self isClosed_Icc hx
  by_cases hl : l < x
  · have hu : u ≤ x := le_of_not_gt fun h => hnot ⟨hl, h⟩
    rw [le_antisymm hx'.2 hu, sub_self, mul_zero]
  · rw [le_antisymm (le_of_not_gt hl) hx'.1, sub_self, zero_mul]

/-- A continuous boundary barrier attains its maximum in a nonempty slice
of the set whenever the corresponding slice of the closure is compact. -/
theorem exists_isMaxOn_inter_of_boundary_barrier {X : Type*} [TopologicalSpace X]
    {S T : Set X} {g : X → ℝ}
    (hgc : ContinuousOn g (closure S)) (hpos : ∀ x ∈ S, 0 < g x)
    (hzero : ∀ x ∈ closure S \ S, g x = 0)
    (hT : IsCompact (closure S ∩ T)) (hne : (S ∩ T).Nonempty) :
    ∃ x ∈ S ∩ T, IsMaxOn g (S ∩ T) x := by
  obtain ⟨a, ha⟩ := hne
  have hsub : S ∩ T ⊆ closure S ∩ T := fun _ hx => ⟨subset_closure hx.1, hx.2⟩
  obtain ⟨x, hx, hmax⟩ := hT.exists_isMaxOn_mem_subset (s := S ∩ T)
    (hgc.mono inter_subset_left) (hsub ha) fun y hy => by
      rw [hzero y ⟨hy.1.1, fun hyS => hy.2 ⟨hyS, hy.1.2⟩⟩]
      exact hpos a ha.1
  exact ⟨x, hx, hmax.of_subset hsub⟩

end RealAnalyticGeometry
