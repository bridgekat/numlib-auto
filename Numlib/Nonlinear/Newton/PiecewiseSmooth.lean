/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Ring.Units
import Numlib.Analysis.Calculus.FDeriv.UniformRemainder
import Numlib.Analysis.Calculus.FiniteSelection
import Numlib.Nonlinear.Newton.LinearModels

/-!
# Newton approximations by active smooth pieces

At a nearby point, any active smooth piece is active at the base point.
The finite family therefore gives common first-order, quadratic, and
inverse estimates for the selected Jacobians.
-/

open Set Filter Metric Topology
open scoped NNReal

namespace Newton

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {P : ι → E → F} {J : ι → E → E →L[ℝ] F} {D : Set E} {a : E}

/-- The Jacobians of the pieces whose values equal the selected value at the current point. -/
def activeJacobians (f : E → F) (P : ι → E → F) (J : ι → E → E →L[ℝ] F)
    (x : E) : Set (E →L[ℝ] F) :=
  (fun i ↦ J i x) '' activePieces f P x

variable [Finite ι]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem eventually_activePieces_subset_of_open
    (hf : IsFiniteSelectionOn f P D) (hp : ∀ i, ContinuousOn (P i) D)
    (hD : IsOpen D) (ha : a ∈ D) :
    ∀ᶠ x in 𝓝 a, activePieces f P x ⊆ activePieces f P a :=
  nhdsWithin_eq_nhds.mpr (hD.mem_nhds ha) ▸ hf.eventually_activePieces_subset hp ha

/-- Active Jacobians form a Newton approximation, with a modulus uniform over the finite family. -/
theorem approximationAt_activeJacobians [ProperSpace E]
    (hf : IsFiniteSelectionOn f P D) (hD : IsOpen D) (ha : a ∈ D)
    (hJ : ∀ i, ContinuousOn (J i) D)
    (hderiv : ∀ i x, x ∈ D → HasFDerivAt (P i) (J i x) x) :
    ApproximationAt f (fun x ↦ (fun M : E →L[ℝ] F ↦ ⇑M) '' activeJacobians f P J x) a := by
  classical
  let := Fintype.ofFinite ι
  have hp (i : ι) : ContinuousOn (P i) D :=
    fun x hx ↦ (hderiv i x hx).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hrball⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds ha)
  let B := closedBall a (r / 2)
  have hB : B ⊆ D := (closedBall_subset_ball (half_lt_self hr)).trans hrball
  have haB : a ∈ B := mem_closedBall_self (half_pos hr).le
  have hmod (i : ι) : ∃ Δ : ℝ → ℝ, (∀ t, 0 ≤ Δ t) ∧ Δ 0 = 0 ∧ ContinuousAt Δ 0 ∧
      ∀ x ∈ B, ‖P i a - P i x - J i x (a - x)‖ ≤ ‖a - x‖ * Δ ‖a - x‖ := by
    obtain ⟨Δ, _, hΔ, hΔ0, hc, hb⟩ :=
      (convex_closedBall a (r / 2)).exists_modulus_norm_image_sub_sub_le
        (isCompact_closedBall _ _) ⟨a, haB⟩ (fun x hx ↦ hderiv i x (hB hx)) ((hJ i).mono hB)
    exact ⟨Δ, hΔ, hΔ0, hc, fun x hx ↦ hb x hx a haB⟩
  choose Δ hΔ hΔ0 hΔcont hΔbound using hmod
  let Δ' (t : ℝ) := ∑ i, Δ i t
  have hcont (s : Finset ι) : ContinuousAt (fun t : ℝ ↦ ∑ i ∈ s, Δ i t) 0 := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuousAt_const
    | insert i s hi ih =>
      have hc : ContinuousAt (fun t ↦ Δ i t + ∑ j ∈ s, Δ j t) 0 := (hΔcont i).add ih
      simpa only [Finset.sum_insert hi] using hc
  have hBa : ∀ᶠ x in 𝓝 a, x ∈ B := closedBall_mem_nhds _ (half_pos hr)
  refine ⟨Δ', hcont Finset.univ, by simp [Δ', hΔ0], fun t ↦ Finset.sum_nonneg fun i _ ↦ hΔ i t, ?_⟩
  filter_upwards [hBa, eventually_activePieces_subset_of_open hf hp hD ha] with x hx hact
  obtain ⟨i₀, hi₀⟩ := hf.2 x (hB hx)
  refine ⟨⟨_, mem_image_of_mem _ (mem_image_of_mem _ hi₀)⟩, ?_⟩
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  have hi' := hact hi
  change f x = P i x at hi
  change f a = P i a at hi'
  have hflip :
      ‖P i x + J i x (a - x) - P i a‖ = ‖P i a - P i x - J i x (a - x)‖ := by
    rw [← norm_neg (P i x + J i x (a - x) - P i a)]
    congr 1
    abel
  have hbound := hΔbound i x hx
  rw [norm_sub_rev a x] at hbound
  refine ⟨map_zero _, ?_⟩
  rw [hi, hi', hflip]
  calc
    _ ≤ ‖x - a‖ * Δ i ‖x - a‖ := hbound
    _ ≤ ‖x - a‖ * Δ' ‖x - a‖ :=
      mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ hΔ j _) (Finset.mem_univ i)) (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- If the Jacobians of the pieces active at the base are locally Lipschitz,
then the Newton approximation by active Jacobians is strong. -/
theorem strongApproximationAt_activeJacobians
    (hf : IsFiniteSelectionOn f P D) (hD : IsOpen D) (ha : a ∈ D)
    (hderiv : ∀ i x, x ∈ D → HasFDerivAt (P i) (J i x) x)
    (hLip : ∀ i ∈ activePieces f P a, ∃ V ∈ 𝓝 a, ∃ K : ℝ≥0, LipschitzOnWith K (J i) V) :
    StrongApproximationAt f (fun x ↦ (fun M : E →L[ℝ] F ↦ ⇑M) '' activeJacobians f P J x) a := by
  classical
  let := Fintype.ofFinite ι
  have hp (i : ι) : ContinuousOn (P i) D :=
    fun x hx ↦ (hderiv i x hx).continuousAt.continuousWithinAt
  have hC (i : ι) : ∃ K : ℝ≥0, ∀ᶠ x in 𝓝 a, i ∈ activePieces f P a →
      ‖P i a - P i x - J i x (a - x)‖ ≤ (K : ℝ) * ‖x - a‖ ^ 2 := by
    by_cases hi : i ∈ activePieces f P a
    · obtain ⟨V, hV, K, hK⟩ := hLip i hi
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hD.mem_nhds ha) hV)
      have hballD : ball a r ⊆ D := hball.trans inter_subset_left
      have hballV : ball a r ⊆ V := hball.trans inter_subset_right
      refine ⟨K, ?_⟩
      filter_upwards [(show ∀ᶠ x in 𝓝 a, x ∈ ball a r from ball_mem_nhds _ hr)] with x hx _
      have hb := (convex_ball a r).norm_image_sub_sub_le_of_norm_hasFDerivAt_sub_le
        (fun w hw ↦ hderiv i w (hballD hw)) hx (mem_ball_self hr) (fun w hw ↦ by
          simpa only [dist_eq_norm] using hK.dist_le_mul w (hballV hw) x (hballV hx))
      rw [norm_sub_rev a x] at hb
      have hK0 : 0 ≤ (K : ℝ) := K.2
      exact hb.trans (mul_le_mul_of_nonneg_right (by linarith only [hK0]) (sq_nonneg _))
    · exact ⟨0, Eventually.of_forall fun _ h ↦ (hi h).elim⟩
  choose K hK using hC
  let K' : ℝ≥0 := Finset.univ.sup K
  have hall : ∀ᶠ x in 𝓝 a, ∀ i, i ∈ activePieces f P a →
      ‖P i a - P i x - J i x (a - x)‖ ≤ (K i : ℝ) * ‖x - a‖ ^ 2 := Filter.eventually_all.mpr hK
  refine ⟨(K' : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [(show ∀ᶠ x in 𝓝 a, x ∈ D from hD.mem_nhds ha), hall,
    eventually_activePieces_subset_of_open hf hp hD ha] with x hx hb hact
  obtain ⟨i₀, hi₀⟩ := hf.2 x hx
  refine ⟨⟨_, mem_image_of_mem _ (mem_image_of_mem _ hi₀)⟩, ?_⟩
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  have hb' := hb i (hact hi)
  have hi' := hact hi
  change f x = P i x at hi
  change f a = P i a at hi'
  refine ⟨map_zero _, ?_⟩
  rw [hi, hi', ← norm_neg (P i x + J i x (a - x) - P i a),
    show -(P i x + J i x (a - x) - P i a) = P i a - P i x - J i x (a - x) by abel]
  exact hb'.trans (mul_le_mul_of_nonneg_right (by
    have hki : K i ≤ K' := Finset.le_sup (Finset.mem_univ i)
    have hki' : (K i : ℝ) ≤ K' := hki
    linarith only [hki']) (sq_nonneg _))

variable [CompleteSpace E]

/-- Invertibility of the base-point active Jacobians persists with a common bound
on the norms of their inverses for every nearby active Jacobian. -/
theorem eventually_uniformly_invertible_activeJacobians
    {f : E → E} {P : ι → E → E} {J : ι → E → E →L[ℝ] E}
    (hf : IsFiniteSelectionOn f P D) (hD : IsOpen D) (ha : a ∈ D)
    (hp : ∀ i, ContinuousOn (P i) D) (hJ : ∀ i, ContinuousOn (J i) D)
    (hunit : ∀ i ∈ activePieces f P a, IsUnit (J i a)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in 𝓝 a, ∀ M ∈ activeJacobians f P J x,
      ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = M ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ K := by
  classical
  let := Fintype.ofFinite ι
  have hbounds (i : ι) : ∃ K : ℝ≥0, ∀ᶠ x in 𝓝 a, i ∈ activePieces f P a →
      ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = J i x ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ K := by
    by_cases hi : i ∈ activePieces f P a
    · obtain ⟨u, hu⟩ := hunit i hi
      have hJc : ContinuousAt (J i) a := (hJ i).continuousAt (hD.mem_nhds ha)
      have hinv : ContinuousAt (fun x ↦ ‖Ring.inverse (J i x)‖₊) a := by
        have hh : ContinuousAt Ring.inverse (J i a) := hu ▸ NormedRing.inverse_continuousAt u
        exact (hh.comp hJc).nnnorm
      let K : ℝ≥0 := ‖Ring.inverse (J i a)‖₊ + 1
      have hK : ‖Ring.inverse (J i a)‖₊ < K := by
        change ‖Ring.inverse (J i a)‖₊ < ‖Ring.inverse (J i a)‖₊ + 1
        exact lt_add_of_pos_right _ zero_lt_one
      have hU : ∀ᶠ x in 𝓝 a, IsUnit (J i x) :=
        hJc.tendsto.eventually (Units.isOpen.mem_nhds (hunit i hi))
      refine ⟨K, ?_⟩
      filter_upwards [hU, hinv.tendsto.eventually (gt_mem_nhds hK)] with x hx hb _
      obtain ⟨v, hv⟩ := hx
      refine ⟨ContinuousLinearEquiv.ofUnit v, hv, ?_⟩
      have hb' : ‖Ring.inverse (J i x)‖ ≤ (K : ℝ) := hb.le
      rwa [← hv, Ring.inverse_unit] at hb'
    · exact ⟨0, Eventually.of_forall fun _ h ↦ (hi h).elim⟩
  choose K hK using hbounds
  let K' : ℝ≥0 := Finset.univ.sup K
  have hall : ∀ᶠ x in 𝓝 a, ∀ i, i ∈ activePieces f P a →
      ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = J i x ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ K i :=
    Filter.eventually_all.mpr hK
  refine ⟨(K' : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [hall, eventually_activePieces_subset_of_open hf hp hD ha] with x hb hact
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨e, he, hbound⟩ := hb i (hact hi)
  have hki : K i ≤ K' := Finset.le_sup (Finset.mem_univ i)
  have hki' : (K i : ℝ) ≤ K' := hki
  exact ⟨e, he, hbound.trans (by linarith only [hki'])⟩

end Newton
