/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Connected.Clopen
import Numlib.Analysis.Variational.Inequality.StrictMonotoneOpen

/-!
# Existence for the strongly monotone equation reduction

Openness gives the local solution property. Strong monotonicity bounds
preimages, and the inverse of the full-range auxiliary operator keeps
their limits in the interior of the feasible set.
-/

open Set Filter Metric
open scoped Topology

namespace FacchineiPang.Chapter12

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {K : Set E} {F H : E → E}

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem strictMonotonicity_nonnegative {S : Set E} (h : IsStrictlyMonotoneOn H S)
    {a b : E} (ha : a ∈ S) (hb : b ∈ S) : 0 ≤ inner ℝ (H a - H b) (a - b) := by
  by_cases he : a = b
  · simp [he]
  · exact (h ha hb he).le

set_option maxHeartbeats 1700000 in
-- Both images and bounds are transferred along the same converging subsequence.
/-- Lemma 12.7.9 of [facchinei2003finite]. Adding a continuous strongly
monotone field on the closed zone to a full-range, strictly monotone
interior field gives a homeomorphism of the interior onto the ambient space. -/
theorem lemma_12_7_9 (hcl : IsClosed K) (_hK : Convex ℝ K) (hne : (interior K).Nonempty)
    (hF : ContinuousOn F K) (hm : IsStronglyMonotoneOn F K)
    (hH : ContinuousOn H (interior K)) (hn : IsStrictlyMonotoneOn H (interior K))
    (honto : SurjOn H (interior K) univ) :
    ∃ e : (interior K : Set E) ≃ₜ E, ∀ x : (interior K : Set E), e x = F x + H x := by
  let G (x : E) := F x + H x
  obtain ⟨eH, heH⟩ := exists_homeomorph_of_strictlyMonotoneOn_of_surjOn isOpen_interior hH hn honto
  obtain ⟨m, hm₀, hFmono⟩ := isStronglyMonotoneOn_iff_exists_pos.mp hm
  rw [isStronglyMonotoneOnWith_real_iff] at hFmono
  have hmG {x y : E} (hx : x ∈ interior K) (hy : y ∈ interior K) :
      m * ‖x - y‖ ^ 2 ≤ inner ℝ (G x - G y) (x - y) := by
    have he : G x - G y = (F x - F y) + (H x - H y) := by dsimp only [G]; abel
    rw [he, inner_add_left]
    exact (hFmono x (interior_subset hx) y (interior_subset hy)).trans
      (le_add_of_nonneg_right (strictMonotonicity_nonnegative hn hx hy))
  have hG : ContinuousOn G (interior K) := (hF.mono interior_subset).add hH
  have hsG : IsStrictlyMonotoneOn G (interior K) := fun x hx y hy hxy =>
    (mul_pos hm₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) 2)).trans_le (hmG hx hy)
  have hLip {x y : E} (hx : x ∈ interior K) (hy : y ∈ interior K) :
      ‖x - y‖ ≤ ‖G x - G y‖ / m := by
    by_cases he : x = y
    · rw [he, sub_self, sub_self, norm_zero, zero_div]
    · have hp : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      have hh := (hmG hx hy).trans
        ((le_abs_self _).trans (abs_real_inner_le_norm (G x - G y) (x - y)))
      apply (le_div_iff₀ hm₀).mpr
      apply le_of_mul_le_mul_right _ hp
      simpa only [pow_two, mul_assoc, mul_comm ‖x - y‖ m] using hh
  have himage : IsOpen (G '' interior K) := by
    have ho := isOpenMap_subtype_of_strictlyMonotoneOn isOpen_interior hG hsG
      (univ : Set (interior K : Set E)) isOpen_univ
    have he : (fun z : (interior K : Set E) => G z) '' univ = G '' interior K := by
      ext p
      constructor
      · rintro ⟨x, -, rfl⟩
        exact ⟨x, x.prop, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
    rwa [he] at ho
  have hclosed : IsClosed (G '' interior K) := by
    apply IsSeqClosed.isClosed
    intro p z hz hp
    choose x hx hGx using hz
    obtain ⟨a, ha⟩ := hne
    obtain ⟨B, hB⟩ := (isBounded_range_of_tendsto _ hp).exists_norm_le
    have hxbound (n : ℕ) : x n ∈ closedBall a ((B + ‖G a‖) / m) := by
      rw [mem_closedBall, dist_eq_norm]
      refine (hLip (hx n) ha).trans (div_le_div_of_nonneg_right ?_ hm₀.le)
      rw [hGx n]
      exact (norm_sub_le _ _).trans (add_le_add (hB _ (mem_range_self n)) le_rfl)
    obtain ⟨b, _, ψ, hψ, hb⟩ := (isCompact_closedBall a _).tendsto_subseq hxbound
    have hbK : b ∈ K := hcl.mem_of_tendsto hb
      (Eventually.of_forall fun n => interior_subset (hx (ψ n)))
    have hFt : Tendsto (fun n => F (x (ψ n))) atTop (𝓝 (F b)) :=
      (hF b hbK).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hb, Eventually.of_forall fun n => interior_subset (hx (ψ n))⟩)
    have hHt : Tendsto (fun n => H (x (ψ n))) atTop (𝓝 (z - F b)) := by
      refine ((hp.comp hψ.tendsto_atTop).sub hFt).congr fun n => ?_
      change p (ψ n) - F (x (ψ n)) = H (x (ψ n))
      rw [← hGx (ψ n)]
      dsimp only [G]
      abel
    let w := eH.symm (z - F b)
    have heT : Tendsto (fun n => eH.symm (H (x (ψ n)))) atTop (𝓝 w) :=
      (eH.symm.continuous.tendsto _).comp hHt
    have hw : Tendsto (fun n => x (ψ n)) atTop (𝓝 w.val) := by
      refine (continuous_subtype_val.tendsto w).comp heT |>.congr fun n => ?_
      change (eH.symm (H (x (ψ n)))).val = x (ψ n)
      rw [← heH ⟨x (ψ n), hx (ψ n)⟩]
      exact congrArg Subtype.val (eH.symm_apply_apply ⟨x (ψ n), hx (ψ n)⟩)
    have hbw : b = w.val := tendsto_nhds_unique hb hw
    have hbint : b ∈ interior K := hbw ▸ w.prop
    refine ⟨b, hbint, ?_⟩
    have hGlim : Tendsto (fun n => G (x (ψ n))) atTop (𝓝 (G b)) :=
      (hG b hbint).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hb, Eventually.of_forall fun n => hx (ψ n)⟩)
    exact tendsto_nhds_unique hGlim ((hp.comp hψ.tendsto_atTop).congr fun n => (hGx (ψ n)).symm)
  have hsurj : SurjOn G (interior K) univ := by
    exact le_of_eq ((IsClopen.eq_univ ⟨hclosed, himage⟩ (hne.image G)).symm)
  exact exists_homeomorph_of_strictlyMonotoneOn_of_surjOn isOpen_interior hG hsG hsurj

end FacchineiPang.Chapter12
