/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Transport along feasible paths

A path starting with strict inequalities remains feasible if, whenever all
inequalities hold, their values are nonincreasing along the path.
-/

open Set

namespace Constrained

/-- If each constraint is nonincreasing while the path is feasible, strict
initial feasibility persists. Constraints with zero derivative at feasible
points keep their initial values. -/
theorem forall_lt_zero_and_eq_of_hasDerivAt_of_feasible {ι : Type*} [Finite ι]
    (f : ι → ℝ → ℝ) (T : Set ι) {b : ℝ} (hb : 0 ≤ b)
    (hcont : ∀ i, ContinuousOn (f i) (Icc 0 b)) (hstart : ∀ i, f i 0 < 0)
    (hd : ∀ s ∈ Ioo 0 b, (∀ i, f i s ≤ 0) → ∀ i, ∃ D ≤ 0,
      (i ∈ T → D = 0) ∧ HasDerivAt (f i) D s) :
    (∀ s ∈ Icc 0 b, ∀ i, f i s < 0) ∧ ∀ i ∈ T, f i b = f i 0 := by
  have hmono (c : ℝ) (hc : c ∈ Icc 0 b)
      (hfeas : ∀ s ∈ Ioo 0 c, ∀ i, f i s ≤ 0) (i : ι) : AntitoneOn (f i) (Icc 0 c) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 c)
      ((hcont i).mono (Icc_subset_Icc_right hc.2))
    · rw [interior_Icc]
      intro s hs
      obtain ⟨D, _, _, hD⟩ := hd s ⟨hs.1, hs.2.trans_le hc.2⟩ (hfeas s hs) i
      exact hD.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨D, hnon, _, hD⟩ := hd s ⟨hs.1, hs.2.trans_le hc.2⟩ (hfeas s hs) i
      rw [hD.deriv]
      exact hnon
  have hkeep : ∀ s ∈ Icc 0 b, ∀ i, f i s < 0 := by
    classical
    intro s hs i
    by_contra! hbad
    have hbadClosed (j : ι) : IsClosed (Icc 0 b ∩ (f j) ⁻¹' Ici 0) :=
      ((hcont j).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
    let bad := ⋃ j, Icc 0 b ∩ (f j) ⁻¹' Ici 0
    have hbadCl : IsClosed bad := isClosed_iUnion_of_finite hbadClosed
    have hsub : bad ⊆ Icc 0 b := by
      intro t ht
      obtain ⟨j, hj⟩ := mem_iUnion.mp ht
      exact hj.1
    have hnon : bad.Nonempty := ⟨s, mem_iUnion.mpr ⟨i, hs, hbad⟩⟩
    obtain ⟨c, hc⟩ := (isCompact_Icc.of_isClosed_subset hbadCl hsub).exists_isLeast hnon
    have hcc := hsub hc.1
    obtain ⟨j, _, hj⟩ := mem_iUnion.mp hc.1
    have hfeas (t : ℝ) (ht : t ∈ Ioo 0 c) (k : ι) : f k t ≤ 0 := by
      by_contra! htk
      exact ht.2.not_ge (hc.2 (mem_iUnion.mpr ⟨k, ⟨ht.1.le, ht.2.le.trans hcc.2⟩, htk.le⟩))
    have hle := hmono c hcc hfeas j ⟨le_rfl, hcc.1⟩ ⟨hcc.1, le_rfl⟩ hcc.1
    exact (hle.trans_lt (hstart j)).not_ge hj
  refine ⟨hkeep, fun i hi => le_antisymm ?_ ?_⟩
  · exact hmono b ⟨hb, le_rfl⟩ (fun s hs j => (hkeep s ⟨hs.1.le, hs.2.le⟩ j).le)
      i ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb
  · have hmon : MonotoneOn (f i) (Icc 0 b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b) (hcont i)
      · rw [interior_Icc]
        intro s hs
        obtain ⟨D, _, _, hD⟩ := hd s hs (fun j => (hkeep s ⟨hs.1.le, hs.2.le⟩ j).le) i
        exact hD.differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        obtain ⟨D, _, hzero, hD⟩ := hd s hs (fun j => (hkeep s ⟨hs.1.le, hs.2.le⟩ j).le) i
        rw [hD.deriv, hzero hi]
    exact hmon ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb

end Constrained
