/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Set.Card
import Numlib.Analysis.Analytic.FiniteFiberArcs
import Numlib.Analysis.Analytic.ProjectedFiberCovers
import Numlib.Analysis.Analytic.RealSemianalyticFrontier
import Numlib.Analysis.Analytic.ScalarFiberCardinality
import Numlib.Analysis.Analytic.SigmaCompact
import Numlib.Topology.Baire.FiberInterior

/-!
# Exceptional vertical fibers of thin planar subanalytic sets
-/

open Bornology Filter Set Topology

namespace RealAnalyticGeometry

/-- For real sets with empty interior, a preconnected cover bound also
bounds the number of points of the set. -/
theorem _root_.Set.HasPreconnectedCoverOfCardLE.encard_le_of_interior_eq_empty
    {S : Set ℝ} {n : ℕ} (hN : S.HasPreconnectedCoverOfCardLE n)
    (hS : interior S = ∅) : S.encard ≤ n := by
  by_contra! h
  have h' : ((n + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    cases he : S.encard using ENat.recTopCoe with
    | top => exact le_top
    | coe k =>
      rw [he] at h
      exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast h : n < k)
  obtain ⟨f, hmem, hf⟩ := (le_encard_iff_exists_fin_injective S (n + 1)).mp h'
  simpa [hS] using hN.interior_nonempty_of_injective_fin hf hmem

private theorem isSemianalytic_vertical_part {S : Set (ℝ × ℝ)} (hS : IsSubanalytic S) (t : ℝ) :
    IsSemianalytic ({t} ×ˢ ((fun y : ℝ => (t, y)) ⁻¹' S)) := by
  have ht : IsSemianalytic ({t} : Set ℝ) := by
    simpa only [← ofPred_eq_eq_singleton] using
      isSemianalytic_setOf_eq (analyticOnNhd_id (s := (univ : Set ℝ))) analyticOnNhd_const
  have hγ : AnalyticOnNhd ℝ (fun y : ℝ => (t, y)) univ :=
    analyticOnNhd_const.prod analyticOnNhd_id
  exact ht.prod ((hS.preimage hγ).isSemianalytic_real)

/-- A bounded planar subanalytic set with empty interior splits into a
semianalytic part supported on finitely many vertical lines and a
subanalytic part with uniformly finite vertical fibers. -/
theorem IsSubanalytic.exists_uniformly_finite_fibers_off_semianalytic_part
    {S : Set (ℝ × ℝ)} (hS : IsSubanalytic S) (hb : IsBounded S) (hi : interior S = ∅) :
    ∃ (A B : Set (ℝ × ℝ)) (n : ℕ), IsSubanalytic A ∧ IsSemianalytic B ∧ S = A ∪ B ∧
      ∀ x : ℝ, ({y : ℝ | (x, y) ∈ A} : Set ℝ).encard ≤ n := by
  classical
  obtain ⟨n, hN⟩ := hS.exists_uniform_preconnected_vertical_fiber_covers_of_isBounded hb
  let F (x : ℝ) := (fun y : ℝ => (x, y)) ⁻¹' S
  let D := {x : ℝ | (interior (F x)).Nonempty}
  have hD : IsSemianalytic D := isSemianalytic_scalar_fiber_nonempty_interior_of_uniform_covers
    hS hb hN
  have hiD : interior D = ∅ := hS.isSigmaCompact.interior_setOf_fiber_interior_nonempty_eq_empty hi
  have hbD : IsBounded D := by
    apply ((ContinuousLinearMap.fst ℝ ℝ ℝ).lipschitzWith.isBounded_image hb).subset
    rintro x ⟨y, hy⟩
    have hyS : y ∈ F x := interior_subset hy
    exact ⟨(x, y), hyS, rfl⟩
  have hf : D.Finite := by
    have hfront := hD.finite_frontier_of_isBounded_real hbD
    rw [frontier, hiD, sdiff_empty] at hfront
    exact hfront.subset subset_closure
  let A := S ∩ (Prod.fst ⁻¹' D)ᶜ
  let B := ⋃ x ∈ hf.toFinset, ({x} : Set ℝ) ×ˢ F x
  have hA : IsSubanalytic A := hS.inter (hD.preimage analyticOnNhd_fst).compl.isSubanalytic
  have hB : IsSemianalytic B := IsSemianalytic.biUnion_finset
    fun x _ => isSemianalytic_vertical_part hS x
  refine ⟨A, B, n, hA, hB, ?_, ?_⟩
  · ext z
    constructor
    · intro hz
      by_cases hd : z.1 ∈ D
      · exact Or.inr (mem_iUnion₂.mpr ⟨z.1, hf.mem_toFinset.mpr hd, rfl, hz⟩)
      · exact Or.inl ⟨hz, hd⟩
    · rintro (hz | hz)
      · exact hz.1
      · obtain ⟨t, ht, hzt, hy⟩ := mem_iUnion₂.mp hz
        have he : z.1 = t := hzt
        change (z.1, z.2) ∈ S
        rw [he]
        exact hy
  · intro x
    by_cases hx : x ∈ D
    · have he : {y : ℝ | (x, y) ∈ A} = ∅ := by
        ext y
        exact ⟨fun hy => (hy.2 hx).elim, False.elim⟩
      simp [he]
    · have hIF : interior (F x) = ∅ := not_nonempty_iff_eq_empty.mp hx
      exact (encard_mono (show {y | (x, y) ∈ A} ⊆ F x from fun _ hy => hy.1)).trans
        ((hN x).encard_le_of_interior_eq_empty hIF)


/-- A bounded planar subanalytic set with empty interior is semianalytic. -/
theorem IsSubanalytic.isSemianalytic_of_isBounded_of_emptyInterior
    {S : Set (ℝ × ℝ)} (hS : IsSubanalytic S) (hb : IsBounded S) (hi : interior S = ∅) :
    IsSemianalytic S := by
  obtain ⟨A, B, n, hA, hB, he, hN⟩ :=
    hS.exists_uniformly_finite_fibers_off_semianalytic_part hb hi
  rw [he]
  exact (hA.isSemianalytic_of_local_punctured_fiber_encard_le fun _ =>
    ⟨univ, univ_mem, n, fun x _ => by simpa only [inter_univ] using hN x⟩).union hB

/-- Every planar subanalytic set with empty interior is semianalytic. -/
theorem IsSubanalytic.isSemianalytic_of_emptyInterior_plane
    {S : Set (ℝ × ℝ)} (hS : IsSubanalytic S) (hi : interior S = ∅) :
    IsSemianalytic S := by
  apply IsSemianalytic.of_locally_eq
  intro z
  obtain ⟨W, hW, hz, _, hb, hW'⟩ :=
    exists_bounded_semianalytic_nhds_subset isOpen_univ (mem_univ z)
  have hi' : interior (S ∩ W) = ∅ :=
    eq_empty_of_subset_empty ((interior_mono inter_subset_left).trans_eq hi)
  refine ⟨W, hW, hz, S ∩ W,
    (hS.inter hW'.isSubanalytic).isSemianalytic_of_isBounded_of_emptyInterior
      (hb.subset inter_subset_right) hi', ?_⟩
  rw [inter_assoc, inter_self]

end RealAnalyticGeometry
