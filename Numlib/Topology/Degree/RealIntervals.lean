/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.Bornology

/-!
# Real connected components and signed endpoint differences
-/

open Bornology Filter Set Topology

namespace BrouwerDegree

/-- The lower and upper endpoints of the connected component containing a point
of a bounded open subset of the real line. -/
noncomputable def realComponentEndpoints (U : Set ℝ) (x : ℝ) : ℝ × ℝ :=
  (sInf (connectedComponentIn U x), sSup (connectedComponentIn U x))

/-- The image of `K` under the component endpoint map for `U`. When `K ⊆ U`,
these are the endpoint pairs of the components that meet `K`. -/
noncomputable def realComponentIntervals (U K : Set ℝ) : Set (ℝ × ℝ) :=
  realComponentEndpoints U '' K

private theorem isOpen_real_connectedComponentIn {U : Set ℝ} (hU : IsOpen U) (x : ℝ) :
    IsOpen (connectedComponentIn U x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hyU := connectedComponentIn_subset U x hy
  obtain ⟨a, b, ⟨ha, hb⟩, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hyU)
  rw [connectedComponentIn_eq hy]
  exact mem_of_superset (Ioo_mem_nhds ha hb)
    (isPreconnected_Ioo.subset_connectedComponentIn ⟨ha, hb⟩ h)

/-- Each component of a bounded open subset of the real line is an open
interval with its infimum and supremum as endpoints. -/
theorem connectedComponentIn_eq_Ioo_realComponentEndpoints {U : Set ℝ} (hU : IsOpen U)
    (hB : IsBounded U) {x : ℝ} (hx : x ∈ U) :
    connectedComponentIn U x =
      Ioo (realComponentEndpoints U x).1 (realComponentEndpoints U x).2 := by
  let C := connectedComponentIn U x
  have hC : IsBounded C := hB.subset (connectedComponentIn_subset _ _)
  have hCopen : IsOpen C := isOpen_real_connectedComponentIn hU x
  have hCc : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  change C = Ioo (sInf C) (sSup C)
  refine subset_antisymm ?_ (hCc.Ioo_csInf_csSup_subset hC.bddBelow hC.bddAbove)
  calc
    C = interior C := hCopen.interior_eq.symm
    _ ⊆ interior (Icc (sInf C) (sSup C)) :=
      interior_mono (subset_Icc_csInf_csSup hC.bddBelow hC.bddAbove)
    _ = Ioo (sInf C) (sSup C) := interior_Icc

/-- Both endpoints of a component belong to the frontier of the ambient
bounded open set. -/
theorem realComponentEndpoints_mem_frontier {U : Set ℝ} (hU : IsOpen U)
    (hB : IsBounded U) {x : ℝ} (hx : x ∈ U) :
    (realComponentEndpoints U x).1 ∈ frontier U ∧ (realComponentEndpoints U x).2 ∈ frontier U := by
  let C := connectedComponentIn U x
  let i := realComponentEndpoints U x
  have hC : C = Ioo i.1 i.2 := connectedComponentIn_eq_Ioo_realComponentEndpoints hU hB hx
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hxI : x ∈ Ioo i.1 i.2 := hC ▸ hxC
  have hi : i.1 < i.2 := hxI.1.trans hxI.2
  have hcl : closure C = Icc i.1 i.2 := by rw [hC, closure_Ioo hi.ne]
  have hCU : C ⊆ U := connectedComponentIn_subset _ _
  have hrel : closure C ∩ U ⊆ C := by
    have hconn : IsPreconnected (closure C ∩ U) :=
      isPreconnected_connectedComponentIn.subset_closure
        (fun _ hy ↦ ⟨subset_closure hy, hCU hy⟩) inter_subset_left
    exact hconn.subset_connectedComponentIn ⟨subset_closure hxC, hx⟩ inter_subset_right
  have hfront (y : ℝ) (hy : y ∈ closure C) (hn : y ∉ C) : y ∈ frontier U := by
    rw [frontier, hU.interior_eq]
    exact ⟨closure_mono hCU hy, fun h ↦ hn (hrel ⟨hy, h⟩)⟩
  exact ⟨hfront i.1 (hcl.symm ▸ left_mem_Icc.mpr hi.le)
      (fun h ↦ lt_irrefl i.1 ((show i.1 ∈ Ioo i.1 i.2 from hC ▸ h).1)),
    hfront i.2 (hcl.symm ▸ right_mem_Icc.mpr hi.le)
      (fun h ↦ lt_irrefl i.2 ((show i.2 ∈ Ioo i.1 i.2 from hC ▸ h).2))⟩

/-- A compact subset of an open real set meets only finitely many of its
connected components. -/
theorem finite_realComponentIntervals {U K : Set ℝ} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) : (realComponentIntervals U K).Finite := by
  let C (x : K) := connectedComponentIn U x.1
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover C
    (fun x ↦ isOpen_real_connectedComponentIn hU x.1) <| by
    exact fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_connectedComponentIn (hKU hx)⟩
  refine (s.finite_toSet.image fun x : K ↦ realComponentEndpoints U x.1).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs hx)
  have h := connectedComponentIn_eq hxy
  exact ⟨y, hy, by simp only [realComponentEndpoints, h]⟩

/-- The endpoint indicator is one when the map value is above the target. -/
noncomputable def realEndpointIndicator (f : ℝ → ℝ) (p x : ℝ) : ℤ :=
  if p < f x then 1 else 0

/-- The signed endpoint contribution of an interval, with positive sign
for a crossing from below to above the target. -/
noncomputable def realEndpointJump (f : ℝ → ℝ) (p : ℝ) (i : ℝ × ℝ) : ℤ :=
  realEndpointIndicator f p i.2 - realEndpointIndicator f p i.1

/-- A continuous real map avoiding the target on a closed interval has the
same target indicator at both endpoints. -/
theorem realEndpointIndicator_eq_of_avoids {f : ℝ → ℝ} {p a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, f x ≠ p) :
    realEndpointIndicator f p b = realEndpointIndicator f p a := by
  by_cases ha : p < f a <;> by_cases hb : p < f b
  · simp [realEndpointIndicator, ha, hb]
  · obtain ⟨x, hx, hxp⟩ := intermediate_value_Icc' hab hf ⟨le_of_not_gt hb, ha.le⟩
    exact (h x hx hxp).elim
  · obtain ⟨x, hx, hxp⟩ := intermediate_value_Icc hab hf ⟨le_of_not_gt ha, hb.le⟩
    exact (h x hx hxp).elim
  · simp [realEndpointIndicator, ha, hb]

private theorem right_le_left_of_disjoint {i j : ℝ × ℝ}
    (hl : i.1 ≤ j.1) (hj : j.1 < j.2) (h : Disjoint (Ioo i.1 i.2) (Ioo j.1 j.2)) :
    i.2 ≤ j.1 := by
  by_contra! hlt
  obtain ⟨x, hx, hx'⟩ := exists_between (lt_min hlt hj)
  exact disjoint_left.mp h ⟨hl.trans_lt hx, hx'.trans_le (min_le_left _ _)⟩
    ⟨hx, hx'.trans_le (min_le_right _ _)⟩

/-- Signed endpoint differences add over finitely many disjoint subintervals
that cover all target preimages. The gaps between the subintervals
contribute zero. -/
theorem realEndpointJump_eq_sum_of_intervals {f : ℝ → ℝ} {p a b : ℝ}
    (S : Finset (ℝ × ℝ)) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hsub : ∀ i ∈ S, a ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ b)
    (hend : ∀ i ∈ S, f i.1 ≠ p ∧ f i.2 ≠ p)
    (hdis : (S : Set (ℝ × ℝ)).PairwiseDisjoint fun i ↦ Ioo i.1 i.2)
    (hcover : ∀ x ∈ Icc a b, f x = p → ∃ i ∈ S, x ∈ Ioo i.1 i.2) :
    realEndpointJump f p (a, b) = ∑ i ∈ S, realEndpointJump f p i := by
  classical
  induction S using Finset.strongInduction generalizing a b with
  | H S ih =>
    obtain rfl | hne := S.eq_empty_or_nonempty
    · have hno (x : ℝ) (hx : x ∈ Icc a b) : f x ≠ p := fun he ↦ by
        obtain ⟨_, hi, _⟩ := hcover x hx he
        exact Finset.notMem_empty _ hi
      simp [realEndpointJump, realEndpointIndicator_eq_of_avoids hab hf hno]
    obtain ⟨i, hi, hmin⟩ := S.exists_min_image Prod.fst hne
    obtain ⟨hai, hii, hib⟩ := hsub i hi
    have hib' := hii.le.trans hib
    have hleft : realEndpointIndicator f p i.1 = realEndpointIndicator f p a := by
      refine realEndpointIndicator_eq_of_avoids hai (hf.mono (Icc_subset_Icc_right hib')) ?_
      intro x hx he
      obtain ⟨j, hj, hxj⟩ := hcover x ((Icc_subset_Icc_right hib') hx) he
      exact hxj.1.not_ge (hx.2.trans (hmin j hj))
    have hsub' (j : ℝ × ℝ) (hj : j ∈ S.erase i) : i.2 ≤ j.1 ∧ j.1 < j.2 ∧ j.2 ≤ b := by
      have hjS := Finset.mem_of_mem_erase hj
      obtain ⟨_, hjj, hjb⟩ := hsub j hjS
      have hij : i ≠ j := fun he ↦ (Finset.ne_of_mem_erase hj) he.symm
      exact ⟨right_le_left_of_disjoint (hmin j hjS) hjj (hdis hi hjS hij), hjj, hjb⟩
    have hcover' (x : ℝ) (hx : x ∈ Icc i.2 b) (hxp : f x = p) :
        ∃ j ∈ S.erase i, x ∈ Ioo j.1 j.2 := by
      obtain ⟨j, hj, hxj⟩ := hcover x ⟨hai.trans (hii.le.trans hx.1), hx.2⟩ hxp
      have hji : j ≠ i := fun he ↦ (he ▸ hxj).2.not_ge hx.1
      exact ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, hxj⟩
    have ht := ih (S.erase i) (Finset.erase_ssubset hi) hib
      (hf.mono (Icc_subset_Icc_left (hai.trans hii.le))) hsub'
      (fun j hj ↦ hend j (Finset.mem_of_mem_erase hj))
      (fun j hj k hk hne ↦ hdis (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hne)
      hcover'
    rw [← Finset.sum_erase_add _ _ hi, ← ht]
    simp only [realEndpointJump, hleft]
    abel

end BrouwerDegree
