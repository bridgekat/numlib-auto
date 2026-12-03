/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Numlib.Topology.Degree.Brouwer

/-!
# Local index and finite additivity of the degree

At an isolated preimage, the index is independent of the isolating
neighborhood. A finite fiber contributes the sum of the indices at its points.
-/

open Bornology Metric Set
open scoped BigOperators

namespace BrouwerDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (d : BrouwerDegree E) {U V : Set E} {f : E → E} {p x : E}

/-- A bounded open neighborhood of a point on whose closure the point is the
unique preimage of its value. -/
def IsIsolatingNeighborhood (f : E → E) (x : E) (U : Set E) : Prop :=
  Admissible f U (f x) ∧ x ∈ U ∧ ∀ y ∈ U, f y = f x → y = x

/-- The local degree at an isolated preimage, with value zero when no isolating
degree domain exists. -/
noncomputable def index (f : E → E) (x : E) : ℤ := by
  classical
  exact if h : ∃ U, IsIsolatingNeighborhood f x U then
    d.value f h.choose (f x) else 0

private theorem value_eq_of_isolating (hU : IsIsolatingNeighborhood f x U)
    (hV : IsIsolatingNeighborhood f x V) : d.value f U (f x) = d.value f V (f x) := by
  have ho : IsOpen (U ∩ V) := hU.1.1.inter hV.1.1
  have hu := d.excision hU.1 inter_subset_left ho
    (fun y hy he => ⟨hy, (hU.2.2 y hy he).symm ▸ hV.2.1⟩)
  have hv := d.excision hV.1 inter_subset_right ho
    (fun y hy he => ⟨(hV.2.2 y hy he).symm ▸ hU.2.1, hy⟩)
  exact hu.trans hv.symm

/-- Any isolating neighborhood computes the same local index. -/
theorem index_eq_value (hU : IsIsolatingNeighborhood f x U) :
    d.index f x = d.value f U (f x) := by
  classical
  rw [index, dite_eq_left (show ∃ V, IsIsolatingNeighborhood f x V from ⟨U, hU⟩)]
  exact d.value_eq_of_isolating (Exists.choose_spec (⟨U, hU⟩ :
    ∃ V, IsIsolatingNeighborhood f x V)) hU

omit [NormedSpace ℝ E] in
private theorem admissible_right_of_disjoint_union {A B : Set E}
    (h : Admissible f (A ∪ B) p) (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint A B) :
    Admissible f B p := by
  have hc := closure_mono (subset_union_right : B ⊆ A ∪ B)
  refine ⟨hB, h.2.1.subset subset_union_right, h.2.2.1.mono hc, ?_⟩
  rintro ⟨x, hx, he⟩
  apply h.2.2.2
  refine ⟨x, ⟨hc hx.1, ?_⟩, he⟩
  intro hi
  rcases h.1.interior_eq ▸ hi with hxA | hxB
  · exact disjoint_left.mp (hd.closure_right hA) hxA hx.1
  · exact hx.2 (hB.interior_eq.symm ▸ hxB)

private theorem value_finset_union {ι : Type*} (s : Finset ι) (D : ι → Set E)
    (ho : ∀ i ∈ s, IsOpen (D i)) (hd : (↑s : Set ι).PairwiseDisjoint D)
    (h : Admissible f (⋃ i ∈ s, D i) p) :
    d.value f (⋃ i ∈ s, D i) p = ∑ i ∈ s, d.value f (D i) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using d.value_empty f p
  | @insert i s hi ih =>
      have hoTail : IsOpen (⋃ j ∈ s, D j) :=
        isOpen_iUnion fun j => isOpen_iUnion fun hj => ho j (Finset.mem_insert_of_mem hj)
      have hoI := ho i (Finset.mem_insert_self i s)
      have hdTail : Disjoint (D i) (⋃ j ∈ s, D j) := by
        refine disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj => ?_
        exact hd (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
          (fun he => hi (he ▸ hj))
      have he : (⋃ j ∈ insert i s, D j) = D i ∪ ⋃ j ∈ s, D j := by
        change (⋃ j ∈ (↑(insert i s) : Set ι), D j) = D i ∪ ⋃ j ∈ s, D j
        rw [Finset.coe_insert, Set.biUnion_insert]
        rfl
      have hd' : (↑s : Set ι).PairwiseDisjoint D := fun _ hj _ hk hne =>
        hd (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) hne
      rw [he] at h ⊢
      rw [Finset.sum_insert hi, d.value_disjoint_union h hoI hoTail hdTail rfl,
        ih (fun j hj => ho j (Finset.mem_insert_of_mem hj))
          hd'
          (admissible_right_of_disjoint_union h hoI hoTail hdTail)]

/-- The degree is the sum of the indices of a finite target fiber. -/
theorem value_eq_sum_index (h : Admissible f U p) (hfin : {x ∈ U | f x = p}.Finite) :
    d.value f U p = ∑ x ∈ hfin.toFinset, d.index f x := by
  classical
  let s := hfin.toFinset
  have hs (x : E) : x ∈ s ↔ x ∈ U ∧ f x = p := by simp [s]
  have hrad (x : E) (hx : x ∈ s) :
      ∃ r > (0 : ℝ), ball x (2 * r) ⊆ U ∩ (↑(s.erase x) : Set E)ᶜ := by
    have ho : IsOpen (U ∩ (↑(s.erase x) : Set E)ᶜ) := h.1.inter (s.erase x).isClosed.isOpen_compl
    have hxu : x ∈ U ∩ (↑(s.erase x) : Set E)ᶜ := ⟨(hs x).mp hx |>.1, by simp⟩
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho x hxu
    refine ⟨r / 2, half_pos hr, ?_⟩
    rwa [show 2 * (r / 2) = r by ring]
  let r (x : E) := if hx : x ∈ s then (hrad x hx).choose else 0
  have hgood (x : E) (hx : x ∈ s) :
      0 < r x ∧ ball x (2 * r x) ⊆ U ∩ (↑(s.erase x) : Set E)ᶜ := by
    simpa only [r, dite_eq_left hx] using (hrad x hx).choose_spec
  let D (x : E) := ball x (r x)
  have hcl (x : E) (hx : x ∈ s) : closure (D x) ⊆ ball x (2 * r x) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith [(hgood x hx).1]))
  have hclosU (x : E) (hx : x ∈ s) : closure (D x) ⊆ U :=
    (hcl x hx).trans ((hgood x hx).2.trans inter_subset_left)
  have hsolo (x : E) (hx : x ∈ s) (y : E) (hy : y ∈ closure (D x)) (hyf : f y = p) : y = x := by
    by_contra hne
    have hys := (hs y).mpr ⟨hclosU x hx hy, hyf⟩
    exact ((hgood x hx).2 (hcl x hx hy)).2 (Finset.mem_erase.mpr ⟨hne, hys⟩)
  have hd : (↑s : Set E).PairwiseDisjoint D := by
    intro x hx y hy hxy
    have hdist (a b : E) (ha : a ∈ s) (hb : b ∈ s) (hne : b ≠ a) : 2 * r a ≤ dist b a := by
      by_contra! hh
      exact ((hgood a ha).2 (mem_ball.mpr hh)).2 (Finset.mem_erase.mpr ⟨hne, hb⟩)
    refine disjoint_left.mpr fun z hzx hzy => ?_
    have htri := dist_triangle x z y
    have hzx' := mem_ball.mp hzx
    rw [dist_comm z x] at hzx'
    have h1 := hdist x y hx hy hxy.symm
    rw [dist_comm y x] at h1
    linarith [mem_ball.mp hzy, hdist y x hy hx hxy]
  let W := ⋃ x ∈ s, D x
  have hWU : W ⊆ U :=
    iUnion₂_subset fun x hx => subset_closure.trans (hclosU x hx)
  have hoW : IsOpen W := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have hpre (y : E) (hy : y ∈ U) (he : f y = p) : y ∈ W :=
    mem_iUnion₂.mpr ⟨y, (hs y).mpr ⟨hy, he⟩, mem_ball_self (hgood y ((hs y).mpr ⟨hy, he⟩)).1⟩
  have hW : Admissible f W p := by
    refine ⟨hoW, h.2.1.subset hWU, h.2.2.1.mono (closure_mono hWU), ?_⟩
    rintro ⟨y, hy, he⟩
    by_cases hyU : y ∈ U
    · exact hy.2 (hoW.interior_eq.symm ▸ hpre y hyU he)
    · exact h.2.2.2 ⟨y, ⟨closure_mono hWU hy.1, fun hi => hyU (interior_subset hi)⟩, he⟩
  rw [d.excision h hWU hoW hpre, d.value_finset_union s D (fun _ _ => isOpen_ball) hd hW]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxD : x ∈ D x := mem_ball_self (hgood x hx).1
  have hxF := ((hs x).mp hx).2
  have hxI : IsIsolatingNeighborhood f x (D x) := by
    refine ⟨⟨isOpen_ball, isBounded_ball, h.2.2.1.mono ((hclosU x hx).trans subset_closure), ?_⟩,
      hxD, fun y hy he => hsolo x hx y (subset_closure hy) (he.trans hxF)⟩
    rintro ⟨y, hy, he⟩
    have hxI : x ∈ interior (D x) := (isOpen_ball : IsOpen (D x)).interior_eq.symm ▸ hxD
    exact hy.2 ((hsolo x hx y hy.1 (he.trans hxF)).symm ▸ hxI)
  rw [d.index_eq_value hxI, hxF]

/-- If every map along a homotopy has the same isolated zero, and the initial
map is translated identity, the endpoint has local index one. -/
theorem isolatingNeighborhood_and_index_eq_one_of_homotopy {U : Set E} {a : E}
    (ho : IsOpen U) (hb : IsBounded U) (ha : a ∈ U)
    {H : ℝ × E → E} (hH : ContinuousOn H (Icc 0 1 ×ˢ closure U))
    (hiso : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closure U, H (t, y) = 0 ↔ y = a)
    (h₀ : ∀ y, H (0, y) = y - a) :
    BrouwerDegree.IsIsolatingNeighborhood (fun y ↦ H (1, y)) a U ∧
      d.index (fun y ↦ H (1, y)) a = 1 := by
  have haZero := (hiso 1 (by simp) a (subset_closure ha)).2 rfl
  have haFrontier : a ∉ frontier U := by
    intro hh
    exact hh.2 (ho.interior_eq.symm ▸ ha)
  have havoid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : E) (hy : y ∈ frontier U) :
      H (t, y) ≠ (fun _ : ℝ ↦ (0 : E)) t := by
    intro hz
    exact haFrontier ((hiso t ht y (frontier_subset_closure hy)).1 hz ▸ hy)
  have hOne : ContinuousOn (fun y ↦ H (1, y)) (closure U) :=
    hH.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨by simp, hy⟩
  have hOneIso : BrouwerDegree.IsIsolatingNeighborhood (fun y ↦ H (1, y)) a U := by
    refine ⟨⟨ho, hb, hOne, ?_⟩, ha, fun y hy hz ↦ ?_⟩
    · rintro ⟨y, hy, hz⟩
      exact havoid 1 (by simp) y hy (hz.trans haZero)
    · exact (hiso 1 (by simp) y (subset_closure hy)).1 (hz.trans haZero)
  have hid : BrouwerDegree.Admissible (id : E → E) U a := by
    refine ⟨ho, hb, continuousOn_id, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact haFrontier hy
  have hstart : (fun y ↦ H (0, y)) = fun y ↦ y - a := funext h₀
  have he := d.homotopy_invariance ho hb hH continuousOn_const havoid 0 (by simp) 1 (by simp)
  refine ⟨hOneIso, ?_⟩
  rw [d.index_eq_value hOneIso, haZero]
  calc
    d.value (fun y ↦ H (1, y)) U 0 = d.value (fun y ↦ H (0, y)) U 0 := he.symm
    _ = d.value id U a := by rw [hstart]; exact (d.value_sub_target hid).symm
    _ = 1 := d.normalization ho hb ha

end BrouwerDegree
