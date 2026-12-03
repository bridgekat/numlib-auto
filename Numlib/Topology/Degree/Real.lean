/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.Brouwer
import Numlib.Topology.Degree.RealIntervals

/-!
# The Brouwer degree on the real line
-/

open Bornology Set Topology

namespace BrouwerDegree

variable {f g : ℝ → ℝ} {p : ℝ} {U V K : Set ℝ}

private def realRootSet (f : ℝ → ℝ) (U : Set ℝ) (p : ℝ) : Set ℝ :=
  closure U ∩ f ⁻¹' {p}

private theorem admissible_avoids (h : Admissible f U p) {x : ℝ} (hx : x ∈ frontier U) :
    f x ≠ p := fun he ↦ h.2.2.2 ⟨x, hx, he⟩

private theorem realRootSet_subset (h : Admissible f U p) : realRootSet f U p ⊆ U := by
  rintro x ⟨hx, he⟩
  by_contra hnot
  exact admissible_avoids h (by rw [frontier, h.1.interior_eq]; exact ⟨hx, hnot⟩) he

private theorem isCompact_realRootSet (h : Admissible f U p) : IsCompact (realRootSet f U p) :=
  Metric.isCompact_of_isClosed_isBounded
    (h.2.2.1.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton)
    (h.2.1.closure.subset inter_subset_left)

private theorem componentInfo (hU : IsOpen U) (hB : IsBounded U) (hKU : K ⊆ U)
    {i : ℝ × ℝ} (hi : i ∈ realComponentIntervals U K) :
    i.1 < i.2 ∧ Ioo i.1 i.2 ⊆ U ∧ i.1 ∈ frontier U ∧ i.2 ∈ frontier U := by
  obtain ⟨x, hx, rfl⟩ := hi
  have he := connectedComponentIn_eq_Ioo_realComponentEndpoints hU hB (hKU hx)
  have hxi := he ▸ mem_connectedComponentIn (hKU hx)
  exact ⟨hxi.1.trans hxi.2, he ▸ connectedComponentIn_subset U x,
    realComponentEndpoints_mem_frontier hU hB (hKU hx)⟩

private theorem endpointPair_eq_of_mem (hU : IsOpen U) (hB : IsBounded U) (hKU : K ⊆ U)
    {i : ℝ × ℝ} (hi : i ∈ realComponentIntervals U K) {x : ℝ} (hx : x ∈ Ioo i.1 i.2) :
    realComponentEndpoints U x = i := by
  obtain ⟨y, hy, rfl⟩ := hi
  have he := connectedComponentIn_eq_Ioo_realComponentEndpoints hU hB (hKU hy)
  have hx' : x ∈ connectedComponentIn U y := he.symm ▸ hx
  simp only [realComponentEndpoints, connectedComponentIn_eq hx']

private theorem pairwiseDisjoint_componentIntervals (hU : IsOpen U) (hB : IsBounded U)
    (hKU : K ⊆ U) : (realComponentIntervals U K).PairwiseDisjoint fun i ↦ Ioo i.1 i.2 := by
  intro i hi j hj hne
  exact disjoint_left.mpr fun x hx hy ↦ hne
    ((endpointPair_eq_of_mem hU hB hKU hi hx).symm.trans (endpointPair_eq_of_mem hU hB hKU hj hy))

private theorem continuousOn_componentIcc (h : Admissible f U p) (hKU : K ⊆ U)
    {i : ℝ × ℝ} (hi : i ∈ realComponentIntervals U K) : ContinuousOn f (Icc i.1 i.2) := by
  obtain ⟨hi', hsub, _, _⟩ := componentInfo h.1 h.2.1 hKU hi
  rw [← closure_Ioo hi'.ne]
  exact h.2.2.1.mono (closure_mono hsub)

private noncomputable def realValueTerm (f : ℝ → ℝ) (U : Set ℝ) (p : ℝ) (i : ℝ × ℝ) : ℤ := by
  classical
  exact if i ∈ realComponentIntervals U U then realEndpointJump f p i else 0

/-- The one-dimensional degree is the sum of the signed endpoint differences
of the open interval components. On admissible triples only finitely many
components contribute. -/
noncomputable def realValue (f : ℝ → ℝ) (U : Set ℝ) (p : ℝ) : ℤ :=
  ∑ᶠ i : ℝ × ℝ, realValueTerm f U p i

/-- Any compact subset containing the target preimages supplies a finite
set of components over which to compute the signed endpoint sum. -/
theorem realValue_eq_sum_of_isCompact (h : Admissible f U p) (hK : IsCompact K) (hKU : K ⊆ U)
    (hzero : ∀ x ∈ closure U, f x = p → x ∈ K) :
    realValue f U p =
      ∑ i ∈ (finite_realComponentIntervals h.1 hK hKU).toFinset, realEndpointJump f p i := by
  classical
  let s := (finite_realComponentIntervals h.1 hK hKU).toFinset
  have hsup : Function.support (realValueTerm f U p) ⊆ (s : Set (ℝ × ℝ)) := by
    intro i hi
    have hiC : i ∈ realComponentIntervals U U := by
      by_contra hn
      exact hi (by simp [realValueTerm, hn])
    have hJ : realEndpointJump f p i ≠ 0 := by
      simpa only [Function.mem_support, realValueTerm, ite_eq_left hiC] using hi
    obtain ⟨hlt, hsub, hleft, hright⟩ := componentInfo h.1 h.2.1 Subset.rfl hiC
    have hclosure : Icc i.1 i.2 ⊆ closure U := by
      rw [← closure_Ioo hlt.ne]
      exact closure_mono hsub
    have hex : ∃ x ∈ Ioo i.1 i.2, f x = p := by
      by_contra! hn
      have havoids (x : ℝ) (hx : x ∈ Icc i.1 i.2) : f x ≠ p := by
        rcases hx.1.eq_or_lt with he | hl
        · exact he ▸ admissible_avoids h hleft
        rcases hx.2.eq_or_lt with he | hr
        · exact he.symm ▸ admissible_avoids h hright
        exact hn x ⟨hl, hr⟩
      exact hJ (sub_eq_zero.mpr (realEndpointIndicator_eq_of_avoids hlt.le
        (h.2.2.1.mono hclosure) havoids))
    obtain ⟨x, hx, hfx⟩ := hex
    have hxK := hzero x (hclosure (Ioo_subset_Icc_self hx)) hfx
    exact (Set.Finite.mem_toFinset _).mpr
      ⟨x, hxK, endpointPair_eq_of_mem h.1 h.2.1 Subset.rfl hiC hx⟩
  rw [realValue, finsum_eq_sum_of_support_subset _ hsup]
  apply Finset.sum_congr rfl
  intro i hi
  have hiC : i ∈ realComponentIntervals U U := (image_mono hKU) ((Set.Finite.mem_toFinset _).mp hi)
  simp only [realValueTerm, ite_eq_left hiC]

private theorem realValue_eq_sum_of_roots (h : Admissible f U p) :
    realValue f U p = ∑ i ∈ (finite_realComponentIntervals h.1 (isCompact_realRootSet h)
        (realRootSet_subset h)).toFinset, realEndpointJump f p i :=
  realValue_eq_sum_of_isCompact h (isCompact_realRootSet h) (realRootSet_subset h)
    (fun _ hx he ↦ ⟨hx, he⟩)

/-- The signed endpoint sum can be computed using any finite disjoint
family of open subintervals covering the target preimages, as long
as their endpoints avoid the target. -/
theorem realValue_eq_sum_of_intervals (h : Admissible f U p) (S : Finset (ℝ × ℝ))
    (hS : ∀ i ∈ S, i.1 < i.2 ∧ Ioo i.1 i.2 ⊆ U ∧ f i.1 ≠ p ∧ f i.2 ≠ p)
    (hdis : (S : Set (ℝ × ℝ)).PairwiseDisjoint fun i ↦ Ioo i.1 i.2)
    (hcover : ∀ x ∈ closure U, f x = p → ∃ i ∈ S, x ∈ Ioo i.1 i.2) :
    realValue f U p = ∑ i ∈ S, realEndpointJump f p i := by
  classical
  let m (i : ℝ × ℝ) := (i.1 + i.2) / 2
  let K := realRootSet f U p ∪ m '' (S : Set (ℝ × ℝ))
  have hmid (i : ℝ × ℝ) (hi : i ∈ S) : m i ∈ Ioo i.1 i.2 :=
    ⟨left_lt_add_div_two.mpr (hS i hi).1, add_div_two_lt_right.mpr (hS i hi).1⟩
  have hK : IsCompact K := (isCompact_realRootSet h).union (S.finite_toSet.image m).isCompact
  have hKU : K ⊆ U := by
    refine union_subset (realRootSet_subset h) ?_
    rintro y ⟨i, hi, rfl⟩
    exact (hS i hi).2.1 (hmid i hi)
  let T := (finite_realComponentIntervals h.1 hK hKU).toFinset
  let parent (i : ℝ × ℝ) := realComponentEndpoints U (m i)
  have hp (i : ℝ × ℝ) (hi : i ∈ S) : parent i ∈ T :=
    (Set.Finite.mem_toFinset _).mpr ⟨m i, Or.inr ⟨i, hi, rfl⟩, rfl⟩
  have hpSub (i : ℝ × ℝ) (hi : i ∈ S) : Ioo i.1 i.2 ⊆ Ioo (parent i).1 (parent i).2 := by
    rw [← connectedComponentIn_eq_Ioo_realComponentEndpoints h.1 h.2.1
      ((hS i hi).2.1 (hmid i hi))]
    exact isPreconnected_Ioo.subset_connectedComponentIn (hmid i hi) (hS i hi).2.1
  rw [realValue_eq_sum_of_isCompact h hK hKU (fun _ hx hxp ↦ Or.inl ⟨hx, hxp⟩),
    ← Finset.sum_fiberwise_of_maps_to hp (realEndpointJump f p)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ∈ realComponentIntervals U K := (Set.Finite.mem_toFinset _).mp hj
  obtain ⟨hjj, hjU, hja, hjb⟩ := componentInfo h.1 h.2.1 hKU hj'
  apply realEndpointJump_eq_sum_of_intervals _ hjj.le (continuousOn_componentIcc h hKU hj')
  · intro i hi
    obtain ⟨hiS, hip⟩ := Finset.mem_filter.mp hi
    have hi' := hpSub i hiS
    rw [hip] at hi'
    obtain ⟨hlo, hhi⟩ := (Ioo_subset_Ioo_iff (hS i hiS).1).mp hi'
    exact ⟨hlo, (hS i hiS).1, hhi⟩
  · exact fun i hi ↦ (hS i ((Finset.mem_filter.mp hi).1)).2.2
  · exact fun i hi k hk hne ↦ hdis ((Finset.mem_filter.mp hi).1) ((Finset.mem_filter.mp hk).1) hne
  · intro x hx hxp
    have hx' : x ∈ Ioo j.1 j.2 :=
      ⟨lt_of_le_of_ne hx.1 (fun he ↦ admissible_avoids h hja (he.symm ▸ hxp)),
       lt_of_le_of_ne hx.2 (fun he ↦ admissible_avoids h hjb (he ▸ hxp))⟩
    obtain ⟨i, hi, hxi⟩ := hcover x (subset_closure (hjU hx')) hxp
    have hparent := endpointPair_eq_of_mem h.1 h.2.1 hKU
      ((Set.Finite.mem_toFinset _).mp (hp i hi)) (hpSub i hi hxi)
    have hhere := endpointPair_eq_of_mem h.1 h.2.1 hKU hj' hx'
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hparent.symm.trans hhere⟩, hxi⟩

private theorem realValue_congr (hf : Admissible f U p) (hg : Admissible g U p)
    (he : EqOn f g (closure U)) : realValue f U p = realValue g U p := by
  classical
  let K := realRootSet f U p
  have hroot : ∀ x ∈ closure U, g x = p → x ∈ K := by
    intro x hx hxp
    exact ⟨hx, (he hx).trans hxp⟩
  rw [realValue_eq_sum_of_roots hf,
    realValue_eq_sum_of_isCompact hg (isCompact_realRootSet hf) (realRootSet_subset hf) hroot]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ∈ realComponentIntervals U K := (Set.Finite.mem_toFinset _).mp hi
  obtain ⟨_, _, hia, hib⟩ := componentInfo hf.1 hf.2.1 (realRootSet_subset hf) hi'
  simp only [realEndpointJump, realEndpointIndicator, he (frontier_subset_closure hia),
    he (frontier_subset_closure hib)]

private theorem realValue_normalization (hU : IsOpen U) (hB : IsBounded U) (hp : p ∈ U) :
    realValue id U p = 1 := by
  classical
  have h : Admissible id U p := by
    refine ⟨hU, hB, continuous_id.continuousOn, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact hx.2 (hU.interior_eq.symm ▸ hp)
  have hUp : ({p} : Set ℝ) ⊆ U := singleton_subset_iff.mpr hp
  have hroot : ∀ x ∈ closure U, id x = p → x ∈ ({p} : Set ℝ) := fun _ _ hx ↦ hx
  have he := connectedComponentIn_eq_Ioo_realComponentEndpoints hU hB hp
  have hpi := he ▸ mem_connectedComponentIn hp
  have hF : (finite_realComponentIntervals hU isCompact_singleton hUp).toFinset =
      {realComponentEndpoints U p} := by
    ext i
    simp only [Set.Finite.mem_toFinset, realComponentIntervals, image_singleton,
      mem_singleton_iff, Finset.mem_singleton]
  rw [realValue_eq_sum_of_isCompact h isCompact_singleton hUp hroot, hF, Finset.sum_singleton]
  simp only [realEndpointJump, realEndpointIndicator, id_eq, ite_eq_left hpi.2,
    ite_eq_right (not_lt_of_ge hpi.1.le), sub_zero]

private theorem admissible_of_split_left {U₁ U₂ : Set ℝ} (h : Admissible f U p)
    (h₁ : U₁ ⊆ U) (ho₁ : IsOpen U₁) (ho₂ : IsOpen U₂) (hd : Disjoint U₁ U₂)
    (hc : ∀ x ∈ closure U, f x = p → x ∈ U₁ ∪ U₂) : Admissible f U₁ p := by
  have hC : closure U₁ ⊆ closure U := closure_mono h₁
  refine ⟨ho₁, h.2.1.subset h₁, h.2.2.1.mono hC, ?_⟩
  rintro ⟨x, hx, he⟩
  have hxc := frontier_subset_closure hx
  rcases hc x (hC hxc) he with hx₁ | hx₂
  · exact hx.2 (ho₁.interior_eq.symm ▸ hx₁)
  · have hs : U₁ ⊆ U₂ᶜ := fun _ hy hy' ↦ disjoint_left.mp hd hy hy'
    exact (closure_minimal hs ho₂.isClosed_compl hxc) hx₂

private theorem realValue_additivity {U₁ U₂ : Set ℝ} (h : Admissible f U p)
    (h₁ : U₁ ⊆ U) (h₂ : U₂ ⊆ U) (ho₁ : IsOpen U₁) (ho₂ : IsOpen U₂)
    (hd : Disjoint U₁ U₂) (hc : ∀ x ∈ closure U, f x = p → x ∈ U₁ ∪ U₂) :
    realValue f U p = realValue f U₁ p + realValue f U₂ p := by
  classical
  have hA₁ := admissible_of_split_left h h₁ ho₁ ho₂ hd hc
  have hA₂ := admissible_of_split_left h h₂ ho₂ ho₁ hd.symm (by simpa [union_comm] using hc)
  let S₁ := (finite_realComponentIntervals ho₁ (isCompact_realRootSet hA₁)
    (realRootSet_subset hA₁)).toFinset
  let S₂ := (finite_realComponentIntervals ho₂ (isCompact_realRootSet hA₂)
    (realRootSet_subset hA₂)).toFinset
  have hi₁ {i : ℝ × ℝ} (hi : i ∈ S₁) :
      i.1 < i.2 ∧ Ioo i.1 i.2 ⊆ U₁ ∧ f i.1 ≠ p ∧ f i.2 ≠ p := by
    obtain ⟨hi', hsub, ha, hb⟩ := componentInfo ho₁ hA₁.2.1 (realRootSet_subset hA₁)
      ((Set.Finite.mem_toFinset _).mp hi)
    exact ⟨hi', hsub, admissible_avoids hA₁ ha, admissible_avoids hA₁ hb⟩
  have hi₂ {i : ℝ × ℝ} (hi : i ∈ S₂) :
      i.1 < i.2 ∧ Ioo i.1 i.2 ⊆ U₂ ∧ f i.1 ≠ p ∧ f i.2 ≠ p := by
    obtain ⟨hi', hsub, ha, hb⟩ := componentInfo ho₂ hA₂.2.1 (realRootSet_subset hA₂)
      ((Set.Finite.mem_toFinset _).mp hi)
    exact ⟨hi', hsub, admissible_avoids hA₂ ha, admissible_avoids hA₂ hb⟩
  have hcross {i j : ℝ × ℝ} (hi : i ∈ S₁) (hj : j ∈ S₂) :
      Disjoint (Ioo i.1 i.2) (Ioo j.1 j.2) :=
    hd.mono (hi₁ hi).2.1 (hi₂ hj).2.1
  have hsD : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi h'i ↦ by
    obtain ⟨x, hx⟩ := nonempty_Ioo.mpr (hi₁ hi).1
    exact disjoint_left.mp (hcross hi h'i) hx hx
  have hsInfo (i : ℝ × ℝ) (hi : i ∈ S₁ ∪ S₂) :
      i.1 < i.2 ∧ Ioo i.1 i.2 ⊆ U ∧ f i.1 ≠ p ∧ f i.2 ≠ p := by
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨h, hs, he⟩ := hi₁ hi
      exact ⟨h, hs.trans h₁, he⟩
    · obtain ⟨h, hs, he⟩ := hi₂ hi
      exact ⟨h, hs.trans h₂, he⟩
  have hsPair : ((↑(S₁ ∪ S₂)) : Set (ℝ × ℝ)).PairwiseDisjoint fun i ↦ Ioo i.1 i.2 := by
    intro i hi j hj hne
    rcases Finset.mem_union.mp hi with hi | hi <;> rcases Finset.mem_union.mp hj with hj | hj
    · exact pairwiseDisjoint_componentIntervals ho₁ hA₁.2.1 (realRootSet_subset hA₁)
        ((Set.Finite.mem_toFinset _).mp hi) ((Set.Finite.mem_toFinset _).mp hj) hne
    · exact hcross hi hj
    · exact (hcross hj hi).symm
    · exact pairwiseDisjoint_componentIntervals ho₂ hA₂.2.1 (realRootSet_subset hA₂)
        ((Set.Finite.mem_toFinset _).mp hi) ((Set.Finite.mem_toFinset _).mp hj) hne
  have hsCover (x : ℝ) (hx : x ∈ closure U) (he : f x = p) :
      ∃ i ∈ S₁ ∪ S₂, x ∈ Ioo i.1 i.2 := by
    rcases hc x hx he with hx₁ | hx₂
    · refine ⟨realComponentEndpoints U₁ x, Finset.mem_union_left _ ?_, ?_⟩
      · exact (Set.Finite.mem_toFinset _).mpr ⟨x, ⟨subset_closure hx₁, he⟩, rfl⟩
      · exact (connectedComponentIn_eq_Ioo_realComponentEndpoints ho₁ hA₁.2.1 hx₁) ▸
          mem_connectedComponentIn hx₁
    · refine ⟨realComponentEndpoints U₂ x, Finset.mem_union_right _ ?_, ?_⟩
      · exact (Set.Finite.mem_toFinset _).mpr ⟨x, ⟨subset_closure hx₂, he⟩, rfl⟩
      · exact (connectedComponentIn_eq_Ioo_realComponentEndpoints ho₂ hA₂.2.1 hx₂) ▸
          mem_connectedComponentIn hx₂
  rw [realValue_eq_sum_of_intervals h (S₁ ∪ S₂) hsInfo hsPair hsCover, Finset.sum_union hsD,
    realValue_eq_sum_of_roots hA₁, realValue_eq_sum_of_roots hA₂]

private theorem realValue_homotopy_invariance {U : Set ℝ} {H : ℝ × ℝ → ℝ} {q : ℝ → ℝ}
    (hU : IsOpen U) (hB : IsBounded U) (hH : ContinuousOn H (Icc 0 1 ×ˢ closure U))
    (hq : ContinuousOn q (Icc 0 1))
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, H (t, x) ≠ q t)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    realValue (fun x ↦ H (s, x)) U (q s) = realValue (fun x ↦ H (t, x)) U (q t) := by
  classical
  let D := Icc (0 : ℝ) 1 ×ˢ closure U
  let F (z : ℝ × ℝ) := H z - q z.1
  let Z := D ∩ F ⁻¹' ({0} : Set ℝ)
  let K := Prod.snd '' Z
  have hD : IsCompact D := isCompact_Icc.prod hB.isCompact_closure
  have hF : ContinuousOn F D := hH.sub (hq.comp continuousOn_fst fun _ hz ↦ hz.1)
  have hZ : IsCompact Z := hD.of_isClosed_subset
    (hF.preimage_isClosed_of_isClosed hD.isClosed isClosed_singleton) inter_subset_left
  have hK : IsCompact K := hZ.image continuous_snd
  have hKU : K ⊆ U := by
    rintro x ⟨⟨v, y⟩, ⟨⟨hv, hy⟩, he⟩, rfl⟩
    by_contra hn
    have hb : y ∈ frontier U := by rw [frontier, hU.interior_eq]; exact ⟨hy, hn⟩
    exact havoid v hv y hb (sub_eq_zero.mp he)
  have hslice (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : Admissible (fun x ↦ H (v, x)) U (q v) := by
    refine ⟨hU, hB, hH.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx ↦ ⟨hv, hx⟩), ?_⟩
    rintro ⟨x, hx, he⟩
    exact havoid v hv x hx he
  have hroot (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1)
      (x : ℝ) (hx : x ∈ closure U) (he : H (v, x) = q v) : x ∈ K :=
    ⟨(v, x), ⟨⟨hv, hx⟩, sub_eq_zero.mpr he⟩, rfl⟩
  rw [realValue_eq_sum_of_isCompact (hslice s hs) hK hKU (hroot s hs),
    realValue_eq_sum_of_isCompact (hslice t ht) hK hKU (hroot t ht)]
  have hsign (x : ℝ) (hx : x ∈ frontier U) :
      realEndpointIndicator (fun y ↦ H (s, y)) (q s) x =
        realEndpointIndicator (fun y ↦ H (t, y)) (q t) x := by
    have htime (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
        realEndpointIndicator (fun y ↦ H (v, y)) (q v) x =
          realEndpointIndicator (fun y ↦ H (0, y)) (q 0) x := by
      let J (u : ℝ) := F (u, x)
      have hJ : ContinuousOn J (Icc 0 v) :=
        hF.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun z hz ↦ ⟨⟨hz.1, hz.2.trans hv.2⟩, frontier_subset_closure hx⟩)
      have hav (u : ℝ) (hu : u ∈ Icc 0 v) : J u ≠ 0 :=
        sub_ne_zero.mpr (havoid u ⟨hu.1, hu.2.trans hv.2⟩ x hx)
      simpa only [J, F, realEndpointIndicator, sub_pos] using
        realEndpointIndicator_eq_of_avoids hv.1 hJ hav
    exact (htime s hs).trans (htime t ht).symm
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨_, _, hia, hib⟩ := componentInfo hU hB hKU ((Set.Finite.mem_toFinset _).mp hi)
  simp only [realEndpointJump, hsign i.1 hia, hsign i.2 hib]

/-- The concrete Brouwer degree on the real line, given by signed endpoint
differences on the interval components of the degree domain. -/
noncomputable def real : BrouwerDegree ℝ where
  value := realValue
  congr := realValue_congr
  normalization := realValue_normalization
  additivity {_ _ _} h {_ _} h₁ h₂ ho₁ ho₂ hd hc :=
    realValue_additivity h h₁ h₂ ho₁ ho₂ hd hc
  homotopy_invariance := realValue_homotopy_invariance

/-- On a nonempty open interval the real Brouwer degree is precisely
the difference of the two endpoint indicators. -/
theorem real_value_Ioo {a b : ℝ} (hab : a < b) (h : Admissible f (Ioo a b) p) :
    real.value f (Ioo a b) p = realEndpointJump f p (a, b) := by
  classical
  have hends : a ∈ frontier (Ioo a b) ∧ b ∈ frontier (Ioo a b) := by
    rw [frontier_Ioo hab]
    simp
  change realValue f (Ioo a b) p = _
  suffices h' : realValue f (Ioo a b) p = ∑ i ∈ ({(a, b)} : Finset (ℝ × ℝ)),
      realEndpointJump f p i by
    simpa only [Finset.sum_singleton] using h'
  apply realValue_eq_sum_of_intervals h
  · intro i hi
    obtain rfl : i = (a, b) := Finset.mem_singleton.mp hi
    exact ⟨hab, Subset.rfl, admissible_avoids h hends.1, admissible_avoids h hends.2⟩
  · simp
  · exact fun x hx he ↦ ⟨(a, b), Finset.mem_singleton_self _, realRootSet_subset h ⟨hx, he⟩⟩

end BrouwerDegree
