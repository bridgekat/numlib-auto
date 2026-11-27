/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.AffineBrickTrace

/-! # Physical facet incidences of face-to-face affine brick meshes

An intersection at a relative-open facet point forces a whole common facet by
the signed coordinate matching of `PoissonBrickMesh`. The area measures and
opposite outward normals are the physical data for the two-sided face terms
of ESW §8.4.2, (8.62)–(8.63).
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set TopologicalSpace StokesAffineBrick
open scoped InnerProductSpace Topology

/-- An affine brick facet slot consists of a cell, a reference axis and a side. -/
abbrev StokesAffineBrickFacetIncidence (I : Type*) := I × Fin 3 × Bool

namespace StokesAffineBrickFacetIncidence

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} (M : PoissonBrickMesh Ω I)

local notation "F" => StokesAffineBrickFacetIncidence I
local notation "K(" i ")" => (poissonAffineBrick (M.linear i) (M.origin i) : Set V)
local notation "C(" i ")" => poissonBrickCoords (M.linear i) (M.origin i)
local notation "endpt" => poissonBrickEndpoint

/-- The actual relative-open facet at a cell slot. -/
def openFace (a : F) : Set V := relativeOpenFace (M.linear a.1) (M.origin a.1) a.2

/-- The entire closed facet at a cell slot, including its edges and vertices. -/
def closedFace (a : F) : Set V :=
  poissonBrickFace (M.linear a.1) (M.origin a.1)
    (fun k => if k = a.2.1 then some a.2.2 else none)

/-- The physical area measure of a facet slot. -/
def areaMeasure (a : F) : Measure V := faceMeasure (M.linear a.1) (M.origin a.1) a.2

instance (a : F) : IsFiniteMeasure (areaMeasure M a) :=
  inferInstanceAs (IsFiniteMeasure (faceMeasure (M.linear a.1) (M.origin a.1) a.2))

/-- The physical outward unit normal of a facet slot. -/
def normal (a : F) : V := faceNormal (M.linear a.1) a.2

/-- A facet slot is interior if its relative-open facet meets the open domain. -/
def IsInterior (a : F) : Prop := (openFace M a ∩ (Ω : Set V)).Nonempty

/-- Two slots match when distinct cells have a common relative-open facet point. -/
def Matches (a b : F) : Prop := a.1 ≠ b.1 ∧ (openFace M a ∩ openFace M b).Nonempty

/-- Matching of physical slots is symmetric. -/
theorem matches_symm {a b : F} (h : Matches M a b) : Matches M b a :=
  ⟨h.1.symm, (inter_comm _ _) ▸ h.2⟩

private theorem endpoint_not_mem_open (b : Bool) : endpt b ∉ Ioo (-1 : ℝ) 1 := by
  cases b <;> norm_num [poissonBrickEndpoint]

private theorem endpoint_injective : Function.Injective endpt := by
  intro b d h
  cases b <;> cases d <;> first | rfl | norm_num [poissonBrickEndpoint] at h

private theorem fixed_coordinate_of_mem_openFace {a : F} {x : V}
    (hx : x ∈ openFace M a) {k : Fin 3} {b : Bool} (he : C(a.1) x k = endpt b) :
    k = a.2.1 ∧ b = a.2.2 := by
  have hk : k = a.2.1 := by
    by_contra hk
    exact endpoint_not_mem_open b (he ▸ hx.2 k hk)
  subst k
  exact ⟨rfl, endpoint_injective (he.symm.trans hx.1)⟩

/-- Each physical relative-open facet contains its face center. -/
theorem openFace_nonempty (a : F) : (openFace M a).Nonempty := by
  refine ⟨M.linear a.1 (single a.2.1 (endpt a.2.2)) + M.origin a.1, ?_⟩
  change _ = _ ∧ _
  rw [poissonBrickCoords_apply_map]
  refine ⟨by simp, fun k hk => ?_⟩
  change (single a.2.1 (endpt a.2.2) : V) k ∈ Ioo (-1 : ℝ) 1
  norm_num [hk]

/-- The relative-open facet lies in the corresponding closed facet. -/
theorem openFace_subset_closedFace (a : F) : openFace M a ⊆ closedFace M a := by
  intro x hx
  refine ⟨(relativeOpenFace_subset_frontier _ _ _ hx).1, ?_⟩
  intro k b hk
  change (if k = a.2.1 then some a.2.2 else none) = some b at hk
  split at hk
  · rename_i he
    subst k
    rw [← Option.some.inj hk]
    exact hx.1
  · cases hk

private theorem closedFace_subset_closure (a : F) : closedFace M a ⊆ closure K(a.1) :=
  fun _ hx => hx.1

private theorem origin_mem (i : I) : M.origin i ∈ K(i) := by
  apply (mem_cell_iff_coordinates _ _ _).2
  intro k
  norm_num [poissonBrickCoords]

/-- At a relative-open facet point, a distinct closed incident cell meets the
first cell in the entire closed facet and has a matching relative-open slot. -/
theorem exists_facet_of_mem_closure {a : F} {j : I} {x : V} (hj : a.1 ≠ j)
    (hx : x ∈ openFace M a) (hxj : x ∈ closure K(j)) :
    ∃ s : Fin 3 × Bool, closure K(a.1) ∩ closure K(j) = closedFace M a ∧
      openFace M a ⊆ openFace M (j, s) := by
  have hxi := closedFace_subset_closure M a (openFace_subset_closedFace M a hx)
  rcases M.shared_faces a.1 j with hd | ⟨side, σ, rev, hinter, hcoords⟩
  · exact (Set.disjoint_left.1 hd hxi hxj).elim
  have hface : x ∈ poissonBrickFace (M.linear a.1) (M.origin a.1) side :=
    hinter ▸ ⟨hxi, hxj⟩
  have hfree (k : Fin 3) (hk : k ≠ a.2.1) : side k = none := by
    cases h : side k with
    | none => rfl
    | some b => exact (hk (fixed_coordinate_of_mem_openFace M hx (hface.2 k b h)).1).elim
  have hfixed : side a.2.1 = some a.2.2 := by
    cases h : side a.2.1 with
    | some b =>
      rw [(fixed_coordinate_of_mem_openFace M hx (hface.2 _ b h)).2]
    | none =>
      exfalso
      have hn (k : Fin 3) : side k = none := by
        by_cases hk : k = a.2.1
        · simpa [hk] using h
        · exact hfree k hk
      have ho : M.origin a.1 ∈ poissonBrickFace (M.linear a.1) (M.origin a.1) side :=
        ⟨subset_closure (origin_mem M a.1), fun k b hk => by simp [hn k] at hk⟩
      rw [← hinter] at ho
      have hc : closure K(j) ⊆ K(a.1)ᶜ :=
        closure_minimal (fun y hy hya => Set.disjoint_left.1 (M.cell_disjoint hj) hya hy)
          (poissonAffineBrick (M.linear a.1) (M.origin a.1)).isOpen.isClosed_compl
      exact hc ho.2 (origin_mem M a.1)
  have hs : side = fun k => if k = a.2.1 then some a.2.2 else none := by
    funext k
    by_cases hk : k = a.2.1
    · simpa [hk] using hfixed
    · simp [hk, hfree k hk]
  have hwhole : closure K(a.1) ∩ closure K(j) = closedFace M a := by
    simpa [closedFace, hs] using hinter
  let l := σ.symm a.2.1
  let b := if rev l then !a.2.2 else a.2.2
  refine ⟨(l, b), hwhole, fun y hy => ?_⟩
  have hyface := openFace_subset_closedFace M a hy
  have hmap (k : Fin 3) : C(j) y k =
      if rev k then -C(a.1) y (σ k) else C(a.1) y (σ k) :=
    congrFun (hcoords y (hs.symm ▸ hyface)) k
  change C(j) y l = endpt b ∧ ∀ k ≠ l, C(j) y k ∈ Ioo (-1 : ℝ) 1
  have hl : σ l = a.2.1 := σ.apply_symm_apply _
  refine ⟨?_, fun k hk => ?_⟩
  · rw [hmap, hl, hy.1]
    rcases a with ⟨i, a, p⟩
    cases hp : rev l <;> cases p <;> simp [b, hp, poissonBrickEndpoint]
  · have hk' : σ k ≠ a.2.1 := fun e => hk (σ.injective (e.trans hl.symm))
    have he := hy.2 (σ k) hk'
    rw [hmap]
    cases h : rev k <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Ioo]
    · exact he
    · exact ⟨by linarith [he.2], by linarith [he.1]⟩

/-- Matching picks out both whole closed facets and their common relative interior. -/
theorem matches_faces {a b : F} (h : Matches M a b) :
    closure K(a.1) ∩ closure K(b.1) = closedFace M a ∧
    closure K(a.1) ∩ closure K(b.1) = closedFace M b ∧
    openFace M a = openFace M b := by
  obtain ⟨x, hx, hy⟩ := h.2
  have hxc := closedFace_subset_closure M a (openFace_subset_closedFace M a hx)
  have hyc := closedFace_subset_closure M b (openFace_subset_closedFace M b hy)
  obtain ⟨s, hs, hsub⟩ := exists_facet_of_mem_closure M h.1 hx hyc
  obtain ⟨t, ht, hsub'⟩ := exists_facet_of_mem_closure M h.1.symm hy hxc
  have hb : s = b.2 := by
    by_contra hn
    exact Set.disjoint_left.1 (relativeOpenFace_disjoint _ _ hn) (hsub hx) hy
  have ha : t = a.2 := by
    by_contra hn
    exact Set.disjoint_left.1 (relativeOpenFace_disjoint _ _ hn) (hsub' hy) hx
  subst s
  subst t
  exact ⟨hs, (inter_comm _ _).trans ht, Subset.antisymm hsub hsub'⟩

/-- The two parametrizations of a shared facet induce the same physical area measure. -/
theorem areaMeasure_eq_of_matches {a b : F} (h : Matches M a b) :
    areaMeasure M b = areaMeasure M a := by
  unfold areaMeasure
  rw [faceMeasure_eq_hausdorff, faceMeasure_eq_hausdorff]
  exact congrArg _ (matches_faces M h).2.2.symm

/-- Each physical facet normal has unit length. -/
theorem norm_normal (a : F) : ‖normal M a‖ = 1 := norm_faceNormal _ _

private theorem continuous_coordinate (i : I) (k : Fin 3) : Continuous (fun y => C(i) y k) :=
  (EuclideanSpace.proj k : V →L[ℝ] ℝ).continuous.comp
    ((M.linear i).symm.continuous.comp (continuous_id.sub continuous_const))

private theorem inner_normal_sub (a : F) {x y : V} (hx : x ∈ openFace M a) :
    ⟪y - x, normal M a⟫_ℝ =
      (endpt a.2.2 / ‖faceGradient (M.linear a.1) a.2.1‖) *
        (C(a.1) y a.2.1 - endpt a.2.2) := by
  have he : (M.linear a.1).symm (x - M.origin a.1) a.2.1 = endpt a.2.2 := hx.1
  rw [normal, inner_faceNormal,
    show y - x = (y - M.origin a.1) - (x - M.origin a.1) by abel, map_sub, PiLp.sub_apply, he]
  rfl

/-- Near a relative-open facet point the actual cell and its closure are
respectively the inward open and closed half-spaces of the outward normal. -/
theorem eventually_mem_halfspaces (a : F) {x : V} (hx : x ∈ openFace M a) :
    ∀ᶠ y in 𝓝 x,
      (y ∈ K(a.1) ↔ ⟪y - x, normal M a⟫_ℝ < 0) ∧
      (y ∈ closure K(a.1) ↔ ⟪y - x, normal M a⟫_ℝ ≤ 0) := by
  rcases a with ⟨i, k, b⟩
  have hxk : C(i) x k = endpt b := hx.1
  have hnear : ∀ᶠ y in 𝓝 x, ∀ l ≠ k, C(i) y l ∈ Ioo (-1 : ℝ) 1 := by
    refine Filter.eventually_all.2 fun l => ?_
    by_cases hl : l = k
    · exact Filter.Eventually.of_forall fun _ hn => (hn hl).elim
    · have he : ∀ᶠ y in 𝓝 x, C(i) y l ∈ Ioo (-1 : ℝ) 1 :=
        (continuous_coordinate M i l).continuousAt (Ioo_mem_nhds (hx.2 l hl).1 (hx.2 l hl).2)
      exact he.mono fun _ hy _ => hy
  have hmem (y : V) (hy : ∀ l ≠ k, C(i) y l ∈ Ioo (-1 : ℝ) 1) :
      (y ∈ K(i) ↔ C(i) y k ∈ Ioo (-1 : ℝ) 1) ∧
      (y ∈ closure K(i) ↔ C(i) y k ∈ Icc (-1 : ℝ) 1) := by
    rw [mem_cell_iff_coordinates, mem_poissonAffineBrick_closure]
    refine ⟨⟨fun h => h k, fun h l => ?_⟩, ⟨fun h => h k, fun h l => ?_⟩⟩
    · by_cases hl : l = k
      · simpa [hl] using h
      · exact hy l hl
    · by_cases hl : l = k
      · simpa [hl] using h
      · exact Ioo_subset_Icc_self (hy l hl)
  have hg := norm_faceGradient_pos (M.linear i) k
  cases b
  · have hxL : C(i) x k = -1 := hxk
    have htop : ∀ᶠ y in 𝓝 x, C(i) y k < 1 :=
      (continuous_coordinate M i k).continuousAt
        (Iio_mem_nhds (show C(i) x k < 1 by rw [hxL]; norm_num))
    filter_upwards [hnear, htop] with y hy hy'
    have hh := hmem y hy
    have hd : (-1 : ℝ) / ‖faceGradient (M.linear i) k‖ < 0 :=
      div_neg_of_neg_of_pos (by norm_num) hg
    rw [hh.1, hh.2, inner_normal_sub M (i, k, false) hx]
    change (_ ↔ (-1 : ℝ) / ‖faceGradient (M.linear i) k‖ * (C(i) y k - -1) < 0) ∧
      (_ ↔ (-1 : ℝ) / ‖faceGradient (M.linear i) k‖ * (C(i) y k - -1) ≤ 0)
    simp only [mem_Ioo, mem_Icc, hy', hy'.le, and_true]
    constructor
    · simpa only [sub_pos, mul_zero] using
        (mul_lt_mul_left_of_neg hd : _ ↔ 0 < C(i) y k - -1).symm
    · simpa only [sub_nonneg, mul_zero] using
        (mul_le_mul_left_of_neg hd : _ ↔ 0 ≤ C(i) y k - -1).symm
  · have hxR : C(i) x k = 1 := hxk
    have hbot : ∀ᶠ y in 𝓝 x, -1 < C(i) y k :=
      (continuous_coordinate M i k).continuousAt
        (Ioi_mem_nhds (show -1 < C(i) x k by rw [hxR]; norm_num))
    filter_upwards [hnear, hbot] with y hy hy'
    have hh := hmem y hy
    have hd : 0 < (1 : ℝ) / ‖faceGradient (M.linear i) k‖ := div_pos one_pos hg
    rw [hh.1, hh.2, inner_normal_sub M (i, k, true) hx]
    change (_ ↔ (1 : ℝ) / ‖faceGradient (M.linear i) k‖ * (C(i) y k - 1) < 0) ∧
      (_ ↔ (1 : ℝ) / ‖faceGradient (M.linear i) k‖ * (C(i) y k - 1) ≤ 0)
    simp only [mem_Ioo, mem_Icc, hy', hy'.le, true_and]
    constructor
    · simpa only [sub_neg, mul_zero] using
        (mul_lt_mul_iff_right₀ hd : _ ↔ C(i) y k - 1 < 0).symm
    · simpa only [sub_nonpos, mul_zero] using
        (mul_le_mul_iff_right₀ hd : _ ↔ C(i) y k - 1 ≤ 0).symm

private theorem exists_positive_step {p : V → Prop} {x : V} (d : V)
    (h : ∀ᶠ y in 𝓝 x, p y) : ∃ t : ℝ, 0 < t ∧ p (x + t • d) := by
  have hc : Continuous (fun t : ℝ => x + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hc₀ := hc.continuousAt (x := 0)
  change Tendsto (fun t : ℝ => x + t • d) (𝓝 0) (𝓝 (x + (0 : ℝ) • d)) at hc₀
  have hlim : Tendsto (fun t : ℝ => x + t • d) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using hc₀
  have ht := hlim.eventually h
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0 := self_mem_nhdsWithin
  exact (hp.and (ht.filter_mono nhdsWithin_le_nhds)).exists

/-- The physical outward normals of two matching slots have opposite signs. -/
theorem normal_eq_neg_of_matches {a b : F} (h : Matches M a b) :
    normal M b = -normal M a := by
  obtain ⟨x, hx, hy⟩ := h.2
  by_contra hn
  have hsum : normal M a + normal M b ≠ 0 := by
    intro he
    exact hn (eq_neg_of_add_eq_zero_right he)
  have hni : 0 < ‖normal M a + normal M b‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 hsum) _
  rw [norm_add_sq_real, norm_normal M a, norm_normal M b] at hni
  let d := -(normal M a + normal M b)
  have hda : ⟪d, normal M a⟫_ℝ < 0 := by
    rw [show d = -(normal M a + normal M b) from rfl, inner_neg_left, inner_add_left,
      real_inner_self_eq_norm_sq, norm_normal, ← real_inner_comm (normal M b) (normal M a)]
    linarith
  have hdb : ⟪d, normal M b⟫_ℝ < 0 := by
    rw [show d = -(normal M a + normal M b) from rfl, inner_neg_left, inner_add_left,
      real_inner_self_eq_norm_sq, norm_normal]
    linarith
  obtain ⟨t, ht, ha, hb⟩ :=
    exists_positive_step d ((eventually_mem_halfspaces M a hx).and
      (eventually_mem_halfspaces M b hy))
  apply Set.disjoint_left.1 (M.cell_disjoint h.1) (ha.1.2 ?_) (hb.1.2 ?_)
  · simpa [real_inner_smul_left] using mul_neg_of_pos_of_neg ht hda
  · simpa [real_inner_smul_left] using mul_neg_of_pos_of_neg ht hdb

/-- At a common relative-open point, the union of the two closed cells
contains a neighborhood. This also covers a geometrically matched slit. -/
theorem openFace_subset_interior_closure_of_matches {a b : F} (h : Matches M a b) :
    openFace M a ⊆ interior (closure (Ω : Set V)) := by
  intro x hx
  have hy := (matches_faces M h).2.2 ▸ hx
  apply mem_interior_iff_mem_nhds.2
  filter_upwards [eventually_mem_halfspaces M a hx, eventually_mem_halfspaces M b hy] with y ha hb
  by_cases hy' : ⟪y - x, normal M a⟫_ℝ ≤ 0
  · exact closure_mono (M.cell_le a.1) (ha.2.2 hy')
  · apply closure_mono (M.cell_le b.1) (hb.2.2 ?_)
    rw [normal_eq_neg_of_matches M h, inner_neg_right]
    exact neg_nonpos.mpr (le_of_not_ge hy')

private theorem exists_distinct_closed_cell [Finite I] {a : F} {x : V}
    (hx : x ∈ openFace M a) (hΩ : x ∈ (Ω : Set V)) :
    ∃ j ≠ a.1, x ∈ closure K(j) := by
  classical
  by_contra! hn
  let other := ⋃ j : {j : I // j ≠ a.1}, closure K(j.val)
  let N := (Ω : Set V) \ other
  have hopen : IsOpen N := Ω.isOpen.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hxN : x ∈ N := ⟨hΩ, fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact hn j.val j.property hj⟩
  have hN : N ⊆ closure K(a.1) := by
    intro y hy
    have hc : y ∈ closure (Ω : Set V) := subset_closure hy.1
    rw [M.closure_eq] at hc
    obtain ⟨j, hj⟩ := mem_iUnion.1 hc
    by_cases he : j = a.1
    · exact he ▸ hj
    · exact (hy.2 (mem_iUnion.2 ⟨⟨j, he⟩, hj⟩)).elim
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ N := hopen.mem_nhds hxN
  obtain ⟨t, ht, htN, htK⟩ :=
    exists_positive_step (normal M a) (hnear.and (eventually_mem_halfspaces M a hx))
  have hpos : 0 < ⟪x + t • normal M a - x, normal M a⟫_ℝ := by
    simpa [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_normal] using ht
  exact (not_le_of_gt hpos) (htK.2.1 (hN htN))

private theorem match_unique {a b c : F} (hab : Matches M a b) (hac : Matches M a c) :
    b = c := by
  obtain ⟨x, hx, hy⟩ := hab.2
  have hz : x ∈ openFace M c := (matches_faces M hac).2.2 ▸ hx
  have hs : b.1 = c.1 := by
    by_contra hn
    have hbc : Matches M b c := ⟨hn, ⟨x, hy, hz⟩⟩
    have hnb := normal_eq_neg_of_matches M hab
    have hnc := normal_eq_neg_of_matches M hac
    have hopp := normal_eq_neg_of_matches M hbc
    rw [← hnb] at hnc
    rw [hnc] at hopp
    have hzero : normal M b = 0 := by
      have he : normal M b + normal M b = 0 := by
        nth_rw 2 [hopp]
        exact add_neg_cancel _
      rw [← two_smul ℝ] at he
      exact (smul_eq_zero.1 he).resolve_left (by norm_num)
    have hnorm := norm_normal M b
    simp [hzero] at hnorm
  rcases b with ⟨i, s⟩
  rcases c with ⟨j, t⟩
  change i = j at hs
  subst j
  congr 1
  by_contra hst
  exact Set.disjoint_left.1 (relativeOpenFace_disjoint _ _ hst) hy hz

/-- A relative-open facet slot meeting the domain has exactly one physical match. -/
theorem existsUnique_match [Finite I] (a : F) (ha : IsInterior M a) :
    ∃! b, Matches M a b := by
  obtain ⟨x, hx, hΩ⟩ := ha
  obtain ⟨j, hj, hxj⟩ := exists_distinct_closed_cell M hx hΩ
  obtain ⟨s, _, hs⟩ := exists_facet_of_mem_closure M hj.symm hx hxj
  have hb : Matches M a (j, s) := ⟨hj.symm, ⟨x, hx, hs hx⟩⟩
  exact ⟨(j, s), hb, fun _ hc => match_unique M hc hb⟩

/-- In a regular-open domain, the entire relative interior of a
geometrically matched facet lies in the domain. -/
theorem openFace_subset_domain_of_matches (hΩ : interior (closure (Ω : Set V)) ⊆ Ω)
    {a b : F} (h : Matches M a b) : openFace M a ⊆ Ω :=
  (openFace_subset_interior_closure_of_matches M h).trans hΩ

/-- On a finite regular-open mesh domain, interior slots are precisely those with
a whole geometric match across the facet. -/
theorem isInterior_iff_exists_match [Finite I]
    (hΩ : interior (closure (Ω : Set V)) ⊆ Ω) (a : F) :
    IsInterior M a ↔ ∃ b, Matches M a b := by
  refine ⟨fun ha => (existsUnique_match M a ha).exists, ?_⟩
  rintro ⟨b, h⟩
  obtain ⟨x, hx, _⟩ := h.2
  exact ⟨x, hx, openFace_subset_domain_of_matches M hΩ h hx⟩

/-- A slot misses the open domain precisely when its relative interior lies
in the domain frontier. -/
theorem not_isInterior_iff_subset_frontier (a : F) :
    ¬IsInterior M a ↔ openFace M a ⊆ frontier (Ω : Set V) := by
  rw [Ω.isOpen.frontier_eq]
  constructor
  · intro ha x hx
    have hc := closedFace_subset_closure M a (openFace_subset_closedFace M a hx)
    exact ⟨closure_mono (M.cell_le a.1) hc, fun hΩ => ha ⟨x, hx, hΩ⟩⟩
  · rintro ha ⟨x, hx, hΩ⟩
    exact (ha hx).2 hΩ

private theorem closedFace_subset_brickFace_of_mem {a : F} {x : V}
    (hx : x ∈ openFace M a) {side : Fin 3 → Option Bool}
    (hside : x ∈ poissonBrickFace (M.linear a.1) (M.origin a.1) side) :
    closedFace M a ⊆ poissonBrickFace (M.linear a.1) (M.origin a.1) side := by
  intro y hy
  refine ⟨hy.1, fun k b hk => ?_⟩
  obtain ⟨rfl, rfl⟩ := fixed_coordinate_of_mem_openFace M hx (hside.2 k b hk)
  exact hy.2 _ _ (ite_eq_left rfl)

/-- If the relative interior of a facet touches the domain frontier, the
entire closed facet lies there. This uses the mesh's whole-face boundary data. -/
theorem closedFace_subset_frontier_of_mem {a : F} {x : V}
    (hx : x ∈ openFace M a) (hΩ : x ∈ frontier (Ω : Set V)) :
    closedFace M a ⊆ frontier (Ω : Set V) := by
  obtain ⟨j, side, hxj, hsub⟩ := M.boundary_faces x hΩ
  by_cases hj : a.1 = j
  · subst j
    exact (closedFace_subset_brickFace_of_mem M hx hxj).trans hsub
  · obtain ⟨s, _, hs⟩ := exists_facet_of_mem_closure M hj hx hxj.1
    have hm : Matches M a (j, s) := ⟨hj, ⟨x, hx, hs hx⟩⟩
    obtain ⟨ha, hb, _⟩ := matches_faces M hm
    rw [← ha, hb]
    exact (closedFace_subset_brickFace_of_mem M (hs hx) hxj).trans hsub

/-- If a relative-open facet meets the domain, its whole relative interior
lies in the domain. -/
theorem openFace_subset_domain {a : F} (ha : IsInterior M a) : openFace M a ⊆ Ω := by
  intro x hx
  by_contra hn
  have hc := closedFace_subset_closure M a (openFace_subset_closedFace M a hx)
  have hfront : x ∈ frontier (Ω : Set V) := by
    rw [Ω.isOpen.frontier_eq]
    exact ⟨closure_mono (M.cell_le a.1) hc, hn⟩
  obtain ⟨y, hy, hΩ⟩ := ha
  have hfy := closedFace_subset_frontier_of_mem M hx hfront (openFace_subset_closedFace M a hy)
  exact (Ω.isOpen.frontier_eq ▸ hfy).2 hΩ

/-- The facet partner crosses an interior facet and fixes slots on the domain frontier. -/
def partner [Finite I] (a : F) : F := by
  classical
  exact if ha : IsInterior M a then (existsUnique_match M a ha).exists.choose else a

/-- A slot on the domain frontier is fixed. -/
theorem partner_of_not_isInterior [Finite I] {a : F} (ha : ¬IsInterior M a) :
    partner M a = a := by
  rw [partner, dite_eq_right ha]

/-- The partner of an interior slot is its physical match. -/
theorem partner_matches [Finite I] {a : F} (ha : IsInterior M a) :
    Matches M a (partner M a) := by
  rw [partner, dite_eq_left ha]
  exact (existsUnique_match M a ha).exists.choose_spec

/-- A geometric match for an interior slot must be its partner. -/
theorem eq_partner_of_matches [Finite I] {a b : F} (ha : IsInterior M a) (h : Matches M a b) :
    b = partner M a :=
  match_unique M h (partner_matches M ha)

/-- The partner shares the actual relative-open facet. -/
theorem openFace_partner [Finite I] (a : F) : openFace M (partner M a) = openFace M a := by
  by_cases ha : IsInterior M a
  · exact (matches_faces M (partner_matches M ha)).2.2.symm
  · rw [partner_of_not_isInterior M ha]

/-- An interior partner is interior. -/
theorem partner_isInterior [Finite I] {a : F} (ha : IsInterior M a) :
    IsInterior M (partner M a) := by
  unfold IsInterior
  rw [openFace_partner]
  exact ha

/-- On the finite mesh, pairing the physical slots defines an involution. -/
theorem partner_involutive [Finite I] : Function.Involutive (partner M) := by
  intro a
  by_cases ha : IsInterior M a
  · exact (eq_partner_of_matches M (partner_isInterior M ha)
      (matches_symm M (partner_matches M ha))).symm
  · rw [partner_of_not_isInterior M ha, partner_of_not_isInterior M ha]

/-- The involution fixes precisely the slots whose relative-open facets lie on the frontier. -/
theorem partner_eq_self_iff_subset_frontier [Finite I] (a : F) :
    partner M a = a ↔ openFace M a ⊆ frontier (Ω : Set V) := by
  rw [← not_isInterior_iff_subset_frontier]
  refine ⟨fun he ha => ?_, partner_of_not_isInterior M⟩
  exact (partner_matches M ha).1 (congrArg Prod.fst he).symm

/-- The fixed slots are precisely the closed physical facets on the frontier. -/
theorem partner_eq_self_iff_closedFace_subset_frontier [Finite I] (a : F) :
    partner M a = a ↔ closedFace M a ⊆ frontier (Ω : Set V) := by
  rw [partner_eq_self_iff_subset_frontier]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := openFace_nonempty M a
    exact closedFace_subset_frontier_of_mem M hx (h hx)
  · exact fun h => (openFace_subset_closedFace M a).trans h

/-- The closed cells of an interior pair intersect in the entire facet. -/
theorem closedFace_eq_inter_partner [Finite I] {a : F} (ha : IsInterior M a) :
    closedFace M a = closure K(a.1) ∩ closure K((partner M a).1) :=
  (matches_faces M (partner_matches M ha)).1.symm

/-- The partner shares the entire closed physical facet. -/
theorem closedFace_partner [Finite I] (a : F) :
    closedFace M (partner M a) = closedFace M a := by
  by_cases ha : IsInterior M a
  · obtain ⟨h₁, h₂, _⟩ := matches_faces M (partner_matches M ha)
    exact h₂.symm.trans h₁
  · rw [partner_of_not_isInterior M ha]

/-- Pairing preserves the two-dimensional physical area measure. -/
theorem areaMeasure_partner [Finite I] (a : F) :
    areaMeasure M (partner M a) = areaMeasure M a := by
  by_cases ha : IsInterior M a
  · exact areaMeasure_eq_of_matches M (partner_matches M ha)
  · rw [partner_of_not_isInterior M ha]

/-- The paired physical outward normals oppose at every interior slot. -/
theorem normal_partner [Finite I] {a : F} (ha : IsInterior M a) :
    normal M (partner M a) = -normal M a :=
  normal_eq_neg_of_matches M (partner_matches M ha)

/-- The actual cell boundary normals oppose almost everywhere on the shared facet. -/
theorem ae_cellBoundaryNormal_partner [Finite I] {a : F} (ha : IsInterior M a) :
    ∀ᵐ x ∂areaMeasure M a,
      (boundaryData (M.linear (partner M a).1) (M.origin (partner M a).1)).ν x =
        -(boundaryData (M.linear a.1) (M.origin a.1)).ν x := by
  have hp : ∀ᵐ x ∂areaMeasure M (partner M a),
      (boundaryData (M.linear (partner M a).1) (M.origin (partner M a).1)).ν x =
        normal M (partner M a) := boundaryData_normal_ae_eq _ _ _
  have hq : ∀ᵐ x ∂areaMeasure M a,
      (boundaryData (M.linear a.1) (M.origin a.1)).ν x = normal M a :=
    boundaryData_normal_ae_eq _ _ _
  rw [areaMeasure_partner M a] at hp
  filter_upwards [hp, hq] with x hp' hq'
  rw [hp', hq', normal_partner M ha]

end

end StokesAffineBrickFacetIncidence
end ElmanSilvesterWathen.Chapter03
