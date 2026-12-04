/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.ArcFrontierComplement

/-!
# Subanalytic strips between ordered planar traces
-/

open Bornology Set Topology

namespace RealAnalyticGeometry

/-- The open vertical fibers between two real profiles over a horizontal interval. -/
def verticalStrip (a b : ℝ) (l u : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo (l p.1) (u p.1)}

/-- A strip between ordered continuous profiles is preconnected, via vertical
interpolation from an open rectangle. -/
theorem isPreconnected_verticalStrip {a b : ℝ} {l u : ℝ → ℝ}
    (hl : ContinuousOn l (Ioo a b)) (hu : ContinuousOn u (Ioo a b))
    (hlt : ∀ x ∈ Ioo a b, l x < u x) : IsPreconnected (verticalStrip a b l u) := by
  let V := Ioo a b ×ˢ Ioo (0 : ℝ) 1
  let φ (p : ℝ × ℝ) := (p.1, (1 - p.2) * l p.1 + p.2 * u p.1)
  have hc : ContinuousOn φ V := by
    have hl' := hl.comp continuous_fst.continuousOn (fun _ hp => hp.1 : MapsTo Prod.fst V _)
    have hu' := hu.comp continuous_fst.continuousOn (fun _ hp => hp.1 : MapsTo Prod.fst V _)
    exact continuous_fst.continuousOn.prodMk
      (((continuousOn_const.sub continuous_snd.continuousOn).mul hl').add
        (continuous_snd.continuousOn.mul hu'))
  have he : φ '' V = verticalStrip a b l u := by
    ext p
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have h := hlt x hx
      change _ ∧ l x < (1 - t) * l x + t * u x ∧ (1 - t) * l x + t * u x < u x
      refine ⟨hx, ?_, ?_⟩
      · nlinarith only [mul_pos ht.1 (sub_pos.mpr h)]
      · nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr h)]
    · rintro ⟨hx, hyl, hyu⟩
      let t := (p.2 - l p.1) / (u p.1 - l p.1)
      have hpos := sub_pos.mpr (hlt p.1 hx)
      have ht : t ∈ Ioo 0 1 := ⟨div_pos (sub_pos.mpr hyl) hpos,
        (div_lt_one hpos).mpr (sub_lt_sub_right hyu _)⟩
      refine ⟨(p.1, t), ⟨hx, ht⟩, Prod.ext rfl ?_⟩
      change (1 - t) * l p.1 + t * u p.1 = p.2
      have ht' := div_mul_cancel₀ (p.2 - l p.1) hpos.ne'
      change t * (u p.1 - l p.1) = p.2 - l p.1 at ht'
      linarith only [show t * (u p.1 - l p.1) = p.2 - l p.1 from ht']
  rw [← he]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image φ hc

/-- A strip between continuous profiles whose graphs over the closed interval are
subanalytic is a bounded subanalytic projection. -/
theorem isSubanalytic_verticalStrip {a b : ℝ} {l u : ℝ → ℝ}
    (hl : ContinuousOn l (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (hls : IsSubanalytic ((Icc a b).graphOn l))
    (hus : IsSubanalytic ((Icc a b).graphOn u)) : IsSubanalytic (verticalStrip a b l u) := by
  let P := (ℝ × ℝ) × (ℝ × ℝ)
  let W : Set P := {z | z.1.1 ∈ Ioo a b ∧ (z.1.1, z.2.1) ∈ (Icc a b).graphOn l ∧
    (z.1.1, z.2.2) ∈ (Icc a b).graphOn u ∧ z.2.1 < z.1.2 ∧ z.1.2 < z.2.2}
  have hleft : IsSubanalytic {z : P | z.1.1 ∈ Ioo a b} := by
    have hI : IsSemianalytic (Ioo a b) :=
      (isSemianalytic_setOf_lt analyticOnNhd_const analyticOnNhd_id).inter
        (isSemianalytic_setOf_lt analyticOnNhd_id analyticOnNhd_const)
    exact hI.isSubanalytic.preimage (analyticOnNhd_fst.comp analyticOnNhd_fst (mapsTo_univ _ _))
  have hl' : IsSubanalytic {z : P | (z.1.1, z.2.1) ∈ (Icc a b).graphOn l} :=
    hls.preimage ((analyticOnNhd_fst.comp analyticOnNhd_fst (mapsTo_univ _ _)).prod
      (analyticOnNhd_fst.comp analyticOnNhd_snd (mapsTo_univ _ _)))
  have hu' : IsSubanalytic {z : P | (z.1.1, z.2.2) ∈ (Icc a b).graphOn u} :=
    hus.preimage ((analyticOnNhd_fst.comp analyticOnNhd_fst (mapsTo_univ _ _)).prod
      (analyticOnNhd_snd.comp analyticOnNhd_snd (mapsTo_univ _ _)))
  have hyl : IsSubanalytic {z : P | z.2.1 < z.1.2} :=
    (isSemianalytic_setOf_lt (analyticOnNhd_fst.comp analyticOnNhd_snd (mapsTo_univ _ _))
      (analyticOnNhd_snd.comp analyticOnNhd_fst (mapsTo_univ _ _))).isSubanalytic
  have hyu : IsSubanalytic {z : P | z.1.2 < z.2.2} :=
    (isSemianalytic_setOf_lt (analyticOnNhd_snd.comp analyticOnNhd_fst (mapsTo_univ _ _))
      (analyticOnNhd_snd.comp analyticOnNhd_snd (mapsTo_univ _ _))).isSubanalytic
  have hW : IsSubanalytic W := hleft.inter (hl'.inter (hu'.inter (hyl.inter hyu)))
  obtain ⟨L, hL⟩ := (isCompact_Icc.image_of_continuousOn hl).isBounded.exists_norm_le
  obtain ⟨U, hU⟩ := (isCompact_Icc.image_of_continuousOn hu).isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := a) (b := b)).isBounded.exists_norm_le
  let B := max R (max L U)
  have hb : IsBounded W := isBounded_iff_forall_norm_le.mpr ⟨B, fun z hz => by
    obtain ⟨hx, hzl, hzu, hyl', hyu'⟩ := hz
    have hxb := hR z.1.1 (Ioo_subset_Icc_self hx)
    have hlb := hL z.2.1 ⟨z.1.1, (mem_graphOn.mp hzl).1, (mem_graphOn.mp hzl).2⟩
    have hub := hU z.2.2 ⟨z.1.1, (mem_graphOn.mp hzu).1, (mem_graphOn.mp hzu).2⟩
    have hLB : L ≤ B := (le_max_left L U).trans (le_max_right _ _)
    have hUB : U ≤ B := (le_max_right L U).trans (le_max_right _ _)
    have hyb : ‖z.1.2‖ ≤ B := by
      rw [Real.norm_eq_abs] at hlb hub ⊢
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [(abs_le.mp hlb).1]
      · linarith [(abs_le.mp hub).2]
    exact max_le (max_le (hxb.trans (le_max_left _ _)) hyb)
      (max_le (hlb.trans hLB) (hub.trans hUB))⟩
  have hp := hW.image_fst_of_isCompact_closure hb.isCompact_closure
  convert hp using 1
  ext z
  constructor
  · rintro ⟨hx, hzl, hzu⟩
    exact ⟨(z, l z.1, u z.1), ⟨hx, mem_graphOn.mpr ⟨Ioo_subset_Icc_self hx, rfl⟩,
      mem_graphOn.mpr ⟨Ioo_subset_Icc_self hx, rfl⟩, hzl, hzu⟩, rfl⟩
  · rintro ⟨⟨w, s, t⟩, ⟨hw, hs, ht, hsl, htu⟩, rfl⟩
    exact ⟨hw, (mem_graphOn.mp hs).2 ▸ hsl, (mem_graphOn.mp ht).2 ▸ htu⟩

/-- A finite local arrangement of arc images and frontier-free vertical strips
suffices for subanalytic complementation in the plane. -/
theorem IsSubanalyticAt.compl_of_local_verticalStrips {I J : Type*} [Finite I] [Finite J]
    {S U : Set (ℝ × ℝ)} {x : ℝ × ℝ} (hS : IsSubanalytic S) (hU : IsOpen U) (hx : x ∈ U)
    {K D : I → Set ℝ} {γ : I → ℝ → ℝ × ℝ} {a b : J → ℝ} {l u : J → ℝ → ℝ}
    (hKc : ∀ i, IsCompact (K i)) (hKs : ∀ i, IsSemianalytic (K i))
    (hD : ∀ i, IsSubanalytic (D i)) (hDK : ∀ i, D i ⊆ K i)
    (hγ : ∀ i, AnalyticOnNhd ℝ (γ i) (K i))
    (hl : ∀ j, ContinuousOn (l j) (Icc (a j) (b j)))
    (hu : ∀ j, ContinuousOn (u j) (Icc (a j) (b j)))
    (hls : ∀ j, IsSubanalytic ((Icc (a j) (b j)).graphOn (l j)))
    (hus : ∀ j, IsSubanalytic ((Icc (a j) (b j)).graphOn (u j)))
    (hlt : ∀ j t, t ∈ Ioo (a j) (b j) → l j t < u j t)
    (hf : ∀ j, verticalStrip (a j) (b j) (l j) (u j) ⊆ (frontier S)ᶜ)
    (hcover : U ⊆ (⋃ i, γ i '' D i) ∪ ⋃ j, verticalStrip (a j) (b j) (l j) (u j)) :
    IsSubanalyticAt Sᶜ x :=
  IsSubanalyticAt.compl_of_finite_arc_cells hS hU hx hKc hKs hD hDK hγ
    (fun j => isSubanalytic_verticalStrip (hl j) (hu j) (hls j) (hus j))
    (fun j => isPreconnected_verticalStrip ((hl j).mono Ioo_subset_Icc_self)
      ((hu j).mono Ioo_subset_Icc_self) (hlt j)) hf hcover

/-- In a rectangle with ordered profiles between its horizontal edges, every interior
point lies on a profile or in the strip between an adjacent pair. -/
theorem rectangle_subset_graphs_union_verticalStrips {n : ℕ} {a b c d : ℝ}
    {f : Fin (n + 1) → ℝ → ℝ}
    (hbot : ∀ x ∈ Ioo a b, f 0 x = c) (htop : ∀ x ∈ Ioo a b, f (Fin.last n) x = d) :
    Ioo a b ×ˢ Ioo c d ⊆ (⋃ i, (Ioo a b).graphOn (f i)) ∪
      ⋃ j : Fin n, verticalStrip a b (f j.castSucc) (f j.succ) := by
  classical
  intro z hz
  by_cases h : ∃ i, f i z.1 = z.2
  · obtain ⟨i, hi⟩ := h
    exact Or.inl (mem_iUnion.mpr ⟨i, mem_graphOn.mpr ⟨hz.1, hi⟩⟩)
  let A := Finset.univ.filter fun i : Fin (n + 1) => f i z.1 < z.2
  have hA : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [hbot _ hz.1]
    exact hz.2.1⟩⟩
  let k := A.max' hA
  have hk : f k z.1 < z.2 := (Finset.mem_filter.mp (A.max'_mem hA)).2
  have hk' : k < Fin.last n := lt_of_le_of_ne k.le_last fun he => by
    rw [he, htop _ hz.1] at hk
    exact hk.not_gt hz.2.2
  let j : Fin n := ⟨k, hk'⟩
  have hj : j.castSucc = k := rfl
  have hj' : k < j.succ := hj ▸ j.castSucc_lt_succ
  have hzu : z.2 < f j.succ z.1 := by
    refine lt_of_le_of_ne ?_ (fun he => h ⟨j.succ, he.symm⟩)
    by_contra! hu
    exact hj'.not_ge (A.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))
  exact Or.inr (mem_iUnion.mpr ⟨j, hz.1, hj.symm ▸ hk, hzu⟩)

/-- If a rectangle's frontier lies on finitely many ordered analytic profiles, its
intersection with the complement is subanalytic. The analytic profile parameters
may differ from one branch to another. -/
theorem IsSubanalytic.compl_inter_rectangle_of_ordered_analytic_profiles
    {S : Set (ℝ × ℝ)} (hS : IsSubanalytic S) {n : ℕ} {a b c d : ℝ}
    {f : Fin (n + 1) → ℝ → ℝ} {K D : Fin (n + 1) → Set ℝ}
    {γ : Fin (n + 1) → ℝ → ℝ × ℝ}
    (hKc : ∀ i, IsCompact (K i)) (hKs : ∀ i, IsSemianalytic (K i))
    (hD : ∀ i, IsSubanalytic (D i)) (hDK : ∀ i, D i ⊆ K i)
    (hγ : ∀ i, AnalyticOnNhd ℝ (γ i) (K i))
    (hgraph : ∀ i, γ i '' D i = (Ioo a b).graphOn (f i))
    (hc : ∀ i, ContinuousOn (f i) (Icc a b))
    (hs : ∀ i, IsSubanalytic ((Icc a b).graphOn (f i)))
    (hmono : ∀ x ∈ Ioo a b, StrictMono (fun i => f i x))
    (hbot : ∀ x ∈ Ioo a b, f 0 x = c) (htop : ∀ x ∈ Ioo a b, f (Fin.last n) x = d)
    (hf : frontier S ∩ (Ioo a b ×ˢ Ioo c d) ⊆ ⋃ i, (Ioo a b).graphOn (f i)) :
    IsSubanalytic (Sᶜ ∩ (Ioo a b ×ˢ Ioo c d)) := by
  let V := Ioo a b ×ˢ Ioo c d
  let C (j : Fin n) := verticalStrip a b (f j.castSucc) (f j.succ)
  have hCf (j : Fin n) : C j ⊆ (frontier S)ᶜ := by
    rintro z ⟨hx, hzl, hzu⟩ hz
    have hm := (hmono z.1 hx).monotone
    have hz₁ : c < z.2 := by
      rw [← hbot z.1 hx]
      exact (hm (Fin.zero_le _)).trans_lt hzl
    have hz₂ : z.2 < d := by
      rw [← htop z.1 hx]
      exact hzu.trans_le (hm (Fin.le_last _))
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hf ⟨hz, hx, hz₁, hz₂⟩)
    have he := (mem_graphOn.mp hi).2
    rcases Fin.succ_le_or_le_castSucc i j with hi | hi
    · exact hzu.not_ge (he ▸ hm hi)
    · exact hzl.not_ge (he ▸ hm hi)
  have hcover : V ⊆ (⋃ i, γ i '' D i) ∪ ⋃ j, C j := by
    simpa only [hgraph] using rectangle_subset_graphs_union_verticalStrips hbot htop
  obtain ⟨W, hW, he⟩ := exists_subanalytic_compl_inter_eq_of_finite_arc_cells (C := C)
    hS hKc hKs hD hDK hγ
    (fun j : Fin n =>
      isSubanalytic_verticalStrip (hc j.castSucc) (hc j.succ) (hs j.castSucc) (hs j.succ))
    (fun j : Fin n => isPreconnected_verticalStrip ((hc j.castSucc).mono Ioo_subset_Icc_self)
      ((hc j.succ).mono Ioo_subset_Icc_self) (fun _ hx => hmono _ hx j.castSucc_lt_succ)) hCf hcover
  change IsSubanalytic (Sᶜ ∩ V)
  rw [he]
  have hI (s t : ℝ) : IsSemianalytic (Ioo s t) :=
    (isSemianalytic_setOf_lt analyticOnNhd_const analyticOnNhd_id).inter
      (isSemianalytic_setOf_lt analyticOnNhd_id analyticOnNhd_const)
  exact hW.inter ((hI a b).prod (hI c d)).isSubanalytic

/-- Left and right rectangular complement descriptions extend across the common vertical
line by taking the complemented analytic trace on that line. -/
theorem IsSubanalyticAt.compl_of_split_rectangle {S : Set (ℝ × ℝ)} (hS : IsSubanalytic S)
    {a b c d : ℝ} {p : ℝ × ℝ} (hp : p ∈ Ioo a b ×ˢ Ioo c d)
    (hL : IsSubanalytic (Sᶜ ∩ (Ioo a p.1 ×ˢ Ioo c d)))
    (hR : IsSubanalytic (Sᶜ ∩ (Ioo p.1 b ×ˢ Ioo c d))) : IsSubanalyticAt Sᶜ p := by
  let γ (y : ℝ) := (p.1, y)
  have hI : IsSemianalytic (Ioo c d) :=
    (isSemianalytic_setOf_lt analyticOnNhd_const analyticOnNhd_id).inter
      (isSemianalytic_setOf_lt analyticOnNhd_id analyticOnNhd_const)
  have hK : IsSemianalytic (Icc c d) :=
    (isSemianalytic_setOf_le analyticOnNhd_const analyticOnNhd_id).inter
      (isSemianalytic_setOf_le analyticOnNhd_id analyticOnNhd_const)
  have hγ : AnalyticOnNhd ℝ γ (Icc c d) := analyticOnNhd_const.prod analyticOnNhd_id
  have hM := hS.compl_inter_analytic_arc_image hI.isSubanalytic Ioo_subset_Icc_self
    isCompact_Icc hK hγ
  let W := ((Sᶜ ∩ (Ioo a p.1 ×ˢ Ioo c d)) ∪ (Sᶜ ∩ γ '' Ioo c d)) ∪
    (Sᶜ ∩ (Ioo p.1 b ×ˢ Ioo c d))
  have hW : IsSubanalytic W := (hL.union hM).union hR
  apply (hW p).congr_on_open (isOpen_Ioo.prod isOpen_Ioo) hp
  ext z
  constructor
  · rintro ⟨hzS, hz⟩
    refine ⟨?_, hz⟩
    rcases lt_trichotomy z.1 p.1 with hl | he | hr
    · exact Or.inl (Or.inl ⟨hzS, ⟨hz.1.1, hl⟩, hz.2⟩)
    · exact Or.inl (Or.inr ⟨hzS, z.2, hz.2, Prod.ext he.symm rfl⟩)
    · exact Or.inr ⟨hzS, ⟨hr, hz.1.2⟩, hz.2⟩
  · rintro ⟨(hl | hm) | hr, hz⟩
    · exact ⟨hl.1, hz⟩
    · exact ⟨hm.1, hz⟩
    · exact ⟨hr.1, hz⟩

end RealAnalyticGeometry
