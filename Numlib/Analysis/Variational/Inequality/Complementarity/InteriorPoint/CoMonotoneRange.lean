/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.EquiProper
import Mathlib.Topology.Connected.Clopen

/-!
# Convexity of the positive range of a co-monotone field
-/

open Set Bornology
open scoped RealInnerProductSpace

namespace Complementarity.InteriorPoint

variable {ι Z W : Type*} [Fintype ι]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × Z
local notation "D" => domain ι Z
local notation "P" => interior (domain ι Z)

private theorem smul_le_abs {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (r : ℝ) :
    s * r ≤ |r| :=
  (mul_le_mul_of_nonneg_left (le_abs_self _) hs).trans (mul_le_of_le_one_left (abs_nonneg _) hs')

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] in
private theorem weighted_comparisons {H h : E → W} {c : W × W → ℝ}
    {p a b : E} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (he : H p = s • H a + t • H b)
    (hpa : ⟪H p - H a, h p - h a⟫ + c (H p, H a) ≤ ⟪p.1 - a.1, p.2.1 - a.2.1⟫)
    (hpb : ⟪H p - H b, h p - h b⟫ + c (H p, H b) ≤ ⟪p.1 - b.1, p.2.1 - b.2.1⟫) :
    ⟪p.1, s • a.2.1 + t • b.2.1⟫ + ⟪p.2.1, s • a.1 + t • b.1⟫ ≤
      ⟪p.1, p.2.1⟫ + s * ⟪a.1, a.2.1⟫ + t * ⟪b.1, b.2.1⟫ -
        (s * t) * ⟪H b - H a, h b - h a⟫ - s * c (H p, H a) - t * c (H p, H b) := by
  have ha : s • H a + t • H a = H a := by rw [← add_smul, hst, one_smul]
  have hb : s • H b + t • H b = H b := by rw [← add_smul, hst, one_smul]
  have hea : H p - H a = t • (H b - H a) := by
    calc
      H p - H a = (s • H a + t • H b) - (s • H a + t • H a) :=
        congrArg₂ (· - ·) he ha.symm
      _ = _ := by rw [smul_sub]; abel
  have heb : H p - H b = -(s • (H b - H a)) := by
    calc
      H p - H b = (s • H a + t • H b) - (s • H b + t • H b) :=
        congrArg₂ (· - ·) he hb.symm
      _ = _ := by rw [smul_sub]; abel
  rw [hea, real_inner_smul_left, inner_sub_right] at hpa
  rw [heb, inner_neg_left, real_inner_smul_left, inner_sub_right] at hpb
  simp only [inner_sub_left, inner_sub_right] at hpa hpb
  rw [real_inner_comm p.2.1 a.1] at hpa
  rw [real_inner_comm p.2.1 b.1] at hpb
  simp only [inner_add_right, real_inner_smul_right, inner_sub_left, inner_sub_right]
  have h1 := mul_le_mul_of_nonneg_left hpa hs
  have h2 := mul_le_mul_of_nonneg_left hpb ht
  have h3 := congrArg (fun r : ℝ => r * ⟪p.1, p.2.1⟫) hst
  nlinarith only [h1, h2, h3]

set_option maxHeartbeats 500000 in
-- The segment calculation elaborates nested product norms and scalar actions.
/-- Compact free-block bounds over the convex hull of the positive field
range suffice for convexity of that range when the positive restriction is open. -/
theorem IsCoMonotoneOn.convex_positiveFieldRange_of_isFreeBlockCoerciveOver {H : E → W}
    (hm : IsCoMonotoneOn H (nonnegPairs ι))
    (hc : IsFreeBlockCoerciveOver H (convexHull ℝ (positiveFieldRange H)))
    (hH : ContinuousOn H D) (ho : IsOpenMap (Set.domRestrict P (interiorMap H))) :
    Convex ℝ (positiveFieldRange H) := by
  obtain ⟨h, c, _, hcc, _, hmono⟩ := hm
  let G := interiorMap H
  have hG : ContinuousOn G D := continuousOn_interiorMap hH
  have hconv : Convex ℝ (G '' P) := convex_iff_segment_subset.mpr <| by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    let I := segment ℝ (G a) (G b)
    have hI : IsCompact I := by
      change IsCompact (segment ℝ (G a) (G b))
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    obtain ⟨M, hM⟩ := hI.isBounded.exists_norm_le
    obtain ⟨Ca, hCa⟩ := (hI.image (hcc.comp (continuous_snd.prodMk continuous_const) :
      Continuous (fun q : V × W => c (q.2, H a)))).isBounded.exists_norm_le
    obtain ⟨Cb, hCb⟩ := (hI.image (hcc.comp (continuous_snd.prodMk continuous_const) :
      Continuous (fun q : V × W => c (q.2, H b)))).isBounded.exists_norm_le
    have ha' := mem_interior_domain_iff.mp ha
    have hb' := mem_interior_domain_iff.mp hb
    obtain ⟨δa, hδa, hδa'⟩ := exists_pos_le_coordinates ha'.1 ha'.2
    obtain ⟨δb, hδb, hδb'⟩ := exists_pos_le_coordinates hb'.1 hb'.2
    let δ := min δa δb
    have hδ : 0 < δ := lt_min hδa hδb
    let R := Fintype.card ι * M + |⟪a.1, a.2.1⟫| + |⟪b.1, b.2.1⟫| +
      |⟪H b - H a, h b - h a⟫| + Ca + Cb
    let B := ‖(WithLp.toLp 2 (fun _ : ι => R / δ) : V)‖
    let A := D ∩ G ⁻¹' I
    have hAD : A ⊆ D := inter_subset_left
    have hAI : A ⊆ P := by
      rintro p ⟨hp, hI⟩
      obtain ⟨s, t, hs, ht, hst, he⟩ := hI
      apply (interiorMap_mem_interior_target_iff (H := H) hp).mp
      rw [mem_interior_target_iff]
      intro i
      have haI := mem_interior_target_iff.mp
        ((interiorMap_mem_interior_target_iff (H := H) (interior_subset ha)).mpr ha) i
      have hbI := mem_interior_target_iff.mp
        ((interiorMap_mem_interior_target_iff (H := H) (interior_subset hb)).mpr hb) i
      have hei : s * (G a).1 i + t * (G b).1 i = (G p).1 i :=
        congrArg (fun q : V × W => q.1 i) he
      change 0 < (G p).1 i
      rw [← hei]
      by_cases hs' : 0 < s
      · exact add_pos_of_pos_of_nonneg (mul_pos hs' haI) (mul_nonneg ht hbI.le)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hs haI.le)
          (mul_pos (by linarith only [not_lt.mp hs', hst]) hbI)
    have hAB : IsBounded A := by
      have hKS : Set.image Prod.snd I ⊆ convexHull ℝ (positiveFieldRange H) := by
        rintro _ ⟨q, hq, rfl⟩
        obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
        have haH : H a ∈ positiveFieldRange H := ⟨a, ha, rfl⟩
        have hbH : H b ∈ positiveFieldRange H := ⟨b, hb, rfl⟩
        exact (convex_convexHull ℝ (positiveFieldRange H))
          (subset_convexHull ℝ _ haH) (subset_convexHull ℝ _ hbH) hs ht hst
      apply (hc _ (hI.image continuous_snd) hKS B).subset
      rintro p ⟨hp, hI⟩
      have hMp : ‖G p‖ ≤ M := hM _ hI
      have hCap : |c (H p, H a)| ≤ Ca := hCa _ ⟨G p, hI, rfl⟩
      have hCbp : |c (H p, H b)| ≤ Cb := hCb _ ⟨G p, hI, rfl⟩
      have htarget : H p ∈ Set.image Prod.snd I := ⟨G p, hI, rfl⟩
      obtain ⟨s, t, hs, ht, hst, he⟩ := hI
      have hs' : s ≤ 1 := by linarith only [hst, ht]
      have ht' : t ≤ 1 := by linarith only [hst, hs]
      have heH : H p = s • H a + t • H b := (congrArg Prod.snd he).symm
      have haD : a ∈ D := interior_subset ha
      have hbD : b ∈ D := interior_subset hb
      have hpPair : p ∈ pairDomain (nonnegPairs ι) := ⟨hp.1, hp.2.1⟩
      have hw := weighted_comparisons hs ht hst heH (hmono hpPair ⟨haD.1, haD.2.1⟩)
        (hmono hpPair ⟨hbD.1, hbD.2.1⟩)
      have hpp : ⟪p.1, p.2.1⟫ ≤ Fintype.card ι * M :=
        inner_le_card_mul_of_coordProduct_le fun i => (le_abs_self _).trans
          ((PiLp.norm_apply_le (G p).1 i).trans ((le_max_left _ _).trans hMp))
      have hxy : ‖(p.1, p.2.1)‖ ≤ B := by
        apply norm_pair_le_of_nonneg_cross_bound (a := s • a.2.1 + t • b.2.1)
          (b := s • a.1 + t • b.1) hp.1 hp.2.1 hδ
        · intro i
          change δ ≤ s * a.2.1 i + t * b.2.1 i
          calc
            δ = s * δ + t * δ := by rw [← add_mul, hst, one_mul]
            _ ≤ _ := add_le_add
              (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hδa' i).2) hs)
              (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (hδb' i).2) ht)
        · intro i
          change δ ≤ s * a.1 i + t * b.1 i
          calc
            δ = s * δ + t * δ := by rw [← add_mul, hst, one_mul]
            _ ≤ _ := add_le_add
              (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hδa' i).1) hs)
              (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (hδb' i).1) ht)
        · have h1 := smul_le_abs hs hs' ⟪a.1, a.2.1⟫
          have h2 := smul_le_abs ht ht' ⟪b.1, b.2.1⟫
          have h3 := smul_le_abs (mul_nonneg hs ht)
            (by simpa only [one_mul] using mul_le_mul hs' ht' ht zero_le_one)
            (-⟪H b - H a, h b - h a⟫)
          have h4 := smul_le_abs hs hs' (-c (H p, H a))
          have h5 := smul_le_abs ht ht' (-c (H p, H b))
          simp only [mul_neg, abs_neg] at h3 h4 h5
          dsimp [R]
          linarith only [hw, hpp, h1, h2, h3, h4, h5, hCap, hCbp]
      exact ⟨hpPair, hxy, htarget⟩
    have hAcl : IsClosed A := by
      have heA : Set.image (Subtype.val : D → E) (Set.domRestrict D G ⁻¹' I) = A := by
        ext p
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨q.2, hq⟩
        · rintro ⟨hp, hpI⟩
          exact ⟨⟨p, hp⟩, hpI, rfl⟩
      rw [← heA]
      exact isClosed_domain.isClosedMap_subtype_val _ (hI.isClosed.preimage hG.domRestrict)
    have hAcomp : IsCompact A := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hAcl, hAB⟩
    have heq : G '' A = I ∩ G '' P := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨hp.2, ⟨p, hAI hp, rfl⟩⟩
      · rintro ⟨hq, p, hp, rfl⟩
        exact ⟨p, ⟨interior_subset hp, hq⟩, rfl⟩
    have hclosed : IsClosed (I ∩ G '' P) :=
      heq ▸ (hAcomp.image_of_continuousOn (hG.mono hAD)).isClosed
    have hopen : IsOpen (G '' P) := by
      convert ho univ isOpen_univ using 1
      rw [image_univ, range_domRestrict]
    let T : Set I := Subtype.val ⁻¹' (G '' P)
    have hT : IsClopen T := ⟨by
      have hval : Continuous (Subtype.val : I → V × W) := continuous_subtype_val
      convert hclosed.preimage hval using 1
      ext q
      exact ⟨fun h => ⟨q.2, h⟩, fun h => h.2⟩,
      hopen.preimage continuous_subtype_val⟩
    let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp
      ((convex_segment (G a) (G b)).isPreconnected)
    have hall : T = univ := hT.eq_univ
      ⟨⟨G a, left_mem_segment ℝ (G a) (G b)⟩, ⟨a, ha, rfl⟩⟩
    intro q hq
    have hq' : (⟨q, hq⟩ : I) ∈ T := hall.symm ▸ mem_univ _
    exact hq'
  let L : V × W →ₗ[ℝ] W := LinearMap.snd ℝ V W
  have hproj : L '' (G '' P) = positiveFieldRange H := by
    rw [image_image]
    rfl
  rw [← hproj]
  exact hconv.linear_image L

/-- A co-monotone field with free-block coercivity has a convex positive
field range whenever the positive interior-point restriction is open. -/
theorem IsCoMonotoneOn.convex_positiveFieldRange_of_isOpenMap {H : E → W}
    (hm : IsCoMonotoneOn H (nonnegPairs ι)) (hc : IsFreeBlockCoerciveOn H (nonnegPairs ι))
    (hH : ContinuousOn H D) (ho : IsOpenMap (Set.domRestrict P (interiorMap H))) :
    Convex ℝ (positiveFieldRange H) :=
  hm.convex_positiveFieldRange_of_isFreeBlockCoerciveOver hc.isFreeBlockCoerciveOver hH ho

end Complementarity.InteriorPoint
