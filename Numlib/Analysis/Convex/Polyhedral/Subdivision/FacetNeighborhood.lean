/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.Subdivision.Adjacency

/-!
# A neighborhood of a common facet in a subdivision

A third full-dimensional cell cannot contain a relative interior point
of a facet already shared by two other cells.
-/

open Set Filter Module Topology

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem proportional_support {f g : E →L[ℝ] ℝ} (hf : f ≠ 0)
    (hker : f.toLinearMap.ker = g.toLinearMap.ker) :
    ∃ c : ℝ, ∀ z : E, g z = c * f z := by
  obtain ⟨v, hv⟩ := LinearMap.surjective
    (f := f.toLinearMap) (fun h => hf (ContinuousLinearMap.coe_injective h)) 1
  change f v = 1 at hv
  refine ⟨g v, fun z => ?_⟩
  have hz : z - f z • v ∈ f.toLinearMap.ker := by
    rw [LinearMap.mem_ker]
    change f (z - f z • v) = 0
    rw [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]
  rw [hker, LinearMap.mem_ker] at hz
  change g (z - f z • v) = 0 at hz
  rw [map_sub, map_smul, smul_eq_mul] at hz
  linarith only [hz]

private theorem IsCommonFacet.no_third {P : Finset (Set E)} (hP : IsPolyhedralSubdivision P)
    {C D T : Set E} (hC : C ∈ P) (hD : D ∈ P) (hT : T ∈ P)
    (hCD : IsCommonFacet C D) {x : E} (hx : x ∈ intrinsicInterior ℝ (C ∩ D)) (hxT : x ∈ T) :
    T = C ∨ T = D := by
  by_contra! hne
  have hxF := intrinsicInterior_subset hx
  obtain ⟨pc, hci⟩ := hP.2.1 C hC
  obtain ⟨pd, hdi⟩ := hP.2.1 D hD
  obtain ⟨pt, hti⟩ := hP.2.1 T hT
  have hboth (R S : Set E) (hR : R ∈ P) (hRS : IsCommonFacet R S)
      (hxRS : x ∈ intrinsicInterior ℝ (R ∩ S)) (hRT : R ≠ T) :
      IsCommonFacet R T ∧ R ∩ T = R ∩ S := by
    have hne' : (R ∩ T).Nonempty := ⟨x, (intrinsicInterior_subset hxRS).1, hxT⟩
    obtain hn | ⟨hl, hr, hproper, _⟩ := hP.2.2 R hR T hT hRT
    · exact (hne'.ne_empty hn).elim
    have hle : R ∩ S ⊆ R ∩ T :=
      hl.subset_of_relint_inter_nonempty inter_subset_left
        ⟨x, hxRS, (intrinsicInterior_subset hxRS).1, hxT⟩
    have he : R ∩ T = R ∩ S := by
      by_contra he
      have hFT : (R ∩ S) ∩ T = R ∩ S := inter_eq_left.mpr (hle.trans inter_subset_right)
      have hface : IsFace (R ∩ T) (R ∩ S) := hFT ▸ hRS.left.inter_convex pt.convex
      have hlt := hface.finrank_vectorSpan_lt hRS.nonempty (fun h => he h.symm)
      have hdim := hl.finrank_vectorSpan_lt hne' hproper
      have htop := (hP.2.1 R hR).1.convex.interior_nonempty_iff_affineSpan_eq_top.mp
        (hP.2.1 R hR).2
      rw [← direction_affineSpan ℝ R, htop, AffineSubspace.direction_top, finrank_top] at hdim
      have hcodim := hRS.codim
      omega
    exact ⟨⟨hne', hl, hr, he.symm ▸ hRS.codim⟩, he⟩
  have hDC : IsCommonFacet D C := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [inter_comm D C] using hCD.nonempty
    · simpa only [inter_comm D C] using hCD.right
    · simpa only [inter_comm D C] using hCD.left
    · rw [inter_comm D C]
      exact hCD.codim
  obtain ⟨hCT, heC⟩ := hboth C D hC hCD hx hne.1.symm
  obtain ⟨hDT, heD⟩ := hboth D C hD hDC (by simpa only [inter_comm D C] using hx) hne.2.symm
  obtain ⟨f, hf, hfC, hfD, hfker⟩ := hCD.exists_separator pc.convex pd.convex hci hdi hxF
  obtain ⟨g, hg, hgC, hgT, hgker⟩ := hCT.exists_separator pc.convex pt.convex hci hti ⟨hxF.1, hxT⟩
  obtain ⟨k, hk, hkD, hkT, hkker⟩ := hDT.exists_separator pd.convex pt.convex hdi hti ⟨hxF.2, hxT⟩
  rw [heC] at hgker
  rw [heD, inter_comm D C] at hkker
  obtain ⟨c, hc⟩ := proportional_support hf (hfker.symm.trans hgker)
  obtain ⟨d, hd⟩ := proportional_support hf (hfker.symm.trans hkker)
  obtain ⟨u, hu, hu'⟩ := exists_strict_of_support pc.convex hci hf hfC
  obtain ⟨v, hv, hv'⟩ := exists_strict_of_support pd.convex hdi (neg_ne_zero.mpr hf) (b := -f x)
    (fun y hy => by simpa only [neg_apply, neg_le_neg_iff] using hfD y hy)
  have hv'₀ : f x < f v := by simpa only [neg_apply, neg_lt_neg_iff] using hv'
  have hc₀ : 0 < c := by
    have hcne : c ≠ 0 := by
      intro he
      apply hg
      ext z
      simp [hc, he]
    have h : 0 ≤ c * (f x - f u) := by
      rw [mul_sub, ← hc x, ← hc u]
      exact sub_nonneg.mpr (hgC u hu)
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left h (sub_pos.mpr hu')) hcne.symm
  have hd₀ : d < 0 := by
    have hdne : d ≠ 0 := by
      intro he
      apply hk
      ext z
      simp [hd, he]
    have h : d * (f v - f x) ≤ 0 := by
      rw [mul_sub, ← hd v, ← hd x]
      exact sub_nonpos.mpr (hkD v hv)
    exact lt_of_le_of_ne (nonpos_of_mul_nonpos_left h (sub_pos.mpr hv'₀)) hdne
  obtain ⟨z, hzT, hz⟩ := exists_strict_of_support pt.convex hti (neg_ne_zero.mpr hg) (b := -g x)
    (fun y hy => by simpa only [neg_apply, neg_le_neg_iff] using hgT y hy)
  have hz' : 0 < c * (f z - f x) := by
    rw [mul_sub, ← hc z, ← hc x]
    exact sub_pos.mpr (by simpa only [neg_apply, neg_lt_neg_iff] using hz)
  have hk' : 0 ≤ d * (f z - f x) := by
    rw [mul_sub, ← hd z, ← hd x]
    exact sub_nonneg.mpr (hkT z hzT)
  exact (mul_neg_of_neg_of_pos hd₀ (pos_of_mul_pos_right hz' hc₀.le)).not_ge hk'

/-- Near a relative interior point of a common facet, a subdivision consists
of the two cells sharing that facet. -/
theorem IsPolyhedralSubdivision.eventually_mem_union_of_commonFacet {P : Finset (Set E)}
    (hP : IsPolyhedralSubdivision P) {C D : Set E} (hC : C ∈ P) (hD : D ∈ P)
    (hCD : IsCommonFacet C D) {x : E} (hx : x ∈ intrinsicInterior ℝ (C ∩ D)) :
    ∀ᶠ y in 𝓝 x, y ∈ C ∪ D := by
  have hev : ∀ᶠ y in 𝓝 x, ∀ T : P, y ∈ T.1 → x ∈ T.1 :=
    eventually_all.mpr fun T => by
      by_cases h : x ∈ T.1
      · exact Eventually.of_forall fun _ _ => h
      · have hn : ∀ᶠ y in 𝓝 x, y ∉ T.1 := (hP.2.1 T.1 T.2).1.isClosed.isOpen_compl.mem_nhds h
        exact hn.mono fun _ hn hy => (hn hy).elim
  filter_upwards [hev] with y hy
  obtain ⟨T, hT, hyT⟩ := hP.1 y
  rcases hCD.no_third hP hC hD hT hx (hy ⟨T, hT⟩ hyT) with rfl | rfl
  · exact Or.inl hyT
  · exact Or.inr hyT

end ConvexAnalysis
