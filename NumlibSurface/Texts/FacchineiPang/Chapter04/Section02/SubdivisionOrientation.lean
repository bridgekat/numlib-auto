/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.PiecewiseAffine.Orientation
import Numlib.Analysis.Calculus.PiecewiseAffine.Polyhedral
import Numlib.Analysis.Calculus.PiecewiseAffine.Selection
import Mathlib.Analysis.Normed.Operator.Banach
import Numlib.Analysis.Convex.Polyhedral.Subdivision.FacetNeighborhood

/-!
# Geometric characterization of coherent orientation

An affine subdivision has coherent orientation when its
facet-adjacent cells still share a facet under their affine maps.
-/

open Set ConvexAnalysis Filter Topology

namespace FacchineiPang.Chapter04

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem affineEquiv_of_det_ne_zero (p : E →ᴬ[ℝ] E)
    (hd : p.toAffineMap.linear.det ≠ 0) :
    ∃ e : E ≃ᴬ[ℝ] E, (∀ x, e x = p x) ∧
      e.toAffineEquiv.linear.toLinearMap = p.toAffineMap.linear := by
  have hinj : Function.Injective p.toAffineMap.linear := LinearMap.ker_eq_bot.mp <| by
    by_contra h
    exact hd (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  let A := (LinearEquiv.ofInjectiveEndo p.toAffineMap.linear hinj).toContinuousLinearEquiv
  let e := A.toContinuousAffineEquiv.trans (ContinuousAffineEquiv.constVAdd ℝ E (p 0))
  refine ⟨e, fun x => ?_, ?_⟩
  · change p 0 + p.toAffineMap.linear x = p x
    rw [congrFun p.decomp x]
    change p 0 + p.toAffineMap.linear x = p.toAffineMap.linear x + p 0
    exact add_comm _ _
  · change (LinearMap.id : E →ₗ[ℝ] E).comp p.toAffineMap.linear = _
    simp

private theorem det_ne_zero_of_image_interior {p : E →ᴬ[ℝ] E} {C : Set E}
    (hc : Convex ℝ C) (hi : (interior (p '' C)).Nonempty) : p.toAffineMap.linear.det ≠ 0 := by
  have hc' := hc.affine_image p.toAffineMap
  have htop := hc'.interior_nonempty_iff_affineSpan_eq_top.mp hi
  have hvec : vectorSpan ℝ (p.toAffineMap '' C) = ⊤ := by
    rw [← direction_affineSpan]
    rw [htop, AffineSubspace.direction_top]
  rw [← p.toAffineMap.map_vectorSpan] at hvec
  have hr : p.toAffineMap.linear.range = ⊤ := by
    apply top_unique
    rw [← hvec, ← Submodule.map_top]
    exact Submodule.map_mono le_top
  have hinj := p.toAffineMap.linear.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp hr)
  intro hz
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr hinj)

/-- **Proposition 4.2.5** of [facchinei2003finite], with the
facet-preservation condition applied to facet-adjacent source cells,
as in its proof and its use in Proposition 4.2.15. -/
theorem proposition_4_2_5 {f : E → E} (hf : IsPiecewiseAffine f) :
    IsCoherentlyOriented f ↔
      ∃ (P : Finset (Set E)) (p : P → E →ᴬ[ℝ] E), IsPolyhedralSubdivision P ∧
        (∀ C : P, EqOn f (p C) C.1) ∧
        (∀ C : P, (interior (f '' C.1)).Nonempty) ∧
        (∀ C D : P, IsCommonFacet C.1 D.1 → IsCommonFacet (f '' C.1) (f '' D.1)) := by
  classical
  constructor
  · intro h
    obtain ⟨P, S, hP, hS⟩ := (isPiecewiseAffine_iff_exists_polyhedralSubdivision hf.1).mp hf
    have hpExists (C : P) : ∃ p : E →ᴬ[ℝ] E, EqOn f p C.1 := by
      obtain ⟨p, _, hp⟩ := hS C.1 C.2
      exact ⟨p, hp⟩
    choose p hp using hpExists
    obtain ⟨_, T, hT, hSign⟩ := h
    have hmem (C : P) : p C ∈ T :=
      (p C).mem_finset_of_eqOn_open isOpen_interior (hP.2.1 C.1 C.2).2
        (fun x hx => by
          obtain ⟨q, hq, hqeq⟩ := hT x
          exact ⟨q, hq, (hp C (interior_subset hx)).symm.trans hqeq⟩)
    have hd (C : P) : (p C).toAffineMap.linear.det ≠ 0 := by
      rcases hSign with hs | hs
      · exact (hs _ (hmem C)).ne'
      · exact (hs _ (hmem C)).ne
    have heExists (C : P) : ∃ e : E ≃ᴬ[ℝ] E,
        (∀ x, e x = p C x) ∧ e.toAffineEquiv.linear.toLinearMap = (p C).toAffineMap.linear :=
      affineEquiv_of_det_ne_zero (p C) (hd C)
    choose e he hlinear using heExists
    have hEq (C : P) : EqOn f (e C) C.1 :=
      fun x hx => (hp C hx).trans (he C x).symm
    refine ⟨P, p, hP, hp, fun C => ?_, fun C D hCD => ?_⟩
    · rw [(hEq C).image_eq]
      change (interior ((e C).toHomeomorph '' C.1)).Nonempty
      rw [← (e C).toHomeomorph.image_interior]
      exact (hP.2.1 C.1 C.2).2.image (e C)
    · rw [(hEq C).image_eq, (hEq D).image_eq]
      have hpair : EqOn (e C) (e D) (C.1 ∩ D.1) :=
        fun x hx => (hEq C hx.1).symm.trans (hEq D hx.2)
      apply (hCD.image_pair_iff_det_pos (hP.2.1 C.1 C.2).1.convex (hP.2.1 D.1 D.2).1.convex
        (hP.2.1 C.1 C.2).2 (hP.2.1 D.1 D.2).2 (e C) (e D) hpair).mpr
      rw [hlinear C, hlinear D]
      rcases hSign with hs | hs
      · exact mul_pos (hs _ (hmem C)) (hs _ (hmem D))
      · exact mul_pos_of_neg_of_neg (hs _ (hmem C)) (hs _ (hmem D))
  · rintro ⟨P, p, hP, hp, hi, hfac⟩
    have hd (C : P) : (p C).toAffineMap.linear.det ≠ 0 :=
      det_ne_zero_of_image_interior (hP.2.1 C.1 C.2).1.convex ((hp C).image_eq ▸ hi C)
    have heExists (C : P) : ∃ e : E ≃ᴬ[ℝ] E,
        (∀ x, e x = p C x) ∧ e.toAffineEquiv.linear.toLinearMap = (p C).toAffineMap.linear :=
      affineEquiv_of_det_ne_zero (p C) (hd C)
    choose e he hlinear using heExists
    have hEq (C : P) : EqOn f (e C) C.1 :=
      fun x hx => (hp C hx).trans (he C x).symm
    have hmul (C D : P) (hCD : IsCommonFacet C.1 D.1) :
        0 < (p C).toAffineMap.linear.det * (p D).toAffineMap.linear.det := by
      have hpair : EqOn (e C) (e D) (C.1 ∩ D.1) :=
        fun x hx => (hEq C hx.1).symm.trans (hEq D hx.2)
      have hprod := (hCD.image_pair_iff_det_pos (hP.2.1 C.1 C.2).1.convex (hP.2.1 D.1 D.2).1.convex
        (hP.2.1 C.1 C.2).2 (hP.2.1 D.1 D.2).2 (e C) (e D) hpair).mp
          ((hEq C).image_eq ▸ (hEq D).image_eq ▸ hfac C D hCD)
      rwa [hlinear C, hlinear D] at hprod
    let label (C : P) := 0 < (p C).toAffineMap.linear.det
    have hSame := hP.eq_const_of_commonFacet label (fun C D hCD => by
      have h := mul_pos_iff.mp (hmul C D hCD)
      rcases h with ht | hf
      · exact propext ⟨fun _ => ht.2, fun _ => ht.1⟩
      · exact propext ⟨fun h => (not_lt_of_ge hf.1.le h).elim,
          fun h => (not_lt_of_ge hf.2.le h).elim⟩)
    obtain ⟨C₀, hC₀, -⟩ := hP.1 (0 : E)
    let C : P := ⟨C₀, hC₀⟩
    refine ⟨hf.1, Finset.univ.image p, fun x => ?_, ?_⟩
    · obtain ⟨D, hD, hx⟩ := hP.1 x
      exact ⟨p ⟨D, hD⟩, Finset.mem_image.mpr ⟨⟨D, hD⟩, Finset.mem_univ _, rfl⟩, hp ⟨D, hD⟩ hx⟩
    · by_cases hpos : label C
      · refine Or.inl fun q hq => ?_
        obtain ⟨D, -, rfl⟩ := Finset.mem_image.mp hq
        exact Eq.mp (hSame C D) hpos
      · refine Or.inr fun q hq => ?_
        obtain ⟨D, -, rfl⟩ := Finset.mem_image.mp hq
        have hDn : ¬ label D := (hSame C D) ▸ hpos
        exact lt_of_le_of_ne (le_of_not_gt hDn) (hd D)


/-- The openness-to-coherent-orientation direction of **Proposition 4.2.15**
of [facchinei2003finite]. At an interior point of a common facet an
orientation reversal puts the entire local image on one side. -/
theorem proposition_4_2_15_of_isOpenMap {f : E → E} (hf : IsPiecewiseAffine f)
    (ho : IsOpenMap f) : IsCoherentlyOriented f := by
  classical
  apply (proposition_4_2_5 hf).mpr
  obtain ⟨P, S, hP, hS⟩ := (isPiecewiseAffine_iff_exists_polyhedralSubdivision hf.1).mp hf
  have hpiece (C : P) : ∃ p : E →ᴬ[ℝ] E, EqOn f p C.1 := by
    obtain ⟨p, _, hp⟩ := hS C.1 C.2
    exact ⟨p, hp⟩
  choose p hp using hpiece
  have hInterior (C : P) : (interior (f '' C.1)).Nonempty := by
    have hincl := interior_maximal (image_mono (interior_subset : interior C.1 ⊆ C.1))
      (ho _ isOpen_interior)
    exact (((hP.2.1 C.1 C.2).2).image f).mono hincl
  have heExists (C : P) : ∃ e : E ≃ᴬ[ℝ] E, (∀ x, e x = p C x) ∧
      e.toAffineEquiv.linear.toLinearMap = (p C).toAffineMap.linear :=
    affineEquiv_of_det_ne_zero (p C)
      (det_ne_zero_of_image_interior (hP.2.1 C.1 C.2).1.convex ((hp C).image_eq ▸ hInterior C))
  choose e he _ using heExists
  have hEq (C : P) : EqOn f (e C) C.1 := fun x hx => (hp C hx).trans (he C x).symm
  refine ⟨P, p, hP, hp, hInterior, fun C D hCD => ?_⟩
  by_contra hBad
  let F := (e D).symm ∘ f
  let L := (e C).trans (e D).symm
  have hFC : EqOn F L C.1 := fun x hx => congrArg (e D).symm (hEq C hx)
  have hFD : EqOn F id D.1 := fun x hx =>
    (congrArg (e D).symm (hEq D hx)).trans ((e D).symm_apply_apply x)
  have hL : EqOn L id (C.1 ∩ D.1) :=
    fun x hx => (hFC hx.1).symm.trans (hFD hx.2)
  have hNo : ¬ IsCommonFacet (L '' C.1) D.1 := by
    intro h
    have h' := h.image_affineEquiv (e D)
    have hC : (e D) '' (L '' C.1) = f '' C.1 := by
      rw [image_image]
      exact EqOn.image_eq (fun x hx => by
        change e D ((e D).symm (e C x)) = f x
        rw [(e D).apply_symm_apply, hEq C hx])
    rw [hC, ← (hEq D).image_eq] at h'
    exact hBad h'
  have hsign := hCD.image_pair_iff_det_pos (hP.2.1 C.1 C.2).1.convex (hP.2.1 D.1 D.2).1.convex
    (hP.2.1 C.1 C.2).2 (hP.2.1 D.1 D.2).2 L (ContinuousAffineEquiv.refl ℝ E) hL
  have heId : (ContinuousAffineEquiv.refl ℝ E) '' D.1 = D.1 := by
    change id '' D.1 = D.1
    exact image_id _
  rw [heId] at hsign
  have hsign' : IsCommonFacet (L '' C.1) D.1 ↔ 0 < L.toAffineEquiv.linear.toLinearMap.det := by
    simpa [ContinuousAffineEquiv.refl, AffineEquiv.refl] using hsign
  have hneg : L.toAffineEquiv.linear.toLinearMap.det < 0 :=
    lt_of_le_of_ne (le_of_not_gt (fun h => hNo (hsign'.mpr h)))
      L.toAffineEquiv.linear.isUnit_det'.ne_zero
  obtain ⟨a, ha⟩ := Convex.relint_nonempty hCD.left.convex hCD.nonempty
  obtain ⟨B, hB, hs⟩ := hCD.exists_halfspace_of_image_left_det_neg
    (hP.2.1 C.1 C.2).1.convex (hP.2.1 D.1 D.2).1.convex
    (hP.2.1 C.1 C.2).2 (hP.2.1 D.1 D.2).2 (intrinsicInterior_subset ha) L hL hneg
  obtain ⟨W, hW, hWo, haW⟩ := mem_nhds_iff.mp
    (hP.eventually_mem_union_of_commonFacet C.2 D.2 hCD ha :
      C.1 ∪ D.1 ∈ 𝓝 a)
  have hF : IsOpenMap F := (e D).symm.toHomeomorph.isOpenMap.comp ho
  have haF : F a = a := hFD (intrinsicInterior_subset ha).2
  have hfs : F '' W ⊆ L '' C.1 ∪ D.1 := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hW hx with hx | hx
    · exact Or.inl ⟨x, hx, (hFC hx).symm⟩
    · exact Or.inr (hFD hx ▸ hx)
  have hcon : Function.Surjective B := LinearMap.surjective
    (f := B.toLinearMap) (fun h => hB (ContinuousLinearMap.coe_injective h))
  have hm : B a ∈ B '' (F '' W) := ⟨a, ⟨a, haW, haF⟩, rfl⟩
  have hev : ∀ᶠ y in 𝓝 (B a), y ∈ B '' (F '' W) :=
    (B.isOpenMap hcon _ (hF _ hWo)).mem_nhds hm
  have hlt : ∀ᶠ y in 𝓝[<] B a, y < B a := self_mem_nhdsWithin
  obtain ⟨y, hy, hyl⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and hlt).exists
  obtain ⟨x, hx, rfl⟩ := hy
  exact hyl.not_ge (hs (hfs hx))

end FacchineiPang.Chapter04
