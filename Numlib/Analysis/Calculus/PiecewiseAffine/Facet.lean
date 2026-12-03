/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Numlib.Analysis.Convex.Set.Face

/-!
# Determinant signs across a common facet

The determinant of an affine equivalence fixing a hyperplane equals
the linear multiplier on the quotient by its direction space.
-/

open Set

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two sets have a common facet if their intersection is a nonempty
face of both sets of codimension one in the ambient space. -/
structure IsCommonFacet (P Q : Set E) : Prop where
  nonempty : (P ∩ Q).Nonempty
  left : IsFace P (P ∩ Q)
  right : IsFace Q (P ∩ Q)
  codim : Module.finrank ℝ (vectorSpan ℝ (P ∩ Q)) + 1 = Module.finrank ℝ E

omit [FiniteDimensional ℝ E] in
private theorem affine_image_isFace {P C : Set E} (h : IsFace P C) (e : E ≃ᴬ[ℝ] E) :
    IsFace (e '' P) (e '' C) := by
  refine ⟨⟨image_mono h.subset, ?_⟩, h.convex.affine_image e.toAffineEquiv.toAffineMap⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hs
  have he : e '' openSegment ℝ x y = openSegment ℝ (e x) (e y) :=
    image_openSegment ℝ e.toAffineEquiv.toAffineMap x y
  rw [← he] at hs
  obtain ⟨w, hw, hwe⟩ := hs
  exact ⟨x, h.left_mem_of_mem_openSegment hx hy hz (e.injective hwe ▸ hw), rfl⟩

omit [FiniteDimensional ℝ E] in
/-- A continuous affine equivalence preserves the common-facet relation. -/
theorem IsCommonFacet.image_affineEquiv {P Q : Set E} (h : IsCommonFacet P Q)
    (e : E ≃ᴬ[ℝ] E) : IsCommonFacet (e '' P) (e '' Q) := by
  have he : e '' (P ∩ Q) = e '' P ∩ e '' Q := Set.image_inter (EquivLike.injective e)
  refine ⟨he ▸ h.nonempty.image e, he ▸ affine_image_isFace h.left e,
    he ▸ affine_image_isFace h.right e, ?_⟩
  rw [← he]
  change Module.finrank ℝ (vectorSpan ℝ (e.toAffineEquiv.toAffineMap '' (P ∩ Q))) + 1 = _
  rw [← e.toAffineEquiv.toAffineMap.map_vectorSpan]
  change Module.finrank ℝ ((vectorSpan ℝ (P ∩ Q)).map e.toAffineEquiv.linear.toLinearMap) + 1 = _
  rw [e.toAffineEquiv.linear.finrank_map_eq]
  exact h.codim

omit [FiniteDimensional ℝ E] in
private theorem vectorSpan_le_ker_of_constant {C : Set E} {f : E →ₗ[ℝ] ℝ} {b : ℝ}
    (h : ∀ x ∈ C, f x = b) : vectorSpan ℝ C ≤ f.ker := by
  rw [vectorSpan_def]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, y, hy, rfl⟩
  change (x - y) ∈ f.ker
  rw [LinearMap.mem_ker]
  rw [map_sub, h x hx, h y hy, sub_self]

/-- A nonzero support functional is strict somewhere on a full-dimensional convex set. -/
theorem exists_strict_of_support {P : Set E} (hp : Convex ℝ P)
    (hi : (interior P).Nonempty) {f : E →L[ℝ] ℝ} (hf : f ≠ 0) {b : ℝ}
    (hb : ∀ x ∈ P, f x ≤ b) : ∃ x ∈ P, f x < b := by
  by_contra! h
  have hker : vectorSpan ℝ P ≤ f.toLinearMap.ker :=
    vectorSpan_le_ker_of_constant (f := f.toLinearMap) (fun x hx => le_antisymm (hb x hx) (h x hx))
  rw [← direction_affineSpan, hp.interior_nonempty_iff_affineSpan_eq_top.mp hi,
    AffineSubspace.direction_top] at hker
  exact hf (ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.mp (top_le_iff.mp hker)))

/-- The common facet defines a supporting hyperplane separating the two cells. -/
theorem IsCommonFacet.exists_separator {P Q : Set E} (h : IsCommonFacet P Q)
    (hP : Convex ℝ P) (hQ : Convex ℝ Q) (hi : (interior P).Nonempty) (hj : (interior Q).Nonempty)
    {p : E} (hp : p ∈ P ∩ Q) :
    ∃ f : E →L[ℝ] ℝ, f ≠ 0 ∧ (∀ x ∈ P, f x ≤ f p) ∧
      (∀ x ∈ Q, f p ≤ f x) ∧ vectorSpan ℝ (P ∩ Q) = f.toLinearMap.ker := by
  have hproper : P ∩ Q ≠ P := by
    intro he
    have hd := h.codim
    rw [he, ← direction_affineSpan, hP.interior_nonempty_iff_affineSpan_eq_top.mp hi,
      AffineSubspace.direction_top, finrank_top] at hd
    omega
  have hdis : Disjoint (interior P) Q := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (Set.disjoint_left.mp (h.left.disjoint_relint hproper))
      ⟨interior_subset hx, hy⟩ (interior_subset_intrinsicInterior hx)
  obtain ⟨f, b, hf, hl, hr⟩ :=
    geometric_hahn_banach_of_nonempty_interior hP hQ hdis hi (hj.mono interior_subset)
  have hp' := le_antisymm (hl p hp.1) (hr p hp.2)
  refine ⟨f, hf, fun x hx => (hl x hx).trans_eq hp'.symm,
    fun x hx => hp'.le.trans (hr x hx), ?_⟩
  have hcst (x : E) (hx : x ∈ P ∩ Q) : f.toLinearMap x = b :=
    le_antisymm (hl x hx.1) (hr x hx.2)
  apply Submodule.eq_of_le_of_finrank_le (vectorSpan_le_ker_of_constant hcst)
  have hn : f.toLinearMap ≠ 0 := fun h => hf (ContinuousLinearMap.coe_injective h)
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  have hc := h.codim
  omega

private theorem det_composition_on_ker {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0)
    {A : E →ₗ[ℝ] E} (hA : ∀ x ∈ f.ker, A x = x) (x : E) :
    f (A x) = A.det * f x := by
  let W := f.ker
  have hW : W ≤ W.comap A := by
    intro u hu
    change A u ∈ W
    rw [hA u hu]
    exact hu
  have hI : A.restrict hW = (LinearMap.id : W →ₗ[ℝ] W) := by
    ext u
    exact hA u u.property
  let e := f.quotKerEquivOfSurjective (LinearMap.surjective hf)
  let B := W.mapQ W A hW
  let G := e.toLinearMap.comp (B.comp e.symm.toLinearMap)
  have hd : A.det = G.det := by
    rw [A.det_eq_det_mul_det W hW, hI, LinearMap.det_id, one_mul]
    exact (LinearMap.det_conj B e).symm
  have hg : G = G 1 • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
    apply LinearMap.ext
    intro t
    simpa only [LinearMap.smul_apply, smul_eq_mul, LinearMap.id_apply, mul_comm, mul_one]
      using G.map_smul t (1 : ℝ)
  have hgdet : G.det = G 1 := by
    nth_rw 1 [hg]
    rw [LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]
  have he : G (f x) = f (A x) := by
    change e (B (e.symm (f x))) = _
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.mapQ_apply,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [← he, hd, hgdet]
  have hh := G.map_smul (f x) (1 : ℝ)
  simpa only [smul_eq_mul, mul_one, one_mul, mul_comm] using hh

private theorem normal_apply_image_of_eqOn_facet {P Q : Set E} {p : E}
    (hp : p ∈ P ∩ Q) (e : E ≃ᴬ[ℝ] E) (he : EqOn e id (P ∩ Q))
    (f : E →L[ℝ] ℝ) (hf : f ≠ 0) (hspan : vectorSpan ℝ (P ∩ Q) = f.toLinearMap.ker) :
    (∀ v ∈ f.toLinearMap.ker, e.toAffineEquiv.linear.toLinearMap v = v) ∧
      ∀ x, f (e x) - f p = e.toAffineEquiv.linear.toLinearMap.det * (f x - f p) := by
  let A := e.toAffineEquiv.linear.toLinearMap
  have hfix (v : E) (hv : v ∈ f.toLinearMap.ker) : A v = v := by
    have hW : vectorSpan ℝ (P ∩ Q) ≤ (A - LinearMap.id).ker := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ hp]
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      change (x - p) ∈ (A - LinearMap.id).ker
      rw [LinearMap.mem_ker]
      change A (x - p) - (x - p) = 0
      have he' : A (x - p) = e x - e p := e.toAffineEquiv.toAffineMap.linear_apply_vsub x p
      rw [he', he hx, he hp, id_eq, id_eq, sub_self]
    exact sub_eq_zero.mp (hW (hspan.symm ▸ hv) : A v - v = 0)
  have hℓ (x : E) : f (e x) - f p = A.det * (f x - f p) := by
    have hval := det_composition_on_ker (f := f.toLinearMap)
      (fun hz => hf (ContinuousLinearMap.coe_injective hz)) hfix (x - p)
    have he' : A (x - p) = e x - e p := e.toAffineEquiv.toAffineMap.linear_apply_vsub x p
    rw [he', he hp, id_eq, map_sub, map_sub] at hval
    exact hval
  exact ⟨hfix, hℓ⟩

private theorem IsCommonFacet.image_left_iff_det_pos {P Q : Set E} (h : IsCommonFacet P Q)
    (hP : Convex ℝ P) (hQ : Convex ℝ Q) (hi : (interior P).Nonempty) (hj : (interior Q).Nonempty)
    (e : E ≃ᴬ[ℝ] E) (he : EqOn e id (P ∩ Q)) :
    IsCommonFacet (e '' P) Q ↔ 0 < e.toAffineEquiv.linear.toLinearMap.det := by
  obtain ⟨p, hp⟩ := h.nonempty
  obtain ⟨f, hf, hP₀, hQ₀, hspan⟩ := h.exists_separator hP hQ hi hj hp
  let A := e.toAffineEquiv.linear.toLinearMap
  obtain ⟨hfix, hℓ⟩ := normal_apply_image_of_eqOn_facet hp e he f hf hspan
  have hfixed (x : E) (hx : f x = f p) : e x = x := by
    have hv : x - p ∈ f.toLinearMap.ker := by
      rw [LinearMap.mem_ker]
      change f (x - p) = 0
      rwa [map_sub, sub_eq_zero]
    have he' : A (x - p) = e x - e p := e.toAffineEquiv.toAffineMap.linear_apply_vsub x p
    rw [hfix _ hv, he hp, id_eq] at he'
    exact (sub_left_inj.mp he').symm
  constructor
  · intro hf'
    have hdet_ne : A.det ≠ 0 := e.toAffineEquiv.linear.isUnit_det'.ne_zero
    by_contra! hneg
    have hneg' := lt_of_le_of_ne hneg hdet_ne
    have hsub : P ∩ Q ⊆ e '' P ∩ Q := fun x hx => ⟨⟨x, hx.1, he hx⟩, hx.2⟩
    have hi' : (interior (e '' P)).Nonempty := by
      change (interior (e.toHomeomorph '' P)).Nonempty
      rw [← e.toHomeomorph.image_interior P]
      exact hi.image e
    obtain ⟨g, hg, hgP, hgQ, hgspan⟩ := hf'.exists_separator
      (hP.affine_image e.toAffineEquiv.toAffineMap) hQ hi' hj (hsub hp)
    have hle : f.toLinearMap.ker ≤ g.toLinearMap.ker := by
      rw [← hspan, ← hgspan]
      exact vectorSpan_mono ℝ hsub
    obtain ⟨v, hv⟩ := LinearMap.surjective
      (f := f.toLinearMap) (fun hz => hf (ContinuousLinearMap.coe_injective hz)) 1
    change f v = 1 at hv
    have hg' (x : E) : g x = g v * f x := by
      have hx : x - f x • v ∈ f.toLinearMap.ker := by
        rw [LinearMap.mem_ker]
        change f (x - f x • v) = 0
        rw [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]
      have hx' := hle hx
      change g (x - f x • v) = 0 at hx'
      rw [map_sub, map_smul, smul_eq_mul] at hx'
      linarith only [hx']
    have hQneg (x : E) (hx : x ∈ Q) : (-f) x ≤ -f p := by
      simpa only [neg_apply, neg_le_neg_iff] using hQ₀ x hx
    obtain ⟨y, hy, hy'⟩ := exists_strict_of_support hQ hj (neg_ne_zero.mpr hf) hQneg
    have hcoef : 0 < g v := by
      have hfg : 0 < f y - f p := by simpa only [neg_apply, neg_lt_neg_iff,
        sub_pos] using hy'
      have hprod : 0 ≤ g v * (f y - f p) := by
        rw [mul_sub, ← hg' y, ← hg' p]
        exact sub_nonneg.mpr (hgQ y hy)
      have hn : 0 ≤ g v := nonneg_of_mul_nonneg_left hprod hfg
      refine lt_of_le_of_ne hn ?_
      intro he0
      exact hg (ContinuousLinearMap.ext fun x => by rw [hg' x, ← he0, zero_mul]; rfl)
    obtain ⟨x, hx, hfx⟩ := exists_strict_of_support hP hi hf hP₀
    have hxpos : 0 < f (e x) - f p := by
      rw [hℓ]
      exact mul_pos_of_neg_of_neg hneg' (sub_neg.mpr hfx)
    have hgp : 0 < g (e x) - g p := by
      rw [hg' (e x), hg' p, ← mul_sub]
      exact mul_pos hcoef hxpos
    exact (not_lt_of_ge (hgP (e x) ⟨x, hx, rfl⟩)) (sub_pos.mp hgp)
  · intro hdet
    have hEq : e '' P ∩ Q = P ∩ Q := by
      apply subset_antisymm
      · rintro y ⟨⟨x, hx, rfl⟩, hy⟩
        have hval := hℓ x
        have hy' := hQ₀ (e x) hy
        have hx' := hP₀ x hx
        have hzero : f x = f p := by
          have hn := mul_nonpos_of_nonneg_of_nonpos hdet.le (sub_nonpos.mpr hx')
          have hnon : 0 ≤ A.det * (f x - f p) := hval ▸ sub_nonneg.mpr hy'
          have heq := le_antisymm hn hnon
          exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hdet.ne')
        exact ⟨by simpa only [hfixed x hzero] using hx, hy⟩
      · intro x hx
        exact ⟨⟨x, hx.1, he hx⟩, hx.2⟩
    have hPic : e '' (P ∩ Q) = P ∩ Q := he.image_eq_self
    refine ⟨hEq.symm ▸ h.nonempty, ?_, hEq.symm ▸ h.right, hEq.symm ▸ h.codim⟩
    rw [hEq, ← hPic]
    exact affine_image_isFace h.left e

/-- If an orientation-reversing affine equivalence fixes the common facet, both
the moved left cell and the original right cell lie in the right halfspace. -/
theorem IsCommonFacet.exists_halfspace_of_image_left_det_neg {P Q : Set E}
    (h : IsCommonFacet P Q) (hP : Convex ℝ P) (hQ : Convex ℝ Q)
    (hi : (interior P).Nonempty) (hj : (interior Q).Nonempty) {p : E} (hp : p ∈ P ∩ Q)
    (e : E ≃ᴬ[ℝ] E) (he : EqOn e id (P ∩ Q)) (hd : e.toAffineEquiv.linear.toLinearMap.det < 0) :
    ∃ f : E →L[ℝ] ℝ, f ≠ 0 ∧ e '' P ∪ Q ⊆ {x | f p ≤ f x} := by
  obtain ⟨f, hf, hP₀, hQ₀, hspan⟩ := h.exists_separator hP hQ hi hj hp
  have hℓ := (normal_apply_image_of_eqOn_facet hp e he f hf hspan).2
  refine ⟨f, hf, ?_⟩
  intro x hx
  rcases hx with ⟨z, hz, rfl⟩ | hx
  · change f p ≤ f (e z)
    apply sub_nonneg.mp
    rw [hℓ]
    exact mul_nonneg_of_nonpos_of_nonpos hd.le (sub_nonpos.mpr (hP₀ z hz))
  · exact hQ₀ x hx

/-- When two invertible affine pieces agree along a common facet,
their image cells share a facet exactly when their determinant signs agree. -/
theorem IsCommonFacet.image_pair_iff_det_pos {P Q : Set E} (h : IsCommonFacet P Q)
    (hP : Convex ℝ P) (hQ : Convex ℝ Q) (hi : (interior P).Nonempty) (hj : (interior Q).Nonempty)
    (e₁ e₂ : E ≃ᴬ[ℝ] E) (he : EqOn e₁ e₂ (P ∩ Q)) :
    IsCommonFacet (e₁ '' P) (e₂ '' Q) ↔
      0 < e₁.toAffineEquiv.linear.toLinearMap.det * e₂.toAffineEquiv.linear.toLinearMap.det := by
  let e := e₁.trans e₂.symm
  have hfix : EqOn e id (P ∩ Q) := fun x hx => by
    change e₂.symm (e₁ x) = x
    rw [he hx, e₂.symm_apply_apply]
  have hsets : IsCommonFacet (e₁ '' P) (e₂ '' Q) ↔ IsCommonFacet (e '' P) Q := by
    constructor
    · intro hh
      have h' := hh.image_affineEquiv e₂.symm
      rw [image_image, image_image] at h'
      have h₂ : (fun x => e₂.symm (e₂ x)) = id := funext e₂.symm_apply_apply
      rw [h₂, image_id] at h'
      exact h'
    · intro hh
      have h' := hh.image_affineEquiv e₂
      simpa only [image_image, Function.comp_apply, e, ContinuousAffineEquiv.trans_apply,
        e₂.apply_symm_apply] using h'
  rw [hsets, h.image_left_iff_det_pos hP hQ hi hj e hfix]
  let s := e₂.toAffineEquiv.linear.toLinearMap.det
  have hs : s ≠ 0 := e₂.toAffineEquiv.linear.isUnit_det'.ne_zero
  have hd : e.toAffineEquiv.linear.toLinearMap.det =
      s⁻¹ * e₁.toAffineEquiv.linear.toLinearMap.det := by
    change LinearMap.det ((e₂.toAffineEquiv.linear.symm : E →ₗ[ℝ] E) ∘ₗ
      (e₁.toAffineEquiv.linear : E →ₗ[ℝ] E)) = _
    rw [LinearMap.det_comp, LinearEquiv.det_coe_symm]
  rw [hd]
  have hsq : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hh : s⁻¹ * e₁.toAffineEquiv.linear.toLinearMap.det * s ^ 2 =
      e₁.toAffineEquiv.linear.toLinearMap.det * s := by field_simp
  constructor
  · intro hab
    exact hh ▸ mul_pos hab hsq
  · intro hab
    by_contra! hn
    exact (mul_nonpos_of_nonpos_of_nonneg hn hsq.le).not_gt (hh.symm ▸ hab)

end ConvexAnalysis
