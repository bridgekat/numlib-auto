/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Numlib.Analysis.Analytic.SemianalyticClosure

/-!
# Bounded semianalytic witnesses for projections
-/

open Bornology Set

namespace RealAnalyticGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private abbrev Aux (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- A set has a bounded semianalytic projection witness if it is the first
coordinate projection of a bounded semianalytic set. -/
def HasBoundedSemianalyticProjection (S : Set E) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ A : Set (E × Aux m),
    IsBounded A ∧ IsSemianalytic A ∧ S = Prod.fst '' A

private theorem isSemianalytic_univ : IsSemianalytic (univ : Set E) := by
  simpa using isSemianalytic_setOf_eq
    (analyticOnNhd_const (v := (0 : ℝ)) (s := (univ : Set E))) (analyticOnNhd_const (v := (0 : ℝ)))

private theorem isSemianalytic_zero (m : ℕ) : IsSemianalytic ({0} : Set (Aux m)) := by
  have h := isSemianalytic_setOf_eq (analyticOnNhd_norm_sq (H := Aux m))
    (analyticOnNhd_const (v := (0 : ℝ)))
  simpa [sq_eq_zero_iff] using h

/-- A witness in any positive-dimensional finite-dimensional real normed
auxiliary space gives a Euclidean projection witness. -/
theorem HasBoundedSemianalyticProjection.of_witness {S : Set E}
    [FiniteDimensional ℝ F] (hF : 0 < Module.finrank ℝ F)
    {A : Set (E × F)} (hb : IsBounded A) (ha : IsSemianalytic A)
    (he : S = Prod.fst '' A) : HasBoundedSemianalyticProjection S := by
  let m := Module.finrank ℝ F
  let e : F ≃L[ℝ] Aux m :=
    (LinearEquiv.ofFinrankEq F (Aux m) (by simp [m])).toContinuousLinearEquiv
  let e' : (E × F) ≃L[ℝ] (E × Aux m) :=
    ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ E) e
  let B := (e' : E × F → E × Aux m) '' A
  have hB : B = e'.symm ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_preimage, e'.symm_apply_apply] using hy
    · intro hx
      exact ⟨e'.symm x, hx, e'.apply_symm_apply x⟩
  refine ⟨m, hF, B, e'.toContinuousLinearMap.lipschitzWith.isBounded_image hb, ?_, ?_⟩
  · rw [hB]
    exact ha.preimage (e'.symm.toContinuousLinearMap.analyticOnNhd univ)
  · rw [he, image_image]
    rfl

/-- A bounded semianalytic set is the projection of itself with one dummy coordinate. -/
theorem HasBoundedSemianalyticProjection.of_isSemianalytic {S : Set E}
    (hb : IsBounded S) (hs : IsSemianalytic S) : HasBoundedSemianalyticProjection S := by
  refine ⟨1, Nat.one_pos, S ×ˢ ({0} : Set (Aux 1)), hb.prod isBounded_singleton,
    hs.prod (isSemianalytic_zero 1), ?_⟩
  exact (fst_image_prod _ (singleton_nonempty _)).symm

/-- An analytic preimage localized to a bounded semianalytic subset of the
base admits a bounded projection witness. -/
theorem HasBoundedSemianalyticProjection.preimage_inter {S : Set F} {U : Set E}
    (hS : HasBoundedSemianalyticProjection S) {f : E → F} (hf : AnalyticOnNhd ℝ f univ)
    (hUb : IsBounded U) (hUs : IsSemianalytic U) :
    HasBoundedSemianalyticProjection (f ⁻¹' S ∩ U) := by
  obtain ⟨m, hm, A, hAb, hAs, he⟩ := hS
  let g (z : E × Aux m) := (f z.1, z.2)
  have hg : AnalyticOnNhd ℝ g univ :=
    (hf.comp analyticOnNhd_fst (mapsTo_univ _ _)).prod analyticOnNhd_snd
  let B := g ⁻¹' A ∩ (U ×ˢ (univ : Set (Aux m)))
  refine ⟨m, hm, B, ?_, (hAs.preimage hg).inter (hUs.prod isSemianalytic_univ), ?_⟩
  · refine (hUb.prod hAb.image_snd).subset fun z hz ↦ ?_
    exact ⟨hz.2.1, ⟨g z, hz.1, rfl⟩⟩
  · rw [he]
    ext x
    constructor
    · rintro ⟨⟨⟨y, w⟩, h, hfx⟩, hxU⟩
      change y = f x at hfx
      subst y
      exact ⟨(x, w), ⟨h, hxU, mem_univ w⟩, rfl⟩
    · rintro ⟨⟨_, w⟩, hw, rfl⟩
      exact ⟨⟨_, hw.1, rfl⟩, hw.2.1⟩

private noncomputable def witnessFirst (m n : ℕ) : E × (Aux m × Aux n) →L[ℝ] E × Aux m :=
  (ContinuousLinearMap.fst ℝ E (Aux m × Aux n)).prod
    ((ContinuousLinearMap.fst ℝ (Aux m) (Aux n)).comp (ContinuousLinearMap.snd ℝ E (Aux m × Aux n)))

private noncomputable def witnessSecond (m n : ℕ) : E × (Aux m × Aux n) →L[ℝ] E × Aux n :=
  (ContinuousLinearMap.fst ℝ E (Aux m × Aux n)).prod
    ((ContinuousLinearMap.snd ℝ (Aux m) (Aux n)).comp (ContinuousLinearMap.snd ℝ E (Aux m × Aux n)))

set_option maxHeartbeats 600000 in
-- Elaborating the paired product witnesses takes more heartbeats than the default.
/-- Pair two witnesses to produce a bounded witness for their common projection. -/
theorem HasBoundedSemianalyticProjection.inter {S T : Set E}
    (hS : HasBoundedSemianalyticProjection S) (hT : HasBoundedSemianalyticProjection T) :
    HasBoundedSemianalyticProjection (S ∩ T) := by
  obtain ⟨m, hm, A, hAb, hAs, hA⟩ := hS
  obtain ⟨n, hn, B, hBb, hBs, hB⟩ := hT
  let C := witnessFirst m n ⁻¹' A ∩ witnessSecond m n ⁻¹' B
  have hC₀ : C ⊆ (Prod.fst '' A) ×ˢ ((Prod.snd '' A) ×ˢ (Prod.snd '' B)) := by
    intro z hz
    exact ⟨⟨witnessFirst m n z, hz.1, rfl⟩, ⟨witnessFirst m n z, hz.1, rfl⟩,
      ⟨witnessSecond m n z, hz.2, rfl⟩⟩
  have hdim : 0 < Module.finrank ℝ (Aux m × Aux n) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega
  have hCb : IsBounded C :=
    (hAb.image_fst.prod (hAb.image_snd.prod hBb.image_snd)).subset hC₀
  have hCs : IsSemianalytic C :=
    (hAs.preimage ((witnessFirst m n).analyticOnNhd univ)).inter
      (hBs.preimage ((witnessSecond m n).analyticOnNhd univ))
  refine HasBoundedSemianalyticProjection.of_witness hdim hCb hCs ?_
  rw [hA, hB]
  ext x
  constructor
  · rintro ⟨⟨⟨y, u⟩, hu, hy⟩, ⟨⟨z, v⟩, hv, hz⟩⟩
    change y = x at hy
    change z = x at hz
    subst y
    subst z
    exact ⟨(x, u, v), ⟨hu, hv⟩, rfl⟩
  · rintro ⟨⟨_, u, v⟩, hz, rfl⟩
    exact ⟨⟨(_, u), hz.1, rfl⟩, ⟨(_, v), hz.2, rfl⟩⟩

/-- Use the product auxiliary space and set the unused witness to zero
in each piece of the union. -/
theorem HasBoundedSemianalyticProjection.union {S T : Set E}
    (hS : HasBoundedSemianalyticProjection S) (hT : HasBoundedSemianalyticProjection T) :
    HasBoundedSemianalyticProjection (S ∪ T) := by
  obtain ⟨m, hm, A, hAb, hAs, hA⟩ := hS
  obtain ⟨n, hn, B, hBb, hBs, hB⟩ := hT
  let C₁ := witnessFirst m n ⁻¹' A ∩ {z : E × (Aux m × Aux n) | z.2.2 = 0}
  let C₂ := witnessSecond m n ⁻¹' B ∩ {z : E × (Aux m × Aux n) | z.2.1 = 0}
  have hb₁ : IsBounded C₁ := by
    have hz : IsBounded ({0} : Set (Aux n)) := isBounded_singleton
    refine (hAb.image_fst.prod (hAb.image_snd.prod hz)).subset ?_
    rintro z ⟨hz, hz₀⟩
    exact ⟨⟨witnessFirst m n z, hz, rfl⟩, ⟨witnessFirst m n z, hz, rfl⟩, hz₀⟩
  have hb₂ : IsBounded C₂ := by
    have hz : IsBounded ({0} : Set (Aux m)) := isBounded_singleton
    refine (hBb.image_fst.prod (hz.prod hBb.image_snd)).subset ?_
    rintro z ⟨hz, hz₀⟩
    exact ⟨⟨witnessSecond m n z, hz, rfl⟩, hz₀, ⟨witnessSecond m n z, hz, rfl⟩⟩
  have hs₁ : IsSemianalytic C₁ := by
    refine (hAs.preimage ((witnessFirst m n).analyticOnNhd univ)).inter ?_
    exact (isSemianalytic_zero n).preimage (analyticOnNhd_snd.comp analyticOnNhd_snd
      (mapsTo_univ _ _))
  have hs₂ : IsSemianalytic C₂ := by
    refine (hBs.preimage ((witnessSecond m n).analyticOnNhd univ)).inter ?_
    exact (isSemianalytic_zero m).preimage (analyticOnNhd_fst.comp analyticOnNhd_snd
      (mapsTo_univ _ _))
  have hdim : 0 < Module.finrank ℝ (Aux m × Aux n) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega
  refine HasBoundedSemianalyticProjection.of_witness hdim (hb₁.union hb₂) (hs₁.union hs₂) ?_
  rw [hA, hB]
  ext x
  constructor
  · rintro (⟨⟨_, u⟩, hu, rfl⟩ | ⟨⟨_, v⟩, hv, rfl⟩)
    · exact ⟨(_, u, 0), Or.inl ⟨hu, rfl⟩, rfl⟩
    · exact ⟨(_, 0, v), Or.inr ⟨hv, rfl⟩, rfl⟩
  · rintro ⟨⟨_, u, v⟩, (⟨hu, _⟩ | ⟨hv, _⟩), rfl⟩
    · exact Or.inl ⟨(_, u), hu, rfl⟩
    · exact Or.inr ⟨(_, v), hv, rfl⟩

/-- Projecting a set with a bounded semianalytic witness preserves that property. -/
theorem HasBoundedSemianalyticProjection.image_fst [FiniteDimensional ℝ F]
    {S : Set (E × F)} (hS : HasBoundedSemianalyticProjection S) :
    HasBoundedSemianalyticProjection (Prod.fst '' S) := by
  obtain ⟨m, hm, A, hAb, hAs, hA⟩ := hS
  let g : E × (F × Aux m) →L[ℝ] (E × F) × Aux m :=
    ((ContinuousLinearMap.fst ℝ E (F × Aux m)).prod
      ((ContinuousLinearMap.fst ℝ F (Aux m)).comp (ContinuousLinearMap.snd ℝ E (F × Aux m)))).prod
        ((ContinuousLinearMap.snd ℝ F (Aux m)).comp (ContinuousLinearMap.snd ℝ E (F × Aux m)))
  let B := g ⁻¹' A
  have hb₀ : B ⊆ (Prod.fst '' (Prod.fst '' A)) ×ˢ
      ((Prod.snd '' (Prod.fst '' A)) ×ˢ (Prod.snd '' A)) := by
    intro z hz
    exact ⟨⟨(g z).1, ⟨g z, hz, rfl⟩, rfl⟩,
      ⟨(g z).1, ⟨g z, hz, rfl⟩, rfl⟩, ⟨g z, hz, rfl⟩⟩
  have hb := ((hAb.image_fst.image_fst).prod
    ((hAb.image_fst.image_snd).prod hAb.image_snd)).subset hb₀
  have hd : 0 < Module.finrank ℝ (F × Aux m) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
    omega
  refine HasBoundedSemianalyticProjection.of_witness hd hb
    (hAs.preimage (g.analyticOnNhd univ)) ?_
  rw [hA]
  ext x
  constructor
  · rintro ⟨⟨_, y⟩, ⟨⟨⟨_, _⟩, w⟩, hw, hxy⟩, rfl⟩
    cases hxy
    exact ⟨(_, y, w), hw, rfl⟩
  · rintro ⟨⟨_, y, w⟩, hw, rfl⟩
    exact ⟨(_, y), ⟨((_, y), w), hw, rfl⟩, rfl⟩

end RealAnalyticGeometry
