/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.HahnBanach
import Numlib.Analysis.Calculus.PiecewiseAffine
import Numlib.Analysis.Convex.Polyhedral.Piecewise
import Numlib.Analysis.Convex.Polyhedral.Subdivision

/-!
# Polyhedral subdivisions for piecewise affine maps

For every pair of different affine pieces, choose a scalar affine functional
which vanishes wherever the pair agrees and is nonzero somewhere. These
comparisons produce a sign arrangement. A continuous affine selection
agrees with a single piece on each strict cell and hence on its closure.
-/

open Set ConvexAnalysis AffineSignArrangement
open scoped Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem exists_affine_comparison {p q : E →ᴬ[ℝ] F} (hne : p ≠ q) :
    ∃ a : E →ᴬ[ℝ] ℝ, a ≠ 0 ∧ ∀ x, p x = q x → a x = 0 := by
  have hne' : (fun x => p x) ≠ fun x => q x :=
    fun h => hne (ContinuousAffineMap.ext fun x => congrFun h x)
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne'
  obtain ⟨L, _, hL⟩ := exists_dual_vector ℝ (p x - q x)
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
  let a := L.toContinuousAffineMap.comp (p - q)
  have ha (y : E) : a y = L (p y - q y) := rfl
  refine ⟨a, ?_, fun y hy => by rw [ha, hy, sub_self, map_zero]⟩
  intro hz
  have hx' := ha x
  rw [hz, hL] at hx'
  exact (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)) hx'.symm

omit [FiniteDimensional ℝ E] in
private theorem exists_eqOn_of_pairwise_distinct
    {S : Finset (E →ᴬ[ℝ] F)} {f : E → F} {U : Set E}
    (hf : Continuous f) (hU : IsPreconnected U) (hne : U.Nonempty)
    (hS : ∀ x ∈ U, ∃ g ∈ S, f x = g x)
    (hdistinct : ∀ x ∈ U, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p x ≠ q x) :
    ∃ g ∈ S, EqOn f g U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p, hp, hxp⟩ := hS x hx
  let Z := {y | f y = p y}
  let T := ⋃ q : {q : S // (q : E →ᴬ[ℝ] F) ≠ p}, {y | f y = q.1.val y}
  refine ⟨p, hp, fun y hy => ?_⟩
  by_contra hnot
  have hyT : y ∈ T := by
    obtain ⟨q, hq, heq⟩ := hS y hy
    exact mem_iUnion.mpr ⟨⟨⟨q, hq⟩, fun he => hnot (he ▸ heq)⟩, heq⟩
  have hcl₁ : IsClosed Z := isClosed_eq hf p.cont
  have hcl₂ : IsClosed T := isClosed_iUnion_of_finite fun q => isClosed_eq hf q.1.val.cont
  have hcover : U ⊆ Z ∪ T := by
    intro w hw
    obtain ⟨q, hq, he⟩ := hS w hw
    by_cases hqp : q = p
    · exact Or.inl (show f w = p w from hqp ▸ he)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨⟨q, hq⟩, hqp⟩, he⟩)
  obtain ⟨w, hw, hwZ, hwT⟩ :=
    isPreconnected_closed_iff.mp hU Z T hcl₁ hcl₂ hcover ⟨x, hx, hxp⟩ ⟨y, hy, hyT⟩
  obtain ⟨q, hq⟩ := mem_iUnion.mp hwT
  exact hdistinct w hw q.1.val q.1.property p hp q.2 (hq.symm.trans hwZ)

/-- Piecewise affine maps are exactly those continuous maps which agree with one of a
finite family of affine maps on each cell of a polyhedral subdivision. -/
theorem isPiecewiseAffine_iff_exists_polyhedralSubdivision {f : E → F} (hf : Continuous f) :
    IsPiecewiseAffine f ↔
      ∃ (P : Finset (Set E)) (S : Finset (E →ᴬ[ℝ] F)),
        IsPolyhedralSubdivision P ∧ ∀ C ∈ P, ∃ p ∈ S, EqOn f p C := by
  classical
  constructor
  · rintro ⟨_, S, hS⟩
    let I := {pq : S × S // pq.1 ≠ pq.2}
    have hcomp (pq : I) : ∃ a : E →ᴬ[ℝ] ℝ, a ≠ 0 ∧
        ∀ x, pq.1.1.val x = pq.1.2.val x → a x = 0 :=
      exists_affine_comparison (fun h => pq.2 (Subtype.ext h))
    choose a hnon hzero using hcomp
    let := Fintype.ofFinite (Chamber a)
    let P := Finset.univ.image fun s : Chamber a => closedCell a s.1
    refine ⟨P, S, isPolyhedralSubdivision a hnon, ?_⟩
    intro C hC
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hC
    have hdistinct (x : E) (hx : x ∈ openCell a s.1)
        (p : E →ᴬ[ℝ] F) (hp : p ∈ S) (q : E →ᴬ[ℝ] F) (hq : q ∈ S) (hne : p ≠ q) :
        p x ≠ q x := by
      intro he
      let i : I := ⟨(⟨p, hp⟩, ⟨q, hq⟩), fun h => hne (congrArg Subtype.val h)⟩
      have hz := hzero i x he
      have hlt := hx i
      cases hs : s.1 i <;> simp [signed, hs, hz] at hlt
    obtain ⟨g, hg, he⟩ := exists_eqOn_of_pairwise_distinct hf (convex_openCell a s.1).isPreconnected
      s.2 (fun x _ => hS x) hdistinct
    refine ⟨g, hg, ?_⟩
    rw [← closure_openCell a s.1 s.2]
    exact he.closure hf g.cont
  · rintro ⟨P, S, hP, hpiece⟩
    refine ⟨hf, S, fun x => ?_⟩
    obtain ⟨C, hC, hx⟩ := hP.1 x
    obtain ⟨p, hp, he⟩ := hpiece C hC
    exact ⟨p, hp, he hx⟩

variable [FiniteDimensional ℝ F]

/-- The range of a piecewise affine map is a finite union of polyhedra. -/
theorem IsPiecewiseAffine.piecewisePolyhedral_range {f : E → F} (hf : IsPiecewiseAffine f) :
    PiecewisePolyhedral (range f) := by
  obtain ⟨P, S, hP, hpiece⟩ := (isPiecewiseAffine_iff_exists_polyhedralSubdivision hf.1).mp hf
  have hex (C : P) : ∃ g : E →ᴬ[ℝ] F, EqOn f g C.1 := by
    obtain ⟨g, _, hg⟩ := hpiece C C.2
    exact ⟨g, hg⟩
  choose g hg using hex
  have he : range f = ⋃ C : P, g C '' C.1 := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨C, hC, hx⟩ := hP.1 x
      exact mem_iUnion.mpr ⟨⟨C, hC⟩, x, hx, (hg ⟨C, hC⟩ hx).symm⟩
    · intro hy
      obtain ⟨C, x, hx, rfl⟩ := mem_iUnion.mp hy
      exact ⟨x, hg C hx⟩
  rw [he]
  refine piecewisePolyhedral_iUnion fun C => ?_
  have hpoly := ((hP.2.1 C C.2).1.image (g C).toAffineMap.linear).add
    (polyhedral_singleton (g C 0))
  have htrans : (g C).toAffineMap.linear '' (C : Set E) + {g C 0} = g C '' C.1 := by
    ext y
    constructor
    · intro hy
      obtain ⟨_, ⟨x, hx, rfl⟩, v, hv, rfl⟩ := Set.mem_add.mp hy
      rw [mem_singleton_iff.mp hv]
      exact ⟨x, hx, congrFun (g C).decomp x⟩
    · rintro ⟨x, hx, rfl⟩
      exact Set.mem_add.mpr ⟨_, ⟨x, hx, rfl⟩, _, mem_singleton _, (congrFun (g C).decomp x).symm⟩
  rwa [htrans] at hpoly

/-- Each fiber of a piecewise affine map is a finite union of polyhedra. -/
theorem IsPiecewiseAffine.piecewisePolyhedral_preimage_singleton {f : E → F}
    (hf : IsPiecewiseAffine f) (q : F) : PiecewisePolyhedral (f ⁻¹' {q}) := by
  obtain ⟨P, S, hP, hpiece⟩ := (isPiecewiseAffine_iff_exists_polyhedralSubdivision hf.1).mp hf
  have hex (C : P) : ∃ g : E →ᴬ[ℝ] F, EqOn f g C.1 := by
    obtain ⟨g, _, hg⟩ := hpiece C C.2
    exact ⟨g, hg⟩
  choose g hg using hex
  have he : f ⁻¹' {q} = ⋃ C : P, C.1 ∩ g C ⁻¹' {q} := by
    ext x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := hP.1 x
      have hfxg := hg ⟨C, hC⟩ hxC
      refine mem_iUnion.mpr ⟨⟨C, hC⟩, hxC, ?_⟩
      change (g ⟨C, hC⟩) x ∈ ({q} : Set F)
      rwa [← hfxg]
    · intro hx
      obtain ⟨C, hxC, hxg⟩ := mem_iUnion.mp hx
      change f x ∈ ({q} : Set F)
      rw [hg C hxC]
      exact hxg
  rw [he]
  refine piecewisePolyhedral_iUnion fun C => (hP.2.1 C C.2).1.inter ?_
  rw [(g C).decomp]
  exact (polyhedral_singleton q).comap_affine (g C).toAffineMap.linear (g C 0)
