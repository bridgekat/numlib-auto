/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.Lipschitz
import Numlib.Analysis.Calculus.PiecewiseAffine.Polyhedral
import Numlib.Topology.LocalHomeomorphism

/-!
# Inverses of bijective piecewise affine maps

Each affine piece of a globally injective map is injective on the whole
space when its cell has interior. Its inverse is affine. The inverse
images of the original closed cells under these affine inverses form a
finite closed cover on which the inverse is continuous.
-/

open ConvexAnalysis Set Filter Metric
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem affine_linear_injective_of_injOn {C : Set V} (hC : (interior C).Nonempty)
    {a : V →ᴬ[ℝ] V} (ha : InjOn a C) : Function.Injective a.toAffineMap.linear := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro d hd
  have hd₀ := LinearMap.mem_ker.mp hd
  obtain ⟨x, hx⟩ := hC
  have hc : Continuous (fun t : ℝ => x + t • d) := by fun_prop
  have ht : Tendsto (fun t : ℝ => x + t • d) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t :=
    self_mem_nhdsWithin
  obtain ⟨t, hxt, ht₀⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.mp hx)).and hpos).exists
  have hdecomp (y : V) : a y = a.toAffineMap.linear y + a 0 := congrFun a.decomp y
  have he : a (x + t • d) = a x := by
    rw [hdecomp (x + t • d), hdecomp x, map_add, map_smul, hd₀, smul_zero, add_zero]
  have hz := ha hxt (interior_subset hx) he
  exact (smul_eq_zero.mp (add_left_cancel (hz.trans (add_zero x).symm))).resolve_left ht₀.ne'

/-- A bijective piecewise affine map has a piecewise affine inverse. -/
theorem IsPiecewiseAffine.exists_inverse_of_bijective {f : V → V}
    (hf : IsPiecewiseAffine f) (hb : Function.Bijective f) :
    ∃ g : V → V, IsPiecewiseAffine g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f := by
  classical
  obtain ⟨P, S, hP, hpiece⟩ := (isPiecewiseAffine_iff_exists_polyhedralSubdivision hf.1).mp hf
  have hp (C : P) : ∃ a : V →ᴬ[ℝ] V, EqOn f a C.1 := by
    obtain ⟨a, _, ha⟩ := hpiece C.1 C.2
    exact ⟨a, ha⟩
  choose a ha using hp
  have hinj (C : P) : Function.Injective (a C).toAffineMap.linear :=
    affine_linear_injective_of_injOn (hP.2.1 C.1 C.2).2 (fun x hx y hy he =>
      hb.1 ((ha C hx).trans (he.trans (ha C hy).symm)))
  let e (C : P) : V ≃ₗ[ℝ] V :=
    LinearEquiv.ofBijective (a C).toAffineMap.linear
      ⟨hinj C, LinearMap.injective_iff_surjective.mp (hinj C)⟩
  let b (C : P) : V →ᴬ[ℝ] V :=
    (e C).symm.toLinearMap.toContinuousLinearMap.toContinuousAffineMap -
      ContinuousAffineMap.const ℝ V ((e C).symm (a C 0))
  have hdecomp (C : P) (x : V) : a C x = e C x + a C 0 := congrFun (a C).decomp x
  have hb₁ (C : P) (x : V) : b C (a C x) = x := by
    change (e C).symm (a C x) - (e C).symm (a C 0) = x
    rw [← map_sub]
    have he : a C x - a C 0 = e C x := by
      rw [hdecomp, add_sub_cancel_right]
    rw [he, LinearEquiv.symm_apply_apply]
  have hb₂ (C : P) (y : V) : a C (b C y) = y := by
    rw [hdecomp]
    change e C ((e C).symm y - (e C).symm (a C 0)) + a C 0 = y
    rw [map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, sub_add_cancel]
  let g := Function.invFun f
  have hleft : Function.LeftInverse g f := Function.leftInverse_invFun hb.1
  have hright : Function.RightInverse g f := Function.rightInverse_invFun hb.2
  have hg (C : P) {y : V} (hy : b C y ∈ C.1) : g y = b C y := by
    have he := (ha C hy).trans (hb₂ C y)
    exact (congrArg g he.symm).trans (hleft (b C y))
  have hex (y : V) : ∃ C : P, g y = b C y ∧ b C y ∈ C.1 := by
    obtain ⟨C, hC, hx⟩ := hP.1 (g y)
    have he := ha ⟨C, hC⟩ hx
    rw [hright] at he
    have h := hb₁ ⟨C, hC⟩ (g y)
    rw [← he] at h
    exact ⟨⟨C, hC⟩, h.symm, h.symm ▸ hx⟩
  refine ⟨g, ⟨?_, Finset.univ.image b, ?_⟩, hleft, hright⟩
  · rw [continuous_iff_isClosed]
    intro D hD
    have he : g ⁻¹' D = ⋃ C : P, (b C) ⁻¹' (C.1 ∩ D) := by
      ext y
      simp only [mem_preimage, mem_iUnion, mem_inter_iff]
      constructor
      · intro hy
        obtain ⟨C, heq, hyC⟩ := hex y
        exact ⟨C, hyC, heq ▸ hy⟩
      · rintro ⟨C, hyC, hyD⟩
        rwa [hg C hyC]
    rw [he]
    exact isClosed_iUnion_of_finite fun C =>
      ((hP.2.1 C.1 C.2).1.isClosed.inter hD).preimage (b C).cont
  · intro y
    obtain ⟨C, hy, -⟩ := hex y
    exact ⟨b C, Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩, hy⟩

/-- A piecewise affine map is a globally Lipschitz homeomorphism if it is bijective. -/
theorem IsPiecewiseAffine.isGloballyLipschitzHomeomorphism_iff_bijective
    {f : V → V} (hf : IsPiecewiseAffine f) :
    IsGloballyLipschitzHomeomorphism f ↔ Function.Bijective f := by
  constructor
  · rintro ⟨e, he, _, _, _, _⟩
    exact he ▸ e.bijective
  · intro hb
    obtain ⟨g, hg, hl, hr⟩ := hf.exists_inverse_of_bijective hb
    let e : V ≃ₜ V :=
      { toEquiv := ⟨f, g, hl, hr⟩
        continuous_toFun := hf.1
        continuous_invFun := hg.1 }
    obtain ⟨K, hK⟩ := hf.exists_lipschitzWith
    obtain ⟨L, hL⟩ := hg.exists_lipschitzWith
    exact ⟨e, rfl, K, L, hK, hL⟩

/-- A bijective piecewise affine map is a homeomorphism. -/
theorem IsPiecewiseAffine.isHomeomorph_iff_bijective {f : V → V} (hf : IsPiecewiseAffine f) :
    IsHomeomorph f ↔ Function.Bijective f := by
  refine ⟨fun h => h.bijective, fun h => ?_⟩
  obtain ⟨e, rfl, _, _, _, _⟩ := hf.isGloballyLipschitzHomeomorphism_iff_bijective.mpr h
  exact e.isHomeomorph
