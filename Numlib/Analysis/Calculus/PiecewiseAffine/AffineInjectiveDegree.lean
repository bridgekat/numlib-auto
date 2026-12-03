/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.CoherentDegree
import Numlib.Analysis.Calculus.PiecewiseAffine.OrientationDegree

/-!
# Injective piecewise affine maps and their orientation

The affine selections with nonempty interior equality regions determine a
proper injection. Their determinant signs are all the same local index.
-/

open Bornology Filter Set Topology

namespace IsPiecewiseAffine

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem injective_contLinear_of_injOn {a : E →ᴬ[ℝ] E} {U : Set E}
    (ho : IsOpen U) (hn : U.Nonempty) (hi : InjOn a U) : Function.Injective a.contLinear := by
  obtain ⟨x, hx⟩ := hn
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  have hv₀ : a.contLinear v = 0 := hv
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, hxt, ht₀⟩ := ((ht.eventually (ho.mem_nhds hx)).and hpos).exists
  have he : a (x + t • v) = a x := by
    rw [add_comm x, ← vadd_eq_add, a.map_vadd]
    simp [map_smul, hv₀]
  have hz := hi hxt hx he
  have htv : t • v = 0 := add_left_cancel (hz.trans (add_zero x).symm)
  exact (smul_eq_zero.mp htv).resolve_left ht₀.ne'

private theorem exists_on_open_invertible_selections {f : E → E} (hf : IsPiecewiseAffine f)
    (hi : Function.Injective f) :
    ∃ S : Finset (E →ᴬ[ℝ] E), (∀ x, ∃ a ∈ S, f x = a x) ∧
      ∀ a ∈ S, Function.Injective a.contLinear ∧ ∃ x, f =ᶠ[𝓝 x] a := by
  classical
  obtain ⟨hc, S, hS⟩ := hf
  let V (a : S) := {x : E | f x = a.1 x}
  have hcl (a : S) : IsClosed (V a) := isClosed_eq hc a.1.cont
  have hcover : (⋃ a : S, V a) = univ := eq_univ_of_forall fun x => by
    obtain ⟨a, ha, hx⟩ := hS x
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, hx⟩
  have hd := dense_iUnion_interior_of_closed hcl hcover
  let T := S.attach.filter fun a : S => (interior (V a)).Nonempty
  refine ⟨T.image Subtype.val, fun x => ?_, fun a ha => ?_⟩
  · have hx := hd x
    rw [closure_iUnion_of_finite] at hx
    obtain ⟨a, hax⟩ := mem_iUnion.mp hx
    have hn : (interior (V a)).Nonempty := by
      by_contra hh
      rw [not_nonempty_iff_eq_empty.mp hh, closure_empty] at hax
      exact hax
    have hv := closure_mono (interior_subset : interior (V a) ⊆ V a) hax
    rw [(hcl a).closure_eq] at hv
    exact ⟨a.1, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hn⟩), hv⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    have hn := (Finset.mem_filter.mp hb).2
    refine ⟨injective_contLinear_of_injOn isOpen_interior hn (fun x hx y hy h => ?_), ?_⟩
    · exact hi ((interior_subset hx : f x = b.1 x).trans
        (h.trans (interior_subset hy : f y = b.1 y).symm))
    · obtain ⟨x, hx⟩ := hn
      have hv : ∀ᶠ y in 𝓝 x, y ∈ interior (V b) := isOpen_interior.mem_nhds hx
      exact ⟨x, hv.mono fun _ hy => interior_subset hy⟩

private theorem proper_of_invertible_selections {f : E → E} (hf : Continuous f)
    (S : Finset (E →ᴬ[ℝ] E)) (hS : ∀ x, ∃ a ∈ S, f x = a x)
    (hi : ∀ a ∈ S, Function.Injective a.contLinear) : IsProperMap f := by
  refine isProperMap_iff_continuous_tendsto_norm_atTop.mpr ⟨hf, tendsto_atTop.2 fun r => ?_⟩
  have hb : ∀ᶠ x in cobounded E, ∀ a ∈ S, r ≤ ‖a x‖ := by
    refine S.eventually_all.mpr fun a ha => ?_
    obtain ⟨_, hanti⟩ := AffineMap.antilipschitzWith_of_finiteDimensional (f := a.toAffineMap)
      (a.toAffineMap.linear_injective_iff.mp (hi a ha))
    exact (_root_.tendsto_norm_cobounded_atTop.comp hanti.tendsto_cobounded).eventually_ge_atTop r
  exact hb.mono fun x hx => by
    obtain ⟨a, ha, rfl'⟩ := hS x
    rw [rfl']
    exact hx a ha

private theorem exists_index_and_orientation {f : E → E} (hf : IsPiecewiseAffine f)
    (hi : Function.Injective f) (d : BrouwerDegree E) :
    IsCoherentlyOriented f ∧ ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ ∀ x, d.index f x = k := by
  obtain ⟨S, hS, hopen⟩ := hf.exists_on_open_invertible_selections hi
  have hp := proper_of_invertible_selections hf.1 S hS fun a ha => (hopen a ha).1
  have hconst (x : E) : d.index f x = d.index f 0 :=
    d.index_eq_of_isProperMap_of_injective hp hi x 0
  have hsign (a : E →ᴬ[ℝ] E) (ha : a ∈ S) :
      d.index f 0 = if 0 < a.toAffineMap.linear.det then 1 else -1 := by
    obtain ⟨hInj, x, hx⟩ := hopen a ha
    have hder : HasFDerivAt a a.contLinear x :=
      (a.contLinear.hasFDerivAt.add_const (a 0)).congr_of_eventuallyEq
        (Eventually.of_forall (congrFun a.decomp))
    rw [← hconst x]
    exact d.index_eq_det_sign_of_hasFDerivAt isOpen_univ (mem_univ x) hf.1.continuousOn
      (hder.congr_of_eventuallyEq hx) hInj
  obtain ⟨a, ha, -⟩ := hS 0
  have hunit : d.index f 0 = 1 ∨ d.index f 0 = -1 := by rw [hsign a ha]; split <;> simp
  refine ⟨⟨hf.1, S, hS, ?_⟩, d.index f 0, hunit, hconst⟩
  rcases hunit with hp | hn
  · left
    intro a ha
    by_contra hh
    have he := hsign a ha
    rw [ite_eq_right hh, hp] at he
    norm_num at he
  · right
    intro a ha
    have hle : a.toAffineMap.linear.det ≤ 0 := by
      by_contra! hh
      have he := hsign a ha
      rw [ite_eq_left hh, hn] at he
      norm_num at he
    refine lt_of_le_of_ne hle fun hzero => ?_
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero)
      (LinearMap.ker_eq_bot.mpr (hopen a ha).1)

/-- An injective piecewise affine map is coherently oriented. -/
theorem isCoherentlyOriented_of_injective_of_degree {f : E → E} (hf : IsPiecewiseAffine f)
    (hi : Function.Injective f) (d : BrouwerDegree E) : IsCoherentlyOriented f :=
  (hf.exists_index_and_orientation hi d).1

/-- An injective piecewise affine map is surjective as well. -/
theorem bijective_of_injective_of_degree {f : E → E} (hf : IsPiecewiseAffine f)
    (hi : Function.Injective f) (d : BrouwerDegree E) : Function.Bijective f :=
  ⟨hi, (hf.isCoherentlyOriented_of_injective_of_degree hi d).surjective_of_degree d⟩

/-- Every point of an injective piecewise affine map has the same local index, equal to ±1. -/
theorem exists_index_eq_unit_of_injective_of_degree {f : E → E} (hf : IsPiecewiseAffine f)
    (hi : Function.Injective f) (d : BrouwerDegree E) :
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ ∀ x, d.index f x = k :=
  (hf.exists_index_and_orientation hi d).2

end IsPiecewiseAffine
