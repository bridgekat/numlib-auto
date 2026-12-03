/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Order.LeftRightNhds
import Numlib.Analysis.Calculus.PiecewiseAffine.Polyhedral
import Numlib.Topology.LocalHomeomorphism.Proper

/-!
# Open piecewise affine maps and homogeneous local models

An open piecewise affine self-map has invertible pieces on a dense set, so
it admits a finite selection of invertible affine maps on the whole space.
An open germ also gives openness of its exact homogeneous model.
-/

open Set Filter Bornology
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous positively homogeneous exact local model of an open map is open. -/
theorem IsOpenMap.of_eventuallyEq_translated_homogeneous {f g : E → E}
    (hf : IsOpenMap f) (hs : ∀ (t : ℝ), 0 ≤ t → ∀ d, g (t • d) = t • g d)
    (x : E) (he : f =ᶠ[𝓝 x] fun y => f x + g (y - x)) : IsOpenMap g := by
  obtain ⟨U, hU, hoU, hxU⟩ := mem_nhds_iff.mp he
  intro W hW
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨d, hd, rfl⟩
  let R : ℝ → E := fun t => x + t • d
  have hR : Continuous R := by fun_prop
  have ht : Tendsto R (𝓝[>] 0) (𝓝 x) := by
    have hR₀ : R 0 = x := by simp [R]
    exact hR₀ ▸ (hR.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, htU, ht₀⟩ := ((ht.eventually (hoU.mem_nhds hxU)).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  have hti : t ≠ 0 := ne_of_gt ht₀
  let V := U ∩ (fun y : E => t⁻¹ • (y - x)) ⁻¹' W
  have hVo : IsOpen V := hoU.inter (hW.preimage (by fun_prop))
  have hRV : R t ∈ V := by
    refine ⟨htU, ?_⟩
    simpa only [R, mem_preimage, add_sub_cancel_left, inv_smul_smul₀ hti] using hd
  let T : E → E := fun w => f x + t • w
  have hT : Continuous T := by fun_prop
  have hTv : T (g d) = f (R t) := by
    simpa only [T, R, add_sub_cancel_left, hs t ht₀.le] using (hU hRV.1).symm
  refine mem_of_superset (((hf V hVo).preimage hT).mem_nhds
    (show g d ∈ T ⁻¹' (f '' V) from ⟨R t, hRV, hTv.symm⟩)) ?_
  rintro w ⟨y, hy, hyw⟩
  refine ⟨t⁻¹ • (y - x), hy.2, ?_⟩
  have e : g (y - x) = t • w := by
    rw [hU hy.1] at hyw
    exact add_left_cancel hyw
  rw [hs _ (inv_nonneg.mpr ht₀.le), e, inv_smul_smul₀ hti]

variable [FiniteDimensional ℝ E]

private theorem injective_affine_of_image_open {a : E →ᴬ[ℝ] E} {U : Set E}
    (ho : IsOpen (a '' U)) (hn : U.Nonempty) : Function.Injective a := by
  let M := a.toAffineMap.linear.range
  let e := Homeomorph.addRight (a 0)
  have hma : e ⁻¹' (a '' U) ⊆ M := by
    rintro z ⟨w, _, he⟩
    refine ⟨w, ?_⟩
    change a w = z + a 0 at he
    rw [show a w = a.toAffineMap.linear w + a 0 from congrFun a.decomp w] at he
    exact add_right_cancel he
  have hne : (e ⁻¹' (a '' U)).Nonempty := by
    obtain ⟨w, hw⟩ := hn
    refine ⟨e.symm (a w), ?_⟩
    change e (e.symm (a w)) ∈ a '' U
    rw [e.apply_symm_apply]
    exact mem_image_of_mem a hw
  have hi : (interior (M : Set E)).Nonempty :=
    hne.mono (interior_maximal hma (ho.preimage e.continuous))
  exact a.toAffineMap.linear_injective_iff.mp
    (LinearMap.injective_iff_surjective.mpr
      (LinearMap.range_eq_top.mp (M.eq_top_of_nonempty_interior' hi)))

/-- An open piecewise affine self-map can be selected from finitely many
injective affine maps. -/
theorem IsPiecewiseAffine.exists_injective_pieces_of_isOpenMap {f : E → E}
    (hf : IsPiecewiseAffine f) (ho : IsOpenMap f) :
    ∃ S : Finset (E →ᴬ[ℝ] E), (∀ x, ∃ p ∈ S, f x = p x) ∧
      ∀ p ∈ S, Function.Injective p := by
  classical
  obtain ⟨hc, S, hS⟩ := hf
  let V (a : S) := {x : E | f x = a.1 x}
  have hcl (a : S) : IsClosed (V a) := isClosed_eq hc a.1.cont
  have hcover : (⋃ a : S, V a) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨a, ha, h⟩ := hS x
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, h⟩
  have hdense := dense_iUnion_interior_of_closed hcl hcover
  let T := S.attach.filter (fun a : S => (interior (V a)).Nonempty)
  refine ⟨T.image Subtype.val, fun x => ?_, ?_⟩
  · have hx := hdense x
    rw [closure_iUnion_of_finite] at hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    have hne : (interior (V a)).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn, closure_empty] at ha
      exact ha
    refine ⟨a.1, Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hne⟩,
      rfl⟩, ?_⟩
    have hxV : x ∈ closure (V a) := closure_mono interior_subset ha
    rwa [(hcl a).closure_eq] at hxV
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    have hne := (Finset.mem_filter.mp hb).2
    have he : EqOn f b.1 (interior (V b)) := fun _ hx => interior_subset hx
    exact injective_affine_of_image_open (he.image_eq ▸ ho _ isOpen_interior) hne

/-- An open piecewise affine self-map of a finite-dimensional real normed space
is proper. -/
theorem IsPiecewiseAffine.isProperMap_of_isOpenMap {f : E → E}
    (hf : IsPiecewiseAffine f) (ho : IsOpenMap f) : IsProperMap f := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨S, hS, hi⟩ := hf.exists_injective_pieces_of_isOpenMap ho
  refine (isProperMap_iff_continuous_tendsto_norm_atTop).mpr ⟨hf.1, ?_⟩
  refine tendsto_atTop.2 fun r => ?_
  have hb : ∀ᶠ x in cobounded E, ∀ p ∈ S, r ≤ ‖p x‖ := by
    refine S.eventually_all.mpr fun p hp => ?_
    obtain ⟨_, ha⟩ :=
      AffineMap.antilipschitzWith_of_finiteDimensional (f := p.toAffineMap) (hi p hp)
    exact (_root_.tendsto_norm_cobounded_atTop.comp ha.tendsto_cobounded).eventually_ge_atTop r
  exact hb.mono fun x hx => by
    obtain ⟨p, hp, he⟩ := hS x
    rw [he]
    exact hx p hp
