/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Numlib.Analysis.Calculus.PiecewiseAffine.Orientation
import Numlib.Topology.Degree.Derivative
import Numlib.Topology.Degree.Perturbation
import Numlib.Topology.LocalHomeomorphism.Proper

/-!
# The local degree of coherently oriented piecewise affine maps

Away from the images of affine coincidence sets, every preimage lies on
an open branch. Finite additivity gives the sign of the local degree by
moving a nearby target off the coincidence images.
-/

open Filter Metric Set Topology

namespace IsCoherentlyOriented

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem exists_homeomorph_of_det_ne_zero (a : E →ᴬ[ℝ] E)
    (ha : a.toAffineMap.linear.det ≠ 0) : ∃ e : E ≃ₜ E, (e : E → E) = a := by
  have hi : Function.Injective a.toAffineMap.linear := LinearMap.ker_eq_bot.mp (by
    by_contra hk
    exact ha (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk))
  let L := (LinearEquiv.ofInjectiveEndo a.toAffineMap.linear hi).toContinuousLinearEquiv
  let e := L.toHomeomorph.trans (Homeomorph.addRight (a 0))
  refine ⟨e, funext fun x => ?_⟩
  change a.toAffineMap.linear x + a 0 = a x
  exact (congrFun a.decomp x).symm

private theorem exists_good_targets {f : E → E} (hf : Continuous f)
    (S : Finset (E →ᴬ[ℝ] E)) (hcov : ∀ x, ∃ a ∈ S, f x = a x)
    (hn : ∀ a ∈ S, a.toAffineMap.linear.det ≠ 0) :
    ∃ G : Set E, (∀ U : Set E, IsOpen U → U.Nonempty → (f '' U ∩ G).Nonempty) ∧
      ∀ x, f x ∈ G → ∃ a ∈ S, f =ᶠ[𝓝 x] a := by
  classical
  have hex (a : S) := exists_homeomorph_of_det_ne_zero a.1 (hn a.1 a.2)
  choose e he using hex
  let J := {ij : S × S // ij.1 ≠ ij.2}
  let H (j : J) := {x | j.1.1.1 x = j.1.2.1 x}
  have hcl (j : J) : IsClosed (H j) := isClosed_eq j.1.1.1.cont j.1.2.1.cont
  have hI (j : J) : interior (H j) = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro h
    have hspan : affineSpan ℝ (interior (H j)) = ⊤ := isOpen_interior.affineSpan_eq_top h
    have he' : j.1.1.1.toAffineMap = j.1.2.1.toAffineMap :=
      AffineMap.ext_on hspan fun x hx => interior_subset hx
    exact j.2 (Subtype.ext (ContinuousAffineMap.ext fun x =>
      congrArg (fun a : E →ᵃ[ℝ] E => a x) he'))
  let V := ⋂ j : J, (H j)ᶜ
  let G := ⋂ aj : S × J, ((e aj.1) '' H aj.2)ᶜ
  have hVd : Dense V := dense_iInter_of_isOpen (fun j => (hcl j).isOpen_compl)
    fun j => interior_eq_empty_iff_dense_compl.mp (hI j)
  have hGcl (a : S × J) : IsOpen (((e a.1) '' H a.2)ᶜ) :=
    ((e a.1).isClosedMap _ (hcl a.2)).isOpen_compl
  have hGd : Dense G := dense_iInter_of_isOpen hGcl fun a => by
    apply interior_eq_empty_iff_dense_compl.mp
    rw [← (e a.1).image_interior, hI, image_empty]
  have hlocal (x : E) (hx : x ∈ V) (a : S) (hax : f x = a.1 x) : f =ᶠ[𝓝 x] a.1 := by
    let T := {b : S // b ≠ a}
    have hne (b : T) : f x ≠ b.1.1 x := by
      rw [hax]
      exact mem_iInter.mp hx ⟨(a, b.1), Ne.symm b.2⟩
    have hev : ∀ᶠ z in 𝓝 x, ∀ b : T, f z ≠ b.1.1 z :=
      eventually_all.mpr fun b =>
        (isOpen_ne_fun hf b.1.1.cont).mem_nhds (hne b)
    filter_upwards [hev] with z hz
    obtain ⟨b, hb, heq⟩ := hcov z
    by_cases he' : (⟨b, hb⟩ : S) = a
    · exact heq.trans (congrArg (fun d : S => d.1 z) he')
    · exact (hz ⟨⟨b, hb⟩, he'⟩ heq).elim
  refine ⟨G, ?_, fun x hx => ?_⟩
  · intro U hU hUn
    obtain ⟨x, hxU, hxV⟩ := hVd.inter_open_nonempty U hU hUn
    obtain ⟨a, ha, hax⟩ := hcov x
    obtain ⟨W, hW, hWo, hxW⟩ := _root_.mem_nhds_iff.mp
      (show {z | f z = a z} ∈ 𝓝 x from hlocal x hxV ⟨a, ha⟩ hax)
    have hO := (e ⟨a, ha⟩).isOpenMap _ (hU.inter hWo)
    obtain ⟨y, hy, hyG⟩ := hGd.inter_open_nonempty _ hO ⟨_, x, ⟨hxU, hxW⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hy
    refine ⟨_, ⟨z, hz.1, ?_⟩, hyG⟩
    exact (hW hz.2).trans (congrFun (he ⟨a, ha⟩) z).symm
  · obtain ⟨a, ha, hax⟩ := hcov x
    have hxV : x ∈ V := mem_iInter.mpr fun j => by
      intro h
      have havoid : f x ∉ (e ⟨a, ha⟩) '' H j := mem_iInter.mp hx (⟨a, ha⟩, j)
      exact havoid ⟨x, h, (congrFun (he ⟨a, ha⟩) x).trans hax.symm⟩
    exact ⟨a, ha, hlocal x hxV ⟨a, ha⟩ hax⟩

private theorem exists_isolating_ball {f : E → E} (hf : IsCoherentlyOriented f)
    {a : E} {V : Set E} (hV : IsOpen V) (haV : a ∈ V) :
    ∃ r > 0, ball a r ⊆ V ∧ BrouwerDegree.IsIsolatingNeighborhood f a (ball a r) := by
  let W := V ∩ (f ⁻¹' {f a} \ {a})ᶜ
  have hfin : (f ⁻¹' {f a} \ {a}).Finite :=
    (hf.finite_preimage_singleton (f a)).subset sdiff_subset
  have hW : IsOpen W := hV.inter hfin.isClosed.isOpen_compl
  have haW : a ∈ W := ⟨haV, by simp⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW a haW
  let B := ball a (r / 2)
  have hBW : closure B ⊆ W := closure_ball_subset_closedBall.trans
    ((closedBall_subset_ball (half_lt_self hr)).trans hsub)
  have huniq (x : E) (hx : x ∈ closure B) (he : f x = f a) : x = a := by
    by_contra hh
    exact (hBW hx).2 ⟨he, hh⟩
  have haB : a ∈ B := mem_ball_self (half_pos hr)
  refine ⟨r / 2, half_pos hr, fun x hx => (hBW (subset_closure hx)).1,
    ⟨isOpen_ball, isBounded_ball, hf.1.continuousOn, ?_⟩, haB,
    fun x hx => huniq x (subset_closure hx)⟩
  rintro ⟨x, hx, he⟩
  have hxB : x ∈ B := (huniq x hx.1 he).symm ▸ haB
  exact hx.2 ((isOpen_ball : IsOpen B).interior_eq.symm ▸ hxB)

private theorem exists_target_ball {f : E → E} {U : Set E} {y : E}
    (ha : BrouwerDegree.Admissible f U y) :
    ∃ ε > 0, ∀ p ∈ ball y ε, BrouwerDegree.Admissible f U p ∧
      ∀ d : BrouwerDegree E, d.value f U y = d.value f U p := by
  have hc : IsCompact (frontier U) :=
    ha.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hF := (hc.image_of_continuousOn (ha.2.2.1.mono frontier_subset_closure)).isClosed
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hF.isOpen_compl y ha.2.2.2
  refine ⟨ε, hε, fun p hp => ⟨⟨ha.1, ha.2.1, ha.2.2.1, hsub hp⟩, fun d => ?_⟩⟩
  apply d.value_eq_at_nearby_target ha
  intro x hx
  rw [dist_comm y p]
  exact (mem_ball.mp hp).trans_le
    (not_lt.mp fun h => hsub (mem_ball.mpr h) (mem_image_of_mem f hx))

private theorem index_eq_det_sign_of_eventuallyEq_affine {f : E → E} {a : E →ᴬ[ℝ] E} {x : E}
    (d : BrouwerDegree E) (hc : Continuous f) (hnear : f =ᶠ[𝓝 x] a)
    (hn : a.toAffineMap.linear.det ≠ 0) :
    d.index f x = if 0 < a.toAffineMap.linear.det then 1 else -1 := by
  have hder : HasFDerivAt a a.contLinear x :=
    (a.contLinear.hasFDerivAt.add_const (a 0)).congr_of_eventuallyEq
      (Eventually.of_forall (congrFun a.decomp))
  have hi : Function.Injective a.contLinear := by
    change Function.Injective a.toAffineMap.linear
    apply LinearMap.ker_eq_bot.mp
    by_contra hk
    exact hn (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk)
  exact d.index_eq_det_sign_of_hasFDerivAt isOpen_univ (mem_univ x) hc.continuousOn
    (hder.congr_of_eventuallyEq hnear) hi

set_option maxHeartbeats 2000000 in
-- Elaborating the degree sum with its dependent finite fiber requires additional heartbeats.
/-- The local index of a finite affine selection has the common
nonzero sign of its selecting affine determinants. -/
theorem index_sign_of_affine_pieces {f : E → E} (hc : Continuous f)
    {S : Finset (E →ᴬ[ℝ] E)} (hS : ∀ x, ∃ p ∈ S, f x = p x)
    (d : BrouwerDegree E) (a : E) :
    ((∀ p ∈ S, 0 < p.toAffineMap.linear.det) → 0 < d.index f a) ∧
      ((∀ p ∈ S, p.toAffineMap.linear.det < 0) → d.index f a < 0) := by
  classical
  have aux (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
      (hSign : ∀ p ∈ S, if 0 < p.toAffineMap.linear.det then σ = 1
        else σ = -1) (hsign : (∀ p ∈ S, 0 < p.toAffineMap.linear.det) ∨
        (∀ p ∈ S, p.toAffineMap.linear.det < 0)) : 0 < σ * d.index f a := by
    have hor : IsCoherentlyOriented f := ⟨hc, S, hS, hsign⟩
    have hn (p : E →ᴬ[ℝ] E) (hp : p ∈ S) : p.toAffineMap.linear.det ≠ 0 := by
      rcases hsign with hpos | hneg
      · exact (hpos p hp).ne'
      · exact (hneg p hp).ne
    obtain ⟨G, hG, hlocal⟩ := exists_good_targets hc S hS hn
    obtain ⟨r, hr, _, hIso⟩ := exists_isolating_ball hor isOpen_univ (mem_univ a)
    let U := ball a r
    have ha : a ∈ U := hIso.2.1
    obtain ⟨ε, hε, he⟩ := exists_target_ball hIso.1
    let V := U ∩ f ⁻¹' ball (f a) ε
    have ho : IsOpen V := isOpen_ball.inter (isOpen_ball.preimage hc)
    have haV : a ∈ V := Set.mem_inter ha (Set.mem_preimage.2 (mem_ball_self hε))
    obtain ⟨p, hp, hpG⟩ := hG V ho ⟨a, haV⟩
    obtain ⟨x₀, hx₀, rfl⟩ := hp
    obtain ⟨hAdm, hval⟩ := he (f x₀) hx₀.2
    have hfin : {x ∈ U | f x = f x₀}.Finite :=
      (hor.finite_preimage_singleton (f x₀)).subset fun _ hx => hx.2
    have hfiber : hfin.toFinset.Nonempty := ⟨x₀, hfin.mem_toFinset.mpr ⟨hx₀.1, rfl⟩⟩
    have hcalc (x : E) (hx : x ∈ hfin.toFinset) :
        ∃ p ∈ S, d.index f x = if 0 < p.toAffineMap.linear.det then 1 else -1 := by
      have hfx := (hfin.mem_toFinset.mp hx).2
      obtain ⟨p, hp, hnear⟩ := hlocal x (hfx.symm ▸ hpG)
      exact ⟨p, hp, index_eq_det_sign_of_eventuallyEq_affine d hc hnear (hn p hp)⟩
    have hind : d.index f a = ∑ x ∈ hfin.toFinset, d.index f x :=
      (d.index_eq_value hIso).trans ((hval d).trans (d.value_eq_sum_index hAdm hfin))
    rw [hind]
    have hEq : ∑ x ∈ hfin.toFinset, d.index f x = ∑ _x ∈ hfin.toFinset, σ :=
      Finset.sum_congr rfl fun x hx => by
        obtain ⟨p, hp, hcalc⟩ := hcalc x hx
        by_cases h : 0 < p.toAffineMap.linear.det
        · simpa only [ite_eq_left h, show σ = 1 from by simpa only [ite_eq_left h] using hSign p hp]
            using hcalc
        · have hs : σ = -1 := by simpa only [ite_eq_right h] using hSign p hp
          simpa only [ite_eq_right h, hs] using hcalc
    rw [hEq, Finset.sum_const]
    have hcard : 0 < hfin.toFinset.card := Finset.card_pos.mpr hfiber
    rcases hσ with rfl | rfl <;> simpa using hcard
  constructor
  · intro h
    simpa using aux 1 (Or.inl rfl) (fun p hp => by simp [h p hp]) (Or.inl h)
  · intro h
    simpa using aux (-1) (Or.inr rfl) (fun p hp => by simp [(h p hp).not_gt]) (Or.inr h)

private theorem index_ne_zero_of_degree {f : E → E} (hf : IsCoherentlyOriented f)
    (d : BrouwerDegree E) (a : E) : d.index f a ≠ 0 := by
  obtain ⟨hc, S, hS, hsign⟩ := hf
  have hs := index_sign_of_affine_pieces hc hS d a
  rcases hsign with h | h
  · exact (hs.1 h).ne'
  · exact (hs.2 h).ne
/-- A coherently oriented piecewise affine map is open, given a Brouwer degree assignment. -/
theorem isOpenMap_of_degree {f : E → E} (hf : IsCoherentlyOriented f)
    (d : BrouwerDegree E) : IsOpenMap f := by
  intro U hu
  rw [Metric.isOpen_iff]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨r, hr, hsub, hIso⟩ := exists_isolating_ball hf hu ha
  obtain ⟨ε, hε, htarget⟩ := exists_target_ball hIso.1
  refine ⟨ε, hε, fun p hp => ?_⟩
  obtain ⟨hAdm, hval⟩ := htarget p hp
  have hne := index_ne_zero_of_degree hf d a
  rw [d.index_eq_value hIso, hval d] at hne
  obtain ⟨x, hx, he⟩ := d.exists_preimage_of_value_ne_zero hAdm hne
  exact ⟨x, hsub hx, he⟩

/-- A coherently oriented piecewise affine map is surjective, given a Brouwer degree assignment. -/
theorem surjective_of_degree {f : E → E} (hf : IsCoherentlyOriented f)
    (d : BrouwerDegree E) : Function.Surjective f := by
  have hProper : IsProperMap f := isProperMap_iff_continuous_tendsto_norm_atTop.mpr
    ⟨hf.1, hf.tendsto_norm_cobounded_atTop⟩
  have hClosed : IsClosed (range f) := by
    rw [← image_univ]
    exact hProper.isClosedMap _ isClosed_univ
  have hOpen : IsOpen (range f) := by
    rw [← image_univ]
    exact hf.isOpenMap_of_degree d _ isOpen_univ
  have he := (IsClopen.eq_univ ⟨hClosed, hOpen⟩ (range_nonempty f))
  exact range_eq_univ.mp he


set_option maxHeartbeats 2000000 in
-- Elaborating relative degree, fiber counts, and the local chart requires additional heartbeats.
/-- An oriented map whose local index is the same unit integer at every point
is a homeomorphism. Each nearby fiber counts once in an isolating ball. -/
theorem isHomeomorph_of_constant_unit_index {f : E → E} (hf : IsCoherentlyOriented f)
    (d : BrouwerDegree E) {k : ℤ} (hk : k = 1 ∨ k = -1) (hconst : ∀ x, d.index f x = k) :
    IsHomeomorph f := by
  refine (isHomeomorph_iff_tendsto_norm_atTop_and_isLocalHomeomorph hf.1).mpr
    ⟨hf.tendsto_norm_cobounded_atTop, ?_⟩
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro a
  obtain ⟨r, hr, -, hIso⟩ := exists_isolating_ball hf isOpen_univ (mem_univ a)
  obtain ⟨ε, hε, htarget⟩ := exists_target_ball hIso.1
  let W := ball a r ∩ f ⁻¹' ball (f a) ε
  have hWo : IsOpen W := isOpen_ball.inter (isOpen_ball.preimage hf.1)
  have haW : a ∈ W := Set.mem_inter (mem_ball_self hr) (Set.mem_preimage.2 (mem_ball_self hε))
  have hI : InjOn f W := by
    intro x hx y hy he
    obtain ⟨hAdm, hval⟩ := htarget (f x) hx.2
    have hfin : {z ∈ ball a r | f z = f x}.Finite :=
      (hf.finite_preimage_singleton (f x)).subset fun _ hz => hz.2
    have hs : d.value f (ball a r) (f x) = ∑ z ∈ hfin.toFinset, d.index f z :=
      d.value_eq_sum_index hAdm hfin
    have heq : k = ∑ z ∈ hfin.toFinset, d.index f z :=
      (hconst a).symm.trans ((d.index_eq_value hIso).trans ((hval d).trans hs))
    have hcard : (hfin.toFinset.card : ℤ) * k = k := by
      simpa only [hconst, Finset.sum_const, nsmul_eq_mul] using heq.symm
    have hle : hfin.toFinset.card ≤ 1 := by rcases hk with rfl | rfl <;> omega
    exact Finset.card_le_one.mp hle x (hfin.mem_toFinset.mpr ⟨hx.1, rfl⟩) y
      (hfin.mem_toFinset.mpr ⟨hy.1, he.symm⟩)
  refine ⟨W, hWo.mem_nhds haW, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hf.1.comp continuous_subtypeVal) (Set.injOn_iff_injective.mp hI) ?_⟩
  exact (hf.isOpenMap_of_degree d).comp hWo.isOpenMap_subtypeVal

end IsCoherentlyOriented
