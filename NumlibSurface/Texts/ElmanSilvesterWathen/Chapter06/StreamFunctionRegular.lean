/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section01
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Elman, Silvester and Wathen, Chapter 6: Planar stream functions and regular level curves

The convection chapter uses the negative of the Stokes stream function. A local inverse-function
chart and the integral curve give the nearby level set. This material accompanies Chapter 6 of
[elman2014finite].
-/

open EuclideanSpace Filter Set TopologicalSpace
open scoped Gradient InnerProductSpace Topology

namespace ElmanSilvesterWathen.Chapter06

open Chapter03

local notation "V" => FlowSpace 2

private theorem streamGradient_coord (ψ : V → ℝ) (x : V) (i : Fin 2) :
    gradient ψ x i = planarPartial i ψ x := by
  calc
    gradient ψ x i = ⟪gradient ψ x, EuclideanSpace.single i 1⟫_ℝ := by
      simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
    _ = planarPartial i ψ x := inner_gradient_left

/-- **Equation (6.9)** of [elman2014finite]. A C¹ solenoidal planar wind on a
simply connected open set admits a C² stream function with the chapter's
orientation convention. -/
theorem streamFunction_exists {Ω : Set V} (hΩ : IsOpen Ω) (hsc : IsSimplyConnected Ω)
    {w : V → V} (hw : ContDiffOn ℝ 1 w Ω) (hdiv : EqOn (EuclideanSpace.div w) 0 Ω) :
    ∃ ψ : V → ℝ, ContDiffOn ℝ 2 ψ Ω ∧ EqOn (streamFunctionWind ψ) w Ω := by
  obtain ⟨φ, hφ, he⟩ := exists_planarStreamFunction hΩ hsc hw hdiv
  refine ⟨fun x => -φ x, hφ.neg, ?_⟩
  intro x hx
  have h := he x hx
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · change -gradient (fun x => -φ x) x 1 = w x 0
    simp only [streamGradient_coord, planarPartial, fderiv_fun_neg, neg_apply, neg_neg]
    exact h.1.symm
  · change gradient (fun x => -φ x) x 0 = w x 1
    simp only [streamGradient_coord, planarPartial, fderiv_fun_neg, neg_apply]
    exact h.2.1.symm

private theorem streamDerivative_coord (ψ : V → ℝ) {x : V}
    (hψ : ContDiffAt ℝ 2 ψ x) (i j : Fin 2) :
    fderiv ℝ (planarPartial j ψ) x (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let e (k : Fin 2) : V := EuclideanSpace.single k 1
  let P := ContinuousLinearMap.apply ℝ ℝ (e j)
  have hd := (hψ.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  change fderiv ℝ (P ∘ fderiv ℝ ψ) x (e i) = _
  rw [(P.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  rfl

private theorem streamFunctionWind_contDiffAt {ψ : V → ℝ} {x : V}
    (hψ : ContDiffAt ℝ 2 ψ x) : ContDiffAt ℝ 1 (streamFunctionWind ψ) x := by
  let e (k : Fin 2) : V := EuclideanSpace.single k 1
  let P (k : Fin 2) := ContinuousLinearMap.apply ℝ ℝ (e k)
  have hc (k : Fin 2) : ContDiffAt ℝ 1 (planarPartial k ψ) x :=
    (P k).contDiff.contDiffAt.comp x (hψ.fderiv_right (m := 1) (by decide))
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  have h : ContDiffAt ℝ 1 (fun y : V => ![-planarPartial 1 ψ y, planarPartial 0 ψ y]) x := by
    rw [contDiffAt_pi]
    intro i
    fin_cases i
    · exact (hc 1).neg
    · exact hc 0
  have he : streamFunctionWind ψ =
      L ∘ (fun y : V => ![-planarPartial 1 ψ y, planarPartial 0 ψ y]) := by
    funext y
    apply WithLp.ofLp_injective
    funext i
    fin_cases i <;> simp [L, streamFunctionWind, streamGradient_coord]
  rw [he]
  exact L.contDiff.contDiffAt.comp x h

/-- The wind of a C² stream function has zero divergence by symmetry
of the second derivative. -/
theorem streamFunctionWind_div_eq_zero (ψ : V → ℝ) {x : V} (hψ : ContDiffAt ℝ 2 ψ x) :
    EuclideanSpace.div (streamFunctionWind ψ) x = 0 := by
  rw [planarDivergence_eq ((streamFunctionWind_contDiffAt hψ).differentiableAt one_ne_zero)]
  change planarPartial 0 (fun y => -gradient ψ y 1) x +
    planarPartial 1 (fun y => gradient ψ y 0) x = 0
  simp only [streamGradient_coord]
  unfold planarPartial at *
  rw [fderiv_fun_neg, neg_apply]
  change -(fderiv ℝ (planarPartial 1 ψ) x (EuclideanSpace.single 0 1)) +
    fderiv ℝ (planarPartial 0 ψ) x (EuclideanSpace.single 1 1) = 0
  rw [streamDerivative_coord ψ hψ, streamDerivative_coord ψ hψ]
  have hc := hψ.isSymmSndFDerivAt (by simp) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  rw [hc, neg_add_cancel]

private theorem streamChart_injOn {ψ : V → ℝ} {x : V} (hψ : ContDiffAt ℝ 2 ψ x)
    (i : Fin 2) (hi : streamFunctionWind ψ x i ≠ 0) :
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧ InjOn (fun y => (y i, ψ y)) U := by
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj i
  let A : V →L[ℝ] (ℝ × ℝ) := L.prod (fderiv ℝ ψ x)
  have hbasis (v : V) : v = planeVector (v 0) (v 1) := by
    ext j
    fin_cases j <;> simp
  have hf (v : V) : fderiv ℝ ψ x v =
      v 0 * planarPartial 0 ψ x + v 1 * planarPartial 1 ψ x := by
    conv_lhs => rw [hbasis v]
    simp only [planeVector, map_add, map_smul, smul_eq_mul, planarPartial]
  have hzero (v : V) (hv : A v = 0) : v = 0 := by
    have hleft : v i = 0 := congrArg Prod.fst hv
    have hright : fderiv ℝ ψ x v = 0 := congrArg Prod.snd hv
    rw [hf] at hright
    fin_cases i
    · change v 0 = 0 at hleft
      change -gradient ψ x 1 ≠ 0 at hi
      rw [streamGradient_coord, neg_ne_zero] at hi
      rw [hleft, zero_mul, zero_add] at hright
      have h₁ := (mul_eq_zero.mp hright).resolve_right hi
      rw [hbasis v, hleft, h₁, planeVector, zero_smul, zero_smul, zero_add]
    · change v 1 = 0 at hleft
      change gradient ψ x 0 ≠ 0 at hi
      rw [streamGradient_coord] at hi
      rw [hleft, zero_mul, add_zero] at hright
      have h₀ := (mul_eq_zero.mp hright).resolve_right hi
      rw [hbasis v, hleft, h₀, planeVector, zero_smul, zero_smul, zero_add]
  have hA : Function.Injective A := by
    intro y z h
    apply sub_eq_zero.mp
    exact hzero _ (by rw [map_sub, h, sub_self])
  have hrank : Module.finrank ℝ V = Module.finrank ℝ (ℝ × ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_self]
  let D := (LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hA hrank).toContinuousLinearEquiv
  have hd : (D : V →L[ℝ] (ℝ × ℝ)) = A := by
    apply ContinuousLinearMap.ext
    intro y
    exact congrArg (fun B : V →ₗ[ℝ] (ℝ × ℝ) => B y)
      (LinearEquiv.coe_ofInjectiveOfFinrankEq A.toLinearMap hA hrank)
  let F (y : V) := (y i, ψ y)
  have hF : HasStrictFDerivAt F (D : V →L[ℝ] (ℝ × ℝ)) x := by
    rw [hd]
    exact L.hasStrictFDerivAt.prodMk (hψ.hasStrictFDerivAt_fderiv (by decide))
  let e := hF.toOpenPartialHomeomorph F
  have he : (e : V → ℝ × ℝ) = F := hF.toOpenPartialHomeomorph_coe
  refine ⟨e.source, e.open_source, hF.mem_toOpenPartialHomeomorph_source, ?_⟩
  change InjOn F e.source
  rw [← he]
  exact e.injOn

set_option maxHeartbeats 1200000 in
-- The local flow and inverse-function chart use different coordinate carriers.
/-- **Equation (6.10)** and Problem 6.2 of [elman2014finite]. At a
regular point of a C² stream function, a nonstationary streamline
parametrizes the whole nearby level set. -/
theorem streamFunction_regularLevelParametrization {ψ : V → ℝ} {x : V}
    (hψ : ContDiffAt ℝ 2 ψ x) (hw : streamFunctionWind ψ x ≠ 0) :
    ∃ (τ : ℝ) (c : ℝ → V) (U : Set V), 0 < τ ∧ IsOpen U ∧ x ∈ U ∧ c 0 = x ∧
      IsStreamline (streamFunctionWind ψ) c (Ioo (-τ) τ) ∧
      InjOn c (Ioo (-τ) τ) ∧
      (∀ t ∈ Ioo (-τ) τ, streamFunctionWind ψ (c t) ≠ 0) ∧
      c '' Ioo (-τ) τ = U ∩ {y | ψ y = ψ x} := by
  let w := streamFunctionWind ψ
  have hi : ∃ i : Fin 2, w x i ≠ 0 := by
    by_contra! h
    apply hw
    apply WithLp.ofLp_injective
    funext i
    exact h i
  obtain ⟨i, hi⟩ := hi
  obtain ⟨U, hUo, hUx, hUinj⟩ := streamChart_injOn hψ i hi
  let L : V →L[ℝ] ℝ := w x i • EuclideanSpace.proj i
  have hL (y : V) : L y = w x i * y i := rfl
  have hLpos : 0 < L (w x) := by rw [hL, ← sq]; exact sq_pos_of_ne_zero hi
  have hUc : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ψ y :=
    (hψ.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)
  have hwreg := streamFunctionWind_contDiffAt hψ
  obtain ⟨c, hc₀, η, hη, hflow⟩ :=
    hwreg.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hI : Ioo (0 - η) (0 + η) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hc : ContinuousAt c 0 := (hflow 0 (mem_of_mem_nhds hI)).continuousAt
  have htime : ∀ᶠ t in 𝓝 (0 : ℝ),
      c t ∈ U ∧ DifferentiableAt ℝ ψ (c t) ∧ 0 < L (w (c t)) ∧
        HasDerivAt c (w (c t)) t := by
    have hxL : ∀ᶠ y in 𝓝 x, 0 < L (w y) :=
      (L.continuous.continuousAt.comp hwreg.continuousAt).eventually
        (Ioi_mem_nhds hLpos)
    have htend : Tendsto c (𝓝 0) (𝓝 x) := hc.tendsto.trans_eq (congrArg nhds hc₀)
    filter_upwards [htend.eventually (hUo.mem_nhds hUx), htend.eventually hUc,
      htend.eventually hxL, hI] with t htU htψ htL htη
    exact ⟨htU, htψ, htL, hflow t htη⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp htime
  let τ := δ / 2
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hgood (t : ℝ) (ht : t ∈ Icc (-τ) τ) :
      c t ∈ U ∧ DifferentiableAt ℝ ψ (c t) ∧ 0 < L (w (c t)) ∧
        HasDerivAt c (w (c t)) t := by
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by dsimp [τ] at ht; linarith [ht.1], by dsimp [τ] at ht; linarith [ht.2]⟩
  let g : ℝ → ℝ := L ∘ c
  have hg (t : ℝ) (ht : t ∈ Icc (-τ) τ) : HasDerivAt g (L (w (c t))) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hgood t ht).2.2.2
  have hgc : ContinuousOn g (Icc (-τ) τ) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hgm : StrictMonoOn g (Icc (-τ) τ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hgc
    intro t ht
    have h := interior_subset ht
    rw [(hg t h).deriv]
    exact (hgood t h).2.2.1
  have hstream : IsStreamline w c (Ioo (-τ) τ) :=
    fun t ht => (hgood t (Ioo_subset_Icc_self ht)).2.2.2
  have hlevel (t : ℝ) (ht : t ∈ Ioo (-τ) τ) : ψ (c t) = ψ x := by
    have hz : ∀ r ∈ Ioo (-τ) τ, HasDerivAt (ψ ∘ c) 0 r := fun r hr =>
      deriv_reducedAlongStreamline (f :=
        fun _ => 0) hstream hr (hgood r (Ioo_subset_Icc_self hr)).2.1
        (streamFunctionWind_tangent ψ (c r))
    have he := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun r hr => (hz r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hz r hr).deriv) ht (by constructor <;> linarith : (0 : ℝ) ∈ Ioo (-τ) τ)
    simpa only [Function.comp_apply, hc₀] using he
  let S : Set V := U ∩ L ⁻¹' Ioo (g (-τ)) (g τ)
  have hS : IsOpen S := hUo.inter (isOpen_Ioo.preimage L.continuous)
  have hleft : -τ ∈ Icc (-τ) τ := ⟨le_rfl, by linarith⟩
  have hright : τ ∈ Icc (-τ) τ := ⟨by linarith, le_rfl⟩
  have hgI (t : ℝ) (ht : t ∈ Ioo (-τ) τ) : g t ∈ Ioo (g (-τ)) (g τ) :=
    ⟨hgm hleft (Ioo_subset_Icc_self ht) ht.1, hgm (Ioo_subset_Icc_self ht) hright ht.2⟩
  have hxS : x ∈ S := by
    refine ⟨hUx, ?_⟩
    simpa only [mem_preimage, g, Function.comp_apply, hc₀] using
      hgI 0 (by constructor <;> linarith)
  refine ⟨τ, c, S, hτ, hS, hxS, hc₀, hstream, ?_, ?_, ?_⟩
  · intro s hs t ht he
    exact hgm.injOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) (congrArg L he)
  · intro t ht he
    have h := (hgood t (Ioo_subset_Icc_self ht)).2.2.1
    change 0 < L (streamFunctionWind ψ (c t)) at h
    rw [he, map_zero] at h
    exact (lt_irrefl 0) h
  · apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨⟨(hgood t (Ioo_subset_Icc_self ht)).1, hgI t ht⟩, hlevel t ht⟩
    · rintro y ⟨⟨hyU, hyL⟩, hyψ⟩
      change L y ∈ Ioo (g (-τ)) (g τ) at hyL
      have hy := (intermediate_value_Icc (show -τ ≤ τ by linarith) hgc) (Ioo_subset_Icc_self hyL)
      obtain ⟨t, ht, hty⟩ := hy
      have ht' : t ∈ Ioo (-τ) τ := by
        constructor
        · refine lt_of_le_of_ne ht.1 fun he => ?_
          have hl := hyL.1
          rw [he, hty] at hl
          exact (lt_irrefl _) hl
        · refine lt_of_le_of_ne ht.2 fun he => ?_
          have hr := hyL.2
          rw [← he, hty] at hr
          exact (lt_irrefl _) hr
      have hcoord : c t i = y i := by
        change L (c t) = L y at hty
        rw [hL, hL] at hty
        exact mul_left_cancel₀ hi hty
      refine ⟨t, ht', hUinj (hgood t ht).1 hyU ?_⟩
      exact Prod.ext hcoord ((hlevel t ht').trans hyψ.symm)



end ElmanSilvesterWathen.Chapter06
