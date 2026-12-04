/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.CompactVerticalProjection
import Numlib.Analysis.Analytic.PreparedSignFamilies

/-!
# Semianalytic images of compact analytic curves
-/

open Filter Set SignType Topology

namespace RealAnalyticGeometry

private theorem isSemianalytic_image_analytic_curve_pi_nonconstant
    {ι : Type*} [Fintype ι] {I K : Set ℝ}
    (hI : IsCompact I) (hIconn : IsPreconnected I) (hK : IsSemianalytic K) (hKI : K ⊆ I)
    {γ : ℝ → ι → ℝ} (hγ : AnalyticOnNhd ℝ γ I)
    (hn : ∀ (i : ι) (c : ℝ), ¬ EqOn (fun t => γ t i) (fun _ => c) I) :
    IsSemianalytic (γ '' K) := by
  classical
  let G : Set ((ι → ℝ) × ℝ) := (fun t => (γ t, t)) '' K
  have hGI : closure G ⊆ (fun t => (γ t, t)) '' I := by
    apply closure_minimal (image_mono hKI)
    exact (hI.image_of_continuousOn (hγ.continuousOn.prodMk continuous_id.continuousOn)).isClosed
  have hGc : IsCompact (closure G) := by
    have him := hI.image_of_continuousOn (hγ.continuousOn.prodMk continuous_id.continuousOn)
    exact him.of_isClosed_subset isClosed_closure hGI
  have hG : Prod.fst '' G = γ '' K := by
    rw [show G = (fun t => (γ t, t)) '' K from rfl, image_image]
  rw [← hG]
  refine isSemianalytic_fst_image_of_vertical_analytic_sign_germs hGc fun z hz => ?_
  have hzI : z.2 ∈ I := by
    obtain ⟨t, ht, rfl⟩ := hGI hz
    exact ht
  obtain ⟨A, P, hA, hRep⟩ := exists_analytic_sign_germs (fun _ : Unit => K) (fun _ => hK) z.2
  let f : ι ⊕ A → (ι → ℝ) × ℝ → ℝ :=
    Sum.elim (fun i w => w.1 i - γ w.2 i) (fun i w => i.val w.2)
  let e := Fintype.equivFin (ι ⊕ A)
  let Q (s : ι ⊕ A → SignType) : Prop :=
    (∀ i, s (Sum.inl i) = 0) ∧ P () (fun i => s (Sum.inr i))
  have hcoord (i : ι) : AnalyticOnNhd ℝ (fun t => γ t i) I :=
    ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticOnNhd univ).comp hγ
      (mapsTo_univ _ _)
  refine ⟨_, f ∘ e.symm, fun s => Q (s ∘ e), ?_, ?_, ?_⟩
  · intro j
    rcases he : e.symm j with i | i
    · simp only [Function.comp_apply, he, f, Sum.elim_inl]
      exact (((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt _).comp
        analyticAt_fst).sub ((hcoord i z.2 hzI).comp analyticAt_snd)
    · simp only [Function.comp_apply, he, f, Sum.elim_inr]
      change AnalyticAt ℝ (i.val ∘ Prod.snd) z
      exact (hA i).comp analyticAt_snd
  · intro j
    rcases he : e.symm j with i | i
    · right
      simp only [Function.comp_apply, he, f, Sum.elim_inl]
      obtain ⟨n, hd⟩ := ENat.ne_top_iff_exists.mp (show
          analyticOrderAt (fun t : ℝ => z.1 i - γ (z.2 + t) i) 0 ≠ ⊤ from by
        intro h
        have he₀ := analyticOrderAt_eq_top.mp h
        have hsub : Tendsto (fun t : ℝ => t - z.2) (𝓝 z.2) (𝓝 0) := by
          have hc := (continuousAt_id.sub continuousAt_const :
            ContinuousAt (fun t : ℝ => t - z.2) z.2).tendsto
          change Tendsto (fun t : ℝ => t - z.2) (𝓝 z.2) (𝓝 (z.2 - z.2)) at hc
          simpa only [sub_self] using hc
        have hconst : (fun t => γ t i) =ᶠ[𝓝 z.2] (fun _ => z.1 i) := by
          filter_upwards [hsub.eventually he₀] with t ht
          have heq : z.2 + (t - z.2) = t := by abel
          exact (sub_eq_zero.mp (heq ▸ ht)).symm
        exact hn i (z.1 i) ((hcoord i).eqOn_of_preconnected_of_eventuallyEq
          analyticOnNhd_const hIconn hzI hconst))
      exact ⟨n, hd.symm⟩
    · simp only [Function.comp_apply, he, f, Sum.elim_inr]
      by_cases h : analyticOrderAt (fun t : ℝ => i.val (z.2 + t)) 0 = ⊤
      · left
        have he₀ := analyticOrderAt_eq_top.mp h
        have hsub : Tendsto (fun w : (ι → ℝ) × ℝ => w.2 - z.2) (𝓝 z) (𝓝 0) := by
          have hc := (continuousAt_snd.sub continuousAt_const :
            ContinuousAt (fun w : (ι → ℝ) × ℝ => w.2 - z.2) z).tendsto
          change Tendsto (fun w : (ι → ℝ) × ℝ => w.2 - z.2) (𝓝 z) (𝓝 (z.2 - z.2)) at hc
          simpa only [sub_self] using hc
        filter_upwards [hsub.eventually he₀] with w hw
        change i.val (z.2 + (w.2 - z.2)) = 0 at hw
        rwa [show z.2 + (w.2 - z.2) = w.2 by abel] at hw
      · obtain ⟨n, hn'⟩ := ENat.ne_top_iff_exists.mp h
        exact Or.inr ⟨n, hn'.symm⟩
  · filter_upwards [continuousAt_snd.tendsto.eventually hRep] with w hw
    change w ∈ G ↔ Q (fun i => sign (f (e.symm (e i)) w))
    simp only [e.symm_apply_apply, Q, f, Sum.elim_inl, Sum.elim_inr,
      sign_eq_zero_iff, sub_eq_zero, ← hw ()]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨fun _ => rfl, ht⟩
    · rintro ⟨he, ht⟩
      exact ⟨w.2, ht, Prod.ext (funext he).symm rfl⟩

private theorem isSemianalytic_image_analytic_curve_pi
    {ι : Type*} [Fintype ι] {I K : Set ℝ}
    (hI : IsCompact I) (hIconn : IsPreconnected I) (hK : IsSemianalytic K) (hKI : K ⊆ I)
    {γ : ℝ → ι → ℝ} (hγ : AnalyticOnNhd ℝ γ I) : IsSemianalytic (γ '' K) := by
  classical
  by_cases hne : I.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    let J := {i : ι | ¬ ∃ c : ℝ, EqOn (fun t => γ t i) (fun _ => c) I}
    let ρ : (ι → ℝ) →L[ℝ] (J → ℝ) :=
      ContinuousLinearMap.pi fun i : J => ContinuousLinearMap.proj i.val
    have hρ : AnalyticOnNhd ℝ ρ univ := ρ.analyticOnNhd univ
    let β : ℝ → J → ℝ := ρ ∘ γ
    have hβ : IsSemianalytic (β '' K) :=
      isSemianalytic_image_analytic_curve_pi_nonconstant hI hIconn hK hKI
        (hρ.comp hγ (mapsTo_univ _ _)) (fun i c hc => i.property ⟨c, hc⟩)
    let S (i : ι) : Set (ι → ℝ) := if i ∈ J then univ else {x | x i = γ t₀ i}
    have hS (i : ι) : IsSemianalytic (S i) := by
      unfold S
      split_ifs
      · simpa using isSemianalytic_setOf_eq
          (analyticOnNhd_const (v := (0 : ℝ)) (s := (univ : Set (ι → ℝ))))
          (analyticOnNhd_const (v := (0 : ℝ)))
      · exact isSemianalytic_setOf_eq
          ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticOnNhd univ) analyticOnNhd_const
    have hconst (i : ι) (hi : i ∉ J) (t : ℝ) (ht : t ∈ I) : γ t i = γ t₀ i := by
      obtain ⟨c, hc⟩ := Classical.byContradiction fun hc => hi hc
      exact (hc ht).trans (hc ht₀).symm
    have he : γ '' K = ρ ⁻¹' (β '' K) ∩ ⋂ i, S i := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨t, ht, rfl⟩, mem_iInter.mpr fun i => ?_⟩
        by_cases hi : i ∈ J
        · simp [S, hi]
        · simpa only [S, ite_eq_right hi, mem_ofPred_eq] using hconst i hi t (hKI ht)
      · rintro ⟨⟨t, ht, he⟩, hx⟩
        refine ⟨t, ht, funext fun i => ?_⟩
        by_cases hi : i ∈ J
        · exact congrFun he ⟨i, hi⟩
        · have hxi : x i = γ t₀ i := by
            simpa only [S, ite_eq_right hi, mem_ofPred_eq] using mem_iInter.mp hx i
          exact (hconst i hi t (hKI ht)).trans hxi.symm
    rw [he]
    exact (hβ.preimage hρ).inter (IsSemianalytic.iInter_finite hS)
  · have hK' : K = ∅ := eq_empty_of_subset_empty (hKI.trans_eq (not_nonempty_iff_eq_empty.mp hne))
    simpa only [hK', image_empty] using (isSemianalytic_empty : IsSemianalytic (∅ : Set (ι → ℝ)))

/-- A semianalytic subset of a compact connected parameter set has
semianalytic image under a real analytic curve in finite dimensions. -/
theorem IsSemianalytic.image_analytic_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {I K : Set ℝ} (hK : IsSemianalytic K) (hKI : K ⊆ I)
    (hI : IsCompact I) (hIconn : IsPreconnected I)
    {γ : ℝ → E} (hγ : AnalyticOnNhd ℝ γ I) : IsSemianalytic (γ '' K) := by
  let H := Fin (Module.finrank ℝ E) → ℝ
  let e : E ≃L[ℝ] H := (LinearEquiv.ofFinrankEq E H (by simp [H])).toContinuousLinearEquiv
  have he : AnalyticOnNhd ℝ e univ := e.toContinuousLinearMap.analyticOnNhd univ
  have h := isSemianalytic_image_analytic_curve_pi hI hIconn hK hKI
    (he.comp hγ (mapsTo_univ _ _))
  have hImage : γ '' K = e ⁻¹' ((e ∘ γ) '' K) := by
    ext x
    exact ⟨fun ⟨t, ht, heq⟩ => ⟨t, ht, congrArg e heq⟩,
      fun ⟨t, ht, heq⟩ => ⟨t, ht, e.injective heq⟩⟩
  exact hImage ▸ h.preimage he

/-- The image of a compact analytic arc is semianalytic. -/
theorem isSemianalytic_image_analytic_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : ℝ} {γ : ℝ → E}
    (hγ : AnalyticOnNhd ℝ γ (Icc a b)) : IsSemianalytic (γ '' Icc a b) := by
  have hI : IsSemianalytic (Icc a b) :=
    (isSemianalytic_setOf_le analyticOnNhd_const analyticOnNhd_id).inter
      (isSemianalytic_setOf_le analyticOnNhd_id analyticOnNhd_const)
  exact hI.image_analytic_curve subset_rfl isCompact_Icc (convex_Icc a b).isPreconnected hγ

end RealAnalyticGeometry
