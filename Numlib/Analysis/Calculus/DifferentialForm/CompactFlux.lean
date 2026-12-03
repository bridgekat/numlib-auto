/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Numlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Conservation of the integral of a compactly supported flux
-/

open Bornology Filter Metric Set Topology
open scoped ContDiff

namespace MeasureTheory

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A space-time flux whose divergence is zero and whose spatial
components are compactly supported has constant integrated time
component. The spatial directions can be any finite family of vectors. -/
theorem setIntegral_timeFlux_eq_of_zero_divergence
    {K : Set E} (hK : IsCompact K) {F : ℝ × E → ℝ} {G : I → ℝ × E → ℝ}
    (v : I → E)
    (hF : ∀ z : ℝ × E, z.1 ∈ Icc (0 : ℝ) 1 → ContDiffAt ℝ 1 F z)
    (hG : ∀ i, ∀ z : ℝ × E, z.1 ∈ Icc (0 : ℝ) 1 → ContDiffAt ℝ 1 (G i) z)
    (hsupp : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ K, G i (t, x) = 0)
    (hdiv : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ K,
      fderiv ℝ F (t, x) (1, 0) + ∑ i, fderiv ℝ (G i) (t, x) (0, v i) = 0)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ x in K, F (s, x) ∂μ) = ∫ x in K, F (t, x) ∂μ := by
  classical
  let M := μ.restrict K
  let : IsFiniteMeasure M := ⟨by
    dsimp [M]
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  let D := Icc (0 : ℝ) 1 ×ˢ K
  let dF (z : ℝ × E) := fderiv ℝ F z (1, 0)
  let J (t : ℝ) := ∫ x, F (t, x) ∂M
  have hD : IsCompact D := isCompact_Icc.prod hK
  have hFc : ContinuousOn (fun z ↦ ‖F z‖) D := fun z hz ↦
    (hF z hz.1).continuousAt.norm.continuousWithinAt
  have hdc : ContinuousOn (fun z ↦ ‖dF z‖) D := fun z hz ↦
    (((hF z hz.1).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).norm.continuousWithinAt
  obtain ⟨C, hC⟩ := (hD.image_of_continuousOn hFc).bddAbove
  obtain ⟨B, hB⟩ := (hD.image_of_continuousOn hdc).bddAbove
  have hfa (z : ℝ × E) (hz : z.1 ∈ Icc (0 : ℝ) 1) :
      ContinuousAt (fun x ↦ F (z.1, x)) z.2 :=
    (hF z hz).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
  have hda (z : ℝ × E) (hz : z.1 ∈ Icc (0 : ℝ) 1) :
      ContinuousAt (fun x ↦ dF (z.1, x)) z.2 :=
    (((hF z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).comp
      (continuous_const.prodMk continuous_id).continuousAt
  have hFmeas (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      AEStronglyMeasurable (fun x ↦ F (u, x)) M :=
    (continuous_iff_continuousAt.mpr fun x ↦ hfa (u, x) hu).aestronglyMeasurable
  have hmem : ∀ᵐ x ∂M, x ∈ K := ae_restrict_mem hK.measurableSet
  have hJc : ContinuousOn J (Icc (0 : ℝ) 1) := by
    apply continuousOn_of_dominated (bound := fun _ ↦ C) hFmeas
    · intro u hu
      exact hmem.mono fun x hx ↦ hC ⟨(u, x), ⟨hu, hx⟩, rfl⟩
    · exact integrable_const _
    · apply Eventually.of_forall
      intro x u hu
      have hcF : ContinuousAt F (u, x) := (hF (u, x) hu).continuousAt
      have hcP : ContinuousAt (fun w : ℝ ↦ (w, x)) u :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact (ContinuousAt.comp_of_eq hcF hcP rfl).continuousWithinAt
  have hdt (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (x : E) :
      HasDerivAt (fun w ↦ F (w, x)) (dF (u, x)) u := by
    have h₁ : HasFDerivAt (fun w : ℝ ↦ (w, x)) (ContinuousLinearMap.inl ℝ ℝ E) u :=
      hasFDerivAt_prodMk_left u x
    have h := ((hF (u, x) hu).differentiableAt one_ne_zero).hasFDerivAt.comp u h₁
    exact h.hasDerivAt
  have hconserve (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : HasDerivAt J 0 u := by
    have hu' := Ioo_subset_Icc_self hu
    have huNear : ∀ᶠ w in 𝓝 u, w ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds hu
    have hmeas : ∀ᶠ w in 𝓝 u, AEStronglyMeasurable (fun x ↦ F (w, x)) M :=
      huNear.mono fun w hw ↦ hFmeas w (Ioo_subset_Icc_self hw)
    have hFint : Integrable (fun x ↦ F (u, x)) M :=
      (continuous_iff_continuousAt.mpr fun x ↦ hfa (u, x) hu').continuousOn.integrableOn_compact hK
    have hdmeas : AEStronglyMeasurable (fun x ↦ dF (u, x)) M :=
      (continuous_iff_continuousAt.mpr fun x ↦ hda (u, x) hu').aestronglyMeasurable
    obtain ⟨_, hJ⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w x ↦ F (w, x)) (F' := fun w x ↦ dF (w, x))
      (s := Ioo (0 : ℝ) 1) (bound := fun _ ↦ B) (isOpen_Ioo.mem_nhds hu)
      hmeas hFint hdmeas
      (hmem.mono fun x hx w hw ↦ hB ⟨(w, x), ⟨Ioo_subset_Icc_self hw, hx⟩, rfl⟩)
      (integrable_const _) (Eventually.of_forall fun x w hw ↦ hdt w (Ioo_subset_Icc_self hw) x)
    let Q (i : I) (x : E) := fderiv ℝ (fun y ↦ G i (u, y)) x (v i)
    have hQ (i : I) (x : E) : Q i x = fderiv ℝ (G i) (u, x) (0, v i) := by
      have he := (((hG i (u, x) hu').differentiableAt one_ne_zero).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right u x)).fderiv
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (v i)) he
    have hGi (i : I) : ContDiff ℝ 1 (fun x ↦ G i (u, x)) :=
      contDiff_iff_contDiffAt.mpr fun x ↦ (hG i (u, x) hu').comp x
        (contDiffAt_const.prodMk contDiffAt_id)
    have hQi (i : I) : Integrable (Q i) M :=
      (((hGi i).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
        |>.integrableOn_compact hK
    have hin (i : I) : ∫ x, Q i x ∂M = 0 := by
      have hsGi : HasCompactSupport (fun x ↦ G i (u, x)) :=
        HasCompactSupport.of_support_subset_isCompact hK
          (fun x hx ↦ by by_contra hn; exact hx (hsupp i u hu' x hn))
      have hQoutside (x : E) (hx : x ∈ univ \ K) : Q i x = 0 := by
        have hnear : ∀ᶠ y in 𝓝 x, y ∉ K := hK.isClosed.isOpen_compl.mem_nhds hx.2
        have heq : (fun y ↦ G i (u, y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          hnear.mono fun y hy ↦ hsupp i u hu' y hy
        simp [Q, heq.fderiv_eq]
      have heq : ∫ x, Q i x ∂μ = ∫ x in K, Q i x ∂μ := by
        rw [← setIntegral_univ]
        exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          MeasurableSet.univ (subset_univ _) hQoutside
      exact heq.symm.trans (integral_fderiv_apply_eq_zero_of_contDiff (hGi i) hsGi (v i))
    have he : ∫ x, dF (u, x) ∂M = 0 := by
      have hh : ∀ᵐ x ∂M, dF (u, x) = -∑ i, Q i x :=
        hmem.mono fun x hx ↦
          eq_neg_of_add_eq_zero_left (by simpa only [dF, hQ] using hdiv u hu x hx)
      rw [integral_congr_ae hh, integral_neg]
      rw [integral_finsetSum _ (fun i _ ↦ hQi i)]
      simp only [hin, Finset.sum_const_zero, neg_zero]
    exact he ▸ hJ
  have hdif : DifferentiableOn ℝ J (Ioo (0 : ℝ) 1) :=
    fun x hx ↦ (hconserve x hx).differentiableAt.differentiableWithinAt
  have hsame (x y : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) : J x = J y :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdif
      (fun z hz ↦ (hconserve z hz).deriv) hx hy
  let m : ℝ := 1 / 2
  have hm : m ∈ Ioo (0 : ℝ) 1 := by norm_num [m]
  have he : EqOn J (fun _ ↦ J m) (Ioo (0 : ℝ) 1) := fun x hx ↦ hsame x m hx hm
  have hCc : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  have he' := he.of_subset_closure hJc continuousOn_const Ioo_subset_Icc_self hCc.symm.subset
  exact (he' hs).trans (he' ht).symm

end MeasureTheory
