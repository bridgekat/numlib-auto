/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PlaneSlopeBlowup

/-!
# Projected analytic arcs from finite curve covers

A compact parameter cover lets a point in the closure of the image lift
to an accumulating parameter. One-sided analytic stabilization then
selects an arc in the semianalytic witness before mapping the arc down.
-/

open Filter Metric Set Topology

namespace RealAnalyticGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An analytic parameter germ whose preimage of a semianalytic set
accumulates at a missing parameter yields an arc in that set. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_closure_preimage {S : Set E}
    (hS : IsSemianalytic S) {γ : ℝ → E} {a : ℝ} (hγ : AnalyticAt ℝ γ a)
    (hcl : a ∈ closure (γ ⁻¹' S)) (hmiss : γ a ∉ S) :
    HasAnalyticArcWithinAt S (γ a) := by
  let plus (t : ℝ) := γ (a + t)
  let minus (t : ℝ) := γ (a - t)
  have hplus : AnalyticAt ℝ plus 0 :=
    hγ.fun_comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero a)
  have hminus : AnalyticAt ℝ minus 0 :=
    hγ.fun_comp_of_eq (analyticAt_const.sub analyticAt_id) (sub_zero a)
  have hplus₀ : plus 0 = γ a := by simp [plus]
  have hminus₀ : minus 0 = γ a := by simp [minus]
  rcases eventuallyConst_pred.mp (hS.eventuallyConst_mem_analyticAt hplus) with hplusS | hplusS
  · exact HasAnalyticArcWithinAt.of_analyticAt_eventually_mem hplus hplus₀ hplusS
  rcases eventuallyConst_pred.mp (hS.eventuallyConst_mem_analyticAt hminus) with hminusS | hminusS
  · exact HasAnalyticArcWithinAt.of_analyticAt_eventually_mem hminus hminus₀ hminusS
  exfalso
  obtain ⟨r, hr, hrout⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hplusS
  obtain ⟨s, hs, hsout⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hminusS
  obtain ⟨t, htS, ht⟩ := Metric.mem_closure_iff.mp hcl (min r s) (lt_min hr hs)
  have ht' : |t - a| < min r s := by simpa only [Real.dist_eq, abs_sub_comm] using ht
  rcases lt_trichotomy t a with hlt | heq | hgt
  · have hbound : a - t ≤ s := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at ht'
      exact ht'.le.trans (min_le_right _ _)
    have hout := hsout ⟨sub_pos.mpr hlt, hbound⟩
    change γ (a - (a - t)) ∉ S at hout
    rw [sub_sub_cancel] at hout
    exact hout htS
  · exact hmiss (heq ▸ htS)
  · have hbound : t - a ≤ r := by
      rw [abs_of_pos (sub_pos.mpr hgt)] at ht'
      exact ht'.le.trans (min_le_left _ _)
    have hout := hrout ⟨sub_pos.mpr hgt, hbound⟩
    change γ (a + (t - a)) ∉ S at hout
    rw [show a + (t - a) = t by abel] at hout
    exact hout htS

/-- A punctured analytic image of a semianalytic set covered by finitely
many compact analytic curves admits analytic curve selection. The selected
arc avoids the image base point for all positive parameters. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_image_of_finite_analytic_curves
    {ι : Type*} [Finite ι] {A : Set E} (hA : IsSemianalytic A) {π : E → F}
    (hπ : AnalyticOnNhd ℝ π univ) {x : F} (hx : x ∈ closure (π '' A)) (hmiss : x ∉ π '' A)
    {K : ι → Set ℝ} {γ : ι → ℝ → E} (hK : ∀ i, IsCompact (K i))
    (hγ : ∀ i, AnalyticOnNhd ℝ (γ i) (K i)) (hcover : A ⊆ ⋃ i, γ i '' K i) :
    HasAnalyticArcWithinAt (π '' A \ {x}) x := by
  let B (i : ι) := K i ∩ (γ i) ⁻¹' A
  let β (i : ι) := π ∘ γ i
  have hImage : π '' A = ⋃ i, β i '' B i := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp (hcover hz)
      exact mem_iUnion.mpr ⟨i, t, ⟨ht, hz⟩, rfl⟩
    · intro hy
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hy
      exact ⟨γ i t, ht.2, rfl⟩
  rw [hImage, closure_iUnion_of_finite] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have hBK : closure (B i) ⊆ K i := closure_minimal inter_subset_left (hK i).isClosed
  have hBc : IsCompact (closure (B i)) := (hK i).of_isClosed_subset isClosed_closure hBK
  have hβ : ContinuousOn (β i) (closure (B i)) :=
    (hπ.comp (hγ i) (mapsTo_univ _ _)).continuousOn.mono hBK
  obtain ⟨t, ht, he⟩ := closure_minimal (image_mono subset_closure)
    (hBc.image_of_continuousOn hβ).isClosed hi
  have hmiss' : γ i t ∉ A := fun htA ↦ hmiss ⟨γ i t, htA, he⟩
  have hArc := hA.hasAnalyticArcWithinAt_of_closure_preimage (hγ i t (hBK ht))
    (closure_mono inter_subset_right ht) hmiss'
  have hmaps : MapsTo π A (π '' A \ {x}) := fun y hy ↦
    ⟨⟨y, hy, rfl⟩, fun h ↦ hmiss ⟨y, hy, mem_singleton_iff.mp h⟩⟩
  have hArc' := hArc.mapsTo hπ hmaps
  change π (γ i t) = x at he
  rwa [he] at hArc'

/-- A subanalytic germ with a semianalytic projection witness covered by
finitely many compact analytic curves admits a puncture-preserving analytic
arc. The auxiliary space can have any dimension. -/
theorem hasAnalyticArcWithinAt_of_finite_curve_witness [CompleteSpace F]
    {ι : Type*} [Finite ι] {S U : Set F} {x : F} (hU : U ∈ 𝓝 x)
    (hx : x ∈ closure S) (hmiss : x ∉ S) {A : Set (F × E)}
    (hA : IsSemianalytic A) (hProj : Prod.fst '' A = S ∩ U)
    {K : ι → Set ℝ} {γ : ι → ℝ → F × E} (hK : ∀ i, IsCompact (K i))
    (hγ : ∀ i, AnalyticOnNhd ℝ (γ i) (K i)) (hcover : A ⊆ ⋃ i, γ i '' K i) :
    HasAnalyticArcWithinAt (S \ {x}) x := by
  have hcl : x ∈ closure (Prod.fst '' A) := by
    rw [hProj, mem_closure_iff_nhdsWithin_neBot,
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hU)]
    exact mem_closure_iff_nhdsWithin_neBot.mp hx
  have hmiss' : x ∉ Prod.fst '' A := fun hxA ↦ hmiss (hProj ▸ hxA).1
  have hArc := hA.hasAnalyticArcWithinAt_image_of_finite_analytic_curves analyticOnNhd_fst
    hcl hmiss' hK hγ hcover
  exact hArc.mapsTo analyticOnNhd_id fun _ hy ↦ ⟨(hProj ▸ hy.1).1, hy.2⟩

end RealAnalyticGeometry
