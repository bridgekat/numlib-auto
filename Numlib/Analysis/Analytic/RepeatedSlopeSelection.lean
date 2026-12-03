/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.AnalyticSlopeBlowup

/-!
# Translated and repeated slope selection

The ordinary analytic tangent criterion can be applied at a translated
point, in a bounded planar projection witness, or after an earlier blow-up.
-/

open Filter Set Topology

namespace RealAnalyticGeometry

/-- The simple-tangent criterion at an arbitrary plane point, using
Taylor coefficients centered at that point. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_analytic_simple_tangents_at
    {S : Set (ℝ × ℝ)} (hS : IsSemianalytic S) {a : ℝ × ℝ}
    (hcl : a ∈ closure S) (hmiss : a ∉ S)
    {f : ℝ × ℝ → ℝ} {p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ} {m : ℕ}
    (hf : HasFPowerSeriesAt f p a) (horder : ∀ n < m, ∀ x : ℝ × ℝ, p n (fun _ ↦ x) = 0)
    (hzero : ∀ᶠ y in 𝓝[S] a, f y = 0)
    (hsimple : ∀ (vertical : Bool) (s : ℝ), |s| ≤ 1 → planeAnalyticTangent p m vertical s = 0 →
      deriv (planeAnalyticTangent p m vertical) s ≠ 0) : HasAnalyticArcWithinAt S a := by
  let e := Homeomorph.addRight a
  let T := e ⁻¹' S
  have he : AnalyticOnNhd ℝ e univ := analyticOnNhd_id.add analyticOnNhd_const
  have hT := hS.preimage he
  have hbase : e (0, 0) = a := by change (0 : ℝ × ℝ) + a = a; exact zero_add _
  have hclT : (0, 0) ∈ closure T := by
    rw [← e.preimage_closure]
    change e (0, 0) ∈ closure S
    rwa [hbase]
  have hmissT : (0, 0) ∉ T := by
    change e (0, 0) ∉ S
    rwa [hbase]
  have hE : Tendsto e (𝓝[T] (0, 0)) (𝓝[S] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, self_mem_nhdsWithin⟩
    have h := e.continuous.continuousAt (x := ((0, 0) : ℝ × ℝ))
    rw [← hbase]
    exact h.tendsto.mono_left nhdsWithin_le_nhds
  have hfT : HasFPowerSeriesAt (fun z ↦ f (e z)) p (0, 0) := by
    change HasFPowerSeriesAt (fun z ↦ f (z + a)) p (0 : ℝ × ℝ)
    simpa only [sub_neg_eq_add, add_neg_cancel] using hf.comp_sub (-a)
  have hArc := hT.hasAnalyticArcWithinAt_of_analytic_simple_tangents hclT hmissT hfT horder
    (hE.eventually hzero) hsimple
  rw [← hbase]
  exact hArc.mapsTo he (fun _ h ↦ h)

/-- A punctured finite union of images of bounded semianalytic plane
pieces admits an analytic arc when each possible accumulating lift lies
on an analytic equation with simple tangent roots. This applies to the
projection of a witness given by finitely many such planar pieces. -/
theorem hasAnalyticArcWithinAt_of_finite_planar_simple_tangent_images
    {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Finite ι]
    {B : ι → Set (ℝ × ℝ)} {φ : ι → (ℝ × ℝ) → F} {S : Set F} {x : F}
    (hB : ∀ i, IsSemianalytic (B i)) (hBc : ∀ i, IsCompact (closure (B i)))
    (hφ : ∀ i, AnalyticOnNhd ℝ (φ i) univ) (hcover : S = ⋃ i, φ i '' B i)
    (hcl : x ∈ closure S) (hmiss : x ∉ S)
    (hcurve : ∀ i a, a ∈ closure (B i) → φ i a = x →
      ∃ (f : ℝ × ℝ → ℝ) (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ) (m : ℕ),
        HasFPowerSeriesAt f p a ∧
        (∀ n < m, ∀ y : ℝ × ℝ, p n (fun _ ↦ y) = 0) ∧
        (∀ᶠ y in 𝓝[B i] a, f y = 0) ∧
        ∀ (vertical : Bool) (s : ℝ), |s| ≤ 1 → planeAnalyticTangent p m vertical s = 0 →
          deriv (planeAnalyticTangent p m vertical) s ≠ 0) :
    HasAnalyticArcWithinAt (S \ {x}) x := by
  rw [hcover, closure_iUnion_of_finite] at hcl
  obtain ⟨i, hi⟩ := mem_iUnion.mp hcl
  have hclosed : IsClosed (φ i '' closure (B i)) :=
    ((hBc i).image (hφ i).continuous).isClosed
  obtain ⟨a, ha, he⟩ := closure_minimal (image_mono subset_closure) hclosed hi
  have hmem (b : ℝ × ℝ) (hb : b ∈ B i) : φ i b ∈ S :=
    hcover.symm ▸ mem_iUnion.mpr ⟨i, b, hb, rfl⟩
  have hmiss' : a ∉ B i := fun ha' ↦ hmiss (he ▸ hmem a ha')
  obtain ⟨f, p, m, hf, horder, hzero, hsimple⟩ := hcurve i a ha he
  have hArc := (hB i).hasAnalyticArcWithinAt_of_analytic_simple_tangents_at
    ha hmiss' hf horder hzero hsimple
  have hmaps : MapsTo (φ i) (B i) (S \ {x}) := fun y hy ↦
    ⟨hmem y hy, fun he' ↦ hmiss (mem_singleton_iff.mp he' ▸ hmem y hy)⟩
  have hArc' := hArc.mapsTo (hφ i) hmaps
  rwa [he] at hArc'

/-- When the first factored slope lift has ordinary analytic tangents at a
lifted accumulation point, one more slope-selection step gives an arc in
the original punctured germ. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_two_slope_steps {S : Set (ℝ × ℝ)}
    (hS : IsSemianalytic S) {s : ℝ} (hcl : (0, s) ∈ closure (planeSlopeLift S))
    {f H : ℝ × ℝ → ℝ} (hzero : ∀ᶠ y in 𝓝[S] ((0, 0) : ℝ × ℝ), f y = 0)
    (m : ℕ) (hfactor : ∀ᶠ z in 𝓝 ((0, s) : ℝ × ℝ),
      f (planeSlopeBlowup z) = z.1 ^ m * H z)
    {p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ} {n : ℕ}
    (hH : HasFPowerSeriesAt H p (0, s)) (horder : ∀ i < n, ∀ y : ℝ × ℝ, p i (fun _ ↦ y) = 0)
    (hsimple : ∀ (vertical : Bool) (t : ℝ), |t| ≤ 1 → planeAnalyticTangent p n vertical t = 0 →
      deriv (planeAnalyticTangent p n vertical) t ≠ 0) :
    HasAnalyticArcWithinAt (S ∩ {z : ℝ × ℝ | z.1 ≠ 0}) (0, 0) := by
  let T := planeSlopeLift S
  have hb : planeSlopeBlowup (0, s) = (0, 0) := by simp [planeSlopeBlowup]
  have hπ : AnalyticOnNhd ℝ planeSlopeBlowup univ :=
    analyticOnNhd_fst.prod (analyticOnNhd_fst.mul analyticOnNhd_snd)
  have hmem : ∀ᶠ z in 𝓝[T] (0, s), z ∈ T := self_mem_nhdsWithin
  have hmap : Tendsto planeSlopeBlowup (𝓝[T] (0, s)) (𝓝[S] (0, 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hmem.mono fun _ hz ↦ hz.1⟩
    rw [← hb]
    exact (hπ _ (mem_univ _)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hHnear : ∀ᶠ z in 𝓝[T] (0, s), H z = 0 := by
    filter_upwards [hmap.eventually hzero, hfactor.filter_mono nhdsWithin_le_nhds, hmem]
      with z hz hf ht
    exact (mul_eq_zero.mp (hf.symm.trans hz)).resolve_left (pow_ne_zero m ht.2)
  have hnot : (0, s) ∉ T := fun hz ↦ hz.2 rfl
  have hArc := hS.slopeLift.hasAnalyticArcWithinAt_of_analytic_simple_tangents_at
    hcl hnot hH horder hHnear hsimple
  rw [← hb]
  exact hArc.mapsTo hπ (fun _ hz ↦ ⟨hz.1, hz.2⟩)

end RealAnalyticGeometry
