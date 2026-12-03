/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Compactness

/-!
# Limiting Jacobians and directional derivatives

An upper bound on the projected derivative over nearby differentiability
points bounds the directional derivative at the base point. Almost every
parallel line is suitable for integrating the projected derivative.
-/

open Filter MeasureTheory Metric Module Set Topology
open scoped NNReal Interval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {f : E → F} {a : E} {d : E}

omit [FiniteDimensional ℝ E] in
private theorem ae_parallel_good [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] [SigmaFinite μ]
    {P : E → Prop} (hP : ∀ᵐ x ∂μ, P x) (d : E) :
    ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, P (x + t • d) := by
  obtain ⟨S, hsub, hSM, hS⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hGood : ∀ᵐ x ∂μ, x ∈ Sᶜ := compl_mem_ae_iff.mpr hS
  have hshift : Continuous (fun p : E × ℝ ↦ p.1 + p.2 • d) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have hMeas : MeasurableSet {p : E × ℝ | p.1 + p.2 • d ∈ Sᶜ} :=
    hSM.compl.preimage hshift.measurable
  have hSwap : ∀ᵐ t : ℝ, ∀ᵐ x ∂μ, x + t • d ∈ Sᶜ :=
    Eventually.of_forall fun t ↦
      (measurePreserving_add_right μ (t • d)).quasiMeasurePreserving.ae hGood
  refine ((Measure.ae_ae_comm (μ := μ) (ν := volume) hMeas).mpr hSwap).mono fun x hx ↦ ?_
  exact hx.mono fun t ht ↦ not_not.mp (fun hn ↦ ht (hsub hn))

/-- An upper bound on the projected classical derivative near a point bounds
all sufficiently short projected secants at nearby base points. -/
theorem exists_uniform_rightLineSlope_le_of_eventually_fderiv_apply_le
    {L : F →L[ℝ] ℝ} {c : ℝ} {K : NNReal} {U : Set E}
    (hU : U ∈ 𝓝 a) (hLip : LipschitzOnWith K f U)
    (hb : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x → L (fderiv ℝ f x d) ≤ c) :
    ∃ ρ > (0 : ℝ), ∀ z ∈ ball a ρ, ∀ t ∈ Ioo (0 : ℝ) ρ, L (rightLineSlope f z t d) ≤ c := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let μ := (Basis.ofVectorSpace ℝ E).addHaar
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hb.and hU)
  let W := ball a r
  have hW : IsOpen W := isOpen_ball
  have hKW : LipschitzOnWith K f W := hLip.mono fun x hx ↦ (hball x hx).2
  have hDiff : ∀ᵐ x ∂μ, x ∈ W → DifferentiableAt ℝ f x := by
    filter_upwards [hKW.ae_differentiableWithinAt_of_mem (μ := μ)] with x hx hxW
    exact (hx hxW).differentiableAt (hW.mem_nhds hxW)
  have hGood := ae_parallel_good μ hDiff d
  have hDense : Dense {z : E | ∀ᵐ t : ℝ, z + t • d ∈ W → DifferentiableAt ℝ f (z + t • d)} :=
    Measure.dense_of_ae hGood
  have hFrequent (z : E) : ∃ᶠ w in 𝓝 z, ∀ᵐ t : ℝ, w + t • d ∈ W →
      DifferentiableAt ℝ f (w + t • d) :=
    frequently_nhds_iff.mpr fun V hzV hV ↦ by
      obtain ⟨w, hwd, hwV⟩ := hDense.exists_mem_open hV ⟨z, hzV⟩
      exact ⟨w, hwV, hwd⟩
  let R := r / (2 * (‖d‖ + 1))
  have hR : 0 < R := div_pos hr (by positivity)
  refine ⟨min (r / 2) R, lt_min (half_pos hr) hR, fun z hz t ht => ?_⟩
  have hz' := ball_subset_ball (min_le_left _ _) hz
  have ht : t ∈ Ioo (0 : ℝ) R := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have htd : t * ‖d‖ < r / 2 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2 * (‖d‖ + 1))).mp ht.2
    nlinarith only [hh, ht.1]
  have hpathW (z : E) (hz : z ∈ ball a (r / 2)) (s : ℝ) (hs : s ∈ Icc 0 t) :
      z + s • d ∈ W := by
    have hz' : ‖z - a‖ < r / 2 := by simpa only [mem_ball, dist_eq_norm] using hz
    have hmove := norm_add_le (z - a) (s • d)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at hmove
    have hsd := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg d)
    have he : z + s • d - a = (z - a) + s • d := by abel
    change dist (z + s • d) a < r
    rw [dist_eq_norm, he]
    linarith only [hmove, hsd, htd, hz']
  have hLine (z : E) (hz : z ∈ ball a (r / 2))
      (hzd : ∀ᵐ s : ℝ, z + s • d ∈ W → DifferentiableAt ℝ f (z + s • d)) :
      L (f (z + t • d)) - L (f z) ≤ c * t := by
    let path (s : ℝ) := z + s • d
    let q := (L ∘ f) ∘ path
    have hPathLip : LipschitzWith ‖d‖₊ path := by
      refine LipschitzWith.of_dist_le_mul fun s u ↦ ?_
      change dist (z + s • d) (z + u • d) ≤ _
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul]
      rw [dist_eq_norm, mul_comm]
      rfl
    have hpath : MapsTo path (Icc 0 t) W := fun s hs ↦ hpathW z hz s hs
    have hq : LipschitzOnWith (‖L‖₊ * (K * ‖d‖₊)) q (uIcc 0 t) := by
      rw [uIcc_of_le ht.1.le]
      exact L.lipschitzWith.comp_lipschitzOnWith (hKW.comp hPathLip.lipschitzOnWith hpath)
    have hqA := hq.absolutelyContinuousOnInterval
    have hInt : (∫ s in (0 : ℝ)..t, deriv q s) ≤ ∫ _ in (0 : ℝ)..t, c := by
      apply intervalIntegral.integral_mono_ae_restrict ht.1.le hqA.intervalIntegrable_deriv
        intervalIntegrable_const
      change ∀ᵐ s ∂volume.restrict (Icc 0 t), deriv q s ≤ c
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hzd] with s hs hsI
      have hdiff := hs (hpath hsI)
      have hd := hdiff.hasFDerivAt
      have hp : HasDerivAt path d s := by
        simpa only [path, id_eq, one_smul] using
          ((hasDerivAt_id s).smul_const d).const_add z
      have hline := (L.hasFDerivAt.comp (path s) hd).comp_hasDerivAt s hp
      rw [hline.deriv]
      exact (hball (path s) (hpath hsI)).1 hdiff
    rw [hqA.integral_deriv_eq_sub, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_comm] at hInt
    simpa only [q, path, Function.comp_apply, zero_smul, add_zero] using hInt
  have hCt : ContinuousAt (fun w : E ↦ f (w + t • d)) z := by
    have hct : ContinuousAt (fun w : E ↦ w + t • d) z := by fun_prop
    have hit : z + t • d ∈ W := hpathW z hz' t ⟨ht.1.le, le_rfl⟩
    have hcf : ContinuousAt f (z + t • d) :=
      hKW.continuousOn.continuousAt (hW.mem_nhds hit)
    exact ContinuousAt.comp (f := fun w : E ↦ w + t • d) (g := f) hcf hct
  have hzW : z ∈ W := by
    simpa only [zero_smul, add_zero] using hpathW z hz' 0 ⟨le_rfl, ht.1.le⟩
  have hcz : ContinuousAt f z := hKW.continuousOn.continuousAt (hW.mem_nhds hzW)
  have hleft : Tendsto (fun w ↦ L (f (w + t • d)) - L (f w)) (𝓝 z)
      (𝓝 (L (f (z + t • d)) - L (f z))) :=
    ((L.continuous.continuousAt.comp hCt).sub (L.continuous.continuousAt.comp hcz)).tendsto
  have hseg : L (f (z + t • d)) - L (f z) ≤ c * t := by
    apply le_of_tendsto_of_frequently hleft
    exact ((hFrequent z).and_eventually (isOpen_ball.mem_nhds hz')).mono
      fun w hw ↦ hLine w hw.2 hw.1
  rw [rightLineSlope, map_smul, map_sub, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ ht.1]
  exact hseg

/-- A scalar upper bound on the nearby classical derivatives applied to a
fixed direction also bounds the corresponding Bouligand derivative. -/
theorem le_of_eventually_fderiv_apply_le {L : F →L[ℝ] ℝ} {c : ℝ}
    (hB : BouligandDifferentiableAt f a)
    (hb : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x → L (fderiv ℝ f x d) ≤ c) :
    L (bouligandDerivative f a d) ≤ c := by
  obtain ⟨K, U, hU, hLip⟩ := hB.hasBouligandDerivativeAt.1
  obtain ⟨ρ, hρ, hbound⟩ :=
    exists_uniform_rightLineSlope_le_of_eventually_fderiv_apply_le hU hLip hb
  have hslope :
      Tendsto (fun t ↦ L (rightLineSlope f a t d)) (𝓝[>] 0)
        (𝓝 (L (bouligandDerivative f a d))) :=
    L.continuous.continuousAt.tendsto.comp
      (hasRightLineDerivAt_iff_tendsto.mp (hB.hasBouligandDerivativeAt.2 d))
  refine le_of_tendsto hslope ?_
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 ρ := Ioo_mem_nhdsGT hρ
  filter_upwards [ht] with t ht
  exact hbound a (mem_ball_self hρ) t ht

/-- A Bouligand directional derivative belongs to the closed convex hull of
the limiting Jacobians applied to that direction. -/
theorem bouligandDerivative_mem_closure_convexHull_limitingJacobian_apply {U : Set E}
    (hU : IsOpen U) (ha : a ∈ U) (hB : BouligandDifferentiableAt f a) (d : E) :
    bouligandDerivative f a d ∈
      closure (convexHull ℝ ((fun A : E →L[ℝ] F ↦ A d) '' limitingJacobianWithin f U a)) := by
  let S := closure (convexHull ℝ ((fun A : E →L[ℝ] F ↦ A d) '' limitingJacobianWithin f U a))
  by_contra hn
  obtain ⟨L, c, hL, hcontra⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _).closure (isClosed_closure : IsClosed S) hn
  obtain ⟨K, W, hW, hKW⟩ := hB.hasBouligandDerivativeAt.1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hW
  let V := {A : E →L[ℝ] F | L (A d) < c}
  have hVo : IsOpen V :=
    isOpen_lt (L.continuous.comp (ContinuousLinearMap.apply ℝ F d).continuous) continuous_const
  have hsub : limitingJacobianWithin f U a ⊆ V := by
    intro A hA
    exact hL (A d) (subset_closure (subset_convexHull ℝ _ ⟨A, hA, rfl⟩))
  have hnV := limitingJacobianWithin_eventually_subset_of_isOpen isOpen_ball (mem_ball_self hr)
    (hKW.mono hball) hVo hsub
  have hb : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x → L (fderiv ℝ f x d) ≤ c := by
    filter_upwards [hnV, show U ∈ 𝓝 a from hU.mem_nhds ha] with x hxV hx hdiff
    have hJ : fderiv ℝ f x ∈ limitingJacobianWithin f U x :=
      ⟨fun _ ↦ x, fun _ ↦ ⟨hx, hdiff⟩, tendsto_const_nhds, tendsto_const_nhds⟩
    exact (show L (fderiv ℝ f x d) < c from hxV hJ).le
  exact hcontra.not_ge (le_of_eventually_fderiv_apply_le hB hb)
