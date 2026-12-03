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

/-- A scalar upper bound on the nearby classical derivatives applied to a
fixed direction also bounds the corresponding Bouligand derivative. -/
theorem le_of_eventually_fderiv_apply_le {L : F →L[ℝ] ℝ} {c : ℝ}
    (hB : BouligandDifferentiableAt f a)
    (hb : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x → L (fderiv ℝ f x d) ≤ c) :
    L (bouligandDerivative f a d) ≤ c := by
  let D := bouligandDerivative f a
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let μ := (Basis.ofVectorSpace ℝ E).addHaar
  obtain ⟨K, U, hU, hLip⟩ := hB.hasBouligandDerivativeAt.1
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
  have hFrequent : ∃ᶠ z in 𝓝 a, ∀ᵐ t : ℝ, z + t • d ∈ W →
      DifferentiableAt ℝ f (z + t • d) :=
    frequently_nhds_iff.mpr fun V haV hV ↦ by
      obtain ⟨z, hzd, hzV⟩ := hDense.exists_mem_open hV ⟨a, haV⟩
      exact ⟨z, hzV, hzd⟩
  let R := r / (2 * (‖d‖ + 1))
  have hR : 0 < R := div_pos hr (by positivity)
  have hslope :
      Tendsto (fun t ↦ L (rightLineSlope f a t d)) (𝓝[>] 0) (𝓝 (L (D d))) :=
    L.continuous.continuousAt.tendsto.comp
      (hasRightLineDerivAt_iff_tendsto.mp (hB.hasBouligandDerivativeAt.2 d))
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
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
  have hCt : ContinuousAt (fun z : E ↦ f (z + t • d)) a := by
    have hct : ContinuousAt (fun z : E ↦ z + t • d) a := by fun_prop
    have hit : a + t • d ∈ W := hpathW a (mem_ball_self (half_pos hr)) t
      ⟨ht.1.le, le_rfl⟩
    have hcf : ContinuousAt f (a + t • d) :=
      hKW.continuousOn.continuousAt (hW.mem_nhds hit)
    exact ContinuousAt.comp (f := fun z : E ↦ z + t • d) (g := f) hcf hct
  have hca : ContinuousAt f a := hLip.continuousOn.continuousAt hU
  have hleft : Tendsto (fun z ↦ L (f (z + t • d)) - L (f z)) (𝓝 a)
      (𝓝 (L (f (a + t • d)) - L (f a))) :=
    ((L.continuous.continuousAt.comp hCt).sub (L.continuous.continuousAt.comp hca)).tendsto
  have hseg : L (f (a + t • d)) - L (f a) ≤ c * t := by
    apply le_of_tendsto_of_frequently hleft
    exact (hFrequent.and_eventually (ball_mem_nhds a (half_pos hr))).mono
      fun z hz ↦ hLine z hz.2 hz.1
  rw [rightLineSlope, map_smul, map_sub, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ ht.1]
  exact hseg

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
