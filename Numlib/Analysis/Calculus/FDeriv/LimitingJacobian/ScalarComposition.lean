/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Scalar

/-!
# The scalar Clarke chain rule for a locally Lipschitz composition
-/

open Filter Metric NormedSpace Optimization Set
open scoped NNReal RealInnerProductSpace Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {G : E → F} {g : F → ℝ} {a : E} {U : Set E} {V : Set F} {K L : NNReal}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem clarkeDerivative_le_linear_image_direction
    {x : E} {A : E →L[ℝ] F} {B : E →L[ℝ] ℝ}
    (hA : HasFDerivAt G A x) (hB : HasFDerivAt (g ∘ G) B x)
    (hV : V ∈ 𝓝 (G x)) (hg : LipschitzOnWith L g V) (d : E) :
    B d ≤ clarkeDerivative g (G x) (A d) := by
  let l := 𝓝[>] (0 : ℝ)
  have hpos : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
  let X (t : ℝ) := G (x + t • d)
  let Y (t : ℝ) := G x + t • A d
  have hX : Tendsto X l (𝓝 (G x)) := by
    have hc : Continuous (fun t : ℝ => x + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ht : Tendsto (fun t : ℝ => x + t • d) l (𝓝 x) := by
      simpa only [zero_smul, add_zero] using (hc.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact hA.continuousAt.tendsto.comp ht
  have hY : Tendsto Y l (𝓝 (G x)) := by
    have hc : Continuous Y := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [Y, zero_smul, add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ => ‖rightLineSlope G x t d - A d‖) l (𝓝 0) := by
    have h := hasRightLineDerivAt_iff_tendsto.mp (hA.hasRightLineDerivAt d)
    simpa only [sub_self, norm_zero] using (h.sub (tendsto_const_nhds (x := A d))).norm
  have hQ : Tendsto (fun t : ℝ => (g (X t) - g (G x)) / t) l (𝓝 (B d)) := by
    simpa only [rightLineSlope, smul_eq_mul, ← div_eq_inv_mul, Function.comp_apply, X] using
      hasRightLineDerivAt_iff_tendsto.mp (hB.hasRightLineDerivAt d)
  have hdist : Tendsto (fun t : ℝ => dist ((g (X t) - g (G x)) / t)
      ((g (Y t) - g (G x)) / t)) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
      (by simpa only [mul_zero] using hlim.const_mul (L : ℝ))
    filter_upwards [hX.eventually hV, hY.eventually hV, hpos] with t hx hy ht
    have h := hg.norm_sub_le hx hy
    rw [Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos ht]
    have he : rightLineSlope G x t d - A d = t⁻¹ • (X t - Y t) := by
      dsimp only [X, Y]
      simp only [rightLineSlope, sub_add_eq_sub_sub, smul_sub, inv_smul_smul₀ ht.ne']
    rw [he, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, ← div_eq_inv_mul,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using h) ht.le
  have hYQ := hQ.congr_dist hdist
  by_contra! hn
  obtain ⟨c, hc, hc'⟩ := exists_between hn
  exact hc.not_ge (le_clarkeDerivative_of_eventually_base_quotient_ge hV hg
    ((hYQ.eventually (lt_mem_nhds hc')).mono fun _ ht => ht.le))

/-- The convex set of pullbacks of scalar Clarke Jacobians through the
vector Clarke Jacobians of an inner map. -/
noncomputable def clarkeCompositionPullbacks (g : F → ℝ) (G : E → F) (x : E) :
    Set (E →L[ℝ] ℝ) :=
  convexHull ℝ ((fun p : (F →L[ℝ] ℝ) × (E →L[ℝ] F) => p.1.comp p.2) ''
    (clarkeJacobianWithin g univ (G x) ×ˢ clarkeJacobianWithin G univ x))

set_option maxHeartbeats 1200000 in
-- A separating functional on the domain dual is evaluation in one direction.
/-- The Clarke Jacobian of a scalar Lipschitz composition is contained in
the convex hull of the pullbacks through the individual Clarke Jacobians. -/
theorem clarkeJacobianWithin_comp_subset
    (hU : U ∈ 𝓝 a) (hG : LipschitzOnWith K G U)
    (hV : V ∈ 𝓝 (G a)) (hg : LipschitzOnWith L g V) :
    clarkeJacobianWithin (g ∘ G) univ a ⊆ clarkeCompositionPullbacks g G a := by
  let J := clarkeJacobianWithin G univ
  let H := clarkeJacobianWithin g univ
  let P (p : (F →L[ℝ] ℝ) × (E →L[ℝ] F)) := p.1.comp p.2
  let C := clarkeCompositionPullbacks g G a
  have hCG : IsCompact (J a) :=
    isCompact_clarkeJacobianWithin_of_lipschitzOnWith hU hG
  have hCg : IsCompact (H (G a)) :=
    isCompact_clarkeJacobianWithin_of_lipschitzOnWith hV hg
  have hP : Continuous P := continuous_fst.clm_comp continuous_snd
  have hC : IsCompact C := ((hCg.prod hCG).image hP).convexHull
  have hCv : Convex ℝ C := convex_convexHull ℝ _
  let V₀ := U ∩ G ⁻¹' V
  have hGct := hG.continuousOn.continuousAt hU
  have hV₀ : V₀ ∈ 𝓝 a := inter_mem hU (hGct.eventually hV)
  have hG₀ : LipschitzOnWith K G V₀ := hG.mono inter_subset_left
  have hgc : LipschitzOnWith (L * K) (g ∘ G) V₀ := hg.comp hG₀ (fun _ hy => hy.2)
  intro B hB
  by_contra hn
  obtain ⟨D, c, hD, hsep⟩ := geometric_hahn_banach_closed_point hCv hC.isClosed hn
  obtain ⟨d, hdD⟩ := surjective_inclusionInDoubleDual (𝕜 := ℝ) (V := E) D
  have hEval (A : E →L[ℝ] ℝ) : A d = D A :=
    congrArg (fun T : (E →L[ℝ] ℝ) →L[ℝ] ℝ => T A) hdD
  let S := {p : (F →L[ℝ] ℝ) × (E →L[ℝ] F) | P p d < c}
  have hS : IsOpen S :=
    isOpen_lt ((ContinuousLinearMap.apply ℝ ℝ d).continuous.comp hP) continuous_const
  have hsub : H (G a) ×ˢ J a ⊆ S := by
    intro p hp
    change P p d < c
    rw [hEval]
    exact hD (P p) (subset_convexHull ℝ _ (mem_image_of_mem P hp))
  obtain ⟨Vg, VG, hVg, hVG, hH, hJ, hv⟩ := generalized_tube_lemma hCg hCG hS hsub
  have hnearG := (upperHemicontinuousAt_iff.mp
    (upperHemicontinuousAt_clarkeJacobianWithin_of_lipschitzOnWith (U := univ) hU hG))
    VG (hVG.mem_nhdsSet.mpr hJ)
  have hnearg := hGct.eventually ((upperHemicontinuousAt_iff.mp
    (upperHemicontinuousAt_clarkeJacobianWithin_of_lipschitzOnWith (U := univ) hV hg))
    Vg (hVg.mem_nhdsSet.mpr hH))
  obtain ⟨W, hWV, hWo, haW⟩ := _root_.mem_nhds_iff.mp hV
  let Q (y : E) := (G y, g (G y))
  let L₂ := ContinuousLinearMap.snd ℝ F ℝ
  let L₁ := ContinuousLinearMap.fst ℝ F ℝ
  have hLipQ : LipschitzOnWith (max K (L * K)) Q V₀ := hG₀.prodMk hgc
  have hfderiv : ∀ᶠ y in 𝓝 a, DifferentiableAt ℝ Q y → L₂ (fderiv ℝ Q y d) ≤ c := by
    filter_upwards [hnearG, hnearg, hGct.eventually (hWo.mem_nhds haW)] with y hyG hyg hyW hy
    have hyV : V ∈ 𝓝 (G y) := mem_of_superset (hWo.mem_nhds hyW) hWV
    let Ay := L₁.comp (fderiv ℝ Q y)
    let By := L₂.comp (fderiv ℝ Q y)
    have hAy : HasFDerivAt G Ay y := L₁.hasFDerivAt.comp y hy.hasFDerivAt
    have hBy : HasFDerivAt (g ∘ G) By y := L₂.hasFDerivAt.comp y hy.hasFDerivAt
    have hAyJ : Ay ∈ J y :=
      limitingJacobianWithin_subset_clarkeJacobianWithin
        ⟨fun _ => y, fun _ => ⟨mem_univ _, hAy.differentiableAt⟩, tendsto_const_nhds,
          by
            change Tendsto (fun _ : ℕ => fderiv ℝ G y) atTop (𝓝 Ay)
            rw [hAy.fderiv]
            exact tendsto_const_nhds⟩
    obtain ⟨ζ, hζ, heq⟩ := exists_clarkeSubgradient_support hyV hg (Ay d)
    let Bζ := InnerProductSpace.toDual ℝ F ζ
    have hζH : Bζ ∈ H (G y) := by
      change Bζ ∈ clarkeJacobianWithin g univ (G y)
      rw [clarkeJacobianWithin_eq_toDual_image_clarkeSubgradient
        isOpen_univ (mem_univ _) hyV hg]
      exact mem_image_of_mem _ hζ
    have hζc : Bζ (Ay d) < c := by
      change P (Bζ, Ay) d < c
      exact hv ⟨subset_of_mem_nhdsSet hyg hζH, subset_of_mem_nhdsSet hyG hAyJ⟩
    change Bζ (Ay d) = clarkeDerivative g (G y) (Ay d) at heq
    have hζc' : clarkeDerivative g (G y) (Ay d) ≤ c := heq ▸ hζc.le
    exact (clarkeDerivative_le_linear_image_direction hAy hBy hyV hg d).trans hζc'
  have hbd : clarkeDerivative (g ∘ G) a d ≤ c := by
    change clarkeDerivative (L₂ ∘ Q) a d ≤ c
    exact clarkeDerivative_linear_comp_le_of_eventually_fderiv_apply_le L₂ hV₀ hLipQ hfderiv
  have hBc := (mem_clarkeJacobianWithin_iff_forall_le_clarkeDerivative
    isOpen_univ (mem_univ _) hV₀ hgc).mp hB d
  rw [← hEval] at hsep
  exact hsep.not_ge (hBc.trans hbd)
