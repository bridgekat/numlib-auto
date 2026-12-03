/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Semismooth.DirectionalHessianCoercivity
import Numlib.Analysis.Convex.Polyhedral.Tangent
import Numlib.Analysis.Variational.Inequality.CriticalCone

/-!
# Constrained quadratic growth from directional Hessians
-/

open Asymptotics ConvexAnalysis Filter Metric Set
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {a : E} {X : Set E}

local notation "Hessian" => E →L[ℝ] (E →L[ℝ] ℝ)

omit [FiniteDimensional ℝ E] in
/-- Every directional generalized Hessian agrees with the Bouligand
derivative of the first derivative on its direction of approach. -/
theorem IsSemismoothDifferentiableAt.apply_directionalGeneralizedHessian
    (h : IsSemismoothDifferentiableAt f a) {U : Set E} {d : E} {A : Hessian}
    (hA : A ∈ directionalGeneralizedHessianWithin f U a d) :
    A d = bouligandDerivative (fderiv ℝ f) a d := by
  obtain ⟨_, x, Aₖ, hxa, hx, hd, hmem, hAlim⟩ := hA
  let J := fderiv ℝ f
  let B := bouligandDerivative J a
  let e (k : ℕ) := x k - a
  let w (k : ℕ) := ‖e k‖⁻¹ • e k
  have hB := h.2.1.self_of_nhds.hasBouligandDerivativeAt
  obtain ⟨L, V, hV, hLip⟩ := hB.1
  have hBc : Continuous B := (hB.lipschitzWith hV hLip).continuous
  have hT : Tendsto (fun k => ‖Aₖ k (w k) - B (w k)‖) atTop (𝓝 ‖A d - B d‖) :=
    ((continuous_fst.clm_apply continuous_snd).tendsto (A, d) |>.comp
      (hAlim.prodMk_nhds hd) |>.sub (hBc.tendsto d |>.comp hd)).norm
  have hsmall (c : ℝ) (hc : 0 < c) : ∀ᶠ k in atTop, ‖Aₖ k (w k) - B (w k)‖ ≤ c := by
    have he := eventually_norm_sub_clarke_apply_le (k := 0) (U := U) h.2.1.self_of_nhds
      (by simpa only [zero_add, pow_one] using h.2.2.bound hc)
    filter_upwards [hx.eventually he, hxa] with k hk hne
    have hpos : 0 < ‖e k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hb : ‖Aₖ k (e k) - B (e k)‖ ≤ c * ‖e k‖ := by
      simpa only [zero_add, pow_one] using hk (Aₖ k) (hmem k)
    change ‖Aₖ k (‖e k‖⁻¹ • e k) - B (‖e k‖⁻¹ • e k)‖ ≤ c
    have hmap : B (‖e k‖⁻¹ • e k) = ‖e k‖⁻¹ • B (e k) :=
      hB.map_nonneg_smul (inv_nonneg.mpr hpos.le) _
    have hsub : ‖e k‖⁻¹ • (Aₖ k (e k) - B (e k)) =
        ‖e k‖⁻¹ • Aₖ k (e k) - ‖e k‖⁻¹ • B (e k) := smul_sub _ _ _
    rw [map_smul, hmap]
    change ‖(‖e k‖⁻¹ : ℝ) • Aₖ k (e k) - ‖e k‖⁻¹ • B (e k)‖ ≤ c
    rw [← hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hpos.le)).trans_eq (by
      rw [mul_comm c, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul])
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  by_contra! hpos
  have hle := le_of_tendsto hT (hsmall _ (half_pos hpos))
  linarith

omit [FiniteDimensional ℝ E] in
private theorem norm_hessian_apply_apply_le (H : Hessian) (v : E) :
    ‖H v v‖ ≤ ‖H‖ * ‖v‖ ^ 2 := by
  calc
    ‖H v v‖ ≤ ‖H v‖ * ‖v‖ := (H v).le_opNorm v
    _ ≤ (‖H‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (H.le_opNorm v) (norm_nonneg _)
    _ = ‖H‖ * ‖v‖ ^ 2 := by ring

/-- Strict directional curvature on the critical directions of a
stationary point of a convex constrained problem implies quadratic growth
over the feasible set. -/
theorem IsSemismoothDifferentiableAt.eventually_quadraticGrowth_on
    (h : IsSemismoothDifferentiableAt f a) (hX : Convex ℝ X) (ha : a ∈ X)
    (hstat : ∀ x ∈ X, 0 ≤ fderiv ℝ f a (x - a))
    (hpos : ∀ d ∈ posTangentConeAt X a, fderiv ℝ f a d = 0 → ‖d‖ = 1 →
      ∀ H ∈ directionalGeneralizedHessianWithin f univ a d, 0 < H d d) :
    ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a, x ∈ X → f a + c * ‖x - a‖ ^ 2 ≤ f x := by
  let J := fderiv ℝ f
  let D := J a
  obtain ⟨K, V, hV, hK⟩ := h.2.1.self_of_nhds.hasBouligandDerivativeAt.1
  obtain ⟨r, hr, hVr⟩ := Metric.mem_nhds_iff.mp hV
  have hKr := hK.mono hVr
  by_contra! hn
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp only [ε]; positivity
  have hseq (k : ℕ) : ∃ x ∈ ball a (min r (ε k)), x ∈ X ∧
      ∃ H : Hessian, H ∈ clarkeJacobianWithin J univ x ∧ ‖H‖ ≤ K ∧
        H ∈ closedBall (0 : Hessian) K ∧
          D (x - a) + H (x - a) (x - a) / 2 < 2 * ε k * ‖x - a‖ ^ 2 := by
    have hnear : ∀ᶠ x in 𝓝 a, x ∈ ball a (min r (ε k)) :=
      ball_mem_nhds a (lt_min hr (hε k))
    have hTay := h.eventually_secondOrder_clarke_le (U := univ) (hε k)
    obtain ⟨x, ⟨hxX, hlt⟩, hx, he⟩ := ((hn _ (hε k)).and_eventually (hnear.and hTay)).exists
    have hxr := ball_subset_ball (min_le_left _ _) hx
    obtain ⟨H, hH⟩ := limitingJacobianWithin_nonempty_of_lipschitzOnWith
      isOpen_univ (mem_univ x) (isOpen_ball.mem_nhds hxr) hKr
    have hH' := limitingJacobianWithin_subset_clarkeJacobianWithin hH
    have hnb := limitingJacobianWithin_subset_closedBall isOpen_ball hxr hKr hH
    have hT := (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using he H hH')
    exact ⟨x, hx, hxX, H, hH', mem_closedBall_zero_iff.mp hnb, hnb, by linarith only [hlt, hT]⟩
  choose x hx hxX H hH hnormH hHball hmodel using hseq
  have hxne (k : ℕ) : x k ≠ a := by
    intro he
    have hh := hmodel k
    simp [he] at hh
  let e (k : ℕ) := x k - a
  let d (k : ℕ) := ‖e k‖⁻¹ • e k
  have he (k : ℕ) : 0 < ‖e k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hxne k))
  have hd (k : ℕ) : d k ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    change ‖‖e k‖⁻¹ • e k‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (he k).le), inv_mul_cancel₀ (he k).ne']
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hxlim : Tendsto x atTop (𝓝 a) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun k => (mem_ball.mp (hx k)).le.trans (min_le_right _ _)) hεlim
  have helim : Tendsto (fun k => ‖e k‖) atTop (𝓝 0) := by
    simpa only [e, sub_self, norm_zero] using (hxlim.sub_const a).norm
  obtain ⟨T, hTclosed, hT⟩ := exists_isClosed_pointedCone_eq_posTangentConeAt hX ha
  have hTmem (k : ℕ) : d k ∈ (T : Set E) := by
    have hm := sub_mem_posTangentConeAt_of_segment_subset (hX.segment_subset ha (hxX k))
    rw [hT] at hm
    exact T.smul_mem (inv_nonneg.mpr (he k).le) hm
  have hDx (k : ℕ) : 0 ≤ D (e k) := hstat _ (hxX k)
  have hScale (k : ℕ) : ‖e k‖ • d k = e k := by
    change ‖e k‖ • (‖e k‖⁻¹ • e k) = e k
    rw [smul_smul, mul_inv_cancel₀ (he k).ne', one_smul]
  have hJacScale (k : ℕ) : H k (d k) (d k) * ‖e k‖ ^ 2 = H k (e k) (e k) := by
    conv_rhs => rw [← hScale k]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hDlow (k : ℕ) : 0 ≤ D (d k) := by
    have hb := hDx k
    rw [← hScale k, map_smul, smul_eq_mul] at hb
    exact nonneg_of_mul_nonneg_right hb (he k)
  have hDhigh (k : ℕ) : D (d k) ≤ (2 * ε k + K / 2) * ‖e k‖ := by
    have hb := hmodel k
    change D (e k) + H k (e k) (e k) / 2 < 2 * ε k * ‖e k‖ ^ 2 at hb
    have hHQ : -(H k (e k) (e k)) ≤ K * ‖e k‖ ^ 2 := by
      refine (neg_le_abs _).trans ?_
      rw [← Real.norm_eq_abs]
      exact (norm_hessian_apply_apply_le (H k) (e k)).trans
        (mul_le_mul_of_nonneg_right (hnormH k) (sq_nonneg _))
    have hD : D (e k) ≤ ((2 * ε k + K / 2) * ‖e k‖) * ‖e k‖ := by
      nlinarith only [hHQ, hb]
    have hDE : D (e k) = D (d k) * ‖e k‖ := by
      calc
        D (e k) = D (‖e k‖ • d k) := congrArg D (hScale k).symm
        _ = D (d k) * ‖e k‖ := by rw [map_smul, smul_eq_mul, mul_comm]
    rw [hDE] at hD
    exact le_of_mul_le_mul_right hD (he k)
  have hDlim : Tendsto (fun k => D (d k)) atTop (𝓝 0) := by
    refine squeeze_zero hDlow hDhigh ?_
    simpa only [mul_zero, zero_add] using
      (((hεlim.const_mul (2 : ℝ)).add_const ((K : ℝ) / 2)).mul helim)
  have hEnergy (k : ℕ) : H k (d k) (d k) ≤ 4 * ε k := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (he k))
    rw [hJacScale]
    have hb := hmodel k
    change D (e k) + H k (e k) (e k) / 2 < 2 * ε k * ‖e k‖ ^ 2 at hb
    linarith only [hb, hDx k]
  let : ProperSpace Hessian := FiniteDimensional.proper_rclike ℝ Hessian
  obtain ⟨p, hp, φ, hφ, hlim⟩ :=
    ((isCompact_sphere (0 : E) 1).prod (isCompact_closedBall (0 : Hessian) K)).tendsto_subseq
      (x := fun k => (d k, H k)) (fun k => ⟨hd k, hHball k⟩)
  have hdl : Tendsto (d ∘ φ) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hHl : Tendsto (H ∘ φ) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  have hxl := hxlim.comp hφ.tendsto_atTop
  have hHa : p.2 ∈ clarkeJacobianWithin J univ a :=
    (upperHemicontinuousAt_clarkeJacobianWithin_of_lipschitzOnWith hV hK).mem_of_tendsto
      (isCompact_clarkeJacobianWithin_of_lipschitzOnWith hV hK).isClosed hxl
      (Eventually.of_forall (fun k => hH (φ k))).frequently hHl
  have hDir : p.2 ∈ directionalGeneralizedHessianWithin f univ a p.1 :=
    ⟨hHa, x ∘ φ, H ∘ φ, Eventually.of_forall (fun k => hxne (φ k)), hxl, hdl,
      fun k => hH (φ k), hHl⟩
  have hTan : p.1 ∈ posTangentConeAt X a := by
    rw [hT]
    exact hTclosed.mem_of_tendsto hdl (Eventually.of_forall fun k => hTmem (φ k))
  have hCrit : D p.1 = 0 :=
    tendsto_nhds_unique ((D.continuous.tendsto _).comp hdl) (hDlim.comp hφ.tendsto_atTop)
  have hcont : Continuous (fun p : E × Hessian => p.2 p.1 p.1) :=
    (continuous_snd.clm_apply continuous_fst).clm_apply continuous_fst
  have hle : p.2 p.1 p.1 ≤ 0 := by
    refine le_of_tendsto_of_tendsto ((hcont.tendsto p).comp hlim) ?_
      (Eventually.of_forall (fun k => hEnergy (φ k)))
    simpa only [mul_zero, Function.comp_apply] using
      (hεlim.comp hφ.tendsto_atTop).const_mul (4 : ℝ)
  exact (hpos p.1 hTan hCrit (mem_sphere_zero_iff_norm.mp hp.1) p.2 hDir).not_ge hle

/-- Quadratic growth on a feasible ray forces positive directional
curvature when the first-order term vanishes on that ray. -/
theorem IsSemismoothDifferentiableAt.quadraticGrowth_le_directionalHessian_on_ray
    (h : IsSemismoothDifferentiableAt f a) {d : E} (hd : ‖d‖ = 1)
    (hcrit : fderiv ℝ f a d = 0) (hray : ∀ᶠ t : ℝ in 𝓝[>] 0, a + t • d ∈ X)
    {c : ℝ} (hc : 0 < c) (hg : ∀ᶠ x in 𝓝 a, x ∈ X → f a + c * ‖x - a‖ ^ 2 ≤ f x)
    {H : Hessian} (hH : H ∈ directionalGeneralizedHessianWithin f univ a d) :
    c ≤ H d d := by
  let D := bouligandDerivative (fderiv ℝ f) a
  have hB := h.2.1.self_of_nhds.hasBouligandDerivativeAt
  have hpath : Tendsto (fun t : ℝ => a + t • d) (𝓝[>] 0) (𝓝 a) := by
    have hp : Continuous (fun t : ℝ => a + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using (hp.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htX, hgrowth, hTay⟩ := (htp.and
    (hray.and ((hpath.eventually hg).and
      (hpath.eventually (h.eventually_secondOrder_bouligand_le (half_pos hc)))))).exists
  change 0 < t at ht
  have hdis : a + t • d - a = t • d := add_sub_cancel_left _ _
  specialize hgrowth htX
  rw [hdis, norm_smul, Real.norm_of_nonneg ht.le, hd, mul_one] at hgrowth hTay
  have hDer : fderiv ℝ f a (t • d) = 0 := by rw [map_smul, hcrit, smul_zero]
  have hCurv : D (t • d) (t • d) = t ^ 2 * H d d := by
    have hmap : D (t • d) = t • D d := hB.map_nonneg_smul ht.le _
    have hH' : H d = D d := h.apply_directionalGeneralizedHessian hH
    rw [hmap, ← hH']
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hDer, sub_zero, hCurv, Real.norm_eq_abs] at hTay
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  linarith only [hgrowth, (le_abs_self _).trans hTay]
