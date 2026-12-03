/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Existence
import Numlib.Analysis.Calculus.FDeriv.Semismooth.SecondOrder
import Numlib.Analysis.Convex.Function.Gateaux

/-!
# Limiting Hessians of differentiable convex functions

A limiting Hessian of a differentiable convex function is symmetric and
positive semidefinite. Injectivity at a point makes these forms uniformly
positive in a neighborhood, giving a quadratic lower bound over the
tangent affine functional of the objective.
-/

open Filter Metric Set Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {a : E}

local notation "Hessian" => E →L[ℝ] (E →L[ℝ] ℝ)

private theorem fderiv_apply_monotone_of_convexOn
    (hconv : ConvexOn ℝ univ f) (hf : Differentiable ℝ f) (x y : E) :
    fderiv ℝ f x (y - x) ≤ fderiv ℝ f y (y - x) := by
  have hx := hconv.add_lineDeriv_le (mem_univ x) (mem_univ y) (hf x).hasFDerivAt.hasLineDerivAt
  have hy := hconv.add_lineDeriv_le (mem_univ y) (mem_univ x) (hf y).hasFDerivAt.hasLineDerivAt
  rw [← neg_sub y x, map_neg] at hy
  linarith

private theorem second_fderiv_nonneg_of_convexOn
    (hconv : ConvexOn ℝ univ f) (hf : Differentiable ℝ f) {B : Hessian}
    (hB : HasFDerivAt (fderiv ℝ f) B a) (v : E) : 0 ≤ B v v := by
  let eval := ContinuousLinearMap.apply ℝ ℝ v
  have hline : HasLineDerivAt ℝ (fun x => fderiv ℝ f x v) (B v v) a v :=
    (eval.hasFDerivAt.comp a hB).hasLineDerivAt v
  apply ge_of_tendsto hline.tendsto_slope_zero_right
  filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with t ht
  have hp : 0 < t := ht
  have hmono := fderiv_apply_monotone_of_convexOn hconv hf a (a + t • v)
  rw [add_sub_cancel_left, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hmono
  exact smul_nonneg (inv_nonneg.mpr hp.le)
    (sub_nonneg.mpr ((mul_le_mul_iff_right₀ hp).mp hmono))

/-- Limiting Hessians of a differentiable convex function are symmetric
and positive semidefinite. -/
theorem limitingHessian_symmetric_nonneg_of_convexOn (hconv : ConvexOn ℝ univ f)
    (hf : Differentiable ℝ f) {B : Hessian} (hB : B ∈ limitingJacobianWithin (fderiv ℝ f) univ a) :
    (∀ v w, B v w = B w v) ∧ ∀ v, 0 ≤ B v v := by
  obtain ⟨x, hx, _, hlim⟩ := hB
  have hv (v w : E) : Tendsto (fun k => fderiv ℝ (fderiv ℝ f) (x k) v w) atTop (𝓝 (B v w)) := by
    have hc : Continuous (fun A : Hessian => A v w) :=
      (continuous_id.clm_apply continuous_const).clm_apply continuous_const
    exact hc.continuousAt.tendsto.comp hlim
  refine ⟨fun v w => ?_, fun v => ?_⟩
  · exact tendsto_nhds_unique (hv v w) ((hv w v).congr fun k =>
      second_derivative_symmetric (fun y => (hf y).hasFDerivAt) (hx k).2.hasFDerivAt w v)
  · exact ge_of_tendsto (hv v v) (Eventually.of_forall fun k =>
      second_fderiv_nonneg_of_convexOn hconv hf (hx k).2.hasFDerivAt v)

private theorem hessian_apply_self_pos_of_injective {B : Hessian}
    (hsym : ∀ v w, B v w = B w v) (hpos : ∀ v, 0 ≤ B v v) (hinj : Function.Injective B)
    {v : E} (hv : v ≠ 0) : 0 < B v v := by
  by_contra! h
  have heq := le_antisymm h (hpos v)
  apply hv (hinj ?_)
  ext w
  simp only [map_zero, zero_apply]
  by_contra hne
  let b := B v w
  let c := B w w
  have hc : 0 ≤ c := hpos w
  have hp := hpos ((c + 1) • v - b • w)
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, heq, mul_zero,
    hsym w v] at hp
  change 0 ≤ (c + 1) * (0 - b * b) - b * ((c + 1) * b - b * c) at hp
  have hnegative : b ^ 2 * (-c - 2) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hne) (by linarith)
  nlinarith only [hp, hnegative]

variable [FiniteDimensional ℝ E]

/-- If the limiting Hessians of a convex SC¹ function are injective at the base point,
then all nearby limiting Hessians have a common positive quadratic lower bound. -/
theorem IsSemismoothDifferentiableAt.exists_eventually_limitingHessian_coercive
    (ha : IsSemismoothDifferentiableAt f a) (hf : Differentiable ℝ f) (hconv : ConvexOn ℝ univ f)
    (hinj : ∀ H ∈ limitingJacobianWithin (fderiv ℝ f) univ a, Function.Injective H) :
    ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a, ∀ H ∈ limitingJacobianWithin (fderiv ℝ f) univ x, ∀ v,
      c * ‖v‖ ^ 2 ≤ H v v := by
  let F := fderiv ℝ f
  obtain ⟨K, U, hU, hK⟩ := ha.2.1.self_of_nhds.hasBouligandDerivativeAt.1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hL := hK.mono hball
  have huniform : ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a,
      ∀ H ∈ limitingJacobianWithin F univ x, ∀ v ∈ sphere (0 : E) 1, c ≤ H v v := by
    by_contra! hn
    let e (k : ℕ) := 1 / ((k : ℝ) + 1)
    have he (k : ℕ) : 0 < e k := by dsimp [e]; positivity
    have hel : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hseq (k : ℕ) : ∃ x ∈ ball a (min r (e k)), ∃ H ∈ limitingJacobianWithin F univ x,
        ∃ v ∈ sphere (0 : E) 1, H v v < e k := by
      obtain ⟨x, ⟨H, hH, v, hv, hle⟩, hx⟩ :=
        ((hn _ (he k)).and_eventually (ball_mem_nhds a (lt_min hr (he k)))).exists
      exact ⟨x, hx, H, hH, v, hv, hle⟩
    choose x hx H hH v hv hq using hseq
    have hxl : Tendsto x atTop (𝓝 a) := tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg)
        (fun k => (mem_ball.mp (hx k)).le.trans (min_le_right _ _)) hel)
    have hbounded (k : ℕ) : H k ∈ closedBall (0 : Hessian) K :=
      limitingJacobianWithin_subset_closedBall isOpen_ball
        (ball_subset_ball (min_le_left _ _) (hx k)) hL (hH k)
    let : ProperSpace Hessian := FiniteDimensional.proper_rclike ℝ Hessian
    obtain ⟨p, hp, κ, hκ, hlim⟩ :=
      ((isCompact_closedBall (0 : Hessian) K).prod (isCompact_sphere (0 : E) 1)).tendsto_subseq
        (x := fun k => (H k, v k)) (fun k => ⟨hbounded k, hv k⟩)
    have hlim' : Tendsto (fun k => (H (κ k), v (κ k))) atTop (𝓝 p) := hlim
    have hHl : Tendsto (H ∘ κ) atTop (𝓝 p.1) :=
      ((continuous_fst : Continuous (Prod.fst : Hessian × E → Hessian)).tendsto p).comp hlim'
    have hgraph := (isClosed_graph_limitingJacobianWithin (f := F) (U := univ)).mem_of_tendsto
      ((hxl.comp hκ.tendsto_atTop).prodMk_nhds hHl) (Eventually.of_forall fun k => hH (κ k))
    have hHp : p.1 ∈ limitingJacobianWithin F univ a := hgraph
    have hpne : p.2 ≠ 0 := by
      intro hz
      have hp' := mem_sphere_zero_iff_norm.mp hp.2
      simp [hz] at hp'
    obtain ⟨hsym, hpos⟩ := limitingHessian_symmetric_nonneg_of_convexOn hconv hf hHp
    have hstrict := hessian_apply_self_pos_of_injective hsym hpos (hinj p.1 hHp) hpne
    have hcont : Continuous (fun q : Hessian × E => q.1 q.2 q.2) :=
      (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
    have hle := le_of_tendsto_of_tendsto (hcont.continuousAt.tendsto.comp hlim')
      (hel.comp hκ.tendsto_atTop) (Eventually.of_forall fun k => (hq (κ k)).le)
    exact hstrict.not_ge hle
  obtain ⟨c, hc, hbound⟩ := huniform
  refine ⟨c, hc, ?_⟩
  filter_upwards [hbound] with x hx
  intro H hH v
  by_cases hv : v = 0
  · simp [hv]
  let u := ‖v‖⁻¹ • v
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu : u ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
      inv_mul_cancel₀ hnorm.ne']
  have hscale : ‖v‖ • u = v := by rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
  calc
    c * ‖v‖ ^ 2 ≤ H u u * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (hx H hH u hu) (sq_nonneg _)
    _ = H (‖v‖ • u) (‖v‖ • u) := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    _ = H v v := by rw [hscale]

/-- A uniform lower bound on nearby limiting Hessians gives local quadratic growth above
the tangent functional, without a stationarity assumption. -/
theorem IsSemismoothDifferentiableAt.eventually_quadraticGrowth_above_tangent
    (ha : IsSemismoothDifferentiableAt f a) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ᶠ x in 𝓝 a, ∀ H ∈ limitingJacobianWithin (fderiv ℝ f) univ x, ∀ v,
      c * ‖v‖ ^ 2 ≤ H v v) :
    ∀ᶠ x in 𝓝 a, f a + fderiv ℝ f a (x - a) + c / 4 * ‖x - a‖ ^ 2 ≤ f x := by
  obtain ⟨K, U, hU, hK⟩ := ha.2.1.self_of_nhds.hasBouligandDerivativeAt.1
  obtain ⟨W, hWU, hW, haW⟩ := _root_.mem_nhds_iff.mp hU
  filter_upwards [hbound, ha.eventually_secondOrder_clarke_le (U := univ)
    (show 0 < c / 4 by positivity), hW.mem_nhds haW] with x hx he hxW
  obtain ⟨H, hH⟩ := limitingJacobianWithin_nonempty_of_lipschitzOnWith
    isOpen_univ (mem_univ x) (hW.mem_nhds hxW) (hK.mono hWU)
  have hT := he H (limitingJacobianWithin_subset_clarkeJacobianWithin hH)
  rw [Real.norm_eq_abs] at hT
  linarith only [(neg_le_abs _).trans hT, hx H hH (x - a)]


/-- Semismoothness of the derivative yields a uniform first-order residual bound
for the limiting Hessians. -/
theorem IsSemismoothDifferentiableAt.eventually_limitingHessian_residual
    (ha : IsSemismoothDifferentiableAt f a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 a, ∀ H ∈ limitingJacobianWithin (fderiv ℝ f) univ x,
      ‖fderiv ℝ f x - fderiv ℝ f a - H (x - a)‖ ≤ ε * ‖x - a‖ := by
  have h := ha.2.1.self_of_nhds
  have hclarke := (clarke_directional_iff_clarke_residual (U := univ) h).mp (fun δ hδ => by
    have hb : ∀ᶠ x in 𝓝 a,
        ‖radialDerivativeError (fderiv ℝ f) a x‖ ≤ δ * ‖x - a‖ ^ (0 + 1) := by
      simpa only [Nat.zero_add, pow_one] using ha.2.2.bound hδ
    simpa only [Nat.zero_add, pow_one] using
      eventually_norm_sub_clarke_apply_le (k := 0) (U := univ) h hb)
  filter_upwards [hclarke ε hε] with x hx
  exact fun H hH => hx H (limitingJacobianWithin_subset_clarkeJacobianWithin hH)

omit [FiniteDimensional ℝ E] in
/-- Local quadratic growth at a feasible point of a convex problem gives a
uniform value gap on each complement of a ball centered there. -/
theorem ConvexOn.exists_uniform_gap_of_eventually_quadraticGrowth {X : Set E}
    (h : ConvexOn ℝ X f) (ha : a ∈ X) {c : ℝ} (hc : 0 < c)
    (hg : ∀ᶠ y in 𝓝 a, y ∈ X → f a + c * ‖y - a‖ ^ 2 ≤ f y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ X, ε ≤ ‖x - a‖ → f a + δ ≤ f x := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hg
  let s := min ε (r / 2)
  have hs : 0 < s := lt_min hε (half_pos hr)
  refine ⟨c * s ^ 2, mul_pos hc (sq_pos_of_pos hs), ?_⟩
  intro x hx hdist
  let t := s / ‖x - a‖
  let y := a + t • (x - a)
  have hrx : 0 < ‖x - a‖ := hε.trans_le hdist
  have ht : t ∈ Ioc 0 1 :=
    ⟨div_pos hs hrx, (div_le_one₀ hrx).mpr ((min_le_left _ _).trans hdist)⟩
  have hy : y ∈ X := h.1.add_smul_sub_mem ha hx ⟨ht.1.le, ht.2⟩
  have hnorm : ‖y - a‖ = s := by
    rw [show y - a = t • (x - a) by simp [y], norm_smul, Real.norm_of_nonneg ht.1.le]
    exact div_mul_cancel₀ _ hrx.ne'
  have hnear : y ∈ ball a r := by
    rw [mem_ball, dist_eq_norm, hnorm]
    exact (min_le_right _ _).trans_lt (half_lt_self hr)
  have hlow := hball y hnear hy
  rw [hnorm] at hlow
  have hyEq : (1 - t) • a + t • x = y := by dsimp only [y]; module
  have hupper := h.2 ha hx (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
  rw [hyEq, smul_eq_mul, smul_eq_mul] at hupper
  have hpos : 0 ≤ f x - f a := by
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg ht.1 hn
    nlinarith only [hupper, hlow, hneg, mul_nonneg hc.le (sq_nonneg s)]
  have hmul := mul_le_mul_of_nonneg_right ht.2 hpos
  nlinarith only [hupper, hlow, hmul]
