/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Calculus
import Numlib.Analysis.Calculus.FDeriv.Semismooth.ConvexCurvature
import Numlib.Nonlinear.Newton.DirectionRates
import Numlib.Optimization.LineSearch.BouligandQuadratic
import Numlib.Optimization.LineSearch.QuadraticRate
import Numlib.Optimization.LineSearch.SemismoothArmijo

/-!
# Convex semismooth quadratic line search

A cluster point with injective limiting Hessians provides stationarity,
local quadratic growth, and control of the entire sequence. The regularized
quadratic model residual gives superlinear error for the full trial points.
-/

open Filter Metric Set Topology Newton _root_.LineSearch
open scoped RealInnerProductSpace NNReal

namespace Optimization.LineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → ℝ} {X : Set E} {a : E} {x d : ℕ → E} {γ : ℝ} {i : ℕ → ℕ}
variable {V : ℕ → E →L[ℝ] (E →L[ℝ] ℝ)} {H : ℕ → E →L[ℝ] E} {ε : ℕ → ℝ}

/-- The whole sequence converges to the unique constrained minimizer if a cluster
point has injective limiting Hessians. Full trial points have superlinear error. -/
theorem BouligandQuadraticArmijoRun.tendsto_convex_semismooth
    (h : BouligandQuadraticArmijoRun f X H γ x d i)
    (hX : IsClosed X) (hconv : ConvexOn ℝ univ f) (hXc : Convex ℝ X)
    (hf : ContDiff ℝ 1 f) (hs : IsSemismoothDifferentiableAt f a)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (ha : MapClusterPt a atTop x)
    (hreg : ∀ A ∈ limitingJacobianWithin (fderiv ℝ f) univ a, Function.Injective A)
    (hε : ∀ k, 0 < ε k) (hεl : Tendsto ε atTop (𝓝 0))
    (hV : ∀ k, V k ∈ limitingJacobianWithin (fderiv ℝ f) univ (x k))
    (hmodel : ∀ k v w, ⟪H k v, w⟫ = V k v w + ε k * ⟪v, w⟫) :
    a ∈ X ∧ IsMinOn f X a ∧ (∀ b ∈ X, IsMinOn f X b → b = a) ∧
      Tendsto x atTop (𝓝 a) ∧ SuperlinearDirections x d a := by
  let F := fderiv ℝ f
  have hdiff := hf.differentiable one_ne_zero
  have hb (y : E) := (hf.contDiffAt (x := y)).bouligandDifferentiableAt one_ne_zero
  have hB (y : E) := (hf.contDiffAt (x := y)).hasStrictFDerivAt_fderiv one_ne_zero
  have hn (k : ℕ) : ∀ v, 0 ≤ V k v v :=
    (limitingHessian_symmetric_nonneg_of_convexOn hconv hdiff (hV k)).2
  have hnon (k : ℕ) (v : E) : 0 ≤ ⟪H k v, v⟫ := by
    rw [hmodel, real_inner_self_eq_norm_sq]
    exact add_nonneg (hn k v) (mul_nonneg (hε k).le (sq_nonneg _))
  have hsym (k : ℕ) (v w : E) : ⟪H k v, w⟫ = ⟪H k w, v⟫ := by
    rw [hmodel, hmodel, (limitingHessian_symmetric_nonneg_of_convexOn hconv hdiff (hV k)).1 v w,
      real_inner_comm v w]
  obtain ⟨c, hc, hlo⟩ := hs.exists_eventually_limitingHessian_coercive hdiff hconv hreg
  obtain ⟨K, U, hU, hK⟩ := hs.2.1.self_of_nhds.hasBouligandDerivativeAt.1
  obtain ⟨r, hr, hUball⟩ := Metric.mem_nhds_iff.mp hU
  have hLip := hK.mono hUball
  obtain ⟨κ, hκ, hκlim⟩ := ha.tendsto_subseq
  have hbound : ∀ᶠ k in atTop, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪H (κ k) v, v⟫ ∧
      ⟪H (κ k) v, v⟫ ≤ ((K : ℝ) + 1) * ‖v‖ ^ 2 := by
    filter_upwards [hκlim.eventually hlo, hκlim.eventually (ball_mem_nhds a hr),
      (hεl.comp hκ.tendsto_atTop).eventually (Iio_mem_nhds zero_lt_one)] with k hck hball hεk
    have hVnorm : ‖V (κ k)‖ ≤ (K : ℝ) := mem_closedBall_zero_iff.mp
      (limitingJacobianWithin_subset_closedBall isOpen_ball hball hLip (hV (κ k)))
    intro v
    rw [hmodel, real_inner_self_eq_norm_sq]
    refine ⟨(hck (V (κ k)) (hV (κ k)) v).trans
      (le_add_of_nonneg_right (mul_nonneg (hε (κ k)).le (sq_nonneg _))), ?_⟩
    have hv : V (κ k) v v ≤ (K : ℝ) * ‖v‖ ^ 2 := by
      calc
        V (κ k) v v ≤ ‖V (κ k) v v‖ := Real.le_norm_self _
        _ ≤ ‖V (κ k) v‖ * ‖v‖ := (V (κ k) v).le_opNorm v
        _ ≤ ((K : ℝ) * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right
          (((V (κ k)).le_opNorm v).trans (mul_le_mul_of_nonneg_right hVnorm (norm_nonneg _)))
          (norm_nonneg _)
        _ = (K : ℝ) * ‖v‖ ^ 2 := by ring
    change ε (κ k) < 1 at hεk
    nlinarith only [hv, mul_le_mul_of_nonneg_right hεk.le (sq_nonneg ‖v‖)]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  let κ' (k : ℕ) := κ (k + N)
  have hκ' : StrictMono κ' := fun _ _ hlt => hκ (Nat.add_lt_add_right hlt N)
  have hκ'lim : Tendsto (x ∘ κ') atTop (𝓝 a) :=
    hκlim.comp (tendsto_add_atTop_nat N)
  have hstat := h.isDiniStationary_of_tendsto hX hXc hγ (fun y _ => hb y) hnon hκ' hκ'lim
    (hB a) hc (fun k => hN (k + N) (Nat.le_add_left N k))
  have hVI (y : E) (hy : y ∈ X) : 0 ≤ F a (y - a) := by
    have hv : y - a ∈ feasibleSteps X a := by simpa only [mem_feasibleSteps, add_sub_cancel]
    have hDa := (hB a).hasStrongBouligandDerivativeAt.1
    have he := (isDiniStationary_iff_bouligand_nonneg hXc hstat.1 hDa).mp hstat _ hv
    exact he
  have hconvX := hconv.subset (subset_univ X) hXc
  have hmin : IsMinOn f X a := (isMinOn_iff_forall_lineDeriv_nonneg hconvX
    (fun y _ => (hdiff y).hasFDerivAt.hasLineDerivAt) hstat.1).mpr hVI
  have hgrowth : ∀ᶠ y in 𝓝 a, y ∈ X → f a + c / 4 * ‖y - a‖ ^ 2 ≤ f y := by
    filter_upwards [hs.eventually_quadraticGrowth_above_tangent hc hlo] with y hy hyX
    have hVIy := hVI y hyX
    change 0 ≤ fderiv ℝ f a (y - a) at hVIy
    linarith only [hy, hVIy]
  have hgap {e : ℝ} (he : 0 < e) := hconvX.exists_uniform_gap_of_eventually_quadraticGrowth hstat.1
    (show 0 < c / 4 by positivity) hgrowth he
  have hunique (b : E) (hb : b ∈ X) (hbmin : IsMinOn f X b) : b = a := by
    by_contra hne
    obtain ⟨δ, hδ, hu⟩ := hgap (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hgap' := hu b hb le_rfl
    have hb' := isMinOn_iff.mp hbmin a hstat.1
    linarith
  have hobjanti : Antitone (fun k => f (x k)) := by
    refine antitone_nat_of_succ_le fun k => ?_
    have hD := (hb (x k)).hasBouligandDerivativeAt
    have hσ := neg_nonneg.mpr ((h.2 k).bouligand_neg hXc (h.1.feasible k) hD
      (hnon k) (h.1.nonstationary k)).le
    rw [h.1.next]
    exact (h.1.leastIndex k).1.trans (sub_le_self _
      (mul_nonneg (mul_nonneg hγ.1.le (dyadicStep_pos _).le) hσ))
  have hobjlim : Tendsto (fun k => f (x k)) atTop (𝓝 (f a)) := by
    refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun k =>
      hb.trans_le (isMinOn_iff.mp hmin (x k) (h.1.feasible k)), fun b hb => ?_⟩
    obtain ⟨k, hk⟩ := (((hf.continuous.tendsto a).comp hκlim).eventually (Iio_mem_nhds hb)).exists
    refine eventually_atTop.mpr ⟨κ k, fun j hj => ?_⟩
    exact (hobjanti hj).trans_lt hk
  have hxlim : Tendsto x atTop (𝓝 a) := by
    refine Metric.tendsto_nhds.mpr fun e he => ?_
    obtain ⟨δ, hδ, hu⟩ := hgap he
    filter_upwards [hobjlim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hδ))]
      with k hk
    rw [dist_eq_norm]
    exact lt_of_not_ge fun hne => (not_lt_of_ge (hu (x k) (h.1.feasible k) hne)) hk
  have hfullDir : SuperlinearDirections x d a := by
    let R k := gradient f (x k) - gradient f a - H k (x k - a)
    have hR {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ k in atTop, ‖R k‖ ≤ δ * ‖x k - a‖ := by
      filter_upwards [hxlim.eventually (hs.eventually_limitingHessian_residual (half_pos hδ)),
        hεl.eventually (Iio_mem_nhds (half_pos hδ))] with k hRk hεk
      have hdual : (InnerProductSpace.toDual ℝ E) (R k) =
          (F (x k) - F a - V k (x k - a)) -
            ε k • (InnerProductSpace.toDual ℝ E) (x k - a) := by
        ext w
        simp only [R, map_sub, toDual_gradient, sub_apply, smul_apply, smul_eq_mul,
          InnerProductSpace.toDual_apply_apply, hmodel]
        ring
      rw [← (InnerProductSpace.toDual ℝ E).norm_map, hdual]
      calc
        _ ≤ ‖F (x k) - F a - V k (x k - a)‖ +
            ‖ε k • (InnerProductSpace.toDual ℝ E) (x k - a)‖ := norm_sub_le _ _
        _ ≤ (δ / 2) * ‖x k - a‖ + (δ / 2) * ‖x k - a‖ := by
          refine add_le_add (hRk (V k) (hV k)) ?_
          rw [norm_smul, Real.norm_of_nonneg (hε k).le, (InnerProductSpace.toDual ℝ E).norm_map]
          exact mul_le_mul_of_nonneg_right hεk.le (norm_nonneg _)
        _ = δ * ‖x k - a‖ := by ring
    refine Metric.tendsto_nhds.mpr fun e he => ?_
    filter_upwards [hR (show 0 < c * (e / 2) by positivity), hxlim.eventually hlo] with k hk hck
    have hm : DirectionalQuadraticMinimizer (F (x k)) (H k) X (x k) (d k) :=
      ((hB (x k)).hasStrongBouligandDerivativeAt.1.bouligandDerivative_eq) ▸ h.2 k
    have hHlo (v : E) : c * ‖v‖ ^ 2 ≤ ⟪H k v, v⟫ := by
      rw [hmodel, real_inner_self_eq_norm_sq]
      exact (hck (V k) (hV k) v).trans
        (le_add_of_nonneg_right (mul_nonneg (hε k).le (sq_nonneg _)))
    have hfull := hm.full_trial_error_le hXc hstat (hb a) (hdiff a) (hsym k) hc hHlo
    have hsmall : ‖x k + d k - a‖ ≤ (e / 2) * ‖x k - a‖ :=
      hfull.trans ((mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hc.le)).trans_eq (by
        rw [← mul_assoc, inv_mul_cancel_left₀ hc.ne']))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    by_cases hzero : x k = a
    · simpa [hzero] using he
    · exact ((div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hzero))).mpr hsmall).trans_lt
        (half_lt_self he)
  exact ⟨hstat.1, hmin, hunique, hxlim, hfullDir⟩

/-- Once the full trial points have superlinear error, a convex SC¹ quadratic
line search accepts the full step eventually. The argument applies at a
constrained minimizer with a nonzero gradient. -/
theorem BouligandQuadraticArmijoRun.eventually_full_step_convex_semismooth
    (h : BouligandQuadraticArmijoRun f X H γ x d i)
    (hXc : Convex ℝ X) (hconv : ConvexOn ℝ univ f) (hf : ContDiff ℝ 1 f)
    (hs : IsSemismoothDifferentiableAt f a) (hγ : γ ∈ Ioo (0 : ℝ) (1 / 2))
    (ha : a ∈ X) (hmin : IsMinOn f X a) (hx : Tendsto x atTop (𝓝 a))
    (hd : SuperlinearDirections x d a)
    (hreg : ∀ A ∈ limitingJacobianWithin (fderiv ℝ f) univ a, Function.Injective A)
    (hε : ∀ k, 0 < ε k) (hεl : Tendsto ε atTop (𝓝 0))
    (hV : ∀ k, V k ∈ limitingJacobianWithin (fderiv ℝ f) univ (x k))
    (hmodel : ∀ k v w, ⟪H k v, w⟫ = V k v w + ε k * ⟪v, w⟫) :
    ∀ᶠ k in atTop, dyadicStep (i k) = 1 := by
  let F := fderiv ℝ f
  let g (y : E) := f y - F a y
  have hdiff := hf.differentiable one_ne_zero
  have hD (y : E) := (hf.contDiffAt (x := y)).hasStrictFDerivAt_fderiv one_ne_zero
  have hFg (y : E) : fderiv ℝ g y = F y - F a :=
    ((hdiff y).hasFDerivAt.sub (F a).hasFDerivAt).fderiv
  have hg : IsSemismoothDifferentiableAt g a := by
    refine ⟨hf.contDiffAt.sub (F a).contDiff.contDiffAt, ?_⟩
    rw [funext hFg]
    have hshift : ContDiff ℝ 1 (fun A : E →L[ℝ] ℝ => A - F a) := contDiff_id.sub contDiff_const
    exact hshift.contDiffAt.isSemismoothAt.comp hs.2
  have hg0 : fderiv ℝ g a = 0 := by rw [hFg, sub_self]
  have hVI (y : E) (hy : y ∈ X) : 0 ≤ F a (y - a) :=
    (isMinOn_iff_forall_lineDeriv_nonneg (hconv.subset (subset_univ X) hXc)
      (fun z _ => (hdiff z).hasFDerivAt.hasLineDerivAt) ha).mp hmin y hy
  have hstat : IsDiniStationary f X a :=
    (isDiniStationary_iff_bouligand_nonneg hXc ha (hD a).hasStrongBouligandDerivativeAt.1).mpr
      (fun v hv => by simpa only [add_sub_cancel_left] using hVI (a + v) hv)
  have hne (k : ℕ) : x k ≠ a := fun he => h.1.nonstationary k (he.symm ▸ hstat)
  obtain ⟨c, hc, hlo⟩ := hs.exists_eventually_limitingHessian_coercive hdiff hconv hreg
  have hgrowth : ∀ᶠ y in 𝓝 a, g a + c / 4 * ‖y - a‖ ^ 2 ≤ g y := by
    filter_upwards [hs.eventually_quadraticGrowth_above_tangent hc hlo] with y hy
    dsimp only [g, F]
    rw [map_sub] at hy
    linarith only [hy]
  obtain ⟨ρ, hρ, hdesc⟩ := hg.exists_eventually_quadratic_descent hg0 hx hd hne
    (show 0 < c / 4 by positivity) hgrowth
  let γ' := (γ + 1 / 2) / 2
  have hγ' : γ' < 1 / 2 := by dsimp only [γ']; linarith [hγ.2]
  have hγγ' : γ < γ' := by dsimp only [γ']; linarith [hγ.2]
  let δ := (γ' - γ) * ρ / 4
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr hγγ') hρ) (by norm_num)
  have htrial : ∀ᶠ k in atTop, ‖x k + d k - a‖ ≤ ‖x k - a‖ := by
    filter_upwards [hd.eventually (Iio_mem_nhds zero_lt_one)] with k hk
    have hh := (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hne k)))).mp hk.le
    simpa only [one_mul] using hh
  have hdlen : ∀ᶠ k in atTop, ‖x k - a‖ ≤ 2 * ‖d k‖ := by
    filter_upwards [(hd.tendsto_norm_ratio (Eventually.of_forall hne)).eventually
      (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with k hk
    have hle := (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hne k)))).mp hk.le
    linarith only [hle]
  have hshift_accept := hg.eventually_full_armijo hg0 hx hd hne hρ hγ' hdesc
  have hnon (k : ℕ) (v : E) : 0 ≤ ⟪H k v, v⟫ := by
    rw [hmodel, real_inner_self_eq_norm_sq]
    exact add_nonneg ((limitingHessian_symmetric_nonneg_of_convexOn hconv hdiff (hV k)).2 v)
      (mul_nonneg (hε k).le (sq_nonneg _))
  have hsym (k : ℕ) (v w : E) : ⟪H k v, w⟫ = ⟪H k w, v⟫ := by
    rw [hmodel, hmodel, (limitingHessian_symmetric_nonneg_of_convexOn hconv hdiff (hV k)).1 v w,
      real_inner_comm v w]
  filter_upwards [hshift_accept, hdesc, htrial, hdlen,
    hx.eventually (hs.eventually_limitingHessian_residual (half_pos hδ)),
    hεl.eventually (Iio_mem_nhds (half_pos hδ))] with k haccept hdes htrialk hlen hR hεk
  let z := x k + d k - a
  let e := x k - a
  let R := F (x k) - F a - V k e - ε k • (InnerProductSpace.toDual ℝ E) e
  have hRbound : ‖R‖ ≤ δ * ‖e‖ := by
    change ε k < δ / 2 at hεk
    calc
      ‖R‖ ≤ ‖F (x k) - F a - V k e‖ + ‖ε k • (InnerProductSpace.toDual ℝ E) e‖ := norm_sub_le _ _
      _ ≤ (δ / 2) * ‖e‖ + (δ / 2) * ‖e‖ := by
        refine add_le_add (hR (V k) (hV k)) ?_
        rw [norm_smul, Real.norm_of_nonneg (hε k).le, (InnerProductSpace.toDual ℝ E).norm_map]
        exact mul_le_mul_of_nonneg_right hεk.le (norm_nonneg _)
      _ = δ * ‖e‖ := by ring
  have hm : DirectionalQuadraticMinimizer (F (x k)) (H k) X (x k) (d k) :=
    (hD (x k)).hasStrongBouligandDerivativeAt.1.bouligandDerivative_eq ▸ h.2 k
  have hfeas : a - x k ∈ feasibleSteps X (x k) := by simpa only [mem_feasibleSteps, add_sub_cancel]
  have ho := hm.first_order hXc (hsym k) hfeas
  rw [show a - x k - d k = -z by dsimp only [z]; abel, map_neg, inner_neg_right] at ho
  have hind : d k = z - e := by dsimp only [z, e]; abel
  have hFa_z : F a z ≤ ‖R‖ * ‖z‖ := by
    have heq : F (x k) z + ⟪H k (d k), z⟫ = F a z + R z + ⟪H k z, z⟫ := by
      have hh : H k (d k) = H k z - H k e :=
        (congrArg (H k) hind).trans (map_sub (H k) z e)
      rw [hh, inner_sub_left, hmodel k e z]
      simp only [R, sub_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
      ring
    have hRz := (Real.le_norm_self (-(R z))).trans (by simpa only [norm_neg] using R.le_opNorm z)
    linarith only [ho, heq, hRz, hnon k z]
  have hFa : F a (d k) ≤ δ * ‖e‖ ^ 2 := by
    rw [hind, map_sub]
    exact (sub_le_self _ (hVI (x k) (h.1.feasible k))).trans
      (hFa_z.trans ((mul_le_mul hRbound htrialk (norm_nonneg _)
        (by positivity)).trans_eq (by ring)))
  have hFa' : F a (d k) ≤ (γ' - γ) * ρ * ‖d k‖ ^ 2 := by
    have hp := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hlen) hδ.le
    exact (hFa.trans hp).trans_eq (by dsimp only [δ]; ring)
  have hscaled : (1 - γ) * F a (d k) ≤ (γ' - γ) * ρ * ‖d k‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hFa' (by linarith [hγ.2])).trans ?_
    apply mul_le_of_le_one_left (by positivity)
    linarith [hγ.1]
  have hdes' := mul_le_mul_of_nonneg_left hdes (sub_nonneg.mpr hγγ'.le)
  rw [hFg] at haccept hdes'
  simp only [g, map_add, sub_apply] at haccept hdes'
  have hunit : DiniArmijo f γ (-bouligandDerivative f (x k) (d k)) (x k) (d k) (dyadicStep 0) := by
    rw [DiniArmijo, show dyadicStep 0 = 1 by simp [dyadicStep], one_smul, mul_one,
      (hD (x k)).hasStrongBouligandDerivativeAt.1.bouligandDerivative_eq]
    change f (x k + d k) ≤ f (x k) - γ * -F (x k) (d k)
    nlinarith only [haccept, hscaled, hdes']
  have hi := le_antisymm ((h.1.leastIndex k).2 hunit) (Nat.zero_le _)
  simp [hi, dyadicStep]

end Optimization.LineSearch
