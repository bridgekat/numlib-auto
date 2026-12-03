/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Differential
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.General
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Regularity
import Numlib.Analysis.InnerProductSpace.Monotonicity
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Existence
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Clarke stationarity for monotone complementarity
-/

open Filter InnerProductSpace MeasureTheory Metric Numlib.Optimization Set Topology

namespace Complementarity

private theorem exists_directional_capture {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : V → V} {Θ : V × V → ℝ} {x d : V} {W U : Set V} {K : NNReal}
    {L : (V × V) →L[ℝ] ℝ}
    (hW : W ∈ 𝓝 x) (hK : LipschitzOnWith K F W)
    (hU : U ∈ 𝓝 x) (hmono : IsMonotoneOperatorOn F U)
    (hΘ : HasBouligandDerivativeAt Θ L (x, F x))
    (hcom : DifferentiableAt ℝ (fun y ↦ Θ (y, F y)) x) :
    ∃ e : V, ‖e‖ ≤ (K : ℝ) * ‖d‖ ∧ 0 ≤ inner ℝ e d ∧
      fderiv ℝ (fun y ↦ Θ (y, F y)) x d = L (d, e) := by
  let t (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  have ht (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have ht0 : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  have htp : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall ht⟩
  let s (k : ℕ) := rightLineSlope F x (t k) d
  have hline : Tendsto (fun k ↦ x + t k • d) atTop (𝓝 x) := by
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add
      (ht0.smul (tendsto_const_nhds (x := d)))
  have hnorm : ∀ᶠ k in atTop, ‖s k‖ ≤ (K : ℝ) * ‖d‖ := by
    filter_upwards [hline hW] with k hk
    have hle := hK.norm_sub_le hk (mem_of_mem_nhds hW)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht k).le] at hle
    change ‖(t k)⁻¹ • (F (x + t k • d) - F x)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht k).le)]
    calc
      _ ≤ (t k)⁻¹ * ((K : ℝ) * (t k * ‖d‖)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (ht k).le)
      _ = _ := by calc
        _ = ((t k)⁻¹ * t k) * ((K : ℝ) * ‖d‖) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (ht k).ne', one_mul]
  obtain ⟨e, he, φ, hφ, hs⟩ := tendsto_subseq_of_frequently_bounded
    (isBounded_closedBall (x := (0 : V)) (r := (K : ℝ) * ‖d‖))
    ((hnorm.mono fun _ hk ↦ Metric.mem_closedBall.mpr
      (by simpa only [dist_zero_right] using hk)).frequently)
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [isClosed_closedBall.closure_eq, Metric.mem_closedBall, dist_zero_right] at he
    exact he
  · apply ge_of_tendsto (hs.inner (tendsto_const_nhds (x := d)))
    filter_upwards [(hline.comp hφ.tendsto_atTop) hU] with k hk
    have h := (isMonotoneOperatorOn_iff.mp hmono) hk (mem_of_mem_nhds hU)
    change 0 ≤ inner ℝ (F (x + t (φ k) • d) - F x) (x + t (φ k) • d - x) at h
    rw [add_sub_cancel_left, real_inner_smul_right] at h
    change 0 ≤ inner ℝ ((t (φ k))⁻¹ • (F (x + t (φ k) • d) - F x)) d
    rw [real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.mpr (ht _).le) (nonneg_of_mul_nonneg_right h (ht _))
  · have hDir := (tendsto_const_nhds (x := d)).prodMk_nhds hs
    have hpair := ((htp.comp hφ.tendsto_atTop).prodMk hDir)
    have h1 := (hΘ.tendsto_rightLineSlope_prod (d, e)).comp hpair
    have h2 := ((hasRightLineDerivAt_iff_tendsto.mp
      (hcom.hasFDerivAt.hasRightLineDerivAt d)).comp (htp.comp hφ.tendsto_atTop))
    apply tendsto_nhds_unique h2
    apply h1.congr
    intro k
    have heq : t (φ k) • s (φ k) = F (x + t (φ k) • d) - F x := by
      dsimp [s, rightLineSlope]
      rw [smul_inv_smul₀ (ht _).ne']
    change (t (φ k))⁻¹ • (Θ (x + t (φ k) • d, F x + t (φ k) • s (φ k)) -
      Θ (x, F x)) = _
    rw [heq, show F x + (F (x + t (φ k) • d) - F x) = F (x + t (φ k) • d) by abel]
    rfl

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι
local notation "Pair" => ℝ × ℝ

private noncomputable def scalarLoss (p : Pair) : ℝ := fischerBurmeister p.1 p.2 ^ 2 / 2

private theorem contDiff_scalarLoss : ContDiff ℝ 1 scalarLoss :=
  contDiff_fischerBurmeister_sq.div_const 2

private noncomputable def liftedLoss (p : E × E) : ℝ :=
  ∑ i, scalarLoss (p.1 i, p.2 i)

private theorem contDiff_liftedLoss : ContDiff ℝ 1 (liftedLoss (ι := ι)) := by
  refine ContDiff.sum fun i _ ↦ ?_
  let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
  exact contDiff_scalarLoss.comp ((P.contDiff.comp contDiff_fst).prodMk
    (P.contDiff.comp contDiff_snd))

private noncomputable def firstLossWeights (p : E × E) : E :=
  WithLp.toLp 2 fun i ↦ fderiv ℝ scalarLoss (p.1 i, p.2 i) (1, 0)

private noncomputable def secondLossWeights (p : E × E) : E :=
  WithLp.toLp 2 fun i ↦ fderiv ℝ scalarLoss (p.1 i, p.2 i) (0, 1)

omit [Fintype ι] in
private theorem continuous_lossWeights (d : Pair) :
    Continuous (fun p : E × E ↦
      (WithLp.toLp 2 fun i ↦ fderiv ℝ scalarLoss (p.1 i, p.2 i) d : E)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
  exact ((contDiff_scalarLoss.continuous_fderiv one_ne_zero).comp
    ((P.continuous.comp continuous_fst).prodMk (P.continuous.comp continuous_snd))).clm_apply
      continuous_const

private theorem scalarLoss_derivative (p d : Pair) :
    fderiv ℝ scalarLoss p d = fischerBurmeister p.1 p.2 *
      ((fischerBurmeisterWeights p).1 * d.1 + (fischerBurmeisterWeights p).2 * d.2) := by
  unfold scalarLoss
  rw [(isFischerBurmeisterWeights_weights p).hasFDerivAt_halfSq.fderiv]
  simp [fischerBurmeisterLinear_apply, smul_eq_mul]

private theorem liftedLoss_derivative (p d : E × E) :
    fderiv ℝ liftedLoss p d =
      inner ℝ (firstLossWeights p) d.1 + inner ℝ (secondLossWeights p) d.2 := by
  let P (i : ι) : (E × E) →L[ℝ] Pair :=
    ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ E E)).prod
      ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ E E))
  have hd (i : ι) : HasFDerivAt (fun q : E × E ↦ scalarLoss (q.1 i, q.2 i))
      ((fderiv ℝ scalarLoss (p.1 i, p.2 i)).comp (P i)) p :=
    (contDiff_scalarLoss.differentiable one_ne_zero _).hasFDerivAt.comp p (P i).hasFDerivAt
  have h := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hd i
  have he : liftedLoss = ∑ i : ι, fun q : E × E ↦ scalarLoss (q.1 i, q.2 i) := by
    funext q
    simp only [liftedLoss, Finset.sum_apply]
  rw [he, h.fderiv, sum_apply, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ scalarLoss (p.1 i, p.2 i) (d.1 i, d.2 i) =
    (d.1 i) * fderiv ℝ scalarLoss (p.1 i, p.2 i) (1, 0) +
      (d.2 i) * fderiv ℝ scalarLoss (p.1 i, p.2 i) (0, 1)
  simp only [scalarLoss_derivative]
  ring

private theorem fb_comp_liftedLoss (F : E → E) :
    fischerBurmeisterMerit F = fun y ↦ liftedLoss (y, F y) := by
  funext y
  rw [fischerBurmeisterMerit_eq_sum]
  rfl

private theorem first_secondLossWeights_inner_pos {p : E × E}
    (h : ∃ i, fischerBurmeister (p.1 i) (p.2 i) ≠ 0) :
    0 < inner ℝ (firstLossWeights p) (secondLossWeights p) := by
  rw [PiLp.inner_apply]
  have he (i : ι) : inner ℝ (firstLossWeights p i) (secondLossWeights p i) =
      (fischerBurmeister (p.1 i) (p.2 i) * (fischerBurmeisterWeights (p.1 i, p.2 i)).2) *
        (fischerBurmeister (p.1 i) (p.2 i) * (fischerBurmeisterWeights (p.1 i, p.2 i)).1) := by
    simp [firstLossWeights, secondLossWeights, scalarLoss_derivative]
  have hnonneg (i : ι) : 0 ≤ inner ℝ (firstLossWeights p i) (secondLossWeights p i) := by
    rw [he]
    have hB := (isFischerBurmeisterWeights_weights (p.1 i, p.2 i)).bounds
    nlinarith only [mul_nonneg_of_nonpos_of_nonpos hB.1 hB.2.1,
      mul_nonneg (sq_nonneg (fischerBurmeister (p.1 i) (p.2 i)))
        (mul_nonneg_of_nonpos_of_nonpos hB.1 hB.2.1)]
  obtain ⟨j, hj⟩ := h
  refine (show 0 < inner ℝ (firstLossWeights p j) (secondLossWeights p j) from ?_).trans_le
    (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ j))
  rw [he]
  simp only [mul_comm (fischerBurmeister (p.1 j) (p.2 j))]
  have hweight := isFischerBurmeisterWeights_weights (p.1 j, p.2 j)
  rcases lt_or_gt_of_ne hj with hh | hh
  · exact mul_pos ((hweight.weighted_sign (Or.inr rfl)).1.mpr hh)
      ((hweight.weighted_sign (Or.inl rfl)).1.mpr hh)
  · exact mul_pos_of_neg_of_neg ((hweight.weighted_sign (Or.inr rfl)).2.2.mpr hh)
      ((hweight.weighted_sign (Or.inl rfl)).2.2.mpr hh)

omit [Fintype ι] in
private theorem lossWeights_zero {p : E × E}
    (h : ∀ i, fischerBurmeister (p.1 i) (p.2 i) = 0) :
    firstLossWeights p = 0 ∧ secondLossWeights p = 0 := by
  constructor <;> ext i
  · change fderiv ℝ scalarLoss (p.1 i, p.2 i) (1, 0) = 0
    rw [scalarLoss_derivative, h, zero_mul]
  · change fderiv ℝ scalarLoss (p.1 i, p.2 i) (0, 1) = 0
    rw [scalarLoss_derivative, h, zero_mul]

private theorem limitingJacobianWithin_nonempty_of_mem_closure
    {θ : E → ℝ} {U W : Set E} {x : E} {K : NNReal}
    (hU : IsOpen U) (hx : x ∈ closure U) (hW : IsOpen W) (hxW : x ∈ W)
    (hK : LipschitzOnWith K θ W) :
    (limitingJacobianWithin θ U x).Nonempty := by
  let V := U ∩ W
  have hV : IsOpen V := hU.inter hW
  have hxV : x ∈ closure V := by
    have := hW.closure_inter ⟨hx, hxW⟩
    simpa only [V, inter_comm] using this
  have hKV : LipschitzOnWith K θ V := hK.mono inter_subset_right
  let D := {y | y ∈ V → DifferentiableAt ℝ θ y}
  have hD : ∀ᵐ y : E, y ∈ D := by
    filter_upwards [hKV.ae_differentiableWithinAt_of_mem (μ := volume)] with y hy
    exact fun hyV ↦ (hy hyV).differentiableAt (hV.mem_nhds hyV)
  have hdense : Dense D := Measure.dense_of_ae hD
  have hxD : x ∈ closure (D ∩ V) := by
    simpa only [inter_comm] using
      (closure_minimal (hdense.open_subset_closure_inter hV) isClosed_closure) hxV
  obtain ⟨y, hy, hyl⟩ := mem_closure_iff_seq_limit.mp hxD
  have hb (j : ℕ) : fderiv ℝ θ (y j) ∈ closedBall 0 (K : ℝ) := by
    rw [mem_closedBall, dist_zero_right]
    exact norm_fderiv_le_of_lipschitzOn ℝ (hW.mem_nhds (hy j).2.2) hK
  obtain ⟨A, _, φ, hφ, hA⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  exact ⟨A, y ∘ φ, fun j ↦ ⟨(hy (φ j)).2.1, (hy (φ j)).1 (hy (φ j)).2⟩,
    hyl.comp hφ.tendsto_atTop, hA⟩

/-- A locally Lipschitz field monotone on an open set has no spurious
relative Clarke-stationary Fischer–Burmeister points in its closure.
At the boundary the generalized Jacobian is taken from the monotone
side. -/
theorem zero_mem_clarkeJacobianWithin_fischerBurmeisterMerit_iff
    {F : E → E} (hF : LocallyLipschitz F) {U : Set E} (hU : IsOpen U)
    (hM : IsMonotoneOperatorOn F U) {x : E} (hx : x ∈ closure U) :
    0 ∈ clarkeJacobianWithin (fischerBurmeisterMerit F) U x ↔ IsNonlinearSolution F x := by
  let θ := fischerBurmeisterMerit F
  let P := fun y : E ↦ (y, F y)
  let v := fun y : E ↦ firstLossWeights (P y)
  let z := fun y : E ↦ secondLossWeights (P y)
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨_, V, hyV, hLV⟩ := hF y
    exact hLV.continuousOn.continuousAt hyV
  have hP : Continuous P := continuous_id.prodMk hFc
  have hv : Continuous v := (continuous_lossWeights (1, 0)).comp hP
  have hz : Continuous z := (continuous_lossWeights (0, 1)).comp hP
  obtain ⟨K, S, hxS, hK⟩ := hF x
  obtain ⟨J, T, hxT, hJ⟩ := (contDiff_liftedLoss.contDiffAt (x := P x)).exists_lipschitzOnWith
  obtain ⟨r, hr, hrSub⟩ := Metric.mem_nhds_iff.mp (inter_mem hxS (hP.continuousAt hxT))
  let W := ball x r
  have hxW : x ∈ W := mem_ball_self hr
  have hW : IsOpen W := isOpen_ball
  have hKW := hK.mono (hrSub.trans inter_subset_left)
  have hPW : LipschitzOnWith (max 1 K) P W := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [Prod.dist_eq]
    apply max_le
    · exact le_mul_of_one_le_left dist_nonneg (by exact_mod_cast le_max_left (1 : NNReal) K)
    · exact (hKW.dist_le_mul a ha b hb).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_max_right (1 : NNReal) K) dist_nonneg)
  have hLW : LipschitzOnWith (J * max 1 K) θ W := by
    rw [show θ = liftedLoss ∘ P from fb_comp_liftedLoss F]
    exact hJ.comp hPW (hrSub.trans inter_subset_right)
  have hcapture {y : E} (hyU : y ∈ U) (hyW : y ∈ W) (hd : DifferentiableAt ℝ θ y) (d : E) :
      ∃ e, ‖e‖ ≤ (K : ℝ) * ‖d‖ ∧ 0 ≤ inner ℝ e d ∧
        fderiv ℝ θ y d = inner ℝ (v y) d + inner ℝ (z y) e := by
    have hΘ := (contDiff_liftedLoss.contDiffAt (x := P y)).bouligandDifferentiableAt one_ne_zero
    obtain ⟨_, _, hs, hS⟩ := hΘ.hasBouligandDerivativeAt.1
    have hΘ' := (contDiff_liftedLoss.differentiable one_ne_zero (P y)).hasFDerivAt
      |>.hasBouligandDerivativeAt_of_lipschitzOnWith hs hS
    rw [show θ = _ from fb_comp_liftedLoss F] at hd ⊢
    obtain ⟨e, he, hd', hh⟩ := exists_directional_capture (hW.mem_nhds hyW) hKW
      (hU.mem_nhds hyU) hM hΘ' hd (d := d)
    exact ⟨e, he, hd', hh.trans (liftedLoss_derivative (P y) (d, e))⟩
  have hlimit {L : E →L[ℝ] ℝ} (hL : L ∈ limitingJacobianWithin θ U x) :
      inner ℝ (v x) (z x) ≤ L (z x) ∧
        ∀ d, ‖L d‖ ≤ ‖v x‖ * ‖d‖ + ‖z x‖ * ((K : ℝ) * ‖d‖) := by
    obtain ⟨y, hy, hyl, hJl⟩ := hL
    have hv' : Tendsto (v ∘ y) atTop (𝓝 (v x)) := hv.continuousAt.tendsto.comp hyl
    have hz' : Tendsto (z ∘ y) atTop (𝓝 (z x)) := hz.continuousAt.tendsto.comp hyl
    have eval {w : ℕ → E} {a : E} (hw : Tendsto w atTop (𝓝 a)) :
        Tendsto (fun k ↦ (fderiv ℝ θ (y k)) (w k)) atTop (𝓝 (L a)) :=
      isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp (hJl.prodMk_nhds hw)
    constructor
    · apply le_of_tendsto_of_tendsto (hv'.inner hz') (eval hz')
      filter_upwards [hyl (hW.mem_nhds hxW)] with k hk
      obtain ⟨e, _, hpair, he⟩ := hcapture (hy k).1 hk (hy k).2 (z (y k))
      change _ ≤ fderiv ℝ θ (y k) (z (y k))
      rw [he]
      exact le_add_of_nonneg_right (by rwa [real_inner_comm])
    · intro d
      apply le_of_tendsto_of_tendsto (eval (tendsto_const_nhds (x := d))).norm
        ((hv'.norm.mul_const _).add (hz'.norm.mul_const _))
      filter_upwards [hyl (hW.mem_nhds hxW)] with k hk
      obtain ⟨e, hbound, _, he⟩ := hcapture (hy k).1 hk (hy k).2 d
      change ‖fderiv ℝ θ (y k) d‖ ≤ _
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _)
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hbound (norm_nonneg _))))
  constructor
  · intro h
    by_contra hs
    have hn := mt (isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero F x).mpr hs
    have hex : ∃ i, fischerBurmeister (x i) (F x i) ≠ 0 := by
      by_contra! hh
      exact hn (by ext i; exact hh i)
    have hp := first_secondLossWeights_inner_pos (p := P x) hex
    let S := {L : E →L[ℝ] ℝ | inner ℝ (v x) (z x) ≤ L (z x)}
    have hS : Convex ℝ S :=
      convex_halfSpace_ge (ContinuousLinearMap.apply ℝ ℝ (z x)).toLinearMap.isLinear _
    have hSub : limitingJacobianWithin θ U x ⊆ S := fun L hL ↦ (hlimit hL).1
    exact hp.not_ge (convexHull_min hSub hS h)
  · intro hs
    obtain ⟨L, hL⟩ := limitingJacobianWithin_nonempty_of_mem_closure hU hx hW hxW hLW
    have hZ := lossWeights_zero (p := P x) (fun i ↦
      fischerBurmeister_eq_zero_iff.mpr (isNonlinearSolution_iff.mp hs i))
    have he : L = 0 := by
      apply ContinuousLinearMap.ext
      intro d
      have h := (hlimit hL).2 d
      change ‖L d‖ ≤ ‖firstLossWeights (P x)‖ * ‖d‖ +
        ‖secondLossWeights (P x)‖ * ((K : ℝ) * ‖d‖) at h
      simpa [hZ.1, hZ.2] using h
    exact limitingJacobianWithin_subset_clarkeJacobianWithin (he ▸ hL)

end Complementarity
