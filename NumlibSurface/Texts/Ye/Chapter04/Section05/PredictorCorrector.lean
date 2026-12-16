/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section05.Neighborhood

/-!
# Ye, Section 4.5.1: The predictor–corrector algorithm

The predictor–corrector algorithm of [ye1997interior] uses a zero-target
predictor in a larger central neighborhood and a full corrector that
restores the smaller neighborhood at the reduced gap.

## Main definitions

* Algorithm 4.5, `Ye.IsPredictorCorrectorIteration` and `Ye.predictorCorrectorRun`.
  The predictor maximizes the admissible step on a tolerance-capped ray.

## Main results

* Lemma 4.16, `Ye.lemma_4_16`. Each completed iterate belongs to
  $\mathcal N_2(1/4)$.
* Lemma 4.17, `Ye.lemma_4_17`. The predictor parameter is bounded below by
  the smaller of the quadratic root and the tolerance cap.
* Theorem 4.18, `Ye.theorem_4_18`. The exact iteration bound has the
  stated $O(\sqrt n\log(g_0/\epsilon))$ order.

## Deviations from the source

* **Algorithm 4.5** (reading). The predictor search is capped where the gap reaches the
  positive tolerance, so that a largest strictly feasible step exists. See
  `Ye.IsPredictorCorrectorIteration`.
* **Lemma 4.17** (reading). For the capped search the bound is the minimum of the printed
  root and the cap. See `Ye.lemma_4_17`.
-/

open Matrix Set Metric
open scoped BigOperators Matrix

namespace Ye

variable {n : Type*} [Fintype n]
variable {m : Type*} [Fintype m]
variable [Nonempty n] [DecidableEq m] [DecidableEq n]

omit [Fintype m] [Nonempty n] [DecidableEq m] [DecidableEq n] in
/-- The positive root in Lemma 4.17. Here $R$ is the Euclidean norm of the
coordinatewise direction product, and $\mu$ is the current mean. -/
noncomputable def predictorCorrectorStepBound (η μ R : ℝ) : ℝ :=
  2 / (1 + Real.sqrt (1 + 4 * R / (η * μ)))

omit [Fintype m] [Nonempty n] [DecidableEq m] [DecidableEq n] in
/-- The root in Lemma 4.17 lies in $(0,1]$ and gives a safe bound for the
quadratic residual on the whole predictor segment. -/
theorem predictorCorrectorStepBound_spec {η μ R : ℝ}
    (hη : 0 < η) (hμ : 0 < μ) (hR : 0 ≤ R) :
    let b := predictorCorrectorStepBound η μ R
    0 < b ∧ b ≤ 1 ∧ ∀ θ ∈ Icc 0 b, θ ^ 2 * R ≤ (1 - θ) * η * μ := by
  let b := predictorCorrectorStepBound η μ R
  let c := R / (η * μ)
  let z := Real.sqrt (1 + 4 * R / (η * μ))
  have hc : 0 ≤ c := div_nonneg hR (mul_pos hη hμ).le
  have hz₂ : z ^ 2 = 1 + 4 * c := by
    dsimp only [z, c]
    rw [Real.sq_sqrt (by positivity), mul_div_assoc]
  have hz₁ : 1 ≤ z := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    have h : 0 ≤ 4 * R / (η * μ) := by positivity
    linarith only [h]
  have hden : 0 < 1 + z := by linarith only [hz₁]
  have hb₀ : 0 < b := div_pos (by norm_num) hden
  have hb₁ : b ≤ 1 := (div_le_one hden).2 (by linarith only [hz₁])
  have hb : c * b ^ 2 + b = 1 := by
    change c * (2 / (1 + z)) ^ 2 + (2 / (1 + z)) = 1
    field_simp [hden.ne']
    nlinarith only [hz₂]
  refine ⟨hb₀, hb₁, fun θ hθ => ?_⟩
  have hθs : θ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hθ.1 hθ.2 2
  have hcθ : c * θ ^ 2 + θ ≤ 1 := (add_le_add (mul_le_mul_of_nonneg_left hθs hc) hθ.2).trans_eq hb
  have he : c * (η * μ) = R := div_mul_cancel₀ _ (mul_pos hη hμ).ne'
  calc
    _ = c * θ ^ 2 * (η * μ) := by rw [mul_right_comm, he, mul_comm]
    _ ≤ (1 - θ) * (η * μ) := mul_le_mul_of_nonneg_right (by linarith only [hcθ])
      (mul_pos hη hμ).le
    _ = _ := by ring

omit [DecidableEq m] [DecidableEq n] in
/-- A predictor ray from $\mathcal N_2(\eta)$ satisfies the residual bound
for $\mathcal N_2(2\eta)$ throughout the root interval of Lemma 4.17.
The positive-mean requirement excludes the gap-zero endpoint. -/
theorem predictorRay_segment_bound {P : LinearProgram m n} (q : PrimalDualPotentialState P)
    {d : PrimalDualAnalyticNewtonDirections m n}
    (hd : IsSymmetricNewtonDirection P.A q.x q.ys.2 0 d)
    {η : ℝ} (hη : 0 < η) (hq : q ∈ centralNeighborhoodTwo P η) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hθb : θ ≤ predictorCorrectorStepBound η (pathFollowingMean q.x q.ys.2)
      ‖WithLp.toLp 2 (fun i => d.primal i * d.slack i)‖) :
    let u := pathFollowingRay q d θ
    0 < pathFollowingMean u.1 u.2.2 ∧
      ‖WithLp.toLp 2 (pathFollowingResidual u.1 u.2.2)‖ ≤
        (2 * η) * pathFollowingMean u.1 u.2.2 := by
  let s := q.ys.2
  let μ := pathFollowingMean q.x s
  let R := ‖WithLp.toLp 2 (fun i => d.primal i * d.slack i)‖
  have hd0 : IsSymmetricNewtonDirection P.A q.x s (0 * μ) d := by simpa only [zero_mul] using hd
  have hμ : 0 < μ := q.pathFollowingMean_pos
  have hm := (complementarity_step hd0 θ).1
  simp only [zero_mul, mul_zero, add_zero] at hm
  have hquad : θ ^ 2 * R ≤ (1 - θ) * η * μ :=
    (predictorCorrectorStepBound_spec hη hμ (norm_nonneg _)).2.2 θ ⟨hθ, hθb⟩
  change ‖WithLp.toLp 2 (pathFollowingResidual q.x s)‖ ≤ η * μ at hq
  refine ⟨?_, ?_⟩
  · change 0 < pathFollowingMean (q.x + θ • d.primal) (s + θ • d.slack)
    rw [hm]
    exact mul_pos (sub_pos.mpr hθ₁) hμ
  · change ‖WithLp.toLp 2 (pathFollowingResidual (q.x + θ • d.primal) (s + θ • d.slack))‖ ≤
      (2 * η) * pathFollowingMean (q.x + θ • d.primal) (s + θ • d.slack)
    rw [hm]
    have hr := pathFollowingResidual_step_norm_le hd0 hθ₁.le
    have hmul := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hθ₁.le)
    linarith only [hr, hmul, hquad]

/-- The full corrector of Algorithm 4.5 uses the current mean as its
complementarity target. -/
noncomputable def predictorCorrectorCorrection {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) : (n → ℝ) × ((m → ℝ) × (n → ℝ)) :=
  pathFollowingRay q (symmetricNewtonDirection P.A q.x q.ys.2
    (pathFollowingMean q.x q.ys.2)) 1

/-- The corrector estimate in **Lemma 4.16** of [ye1997interior]. A full
corrector takes a state in the radius-$1/2$ neighborhood to the radius-$1/4$
neighborhood, preserving its complementarity gap. -/
theorem predictorCorrectorCorrection_spec {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (q : PrimalDualPotentialState P)
    (hq : q ∈ centralNeighborhoodTwo P (1 / 2)) :
    let u := predictorCorrectorCorrection q
    u.1 ∈ P.primalInterior ∧ u.2 ∈ P.dualInterior ∧
      (u.1 ⬝ᵥ u.2.2 = q.gap) ∧
      ‖WithLp.toLp 2 (pathFollowingResidual u.1 u.2.2)‖ ≤
        (1 / 4) * pathFollowingMean u.1 u.2.2 := by
  let s := q.ys.2
  let μ := pathFollowingMean q.x s
  let d := symmetricNewtonDirection P.A q.x s μ
  let u := pathFollowingRay q d 1
  let R := ‖WithLp.toLp 2 (fun i => d.primal i * d.slack i)‖
  have hx : ∀ i, 0 < q.x i := (P.mem_primalInterior.mp q.primalInterior).2
  have hs : ∀ i, 0 < s i := (P.mem_dualInterior.mp q.dualInterior).2
  have hμ := q.pathFollowingMean_pos
  have hd : IsSymmetricNewtonDirection P.A q.x s μ d := symmetricNewtonDirection_spec P.A hA hx hs _
  have hd1 : IsSymmetricNewtonDirection P.A q.x s (1 * μ) d := by simpa only [one_mul] using hd
  have hnorm : ‖WithLp.toLp 2 (pathFollowingResidual q.x s)‖ ≤ (1 / 2) * μ := hq
  have hmean : ∑ i, q.x i * s i = (Fintype.card n : ℝ) * μ :=
    q.gap_eq_dotProduct.symm.trans q.gap_eq_card_mul_pathFollowingMean
  have hr := (lemma_4_15 q.x s (η := 1 / 2) hx hs hμ hmean).2.1
    (by norm_num) (by norm_num) hnorm
  have hR : R ≤ μ / 4 := by
    have hrad := (IsSymmetricNewtonDirection.product_norm_le hd1 hx hs).trans
      (mul_le_mul_of_nonneg_left hr (by positivity))
    have hsqrt : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hmul := mul_le_mul_of_nonneg_right hsqrt hμ.le
    norm_num at hrad
    linarith only [hrad, hmul]
  have hmeanRay (t : ℝ) :
      pathFollowingMean (pathFollowingRay q d t).1 (pathFollowingRay q d t).2.2 = μ := by
    change pathFollowingMean (q.x + t • d.primal) (s + t • d.slack) = μ
    rw [(complementarity_step hd1 t).1]
    ring
  have hseg (t : ℝ) (ht : t ∈ Icc 0 (1 : ℝ)) :
      let v := pathFollowingRay q d t
      0 < pathFollowingMean v.1 v.2.2 ∧
        ‖WithLp.toLp 2 (pathFollowingResidual v.1 v.2.2)‖ ≤
          (1 / 2) * pathFollowingMean v.1 v.2.2 := by
    refine ⟨by rw [hmeanRay]; exact hμ, ?_⟩
    rw [hmeanRay]
    have hray := pathFollowingResidual_step_norm_le hd1 ht.2
    have hlin := mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr ht.2)
    have hquad := mul_le_mul_of_nonneg_left hR (sq_nonneg t)
    have ht₂ : t ^ 2 ≤ t := by
      rw [sq]
      exact (mul_le_mul_of_nonneg_left ht.2 ht.1).trans_eq (mul_one _)
    have hmul := mul_le_mul_of_nonneg_right ht₂ hμ.le
    change ‖WithLp.toLp 2 (pathFollowingResidual (q.x + t • d.primal) (s + t • d.slack))‖ ≤ _
    linarith only [hray, hlin, hquad, hmul, mul_nonneg ht.1 hμ.le]
  have hpos := pathFollowingRay_pos_of_segment_bound q d (θ := 1) (η := 1 / 2)
    zero_le_one (by norm_num) hseg
  have haff := pathFollowingRay_affine q hd 1
  have hgap : u.1 ⬝ᵥ u.2.2 = q.gap := by
    change (q.x + (1 : ℝ) • d.primal) ⬝ᵥ (s + (1 : ℝ) • d.slack) = _
    have hqm : q.gap = (Fintype.card n : ℝ) * μ := q.gap_eq_card_mul_pathFollowingMean
    rw [hd.damped_dotProduct, ← q.gap_eq_dotProduct, ← hqm, sub_self, mul_zero, add_zero]
  refine ⟨P.mem_primalInterior.mpr ⟨haff.1, hpos.1⟩,
    P.mem_dualInterior.mpr ⟨haff.2, hpos.2⟩, hgap, ?_⟩
  change ‖WithLp.toLp 2 (pathFollowingResidual u.1 u.2.2)‖ ≤ (1 / 4) * pathFollowingMean u.1 u.2.2
  rw [hmeanRay]
  have hray := pathFollowingResidual_step_norm_le hd1 (θ := 1) le_rfl
  simp only [sub_self, zero_mul, one_pow, one_mul, zero_add] at hray
  have he : μ / 4 = (1 / 4 : ℝ) * μ := by ring
  exact hray.trans (hR.trans_eq he)

/-- The predictor of Algorithm 4.5 takes complementarity target zero. -/
noncomputable def predictorCorrectorPredictor {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) : PrimalDualAnalyticNewtonDirections m n :=
  symmetricNewtonDirection P.A q.x q.ys.2 0

/-- The predictor search is capped where its affine gap reaches $\epsilon$.
The allowed segment is in the radius-$1/2$ Euclidean neighborhood. Strict
positivity throughout the segment follows from its residual bound and the
positive gap cap. -/
noncomputable def predictorCorrectorDomain {P : LinearProgram m n} (q : PrimalDualPotentialState P)
    (ε : ℝ) : Set ℝ :=
  let d := predictorCorrectorPredictor q
  {θ | θ ∈ Icc 0 (1 - ε / q.gap) ∧ ∀ t ∈ Icc 0 θ,
    let u := pathFollowingRay q d t
    ‖WithLp.toLp 2 (pathFollowingResidual u.1 u.2.2)‖ ≤
      (1 / 2) * pathFollowingMean u.1 u.2.2}

/-- The tolerance-capped predictor search of Algorithm 4.5 attains its
largest admissible parameter. -/
theorem predictorCorrectorDomain_exists_isGreatest {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (hq : q ∈ centralNeighborhoodTwo P (1 / 4))
    {ε : ℝ} (hεg : ε < q.gap) : ∃ θ, IsGreatest (predictorCorrectorDomain q ε) θ := by
  let d := predictorCorrectorPredictor q
  let u := pathFollowingRay q d
  let cap := 1 - ε / q.gap
  let D := predictorCorrectorDomain q ε
  let f : ℝ → ℝ := fun t =>
    ‖WithLp.toLp 2 (pathFollowingResidual (u t).1 (u t).2.2)‖ -
      (1 / 2) * pathFollowingMean (u t).1 (u t).2.2
  have hcap : 0 ≤ cap := (sub_pos.mpr ((div_lt_one q.gap_pos).2 hεg)).le
  have hD0 : 0 ∈ D := by
    refine ⟨⟨le_rfl, hcap⟩, fun t ht => ?_⟩
    have hzero : t = 0 := le_antisymm ht.2 ht.1
    rw [hzero]
    have hq' : ‖WithLp.toLp 2 (pathFollowingResidual q.x q.ys.2)‖ ≤
        (1 / 2) * pathFollowingMean q.x q.ys.2 := hq.trans
      (by linarith only [q.pathFollowingMean_pos.le])
    simpa only [pathFollowingRay, zero_smul, add_zero] using hq'
  have hxc (i : n) : Continuous (fun t => (u t).1 i) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hsc (i : n) : Continuous (fun t => (u t).2.2 i) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hμc : Continuous (fun t => pathFollowingMean (u t).1 (u t).2.2) := by
    change Continuous (fun t => (∑ i, (u t).1 i * (u t).2.2 i) / (Fintype.card n : ℝ))
    exact (continuous_finsetSum _ (fun i _ => (hxc i).mul (hsc i))).div_const _
  have hrc : Continuous (fun t => pathFollowingResidual (u t).1 (u t).2.2) := by
    exact continuous_pi (fun i => ((hxc i).mul (hsc i)).sub hμc)
  have hrcLp : Continuous (fun t => (WithLp.toLp 2 (pathFollowingResidual (u t).1 (u t).2.2) :
      EuclideanSpace ℝ n)) :=
    (PiLp.continuous_toLp 2 (fun _ : n => ℝ)).comp hrc
  have hfc : Continuous f := hrcLp.norm.sub (continuous_const.mul hμc)
  have hDeq : D = Icc 0 cap ∩ ⋂ a : Icc (0 : ℝ) 1, {t : ℝ | f (a.val * t) ≤ 0} := by
    ext t
    change (t ∈ Icc 0 cap ∧ ∀ y ∈ Icc 0 t, (‖WithLp.toLp 2
      (pathFollowingResidual (u y).1 (u y).2.2)‖ ≤ (1 / 2) *
      pathFollowingMean (u y).1 (u y).2.2)) ↔ _
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine and_congr_right fun ht => ⟨?_, ?_⟩
    · intro h a
      have ha : a.val * t ∈ Icc 0 t :=
        ⟨mul_nonneg a.property.1 ht.1,
          (mul_le_mul_of_nonneg_right a.property.2 ht.1).trans_eq (one_mul _)⟩
      exact sub_nonpos.mpr (h _ ha)
    · intro h y hy
      by_cases ht0 : t = 0
      · have hy0 : y = 0 := le_antisymm (ht0 ▸ hy.2) hy.1
        have he : (0 : ℝ) * t = y := by rw [zero_mul, hy0]
        exact sub_nonpos.mp (he ▸ h ⟨0, le_rfl, zero_le_one⟩)
      · have htpos := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        let a : Icc (0 : ℝ) 1 := ⟨y / t, div_nonneg hy.1 ht.1, (div_le_one htpos).2 hy.2⟩
        have he : a.val * t = y := div_mul_cancel₀ _ ht0
        exact sub_nonpos.mp (he ▸ h a)
  have hDc : IsClosed D := by
    rw [hDeq]
    exact isClosed_Icc.inter (isClosed_iInter fun a =>
      isClosed_le (hfc.comp (continuous_const.mul continuous_id)) continuous_const)
  have hDcompact : IsCompact D := isCompact_Icc.of_isClosed_subset hDc (fun _ ht => ht.1)
  obtain ⟨θ, hθ, hmax⟩ := hDcompact.exists_isMaxOn ⟨0, hD0⟩ continuousOn_id
  exact ⟨θ, hθ, fun _ ht => isMaxOn_iff.mp hmax _ ht⟩

/-- **Lemma 4.17** of [ye1997interior], with the tolerance cap. Let $(x,s)\in\mathcal N_2(1/4)$
have gap above the tolerance $\epsilon$, and let $\bar\theta$ be the greatest parameter of the
capped predictor search. Then
$$\bar\theta\ge\min\Bigl\{1-\frac{\epsilon}{x^Ts},\ \frac{2}{1+\sqrt{1+4\|Pq/\mu\|/\eta}}\Bigr\}.$$

**Reading.** The source bounds $\bar\theta$ by the root alone. With the tolerance cap of
`Ye.IsPredictorCorrectorIteration`, the step cannot exceed the cap, and the bound is the
minimum of the two; the root bounds every step that continues above tolerance. -/
theorem lemma_4_17 {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A)
    (q : PrimalDualPotentialState P) (hq : q ∈ centralNeighborhoodTwo P (1 / 4))
    {ε θ : ℝ} (hε : 0 < ε) (hεg : ε < q.gap)
    (hθ : IsGreatest (predictorCorrectorDomain q ε) θ) :
    let d := predictorCorrectorPredictor q
    min (1 - ε / q.gap)
      (predictorCorrectorStepBound (1 / 4) (pathFollowingMean q.x q.ys.2)
        ‖WithLp.toLp 2 (fun i => d.primal i * d.slack i)‖) ≤ θ := by
  let d := predictorCorrectorPredictor q
  let μ := pathFollowingMean q.x q.ys.2
  let R := ‖WithLp.toLp 2 (fun i => d.primal i * d.slack i)‖
  let cap := 1 - ε / q.gap
  let b := predictorCorrectorStepBound (1 / 4) μ R
  let t₀ := min cap b
  have hcap : 0 ≤ cap := (sub_pos.mpr ((div_lt_one q.gap_pos).2 hεg)).le
  have hcap₁ : cap < 1 := sub_lt_self _ (div_pos hε q.gap_pos)
  have hb : 0 < b := (predictorCorrectorStepBound_spec (by norm_num)
    q.pathFollowingMean_pos (norm_nonneg _)).1
  have hd : IsSymmetricNewtonDirection P.A q.x q.ys.2 0 d :=
    symmetricNewtonDirection_spec P.A hA q.primalInterior.2 q.dualInterior.2 0
  apply hθ.2
  change t₀ ∈ predictorCorrectorDomain q ε
  refine ⟨⟨le_min hcap hb.le, min_le_left _ _⟩, fun t ht => ?_⟩
  have h := predictorRay_segment_bound q hd (by norm_num) hq ht.1
    ((ht.2.trans (min_le_left _ _)).trans_lt hcap₁) (ht.2.trans (min_le_right _ _))
  norm_num at h
  exact h.2

/-- Every parameter in the capped predictor domain yields a strictly
feasible state in the radius-$1/2$ neighborhood, with gap
$(1-\theta)$ times the original gap. -/
theorem predictorCorrectorPredictor_spec {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (q : PrimalDualPotentialState P)
    {ε θ : ℝ} (hε : 0 < ε) (hθ : θ ∈ predictorCorrectorDomain q ε) :
    let d := predictorCorrectorPredictor q
    let u := pathFollowingRay q d θ
    u.1 ∈ P.primalInterior ∧ u.2 ∈ P.dualInterior ∧
      u.1 ⬝ᵥ u.2.2 = (1 - θ) * q.gap ∧
      ‖WithLp.toLp 2 (pathFollowingResidual u.1 u.2.2)‖ ≤
        (1 / 2) * pathFollowingMean u.1 u.2.2 := by
  let s := q.ys.2
  let μ := pathFollowingMean q.x s
  let d := predictorCorrectorPredictor q
  let u := pathFollowingRay q d θ
  have hd : IsSymmetricNewtonDirection P.A q.x s 0 d :=
    symmetricNewtonDirection_spec P.A hA q.primalInterior.2 q.dualInterior.2 0
  have hd0 : IsSymmetricNewtonDirection P.A q.x s (0 * μ) d := by simpa only [zero_mul] using hd
  have hcap : θ ≤ 1 - ε / q.gap := hθ.1.2
  have hθ₁ : θ < 1 := hcap.trans_lt (sub_lt_self _ (div_pos hε q.gap_pos))
  have hmean (t : ℝ) : pathFollowingMean (pathFollowingRay q d t).1
      (pathFollowingRay q d t).2.2 = (1 - t) * μ := by
    simpa only [pathFollowingRay, zero_mul, mul_zero, add_zero] using (complementarity_step hd0 t).1
  have hpos := pathFollowingRay_pos_of_segment_bound q d hθ.1.1
    (by norm_num : (1 / 2 : ℝ) < 1) fun t ht => by
      refine ⟨?_, hθ.2 t ht⟩
      rw [hmean]
      exact mul_pos (sub_pos.mpr (ht.2.trans_lt hθ₁)) q.pathFollowingMean_pos
  have haff := pathFollowingRay_affine q hd θ
  have hgap : u.1 ⬝ᵥ u.2.2 = (1 - θ) * q.gap := by
    change (q.x + θ • d.primal) ⬝ᵥ (s + θ • d.slack) = _
    rw [hd.damped_dotProduct, q.gap_eq_dotProduct]
    simp only [mul_zero, zero_sub]
    ring
  exact ⟨P.mem_primalInterior.mpr ⟨haff.1, hpos.1⟩,
    P.mem_dualInterior.mpr ⟨haff.2, hpos.2⟩, hgap, hθ.2 θ ⟨hθ.1.1, le_rfl⟩⟩

/-- **Algorithm 4.5** of [ye1997interior], one iteration with gap tolerance $\epsilon$. The
predictor uses the greatest parameter $\bar\theta$ such that the segment $[0,\bar\theta]$ of the
predictor ray stays in $\mathcal N_2(1/2)$ and the gap stays at least $\epsilon$; then one full
corrector step follows. A state with gap at most $\epsilon$ is kept fixed.

**Reading.** The source takes the largest $\bar\theta$ with the segment in $\mathcal N_2(2\eta)$.
The neighborhood consists of strictly positive pairs, so the supremum is not attained when
the ray reaches a solution with zero gap. The search is therefore capped at the parameter
$1-\epsilon/(x^Ts)$ where the gap reaches the tolerance. -/
def IsPredictorCorrectorIteration (P : LinearProgram m n) (ε : ℝ)
    (q qNext : PrimalDualPotentialState P) : Prop :=
  (q.gap ≤ ε ∧ qNext = q) ∨
    (ε < q.gap ∧ ∃ θ, IsGreatest (predictorCorrectorDomain q ε) θ ∧
      ∃ p : PrimalDualPotentialState P, p ∈ centralNeighborhoodTwo P (1 / 2) ∧
        p.x = (pathFollowingRay q (predictorCorrectorPredictor q) θ).1 ∧
        p.ys = (pathFollowingRay q (predictorCorrectorPredictor q) θ).2 ∧
        qNext.x = (predictorCorrectorCorrection p).1 ∧
        qNext.ys = (predictorCorrectorCorrection p).2)

/-- Every state in the narrow neighborhood admits an iteration whose result
is again in that neighborhood. -/
theorem exists_predictorCorrectorIteration {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A)
    {ε : ℝ} (hε : 0 < ε) (q : PrimalDualPotentialState P)
    (hq : q ∈ centralNeighborhoodTwo P (1 / 4)) :
    ∃ next : {v : PrimalDualPotentialState P // v ∈ centralNeighborhoodTwo P (1 / 4)},
      IsPredictorCorrectorIteration P ε q next.1 := by
  by_cases htol : q.gap ≤ ε
  · exact ⟨⟨q, hq⟩, Or.inl ⟨htol, rfl⟩⟩
  have hbefore : ε < q.gap := lt_of_not_ge htol
  obtain ⟨θ, hθ⟩ := predictorCorrectorDomain_exists_isGreatest q hq hbefore
  let u := pathFollowingRay q (predictorCorrectorPredictor q) θ
  obtain ⟨hx, hy, _, hres⟩ := predictorCorrectorPredictor_spec hA q hε hθ.1
  let p : PrimalDualPotentialState P := ⟨u.1, u.2, hx, hy⟩
  have hp : p ∈ centralNeighborhoodTwo P (1 / 2) := hres
  let v := predictorCorrectorCorrection p
  obtain ⟨hvx, hvy, _, hvres⟩ := predictorCorrectorCorrection_spec hA p hp
  let next : PrimalDualPotentialState P := ⟨v.1, v.2, hvx, hvy⟩
  exact ⟨⟨next, hvres⟩, Or.inr ⟨hbefore, θ, hθ, p, hp, rfl, rfl, rfl, rfl⟩⟩

private noncomputable def predictorCorrectorCertifiedRun (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4)) :
    ℕ → {q : PrimalDualPotentialState P // q ∈ centralNeighborhoodTwo P (1 / 4)} :=
  fun k => Nat.rec ⟨q₀, hq₀⟩
    (fun _ q => Classical.choose (exists_predictorCorrectorIteration hA hε q.1 q.2)) k

/-- **Algorithm 4.5** of [ye1997interior]. Each step maximizes the
predictor prefix up to the gap tolerance and then applies one full corrector. -/
noncomputable def predictorCorrectorRun (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    {ε : ℝ} (hε : 0 < ε) (q₀ : PrimalDualPotentialState P)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4)) : ℕ → PrimalDualPotentialState P :=
  fun k => (predictorCorrectorCertifiedRun P hA hε q₀ hq₀ k).1

/-- The predictor–corrector run starts at the supplied state. -/
@[simp] theorem predictorCorrectorRun_zero (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε) (q₀ : PrimalDualPotentialState P)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4)) :
    predictorCorrectorRun P hA hε q₀ hq₀ 0 = q₀ := rfl

/-- A successor of the run obeys the predictor–corrector iteration rule. -/
theorem predictorCorrectorRun_succ_iteration (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε) (q₀ : PrimalDualPotentialState P)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4)) (k : ℕ) :
    IsPredictorCorrectorIteration P ε (predictorCorrectorRun P hA hε q₀ hq₀ k)
      (predictorCorrectorRun P hA hε q₀ hq₀ (k + 1)) :=
  let q := predictorCorrectorCertifiedRun P hA hε q₀ hq₀ k
  Classical.choose_spec (exists_predictorCorrectorIteration hA hε q.1 q.2)

/-- **Lemma 4.16** of [ye1997interior]. Every completed iterate lies in
the radius-$1/4$ Euclidean neighborhood of the central path. -/
theorem lemma_4_16 (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    {ε : ℝ} (hε : 0 < ε) (q₀ : PrimalDualPotentialState P)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4)) (k : ℕ) :
    predictorCorrectorRun P hA hε q₀ hq₀ k ∈ centralNeighborhoodTwo P (1 / 4) :=
  (predictorCorrectorCertifiedRun P hA hε q₀ hq₀ k).2

omit [Fintype m] [Fintype n] [Nonempty n] [DecidableEq m] [DecidableEq n] in
/-- The uniform predictor bound in the proof of Theorem 4.18. -/
noncomputable def predictorCorrectorUniformStep (N : ℕ) : ℝ :=
  2 / (1 + Real.sqrt (1 + 4 * Real.sqrt 2 * (N : ℝ)))

/-- The dimension-dependent bound is at most the current predictor root
through the quadratic product estimate of Lemmas 4.14 and 4.15. -/
theorem predictorCorrectorUniformStep_le_bound {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (q : PrimalDualPotentialState P) :
    let d := predictorCorrectorPredictor q
    predictorCorrectorUniformStep (Fintype.card n) ≤
      predictorCorrectorStepBound (1 / 4) (pathFollowingMean q.x q.ys.2)
        ‖WithLp.toLp 2 (fun i => d.primal i * d.slack i)‖ := by
  let s := q.ys.2
  let μ := pathFollowingMean q.x s
  let N : ℝ := Fintype.card n
  let d := predictorCorrectorPredictor q
  let R := ‖WithLp.toLp 2 (fun i => d.primal i * d.slack i)‖
  have hx : ∀ i, 0 < q.x i := (P.mem_primalInterior.mp q.primalInterior).2
  have hs : ∀ i, 0 < s i := (P.mem_dualInterior.mp q.dualInterior).2
  have hμ : 0 < μ := q.pathFollowingMean_pos
  have hd : IsSymmetricNewtonDirection P.A q.x s 0 d :=
    symmetricNewtonDirection_spec P.A hA hx hs 0
  have hd0 : IsSymmetricNewtonDirection P.A q.x s (0 * μ) d := by simpa only [zero_mul] using hd
  have hmean : ∑ i, q.x i * s i = N * μ :=
    q.gap_eq_dotProduct.symm.trans q.gap_eq_card_mul_pathFollowingMean
  have hr := (lemma_4_15 q.x s (η := 1 / 4) hx hs hμ hmean).1
  have hR : R ≤ Real.sqrt 2 / 4 * (N * μ) := by
    have h := IsSymmetricNewtonDirection.product_norm_le hd0 hx hs
    rw [hr] at h
    exact h
  have hrat : 4 * R / ((1 / 4) * μ) ≤ 4 * Real.sqrt 2 * N :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 4) * μ)).2 (by nlinarith only [hR])
  have hz : Real.sqrt (1 + 4 * R / ((1 / 4) * μ)) ≤ Real.sqrt (1 + 4 * Real.sqrt 2 * N) :=
    Real.sqrt_le_sqrt (add_le_add_right hrat 1)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (add_le_add_right hz 1)

/-- Every iteration still above the gap tolerance contracts the gap by
at least the uniform predictor fraction. -/
theorem IsPredictorCorrectorIteration.gap_contracts {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    {q next : PrimalDualPotentialState P} (hq : q ∈ centralNeighborhoodTwo P (1 / 4))
    (h : IsPredictorCorrectorIteration P ε q next) (hnext : ε < next.gap) :
    next.gap ≤ (1 - predictorCorrectorUniformStep (Fintype.card n)) * q.gap := by
  rcases h with ⟨hstop, rfl⟩ | ⟨hbefore, θ, hθ, p, hp, hpx, hpy, hnx, hny⟩
  · exact (hnext.not_ge hstop).elim
  let d := predictorCorrectorPredictor q
  let b := predictorCorrectorStepBound (1 / 4) (pathFollowingMean q.x q.ys.2)
    ‖WithLp.toLp 2 (fun i => d.primal i * d.slack i)‖
  have hgapPred : p.gap = (1 - θ) * q.gap := by
    rw [p.gap_eq_dotProduct, hpx, hpy]
    exact (predictorCorrectorPredictor_spec hA q hε hθ.1).2.2.1
  have hgapNext : next.gap = p.gap := by
    rw [next.gap_eq_dotProduct, hnx, hny]
    exact (predictorCorrectorCorrection_spec hA p hp).2.2.1
  have hgap : next.gap = (1 - θ) * q.gap := hgapNext.trans hgapPred
  have hbeforecap : θ < 1 - ε / q.gap := by
    rw [hgap, ← div_lt_iff₀ q.gap_pos] at hnext
    linarith only [hnext]
  have hmin : min (1 - ε / q.gap) b ≤ θ := lemma_4_17 hA q hq hε hbefore hθ
  have hb : b ≤ θ := (min_le_iff.mp hmin).resolve_left (not_le.mpr hbeforecap)
  have hu : predictorCorrectorUniformStep (Fintype.card n) ≤ θ :=
    (predictorCorrectorUniformStep_le_bound hA q).trans hb
  rw [hgap]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hu 1) q.gap_pos.le

/-- The exact iteration count using the uniform predictor parameter in the
proof of Theorem 4.18. -/
theorem predictorCorrectorRun_reaches_gap_le (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    {ε : ℝ} (hε : 0 < ε) (q₀ : PrimalDualPotentialState P)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4)) :
    let κ := predictorCorrectorUniformStep (Fintype.card n)
    ∃ k ≤ ⌈Real.log (q₀.gap / ε) / κ⌉₊, (predictorCorrectorRun P hA hε q₀ hq₀ k).gap ≤ ε := by
  let κ := predictorCorrectorUniformStep (Fintype.card n)
  let q := predictorCorrectorRun P hA hε q₀ hq₀
  let K : ℕ := ⌈Real.log (q₀.gap / ε) / κ⌉₊
  have hκ : 0 < κ := by dsimp only [κ, predictorCorrectorUniformStep]; positivity
  have hK : Real.log (q₀.gap / ε) ≤ (K : ℝ) * κ := (div_le_iff₀ hκ).mp (Nat.le_ceil _)
  change ∃ k ≤ K, (q k).gap ≤ ε
  by_contra! hnone
  have hdesc (k : ℕ) (hk : k ≤ K) :
      Real.log (q k).gap ≤ Real.log q₀.gap - (k : ℝ) * κ := by
    induction k with
    | zero => simp [q]
    | succ k ih =>
      have hstep := (predictorCorrectorRun_succ_iteration P hA hε q₀ hq₀ k).gap_contracts
        hA hε (lemma_4_16 P hA hε q₀ hq₀ k) (hnone (k + 1) hk)
      have hratio : (q (k + 1)).gap / (q k).gap ≤ 1 - κ :=
        (div_le_iff₀ (q k).gap_pos).2 hstep
      have hlog := Real.log_le_sub_one_of_pos (div_pos (q (k + 1)).gap_pos (q k).gap_pos)
      rw [Real.log_div (q (k + 1)).gap_pos.ne' (q k).gap_pos.ne'] at hlog
      have hprev := ih ((Nat.le_succ k).trans hk)
      push_cast
      linarith only [hprev, hratio, hlog]
  have hlog := Real.log_lt_log hε (hnone K le_rfl)
  rw [Real.log_div q₀.gap_pos.ne' hε.ne'] at hK
  linarith only [hK, hlog, hdesc K le_rfl]

/-- **Theorem 4.18** of [ye1997interior]. From the radius-$1/4$ Euclidean
neighborhood the predictor–corrector run reaches the gap tolerance in at
most $\lceil 2\sqrt n\log(g_0/\epsilon)\rceil_+$ iterations. -/
theorem theorem_4_18 (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    {ε : ℝ} (hε : 0 < ε) (q₀ : PrimalDualPotentialState P)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4)) :
    ∃ k ≤ ⌈2 * Real.sqrt (Fintype.card n : ℝ) * Real.log (q₀.gap / ε)⌉₊,
      (predictorCorrectorRun P hA hε q₀ hq₀ k).gap ≤ ε := by
  let N : ℝ := Fintype.card n
  let κ := predictorCorrectorUniformStep (Fintype.card n)
  let L := Real.log (q₀.gap / ε)
  by_cases htol : q₀.gap ≤ ε
  · exact ⟨0, Nat.zero_le _, by rwa [predictorCorrectorRun_zero]⟩
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hε).2 (le_of_not_ge htol))
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hsqrtN : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hN
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hrad : 1 + 4 * Real.sqrt 2 * N ≤ 9 * N := by
    have h := mul_le_mul_of_nonneg_right hsqrt2 (zero_le_one.trans hN)
    linarith only [hN, h]
  have hs := Real.sqrt_le_sqrt hrad
  have h9 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), h9] at hs
  have hκ : κ⁻¹ ≤ 2 * Real.sqrt N := by
    change (2 / (1 + Real.sqrt (1 + 4 * Real.sqrt 2 * N)))⁻¹ ≤ _
    rw [inv_div]
    linarith only [hs, hsqrtN]
  have hbound : L / κ ≤ 2 * Real.sqrt N * L := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hκ hL
  obtain ⟨k, hk, hdone⟩ := predictorCorrectorRun_reaches_gap_le P hA hε q₀ hq₀
  exact ⟨k, hk.trans (Nat.ceil_le_ceil hbound), hdone⟩

end Ye
