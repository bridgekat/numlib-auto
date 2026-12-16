/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section05.PredictorCorrector
import NumlibSurface.Texts.Ye.Chapter07.Section03.Support

/-!
# Ye, Section 7.3.1: The predictor step for the monotone LCP

The predictor step of [ye1997interior] for a monotone LCP moves along the Newton ray as far
as the neighborhood $\mathcal N_2(\eta+\tau)$ allows. Monotonicity adds only a nonnegative
quadratic term to the mean, so the step length is bounded below as for LP.

## Main definitions

* `Ye.lcpNewtonRay`: the primal–slack ray of a Newton direction.
* `Ye.lcpPredictorDomain`: the closed admissible predictor prefix.

## Main results

* Lemma 7.7, `Ye.lemma_7_7`: the greatest step is at least
  $2/(1+\sqrt{1+4\|\delta\|/\tau})$.
* Equation (7.17), `Ye.lcpPredictor_step_deficit`: the untraversed fraction of the step is at
  most $\|D_xd_s\|/(\tau\mu)$.

## Deviations from the source

* **Lemma 7.7** (reading). The prefix is closed and may end at an exact complementary solution,
  where the strict neighborhood has no largest step. See `Ye.lcpPredictorDomain`.
-/

open Matrix Set
open scoped Matrix BigOperators Topology

namespace Ye

variable {n : Type*} [Fintype n] [Nonempty n]

/-- The affine primal–slack ray of the LCP predictor or corrector. -/
def lcpNewtonRay (x s : n → ℝ) (d : PrimalDualAnalyticNewtonDirections PEmpty n) (θ : ℝ) :
    (n → ℝ) × (n → ℝ) :=
  (x + θ • d.primal, s + θ • d.slack)

/-- Along the LCP Newton ray, subtracting the mean leaves only the scaled old
residual and the centered quadratic product. -/
theorem IsLCPNewtonDirection.mean_residual {M : Matrix n n ℝ} {x s : n → ℝ} {t : ℝ}
    {d : PrimalDualAnalyticNewtonDirections PEmpty n} (hd : IsLCPNewtonDirection M x s t d)
    (θ : ℝ) :
    let u := lcpNewtonRay x s d θ
    pathFollowingMean u.1 u.2 = (1 - θ) * pathFollowingMean x s + θ * t +
      θ ^ 2 * pathFollowingMean d.primal d.slack ∧
    pathFollowingResidual u.1 u.2 =
      (1 - θ) • pathFollowingResidual x s + θ ^ 2 • pathFollowingResidual d.primal d.slack := by
  intro u
  have hc (i : n) : u.1 i * u.2 i = (1 - θ) * (x i * s i) + θ * t +
      θ ^ 2 * (d.primal i * d.slack i) := by
    change (x i + θ * d.primal i) * (s i + θ * d.slack i) = _
    nlinarith only [congrArg (θ * ·) (hd.complementarity i)]
  have hm : pathFollowingMean u.1 u.2 = (1 - θ) * pathFollowingMean x s + θ * t +
      θ ^ 2 * pathFollowingMean d.primal d.slack := by
    have hN : (Fintype.card n : ℝ) ≠ 0 := by positivity
    unfold pathFollowingMean
    simp only [dotProduct, hc, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
  refine ⟨hm, ?_⟩
  funext i
  simp only [pathFollowingResidual, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, hm]
  ring

/-- Subtracting the mean from a coordinate product contracts the Euclidean norm. -/
theorem lcpCenteredProduct_norm_le (x s : n → ℝ) :
    ‖WithLp.toLp 2 (pathFollowingResidual x s)‖ ≤ ‖WithLp.toLp 2 (fun j ↦ x j * s j)‖ := by
  let μ := pathFollowingMean x s
  let N : ℝ := Fintype.card n
  have hN : 0 < N := by positivity
  have he : ∑ j, x j * s j = N * μ := by
    change _ = N * ((∑ j, x j * s j) / N)
    rw [mul_div_cancel₀ _ hN.ne']
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  change ∑ j, (x j * s j - μ) ^ 2 ≤ ∑ j, (x j * s j) ^ 2
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcross : (∑ j, 2 * (x j * s j) * μ) = (2 * μ) * ∑ j, x j * s j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcross]
  change (∑ j, (x j * s j) ^ 2) - 2 * μ * (∑ j, x j * s j) + N * μ ^ 2 ≤ _
  rw [he]
  nlinarith only [mul_nonneg hN.le (sq_nonneg μ)]

/-- The radius along the predictor ray is bounded by the first-order residual
and the raw second-order product. -/
theorem IsLCPNewtonDirection.residual_norm_le {M : Matrix n n ℝ} {x s : n → ℝ} {t : ℝ}
    {d : PrimalDualAnalyticNewtonDirections PEmpty n} (hd : IsLCPNewtonDirection M x s t d)
    {θ : ℝ} (hθ : θ ≤ 1) :
    let u := lcpNewtonRay x s d θ
    ‖WithLp.toLp 2 (pathFollowingResidual u.1 u.2)‖ ≤
      (1 - θ) * ‖WithLp.toLp 2 (pathFollowingResidual x s)‖ +
        θ ^ 2 * ‖WithLp.toLp 2 (fun i ↦ d.primal i * d.slack i)‖ := by
  intro u
  rw [(hd.mean_residual θ).2, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
  apply (norm_add_le _ _).trans
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hθ),
    abs_of_nonneg (sq_nonneg θ)]
  gcongr
  exact lcpCenteredProduct_norm_le _ _

/-- The closed admissible predictor prefix for the LCP extension of Algorithm
4.5 in §7.3.1 of [ye1997interior]. A zero-mean boundary endpoint is allowed so that an exact
solution can terminate the iteration.

**Reading.** The source takes the largest $\theta$ with the predicted pair in the neighborhood
$\mathcal N_2(\eta+\tau)$ of strictly positive pairs, which does not exist when the ray reaches
an exact solution. The prefix is therefore closed, and its endpoint may be such a solution. -/
noncomputable def lcpPredictorDomain {M : Matrix n n ℝ} {q : n → ℝ}
    (a : LCPPathFollowingState M q) (d : PrimalDualAnalyticNewtonDirections PEmpty n) (r : ℝ) :
    Set ℝ :=
  {θ | θ ∈ Icc 0 1 ∧ ∀ t ∈ Icc 0 θ,
    let u := lcpNewtonRay a.x a.s d t
    ‖WithLp.toLp 2 (pathFollowingResidual u.1 u.2)‖ ≤ r * pathFollowingMean u.1 u.2}

omit [Nonempty n] in
/-- The admissible predictor prefix attains a greatest step parameter. -/
theorem lcpPredictorDomain_exists_isGreatest {M : Matrix n n ℝ} {q : n → ℝ}
    (a : LCPPathFollowingState M q) (d : PrimalDualAnalyticNewtonDirections PEmpty n)
    {r : ℝ} (ha : a ∈ lcpCentralNeighborhoodTwo r) :
    ∃ θ, IsGreatest (lcpPredictorDomain a d r) θ := by
  let D := lcpPredictorDomain a d r
  let u := lcpNewtonRay a.x a.s d
  let f : ℝ → ℝ := fun t ↦
    ‖WithLp.toLp 2 (pathFollowingResidual (u t).1 (u t).2)‖ - r * pathFollowingMean (u t).1 (u t).2
  have h0 : 0 ∈ D := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun t ht ↦ ?_⟩
    rw [le_antisymm ht.2 ht.1]
    simpa only [lcpNewtonRay, zero_smul, add_zero, lcpCentralNeighborhoodTwo,
      Set.mem_ofPred_eq, LCPPathFollowingState.mean] using ha
  have hxc (i : n) : Continuous (fun t ↦ (u t).1 i) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hsc (i : n) : Continuous (fun t ↦ (u t).2 i) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hμc : Continuous (fun t ↦ pathFollowingMean (u t).1 (u t).2) := by
    change Continuous (fun t ↦ (∑ i, (u t).1 i * (u t).2 i) / (Fintype.card n : ℝ))
    exact (continuous_finsetSum _ (fun i _ ↦ (hxc i).mul (hsc i))).div_const _
  have hrc : Continuous (fun t ↦ pathFollowingResidual (u t).1 (u t).2) :=
    continuous_pi (fun i ↦ ((hxc i).mul (hsc i)).sub hμc)
  have hfc : Continuous f :=
    ((PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).comp hrc).norm.sub (continuous_const.mul hμc)
  have hDeq : D = Icc 0 1 ∩ ⋂ a : Icc (0 : ℝ) 1, {t | f (a.val * t) ≤ 0} := by
    ext t
    change (t ∈ Icc 0 1 ∧ ∀ y ∈ Icc 0 t,
      ‖WithLp.toLp 2 (pathFollowingResidual (u y).1 (u y).2)‖ ≤
        r * pathFollowingMean (u y).1 (u y).2) ↔ _
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine and_congr_right fun ht ↦ ⟨?_, ?_⟩
    · intro H a
      have ha : a.val * t ∈ Icc 0 t :=
        ⟨mul_nonneg a.property.1 ht.1,
          (mul_le_mul_of_nonneg_right a.property.2 ht.1).trans_eq (one_mul _)⟩
      exact sub_nonpos.mpr (H _ ha)
    · intro H y hy
      by_cases hzero : t = 0
      · have hy0 : y = 0 := le_antisymm (hzero ▸ hy.2) hy.1
        have he : (0 : ℝ) * t = y := by rw [zero_mul, hy0]
        exact sub_nonpos.mp (he ▸ H ⟨0, le_rfl, zero_le_one⟩)
      · have htpos := lt_of_le_of_ne ht.1 (Ne.symm hzero)
        let a : Icc (0 : ℝ) 1 := ⟨y / t, div_nonneg hy.1 ht.1, (div_le_one htpos).2 hy.2⟩
        have he : a.val * t = y := div_mul_cancel₀ _ hzero
        exact sub_nonpos.mp (he ▸ H a)
  have hDc : IsClosed D := by
    rw [hDeq]
    exact isClosed_Icc.inter (isClosed_iInter fun a ↦
      isClosed_le (hfc.comp (continuous_const.mul continuous_id)) continuous_const)
  obtain ⟨θ, hθ, hmax⟩ :=
    (isCompact_Icc.of_isClosed_subset hDc (fun _ ht ↦ ht.1)).exists_isMaxOn ⟨0, h0⟩ continuousOn_id
  exact ⟨θ, hθ, fun _ ht ↦ isMaxOn_iff.mp hmax _ ht⟩

/-- **Lemma 7.7** of [ye1997interior]. In the closed predictor prefix, the
greatest step is at least the positive root stated in the text. Monotonicity
only increases the mean through the nonnegative quadratic gap term. -/
theorem lemma_7_7 {M : Matrix n n ℝ} {q : n → ℝ}
    (a : LCPPathFollowingState M q) {d : PrimalDualAnalyticNewtonDirections PEmpty n}
    (hd : IsLCPNewtonDirection M a.x a.s 0 d) (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {η τ θ : ℝ} (hη : 0 ≤ η) (hτ : 0 < τ)
    (ha : a ∈ lcpCentralNeighborhoodTwo η)
    (hθ : IsGreatest (lcpPredictorDomain a d (η + τ)) θ) :
    predictorCorrectorStepBound τ a.mean ‖WithLp.toLp 2 (fun i ↦ d.primal i * d.slack i)‖
      ≤ θ := by
  let R := ‖WithLp.toLp 2 (fun i ↦ d.primal i * d.slack i)‖
  let b := predictorCorrectorStepBound τ a.mean R
  obtain ⟨hb, hb₁, hsafe⟩ := predictorCorrectorStepBound_spec hτ a.mean_pos (norm_nonneg _ : 0 ≤ R)
  apply hθ.2
  refine ⟨⟨hb.le, hb₁⟩, fun t ht ↦ ?_⟩
  have ht₁ : t ≤ 1 := ht.2.trans hb₁
  have hrad : 0 ≤ η + τ := add_nonneg hη hτ.le
  have hquad := hsafe t ht
  have hres := hd.residual_norm_le ht₁
  have hlin := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht₁)
  have hm := (hd.mean_residual t).1
  have hμmono : 0 ≤ pathFollowingMean d.primal d.slack :=
    div_nonneg (hd.dot_nonneg hM) (by positivity)
  have hμ : (1 - t) * a.mean ≤
      pathFollowingMean (lcpNewtonRay a.x a.s d t).1 (lcpNewtonRay a.x a.s d t).2 := by
    rw [hm]
    simp only [mul_zero, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg t) hμmono)
  calc
    _ ≤ (1 - t) * (η * a.mean) + (1 - t) * τ * a.mean := (hres.trans (add_le_add hlin hquad))
    _ = (η + τ) * ((1 - t) * a.mean) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hμ hrad


/-- **Equation (7.17)** of [ye1997interior]. The untraversed fraction of the
predictor step is at most the direction-product norm divided by $\tau\mu$. -/
theorem lcpPredictor_step_deficit {M : Matrix n n ℝ} {q : n → ℝ}
    (a : LCPPathFollowingState M q) {d : PrimalDualAnalyticNewtonDirections PEmpty n}
    (hd : IsLCPNewtonDirection M a.x a.s 0 d) (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {η τ θ : ℝ} (hη : 0 ≤ η) (hτ : 0 < τ)
    (ha : a ∈ lcpCentralNeighborhoodTwo η)
    (hθ : IsGreatest (lcpPredictorDomain a d (η + τ)) θ) :
    1 - θ ≤ ‖WithLp.toLp 2 (fun i ↦ d.primal i * d.slack i)‖ / (τ * a.mean) := by
  let R := ‖WithLp.toLp 2 (fun i ↦ d.primal i * d.slack i)‖
  let k := R / (τ * a.mean)
  have hk : 0 ≤ k := div_nonneg (norm_nonneg _) (mul_pos hτ a.mean_pos).le
  have hs : Real.sqrt (1 + 4 * k) ≤ 1 + 2 * k := by
    refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    nlinarith only [sq_nonneg k]
  have h1 : 1 - k ≤ 2 / (2 + 2 * k) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [sq_nonneg k]
  have h2 : 2 / (2 + 2 * k) ≤ predictorCorrectorStepBound τ a.mean R := by
    apply div_le_div_of_nonneg_left (by norm_num)
    · positivity
    · rw [mul_div_assoc]
      change 1 + Real.sqrt (1 + 4 * k) ≤ 2 + 2 * k
      linarith only [hs]
  have h3 := lemma_7_7 a hd hM hη hτ ha hθ
  change 1 - θ ≤ k
  exact sub_le_comm.mp (h1.trans (h2.trans h3))

private theorem affine_pos_of_positive_products {a b p q θ : ℝ}
    (ha : 0 < a) (hθ : 0 ≤ θ)
    (hprod : ∀ t ∈ Icc 0 θ, 0 < (a + t * p) * (b + t * q)) : 0 < a + θ * p := by
  by_contra! h
  have hp : p < 0 := by
    by_contra! hn
    linarith only [ha, h, mul_nonneg hθ hn]
  let t := a / (-p)
  have hn : 0 < -p := neg_pos.mpr hp
  have ht : t ∈ Icc 0 θ := ⟨div_nonneg ha.le hn.le, (div_le_iff₀ hn).mpr (by linarith only [h])⟩
  have hz : a + t * p = 0 := by
    dsimp only [t]
    field_simp [hp.ne]
    ring
  have hpos := hprod t ht
  rw [hz, zero_mul] at hpos
  exact (lt_irrefl 0) hpos

omit [Nonempty n] in
/-- The LCP Newton ray preserves the affine complementarity equations. -/
theorem IsLCPNewtonDirection.ray_affine {M : Matrix n n ℝ} {q : n → ℝ}
    (a : LCPPathFollowingState M q) {d : PrimalDualAnalyticNewtonDirections PEmpty n}
    {t : ℝ} (hd : IsLCPNewtonDirection M a.x a.s t d) (θ : ℝ) :
    let u := lcpNewtonRay a.x a.s d θ
    u.2 = M *ᵥ u.1 + q := by
  change a.s + θ • d.slack = M *ᵥ (a.x + θ • d.primal) + q
  rw [a.affine, mulVec_add, mulVec_smul, hd.affine]
  abel

/-- The closed predictor prefix consists of feasible points. It is strictly
feasible at any positive-mean endpoint and complementary at a zero-mean
endpoint. -/
theorem lcpPredictorDomain_endpoint {M : Matrix n n ℝ} {q : n → ℝ}
    (a : LCPPathFollowingState M q) {d : PrimalDualAnalyticNewtonDirections PEmpty n}
    (hd : IsLCPNewtonDirection M a.x a.s 0 d) (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {r θ : ℝ} (hr : r < 1) (hθ : θ ∈ lcpPredictorDomain a d r) :
    let u := lcpNewtonRay a.x a.s d θ
    LinearComplementarityFeasible M q u.1 u.2 ∧
      ((∀ j, 0 < u.1 j) ∧ (∀ j, 0 < u.2 j) ∨ ∀ j, u.1 j * u.2 j = 0) := by
  intro u
  let ray := lcpNewtonRay a.x a.s d
  have hθ' : θ ∈ Icc (0 : ℝ) 1 := hθ.1
  have hμd : 0 ≤ pathFollowingMean d.primal d.slack :=
    div_nonneg (hd.dot_nonneg hM) (by positivity)
  have hm (t : ℝ) : pathFollowingMean (ray t).1 (ray t).2 =
      (1 - t) * a.mean + t ^ 2 * pathFollowingMean d.primal d.slack := by
    simpa only [ray, LCPPathFollowingState.mean, mul_zero, add_zero] using (hd.mean_residual t).1
  have hμ₀ (t : ℝ) (ht : t ≤ 1) : 0 ≤ pathFollowingMean (ray t).1 (ray t).2 := by
    rw [hm]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht) a.mean_pos.le)
      (mul_nonneg (sq_nonneg t) hμd)
  have hμpos (t : ℝ) (ht : t < 1) : 0 < pathFollowingMean (ray t).1 (ray t).2 := by
    rw [hm]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) a.mean_pos)
      (mul_nonneg (sq_nonneg t) hμd)
  have hstrict (t : ℝ) (ht : t ∈ Icc 0 θ) (hμ : 0 < pathFollowingMean (ray t).1 (ray t).2) :
      (∀ j, 0 < (ray t).1 j) ∧ ∀ j, 0 < (ray t).2 j := by
    have hp (v : ℝ) (hv : v ∈ Icc 0 t) (j : n) :
        0 < (ray v).1 j * (ray v).2 j := by
      have hvθ : v ∈ Icc 0 θ := ⟨hv.1, hv.2.trans ht.2⟩
      have hμv : 0 < pathFollowingMean (ray v).1 (ray v).2 := by
        by_cases hv' : v < 1
        · exact hμpos v hv'
        · have he : v = t :=
            le_antisymm hv.2 ((ht.2.trans hθ'.2).trans (le_of_not_gt hv'))
          rwa [he]
      have hbound := hθ.2 v hvθ
      have hrel := (PiLp.norm_apply_le
        (WithLp.toLp 2 (pathFollowingResidual (ray v).1 (ray v).2)) j).trans hbound
      change |(ray v).1 j * (ray v).2 j - pathFollowingMean (ray v).1 (ray v).2| ≤
        r * pathFollowingMean (ray v).1 (ray v).2 at hrel
      have hn := mul_pos (sub_pos.mpr hr) hμv
      linarith only [(abs_le.mp hrel).1, hn]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · exact affine_pos_of_positive_products (a.primal_pos j) ht.1 (fun v hv ↦ hp v hv j)
    · exact affine_pos_of_positive_products (a.slack_pos j) ht.1
        (fun v hv ↦ by rw [mul_comm]; exact hp v hv j)
  by_cases hμ : 0 < pathFollowingMean u.1 u.2
  · obtain ⟨hx, hs⟩ := hstrict θ ⟨hθ'.1, le_rfl⟩ hμ
    exact ⟨⟨hd.ray_affine a θ, fun j ↦ (hx j).le, fun j ↦ (hs j).le⟩, Or.inl ⟨hx, hs⟩⟩
  · have hmZ : pathFollowingMean u.1 u.2 = 0 :=
      le_antisymm (le_of_not_gt hμ) (hμ₀ θ hθ'.2)
    have h1 : θ = 1 := by
      apply le_antisymm hθ'.2
      exact le_of_not_gt fun ht ↦ hμ (hμpos θ ht)
    have hclose : θ ∈ closure (Ico (0 : ℝ) 1) := by
      rw [h1, closure_Ico zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩
    have hpos (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
        (∀ j, 0 < (ray t).1 j) ∧ ∀ j, 0 < (ray t).2 j :=
      hstrict t ⟨ht.1, h1 ▸ ht.2.le⟩ (hμpos t ht.2)
    have hx (j : n) : 0 ≤ u.1 j := by
      have hc : IsClosed {t : ℝ | 0 ≤ (ray t).1 j} :=
        isClosed_le continuous_const (continuous_const.add (continuous_id.mul continuous_const))
      exact (closure_minimal (fun t ht ↦ ((hpos t ht).1 j).le) hc) hclose
    have hs (j : n) : 0 ≤ u.2 j := by
      have hc : IsClosed {t : ℝ | 0 ≤ (ray t).2 j} :=
        isClosed_le continuous_const (continuous_const.add (continuous_id.mul continuous_const))
      exact (closure_minimal (fun t ht ↦ ((hpos t ht).2 j).le) hc) hclose
    refine ⟨⟨hd.ray_affine a θ, hx, hs⟩, Or.inr fun j ↦ ?_⟩
    have hb := hθ.2 θ ⟨hθ'.1, le_rfl⟩
    change ‖WithLp.toLp 2 (pathFollowingResidual u.1 u.2)‖ ≤ r * pathFollowingMean u.1 u.2 at hb
    rw [hmZ, mul_zero] at hb
    have hw := (PiLp.norm_apply_le (WithLp.toLp 2 (pathFollowingResidual u.1 u.2)) j).trans hb
    change |u.1 j * u.2 j - pathFollowingMean u.1 u.2| ≤ 0 at hw
    rw [hmZ, sub_zero, abs_le, neg_zero] at hw
    exact le_antisymm hw.2 hw.1

end Ye
