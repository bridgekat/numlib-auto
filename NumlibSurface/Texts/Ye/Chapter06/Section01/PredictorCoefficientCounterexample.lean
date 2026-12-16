import NumlibSurface.Texts.Ye.Chapter06.Section01.OneStepProgress

/-!
# Ye, §6.1. Predictor coefficient in Corollary 6.2(i)

The initial complementarity residual and the quadratic product can point
in the same direction. On this 25-variable LP the predictor parameter is
at most one quarter, which violates the contraction with coefficient 8.
-/

namespace Ye

open Matrix Set

private theorem symmetricDirections_primal_slack_eq {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {x s : n → ℝ} {a : ℝ} {d e : PrimalDualAnalyticNewtonDirections m n}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hd : IsSymmetricNewtonDirection A x s a d) (he : IsSymmetricNewtonDirection A x s a e) :
    d.primal = e.primal ∧ d.slack = e.slack := by
  let f : PrimalDualAnalyticNewtonDirections m n :=
    ⟨d.primal - e.primal, d.multiplier - e.multiplier, d.slack - e.slack⟩
  let A₀ : Matrix m n ℝ := A
  have hpr : A₀ *ᵥ f.primal = 0 := by
    change A *ᵥ (d.primal - e.primal) = 0
    rw [mulVec_sub, hd.primal, he.primal, sub_self]
  have hsl : f.slack = -(A₀ᵀ *ᵥ f.multiplier) := by
    change d.slack - e.slack = -(Aᵀ *ᵥ (d.multiplier - e.multiplier))
    rw [hd.slack, he.slack, mulVec_sub, neg_sub]
    abel
  have horth : f.primal ⬝ᵥ f.slack = 0 := by
    rw [hsl, dotProduct_neg, dotProduct_transpose_mulVec, hpr, dotProduct_zero, neg_zero]
  have hlin (i : n) : s i * f.primal i + x i * f.slack i = 0 := by
    change s i * (d.primal i - e.primal i) + x i * (d.slack i - e.slack i) = 0
    linarith only [hd.complementarity i, he.complementarity i]
  have hterm (i : n) : f.primal i * f.slack i = -(s i / x i) * f.primal i ^ 2 := by
    have hval : f.slack i = -(s i * f.primal i) / x i :=
      (eq_div_iff (hx i).ne').mpr (by linarith only [hlin i])
    rw [hval]
    ring
  have hsum : (∑ i, s i / x i * f.primal i ^ 2) = 0 := by
    have h : ∑ i, f.primal i * f.slack i = 0 := horth
    simp_rw [hterm, neg_mul] at h
    rwa [Finset.sum_neg_distrib, neg_eq_zero] at h
  have hf (i : n) : f.primal i = 0 := by
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      mul_nonneg (div_nonneg (hs j).le (hx j).le) (sq_nonneg _))).mp hsum i (Finset.mem_univ i)
    have hf₂ := (mul_eq_zero.mp hterm0).resolve_left (div_pos (hs i) (hx i)).ne'
    simpa only [pow_two, mul_self_eq_zero] using hf₂
  refine ⟨funext fun i ↦ sub_eq_zero.mp (hf i), funext fun i ↦ ?_⟩
  have hfi := hlin i
  rw [hf i, mul_zero, zero_add] at hfi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfi).resolve_left (hx i).ne')

/-- A feasible predictor–corrector iteration meets the product hypothesis
of the printed Corollary 6.2(i) and violates the printed contraction. -/
theorem corollary_6_2_i_counterexample :
    ∃ (P : LinearProgram Unit (Option (Fin 24))) (q next : PrimalDualPotentialState P),
      LinearIndependent ℝ P.A ∧ q ∈ centralNeighborhoodTwo P (1 / 4) ∧
      IsPredictorCorrectorIteration P 1 q next ∧ 1 < next.gap ∧
      (let d := predictorCorrectorPredictor q
       ‖WithLp.toLp 2 (fun i ↦ d.primal i * d.slack i)‖ ≤
         Real.sqrt (Fintype.card (Option (Fin 24))) * pathFollowingMean q.x q.ys.2) ∧
      (1 - 2 / (1 + Real.sqrt (1 + 8 * Real.sqrt (Fintype.card (Option (Fin 24)))))) *
        q.gap < next.gap := by
  classical
  let a := Real.sqrt (24 / 25 : ℝ) / 4
  let w : Option (Fin 24) → ℝ := fun i ↦ if i = none then -a else a / 24
  let v (i : Option (Fin 24)) := 1 + w i
  let x (i : Option (Fin 24)) := Real.sqrt (v i)
  let u (i : Option (Fin 24)) := Real.sqrt (v i / 4 - 20 * w i)
  let dx (i : Option (Fin 24)) := -x i / 2 + u i
  let ds (i : Option (Fin 24)) := -x i / 2 - u i
  have hn : Fintype.card (Option (Fin 24)) = 25 := by simp
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 / 4 := by
    have h := Real.sqrt_le_sqrt (by norm_num : (24 / 25 : ℝ) ≤ 1)
    rw [Real.sqrt_one] at h
    exact div_le_div_of_nonneg_right h (by norm_num)
  have ha₂ : a ^ 2 = 3 / 50 := by
    dsimp [a]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hv (i : Option (Fin 24)) : 0 < v i := by
    cases i <;> simp [v, w] <;> linarith only [ha, ha₁]
  have hu (i : Option (Fin 24)) : 0 ≤ v i / 4 - 20 * w i := by
    cases i <;> simp [v, w] <;> linarith only [ha, ha₁]
  have hx (i : Option (Fin 24)) : 0 < x i := Real.sqrt_pos.mpr (hv i)
  have hxx (i : Option (Fin 24)) : x i * x i = v i := Real.mul_self_sqrt (hv i).le
  have hprod (i : Option (Fin 24)) : dx i * ds i = 20 * w i := by
    have huu : u i * u i = v i / 4 - 20 * w i := Real.mul_self_sqrt (hu i)
    change (-x i / 2 + u i) * (-x i / 2 - u i) = _
    nlinarith only [hxx i, huu]
  have hsum : ∑ i, w i = 0 := by
    rw [Fintype.sum_option]
    simp [w, Finset.sum_const, nsmul_eq_mul]
    ring
  have hwNorm : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Option (Fin 24)))‖ = 1 / 4 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
    simp only [Real.norm_eq_abs, sq_abs, w, ite_true, neg_sq, Option.some_ne_none, ite_false,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change a ^ 2 + 24 * (a / 24) ^ 2 = (1 / 4 : ℝ) ^ 2
    calc
      a ^ 2 + 24 * (a / 24) ^ 2 = (1 + 24 / 24 ^ 2) * a ^ 2 := by ring
      _ = (1 / 4 : ℝ) ^ 2 := by rw [ha₂]; norm_num
  let A : Matrix Unit (Option (Fin 24)) ℝ := fun _ i ↦ ds i
  let P : LinearProgram Unit (Option (Fin 24)) := ⟨A, A *ᵥ x, x⟩
  let q : PrimalDualPotentialState P :=
    ⟨x, (0, x), ⟨⟨rfl, fun i ↦ (hx i).le⟩, hx⟩,
      ⟨⟨by simp [P], fun i ↦ (hx i).le⟩, hx⟩⟩
  let d : PrimalDualAnalyticNewtonDirections Unit (Option (Fin 24)) := ⟨dx, fun _ ↦ -1, ds⟩
  have hA : LinearIndependent ℝ P.A := by
    apply LinearIndependent.of_subsingleton ()
    intro he
    have h := congrFun he none
    change ds none = 0 at h
    have hneg : ds none < 0 := by
      dsimp only [ds]
      have hu₀ : 0 ≤ u none := Real.sqrt_nonneg _
      linarith only [hx none, hu₀]
    exact hneg.ne h
  have hd : IsSymmetricNewtonDirection P.A q.x q.ys.2 0 d := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      change x i * dx i + x i * ds i = 0 - x i * x i
      dsimp only [dx, ds]
      ring
    · funext i
      change ∑ j, ds j * dx j = 0
      simp_rw [mul_comm (ds _) (dx _), hprod, ← Finset.mul_sum, hsum, mul_zero]
    · funext i
      simp [P, A, d, mulVec, dotProduct, Matrix.transpose]
  have hpred0 : IsSymmetricNewtonDirection P.A q.x q.ys.2 0 (predictorCorrectorPredictor q) :=
    symmetricNewtonDirection_spec P.A hA hx hx 0
  obtain ⟨hpredX, hpredS⟩ := symmetricDirections_primal_slack_eq hx hx hpred0 hd
  have hprodPred : (fun i ↦ (predictorCorrectorPredictor q).primal i *
      (predictorCorrectorPredictor q).slack i) = (20 : ℝ) • w := by
    rw [hpredX, hpredS]
    exact funext hprod
  have hg : q.gap = 25 := by
    rw [q.gap_eq_dotProduct]
    change ∑ i, x i * x i = 25
    simp_rw [hxx, v, Finset.sum_add_distrib, hsum]
    norm_num [hn]
  have hμ : pathFollowingMean q.x q.ys.2 = 1 := by
    change (q.x ⬝ᵥ q.ys.2) / (Fintype.card (Option (Fin 24)) : ℝ) = 1
    rw [← q.gap_eq_dotProduct, hg, hn]
    norm_num
  have hres : pathFollowingResidual q.x q.ys.2 = w := by
    funext i
    change x i * x i - pathFollowingMean q.x q.ys.2 = w i
    rw [hxx, hμ]
    simp [v]
  have hq : q ∈ centralNeighborhoodTwo P (1 / 4) := by
    change ‖WithLp.toLp 2 (pathFollowingResidual q.x q.ys.2)‖ ≤
      (1 / 4) * pathFollowingMean q.x q.ys.2
    rw [hres, hμ, hwNorm, mul_one]
  have hε : (0 : ℝ) < 1 := by norm_num
  obtain ⟨next, hnex⟩ := exists_predictorCorrectorIteration hA hε q hq
  obtain ⟨_, θ, hθ, p, hp, hpx, hpy, hnx, hny⟩ := hnex.resolve_left (by rw [hg]; norm_num)
  have hθ₀ : 0 ≤ θ := hθ.1.1.1
  have hθ₁ : θ ≤ 1 := hθ.1.1.2.trans (by rw [hg]; norm_num)
  have hzero : IsSymmetricNewtonDirection P.A q.x q.ys.2
      (0 * pathFollowingMean q.x q.ys.2) (predictorCorrectorPredictor q) := by simpa using hpred0
  have hbound := (predictorCorrectorPredictor_spec hA q hε hθ.1).2.2.2
  have hm := (complementarity_step hzero θ).1
  have he := (complementarity_step hzero θ).2
  simp only [hμ, mul_one, mul_zero, add_zero] at hm
  have he' : pathFollowingResidual (pathFollowingRay q (predictorCorrectorPredictor q) θ).1
      (pathFollowingRay q (predictorCorrectorPredictor q) θ).2.2 =
      ((1 - θ) + θ ^ 2 * 20) • w := by
    rw [show pathFollowingResidual (pathFollowingRay q (predictorCorrectorPredictor q) θ).1
        (pathFollowingRay q (predictorCorrectorPredictor q) θ).2.2 = _ from he]
    rw [hres, hprodPred, smul_smul, ← add_smul]
  have hh : ‖WithLp.toLp 2 (((1 - θ) + θ ^ 2 * 20) • w)‖ ≤ (1 / 2) * (1 - θ) := by
    rw [← he']
    exact hbound.trans_eq (congrArg ((1 / 2 : ℝ) * ·) hm)
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hwNorm] at hh
  have hθq : θ ≤ 1 / 4 := by
    by_contra! ht
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) ht.le 2
    nlinarith only [hh, hs, ht]
  have hpgap : p.gap = (1 - θ) * q.gap := by
    rw [p.gap_eq_dotProduct, hpx, hpy]
    exact (predictorCorrectorPredictor_spec hA q hε hθ.1).2.2.1
  have hngap : next.1.gap = (1 - θ) * q.gap := by
    rw [← hpgap, next.1.gap_eq_dotProduct, hnx, hny]
    exact (predictorCorrectorCorrection_spec hA p hp).2.2.1
  have hsqrt : Real.sqrt (↑(25 : ℕ) : ℝ) = 5 := by
    rw [show (↑(25 : ℕ) : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨P, q, next.1, hA, hq, hnex, ?_, ?_, ?_⟩
  · rw [hngap, hg]
    linarith only [hθq]
  · dsimp only
    rw [hprodPred, WithLp.toLp_smul, norm_smul, hwNorm, hμ, hn, hsqrt]
    norm_num
  · rw [hngap, hn, hsqrt]
    apply mul_lt_mul_of_pos_right _ q.gap_pos
    apply sub_lt_sub_left _ _
    refine hθq.trans_lt ((lt_div_iff₀ (by positivity)).mpr ?_)
    have hh : Real.sqrt (1 + 8 * (5 : ℝ)) < 7 := by
      apply (Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 1 + 8 * 5) (by norm_num)).mpr
      norm_num
    calc
      (1 / 4 : ℝ) * (1 + Real.sqrt (1 + 8 * (5 : ℝ))) < 1 / 4 * (1 + 7) :=
        mul_lt_mul_of_pos_left (add_lt_add_right hh 1) (by norm_num)
      _ = 2 := by norm_num

end Ye
