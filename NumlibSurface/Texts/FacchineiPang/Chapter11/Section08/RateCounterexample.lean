/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Smooth
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Basic
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.LineSearch

/-!
# A square-root shift disproving the printed smoothing rate
-/

open Set Filter LineSearch InnerProductSpace Asymptotics
open scoped Topology Asymptotics

namespace FacchineiPang.Chapter11

private noncomputable def shiftParameters : SmoothingSearchParameters where
  η := 1
  γ := 1 / 4
  p := 3
  ρ := 1
  ρ₁ := 1
  η_pos := by norm_num
  γ_range := by norm_num
  p_gt := by norm_num
  ρ_pos := by norm_num
  ρ₁_nonneg := by norm_num

private noncomputable def sqrtShift (ε x : ℝ) : ℝ := x + Real.sqrt ε

private theorem sqrtShift_fderiv (ε x : ℝ) :
    fderiv ℝ (sqrtShift ε) x = ContinuousLinearMap.id ℝ ℝ :=
  ((hasFDerivAt_id x).add_const (Real.sqrt ε)).fderiv

private theorem sqrtShift_merit_gradient (ε x : ℝ) :
    gradient (squaredResidualMerit (sqrtShift ε)) x = sqrtShift ε x := by
  apply (toDual ℝ ℝ).injective
  rw [toDual_gradient]
  have hd := ((hasFDerivAt_id x).add_const (Real.sqrt ε)).squaredResidualMerit
  change HasFDerivAt (squaredResidualMerit (sqrtShift ε)) _ x at hd
  rw [hd.fderiv]
  rfl

private theorem sqrtShift_merit_fderiv_apply (ε x d : ℝ) :
    fderiv ℝ (squaredResidualMerit (sqrtShift ε)) x d = sqrtShift ε x * d := by
  rw [← inner_gradient_left, sqrtShift_merit_gradient, Real.inner_apply]

private theorem sqrtShift_smoothing : IsSmoothingOn sqrtShift (id : ℝ → ℝ) (Ici 0) univ := by
  refine ⟨mem_Ici.mpr le_rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun k => (1 / 2 : ℝ) ^ k, fun k => ⟨mem_Ici.mpr (by positivity), by positivity⟩, ?_⟩
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · intro ε _ _
    exact (contDiff_id.add contDiff_const).contDiffOn
  · exact (continuous_snd.add (Real.continuous_sqrt.comp continuous_fst)).continuousOn
  · intro x _
    simp [sqrtShift]

private theorem sqrtShift_model :
    HasQuadraticSmoothingModelAt sqrtShift (id : ℝ → ℝ) (Ici 0) univ 0 := by
  refine ⟨1, one_pos, fun _ => 0, fun _ => le_rfl, ?_, univ, univ_mem,
    subset_rfl, fun x _ ε _ _ => ?_⟩
  · exact IsBigO.of_bound 0 (Eventually.of_forall (fun _ => by simp))
  · rw [sqrtShift_fderiv]
    simp only [id_eq, zero_sub, ContinuousLinearMap.id_apply, add_neg_cancel, sub_self,
      norm_zero, sub_zero, Real.norm_eq_abs, sq_abs, one_mul, add_zero]
    positivity

private theorem id_strong_semismooth : IsStronglySemismoothAt (id : ℝ → ℝ) 0 := by
  have hb (x : ℝ) : HasBouligandDerivativeAt (id : ℝ → ℝ) (id : ℝ → ℝ) x :=
    (hasStrictFDerivAt_id x).hasStrongBouligandDerivativeAt.1
  refine ⟨Eventually.of_forall (fun x => ⟨id, hb x⟩), 0, le_rfl, Eventually.of_forall ?_⟩
  intro y
  simp only [radialDerivativeError, (hb y).bouligandDerivative_eq, (hb 0).bouligandDerivative_eq,
    id_eq, sub_self, norm_zero, zero_mul, le_refl]

/-- The printed assumptions of Theorem 11.8.8(b) of
[facchinei2003finite] permit a quadratic smoothing model and a
strongly semismooth residual whose outer iteration has a fixed
positive convergence ratio. The added square-root value error
leaves every smoothing Jacobian unchanged. -/
theorem counterexample_11_8_8_b :
    ∃ (s : SmoothingSearchParameters) (S : ℝ → ℝ → ℝ) (x ε : ℕ → ℝ),
      IsSmoothingOn S (id : ℝ → ℝ) (Ici 0) univ ∧
      HasQuadraticSmoothingModelAt S (id : ℝ → ℝ) (Ici 0) univ 0 ∧
      (∀ q, HasSmoothingJacobianLimitsIn S (Ici 0) univ q
        (clarkeJacobianWithin (id : ℝ → ℝ) univ q)) ∧
      (∀ A ∈ clarkeJacobianWithin (id : ℝ → ℝ) univ 0, Function.Bijective A) ∧
      IsStronglySemismoothAt (id : ℝ → ℝ) 0 ∧
      algorithm_11_8_6 s id S (Ici 0) x ε ∧ Tendsto x atTop (𝓝 0) ∧
      ∀ k, ‖x (k + 1)‖ / ‖x k‖ = Real.sqrt (1 / 2) := by
  let r := Real.sqrt (1 / 2 : ℝ)
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr₁ : r < 1 := by
    have he := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa only [Real.sqrt_one] using he
  have hrs : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  let x (k : ℕ) := -r ^ k
  let ε (k : ℕ) := (r ^ (k + 1)) ^ 2
  have hε (k : ℕ) : 0 < ε k := sq_pos_of_pos (pow_pos hr _)
  have hx (k : ℕ) : x k ≠ 0 := (neg_lt_zero.mpr (pow_pos hr _)).ne
  have hcl (q : ℝ) : clarkeJacobianWithin (id : ℝ → ℝ) univ q =
      {ContinuousLinearMap.id ℝ ℝ} := by
    rw [contDiff_id.contDiffAt.clarkeJacobianWithin_eq_singleton (mem_univ _), fderiv_id]
  refine ⟨shiftParameters, sqrtShift, x, ε, sqrtShift_smoothing, sqrtShift_model, ?_, ?_,
    id_strong_semismooth, ?_, ?_, ?_⟩
  · intro q p t _ _ _
    constructor
    · exact ⟨ContinuousLinearMap.id ℝ ℝ, id, strictMono_id,
        by simpa only [sqrtShift_fderiv] using tendsto_const_nhds⟩
    · intro A φ hφ hA
      simp only [sqrtShift_fderiv] at hA
      rw [hcl]
      exact mem_singleton_iff.mpr (tendsto_nhds_unique hA tendsto_const_nhds)
  · intro A hA
    rw [hcl, mem_singleton_iff] at hA
    subst A
    exact Function.bijective_id
  · refine ⟨fun k => ⟨(hε k).le, (hε k).ne', hx k⟩, fun k => ⟨?_, ?_⟩⟩
    · let y (j : ℕ) := if j = 0 then x k else x (k + 1)
      let d := r ^ k - r ^ (k + 1)
      have hd : 0 ≤ d := sub_nonneg.mpr (pow_le_pow_of_le_one hr.le hr₁.le (Nat.le_succ k))
      have hd₁ : d ≤ 1 := (sub_le_self _ (pow_nonneg hr.le _)).trans
        (pow_le_one₀ hr.le hr₁.le)
      have hroot : sqrtShift (ε k) (x (k + 1)) = 0 := by
        unfold sqrtShift x ε
        rw [Real.sqrt_sq (pow_nonneg hr.le _), neg_add_cancel]
      have hstart : sqrtShift (ε k) (x k) = -d := by
        unfold sqrtShift x ε d
        rw [Real.sqrt_sq (pow_nonneg hr.le _)]
        ring
      have hfull : x (k + 1) = x k + dyadicStep 0 • d := by
        simp only [x, dyadicStep, pow_zero, one_smul, d]
        ring
      have htest : DiniArmijo (squaredResidualMerit (sqrtShift (ε k))) shiftParameters.γ
          (-fderiv ℝ (squaredResidualMerit (sqrtShift (ε k))) (x k) d)
          (x k) d (dyadicStep 0) := by
        unfold DiniArmijo
        rw [← hfull, sqrtShift_merit_fderiv_apply]
        simp only [squaredResidualMerit, hroot, hstart, norm_zero, norm_neg, Real.norm_eq_abs,
          abs_of_nonneg hd, dyadicStep, pow_zero]
        change (1 / 2) * (0 : ℝ) ^ 2 ≤ (1 / 2) * d ^ 2 - (1 / 4) * 1 * -(-d * d)
        nlinarith only [sq_nonneg d]
      have hgood : smoothingNewtonGuard shiftParameters (sqrtShift (ε k)) (x k) d := by
        unfold smoothingNewtonGuard
        rw [sqrtShift_merit_fderiv_apply, sqrtShift_merit_gradient, hstart, norm_neg]
        simp only [Real.norm_eq_abs, abs_of_nonneg hd]
        refine ⟨?_, ?_⟩
        · change (1 : ℝ) * d ^ (3 : ℝ) ≤ -(-d * d)
          rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
          have hh := mul_le_mul_of_nonneg_left hd₁ (sq_nonneg d)
          nlinarith only [hh]
        · exact (one_mul _).le.trans (min_le_left _ _)
      refine ⟨1, y, fun _ => d, fun _ => 0, by decide, by simp [y], by simp [y], ?_, ?_, ?_⟩
      · intro j hj
        have hj₀ : j = 0 := by omega
        subst j
        simp only [y, ite_true, Nat.zero_add, show (1 : ℕ) ≠ 0 by decide, ite_false, id_eq]
        refine ⟨hx k, Or.inl ⟨d, ?_, Or.inl ⟨hgood, rfl⟩⟩,
          ⟨Or.inl htest, fun j _ => Nat.zero_le j⟩, hfull⟩
        simp only [sqrtShift_fderiv, ContinuousLinearMap.id_apply, hstart, neg_add_cancel]
      · intro j hj hj'
        omega
      · left
        rw [sqrtShift_merit_gradient, hroot, norm_zero]
        exact mul_nonneg (norm_nonneg _) shiftParameters.η_pos.le
    · have he : ε (k + 1) = (1 / 2) * ε k := by
        unfold ε
        rw [pow_succ r (k + 1), mul_pow, hrs, mul_comm]
      have hmerit : squaredResidualMerit (id : ℝ → ℝ) (x (k + 1)) = (1 / 2) * ε k := by
        simp only [squaredResidualMerit, id_eq, x, norm_neg, ε, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg hr.le _)]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hε _), abs_of_pos (hε _),
        he, hmerit, min_self]
  · simpa only [x, neg_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁).neg
  · intro k
    simp only [x, norm_neg, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.le _)]
    rw [pow_succ, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')]

end FacchineiPang.Chapter11
