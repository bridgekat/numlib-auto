/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Numlib.Nonlinear.Order
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.ConstrainedLM

/-!
# Incompatible linear models for the constrained Fischer–Burmeister LM method

Source: [facchinei2003finite], Volume II, Theorem 9.1.43(b), pp. 850–852.
Directional exactness at the solution does not imply the derivative identity
used in the source's rate proof.
-/

open Complementarity Filter InnerProductSpace Metric Newton Optimization LineSearch Set Topology
  Numlib.Optimization

namespace FacchineiPang.Chapter09

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "K" => nonnegOrthant (Fin 2)

private noncomputable def lmPoint : E := WithLp.toLp 2 fun _ : Fin 2 ↦ 1

private noncomputable def lmField (x : E) : E := WithLp.toLp 2 fun j ↦ (x j ^ 2 - 1) / 2

private theorem lmField_contDiff : ContDiff ℝ 1 lmField := by
  unfold lmField
  refine (contDiff_piLp 2).mpr fun j ↦ ?_
  fun_prop

private theorem lmField_residual (x : E) : fischerBurmeisterResidual lmField x = lmPoint - x := by
  ext j
  rw [fischerBurmeisterResidual_apply]
  change fischerBurmeister (x j) ((x j ^ 2 - 1) / 2) = 1 - x j
  unfold fischerBurmeister
  rw [show x j ^ 2 + ((x j ^ 2 - 1) / 2) ^ 2 = ((x j ^ 2 + 1) / 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

private theorem lmField_merit (x : E) :
    fischerBurmeisterMerit lmField x = ‖x - lmPoint‖ ^ 2 / 2 := by
  unfold fischerBurmeisterMerit
  rw [lmField_residual, ← norm_neg (x - lmPoint), neg_sub]

private theorem lmField_merit_fderiv (x v : E) :
    fderiv ℝ (fischerBurmeisterMerit lmField) x v = inner ℝ (x - lmPoint) v := by
  rw [funext lmField_merit]
  have hd := (((hasFDerivAt_id x).sub_const lmPoint).norm_sq).const_mul (1 / 2 : ℝ)
  rw [show (fun y : E ↦ ‖y - lmPoint‖ ^ 2 / 2) =
    (fun y : E ↦ (1 / 2 : ℝ) * ‖id y - lmPoint‖ ^ 2) by funext y; simp only [id_eq]; ring,
    hd.fderiv]
  simp [innerSL_apply_apply, smul_eq_mul, inner_sub_left]

private noncomputable def quarterTurn : E →L[ℝ] E :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 1 1) -
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 0 1)

private theorem quarterTurn_zero (z : E) : quarterTurn z 0 = -z 1 := by
  simp [quarterTurn]

private theorem quarterTurn_one (z : E) : quarterTurn z 1 = z 0 := by
  simp [quarterTurn]

private theorem quarterTurn_norm (z : E) : ‖quarterTurn z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two, quarterTurn_zero, quarterTurn_one, neg_sq, add_comm]

private theorem quarterTurn_inner (z : E) : inner ℝ (quarterTurn z) z = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, quarterTurn_zero, quarterTurn_one,
    Real.inner_apply]
  ring

private noncomputable def lmShear (z : E) : E →L[ℝ] E :=
  -1 - ((1 / 4 : ℝ) / ‖z‖ ^ 2) • ((innerSL ℝ (quarterTurn z)).smulRight z)

private theorem lmShear_apply (z v : E) :
    lmShear z v = -v - (((1 / 4 : ℝ) / ‖z‖ ^ 2) * inner ℝ (quarterTurn z) v) • z := by
  simp only [lmShear, sub_apply, neg_apply, one_apply_eq_self, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

private theorem lmShear_radial (z : E) : lmShear z z = -z := by
  rw [lmShear_apply, quarterTurn_inner, mul_zero, zero_smul, sub_zero]

private theorem lmShear_bound {z : E} (hz : z ≠ 0) : ‖lmShear z + 1‖ ≤ 1 / 2 := by
  have hb : ‖(innerSL ℝ (quarterTurn z)).smulRight z‖ ≤ ‖z‖ ^ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
    intro v
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (‖quarterTurn z‖ * ‖v‖) * ‖z‖ := mul_le_mul_of_nonneg_right
        (norm_inner_le_norm (𝕜 := ℝ) _ _) (norm_nonneg _)
      _ = _ := by rw [quarterTurn_norm]; ring
  have hc : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  have he : lmShear z + 1 = -(((1 / 4 : ℝ) / ‖z‖ ^ 2) •
      ((innerSL ℝ (quarterTurn z)).smulRight z)) := by unfold lmShear; abel
  rw [he, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ((1 / 4 : ℝ) / ‖z‖ ^ 2) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (1 / 2 : ℝ) := by rw [div_mul_cancel₀ _ hc]; norm_num

private noncomputable def lmFamily (x : E) : Set (E →L[ℝ] E) :=
  closedBall (-1) (1 / 2) ∩ {A | A (x - lmPoint) = -(x - lmPoint)}

private theorem lmFamily_compact (x : E) : IsCompact (lmFamily x) :=
  (isCompact_closedBall _ _).inter_right
    (isClosed_eq (continuous_id.clm_apply continuous_const) continuous_const)

private theorem lmFamily_nonempty (x : E) : (lmFamily x).Nonempty := by
  refine ⟨-1, mem_closedBall_self (by norm_num), ?_⟩
  change ((-1 : E →L[ℝ] E) (x - lmPoint)) = _
  simp only [neg_apply, one_apply_eq_self]

private theorem lmFamily_residual_remainder (x : E) {H : E →L[ℝ] E} (hH : H ∈ lmFamily x) :
    fischerBurmeisterResidual lmField x + H (lmPoint - x) -
      fischerBurmeisterResidual lmField lmPoint = 0 := by
  have hr := hH.2
  change H (x - lmPoint) = -(x - lmPoint) at hr
  rw [lmField_residual, lmField_residual, sub_self, sub_zero,
    show lmPoint - x = -(x - lmPoint) by abel, map_neg, hr]
  abel

private theorem lmFamily_strong :
    StrongApproximationAt (fischerBurmeisterResidual lmField)
      (fun y ↦ (fun A : E →L[ℝ] E ↦ (A : E → E)) '' lmFamily y) lmPoint := by
  refine ⟨1, one_pos, Eventually.of_forall fun x ↦ ⟨(lmFamily_nonempty x).image _, ?_⟩⟩
  rintro _ ⟨A, hA, rfl⟩
  refine ⟨A.map_zero, ?_⟩
  rw [lmFamily_residual_remainder x hA, norm_zero]
  positivity

private theorem lmFamily_newton :
    IsLinearApproximationAt (fischerBurmeisterResidual lmField) lmFamily lmPoint := by
  refine ⟨?_, lmFamily_strong.approximationAt, lmFamily_nonempty, lmFamily_compact, ?_⟩
  · refine ⟨1, univ, univ_mem, ?_⟩
    apply LipschitzWith.lipschitzOnWith
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [lmField_residual, lmField_residual, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      show lmPoint - x - (lmPoint - y) = y - x by abel, norm_sub_rev]
  · rw [upperHemicontinuousAt_iff]
    intro U hU
    exact Eventually.of_forall fun x ↦ nhdsSet_mono
      (show lmFamily x ⊆ lmFamily lmPoint from fun A hA ↦ ⟨hA.1, by simp⟩) hU

private theorem lmFamily_injective (H : E →L[ℝ] E) (hH : H ∈ lmFamily lmPoint) :
    Function.Injective H := by
  have hbound : ‖H - (-1 : E →L[ℝ] E)‖ ≤ 1 / 2 := by
    simpa only [mem_closedBall, dist_eq_norm] using hH.1
  have hb : ‖H + 1‖ ≤ 1 / 2 := by simpa only [sub_neg_eq_add] using hbound
  have hu : IsUnit (1 - (H + 1)) := isUnit_one_sub_of_norm_lt_one
    (hb.trans_lt (by norm_num))
  have hu' : IsUnit H := by
    convert hu.neg using 1
    abel
  exact (ContinuousLinearMap.isUnit_iff_bijective.mp hu').1

private noncomputable def lmLambda (z : E) : ℝ := ‖z‖ ^ 2 / 2

private noncomputable def lmDenom (z : E) : ℝ :=
  1 + (33 / 16) * lmLambda z + lmLambda z ^ 2

private noncomputable def lmA (z : E) : ℝ := -(17 / 16 + lmLambda z) / lmDenom z

private noncomputable def lmB (z : E) : ℝ := (1 / 4) / lmDenom z

private noncomputable def lmDisplacement (z : E) : E :=
  lmA z • z + lmB z • quarterTurn z

private noncomputable def lmAdvance (z : E) : E := z + lmDisplacement z

private theorem lmDenom_pos (z : E) : 0 < lmDenom z := by
  unfold lmDenom lmLambda
  positivity

private theorem lmAdvance_bounds {z : E} (hz : z ≠ 0) (hsmall : ‖z‖ ≤ 1 / 4) :
    ‖z‖ / 8 ≤ ‖lmAdvance z‖ ∧ ‖lmAdvance z‖ ≤ ‖z‖ / 2 := by
  have hLam : 0 ≤ lmLambda z := by unfold lmLambda; positivity
  have hLam' : lmLambda z ≤ 1 / 16 := by
    unfold lmLambda
    have hsq := pow_le_pow_left₀ (norm_nonneg z) hsmall 2
    linarith only [hsq]
  have hLamsq := pow_le_pow_left₀ hLam hLam' 2
  have hden : 1 ≤ lmDenom z ∧ lmDenom z ≤ 2 := by
    unfold lmDenom
    constructor <;> linarith only [hLam, hLam', hLamsq, sq_nonneg (lmLambda z)]
  have hdp := lmDenom_pos z
  have hB₀ : 1 / 8 ≤ lmB z := (le_div_iff₀ hdp).mpr (by linarith only [hden.2])
  have hB₁ : lmB z ≤ 1 / 4 := (div_le_iff₀ hdp).mpr (by linarith only [hden.1])
  have hA : |1 + lmA z| ≤ 1 / 4 := by
    have hEq : 1 + lmA z = (lmDenom z - (17 / 16 + lmLambda z)) / lmDenom z := by
      unfold lmA
      field_simp
      ring
    rw [hEq, abs_div, abs_of_pos hdp, div_le_iff₀ hdp, abs_le]
    unfold lmDenom
    constructor <;> linarith only [hLam, hLam', hLamsq, sq_nonneg (lmLambda z)]
  have hstep : lmAdvance z = (1 + lmA z) • z + lmB z • quarterTurn z := by
    unfold lmAdvance lmDisplacement
    rw [add_smul, one_smul, add_assoc]
  constructor
  · have hinner : inner ℝ (quarterTurn z) (lmAdvance z) = lmB z * ‖z‖ ^ 2 := by
      rw [hstep, inner_add_right, real_inner_smul_right, real_inner_smul_right, quarterTurn_inner,
        mul_zero, zero_add, real_inner_self_eq_norm_sq, quarterTurn_norm]
    have hCS := norm_inner_le_norm (𝕜 := ℝ) (quarterTurn z) (lmAdvance z)
    rw [hinner, Real.norm_of_nonneg (mul_nonneg (by linarith only [hB₀]) (sq_nonneg _)),
      quarterTurn_norm] at hCS
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
    have hmul := mul_le_mul_of_nonneg_right hB₀ (sq_nonneg ‖z‖)
    nlinarith only [hCS, hmul]
  · rw [hstep]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ lmB z by linarith only [hB₀]), quarterTurn_norm]
    have hbd := add_le_add (mul_le_mul_of_nonneg_right hA (norm_nonneg z))
      (mul_le_mul_of_nonneg_right hB₁ (norm_nonneg z))
    linarith only [hbd]

private theorem lmShear_inner_left {z : E} (hz : z ≠ 0) (v : E) :
    inner ℝ z (lmShear z v) =
      -inner ℝ z v - (1 / 4) * inner ℝ (quarterTurn z) v := by
  rw [lmShear_apply, inner_sub_right, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hz]

private theorem lmShear_inner_right (z v : E) :
    inner ℝ (quarterTurn z) (lmShear z v) = -inner ℝ (quarterTurn z) v := by
  rw [lmShear_apply, inner_sub_right, inner_neg_right, real_inner_smul_right,
    quarterTurn_inner, mul_zero, sub_zero]

private theorem lmShear_quarterTurn {z : E} (hz : z ≠ 0) :
    lmShear z (quarterTurn z) = -(quarterTurn z) - (1 / 4 : ℝ) • z := by
  rw [lmShear_apply, real_inner_self_eq_norm_sq, quarterTurn_norm,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))]

private theorem lmStationary {z : E} (hz : z ≠ 0) (v : E) :
    inner ℝ z v +
      inner ℝ (quadratic_9_1_60 (lmShear z) (lmLambda z) (lmDisplacement z)) v = 0 := by
  simp only [quadratic_9_1_60, add_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self,
    inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    lmDisplacement, map_add, map_smul, lmShear_radial, lmShear_quarterTurn hz,
    inner_neg_left, inner_sub_left, lmShear_inner_left hz, lmShear_inner_right]
  unfold lmA lmB
  field_simp [ne_of_gt (lmDenom_pos z)]
  unfold lmDenom
  ring

private theorem lmDisplacement_minimizes {z : E} (hz : z ≠ 0)
    (hx : lmPoint + lmAdvance z ∈ K) :
    DirectionalQuadraticMinimizer (fderiv ℝ (fischerBurmeisterMerit lmField) (lmPoint + z))
      (quadratic_9_1_60 (lmShear z) (lmLambda z)) K (lmPoint + z) (lmDisplacement z) := by
  refine ⟨?_, ?_⟩
  · change lmPoint + z + lmDisplacement z ∈ K
    simpa only [lmAdvance, ← add_assoc] using hx
  · apply isMinOn_iff.mpr
    intro v _
    let H := lmShear z
    let q := directionalQuadratic (fderiv ℝ (fischerBurmeisterMerit lmField) (lmPoint + z))
      (quadratic_9_1_60 H (lmLambda z))
    have hQ (w : E) : q w =
        inner ℝ z w + (‖H w‖ ^ 2 + lmLambda z * ‖w‖ ^ 2) / 2 := by
      dsimp only [q]
      simp only [directionalQuadratic, lmField_merit_fderiv, add_sub_cancel_left,
        quadratic_9_1_60, add_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self,
        inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
        real_inner_self_eq_norm_sq]
    let d := lmDisplacement z
    let e := v - d
    have hEq : v = d + e := by dsimp [e]; abel
    have hst := lmStationary hz e
    change inner ℝ z e + inner ℝ (quadratic_9_1_60 H (lmLambda z) d) e = 0 at hst
    simp only [quadratic_9_1_60, add_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self,
      inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left] at hst
    change q d ≤ q v
    rw [hEq, hQ, hQ, map_add, norm_add_sq_real, norm_add_sq_real, inner_add_right]
    have hp := mul_nonneg (show 0 ≤ lmLambda z by unfold lmLambda; positivity) (sq_nonneg ‖e‖)
    nlinarith only [hst, hp, sq_nonneg ‖H e‖]

private noncomputable def lmErrorSequence : ℕ → E
  | 0 => EuclideanSpace.single 0 (1 / 4)
  | k + 1 => lmAdvance (lmErrorSequence k)

private theorem lmErrorSequence_bounds (k : ℕ) :
    0 < ‖lmErrorSequence k‖ ∧ ‖lmErrorSequence k‖ ≤ (1 / 4 : ℝ) * (1 / 2) ^ k := by
  induction k with
  | zero => norm_num [lmErrorSequence, PiLp.norm_single]
  | succ k ih =>
    have hhalf : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hk : ‖lmErrorSequence k‖ ≤ 1 / 4 := ih.2.trans (by linarith only [hhalf])
    have hb := lmAdvance_bounds (norm_pos_iff.mp ih.1) hk
    refine ⟨(div_pos ih.1 (by norm_num : (0 : ℝ) < 8)).trans_le hb.1, hb.2.trans ?_⟩
    rw [pow_succ]
    linarith only [ih.2]

private theorem lmErrorSequence_small (k : ℕ) : ‖lmErrorSequence k‖ ≤ 1 / 4 :=
  (lmErrorSequence_bounds k).2.trans
    (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))

private theorem lmPoint_feasible_of_small {z : E} (hz : ‖z‖ ≤ 1 / 4) :
    ∀ j, 0 < (lmPoint + z) j := by
  intro j
  have hj := (PiLp.norm_apply_le z j).trans hz
  rw [Real.norm_eq_abs, abs_le] at hj
  change 0 < 1 + z j
  linarith only [hj.1]

/-- The Q-superlinear rate in Theorem 9.1.43(b) fails for an unrestricted
linear Newton model family. Even a strong nonsingular family and identity
damping admit a run whose error ratios are at least one eighth. -/
theorem counterexample_9_1_43_b_unrestricted_models :
    ∃ (F : E → E) (T : E → Set (E →L[ℝ] E)) (a : E)
      (x d : ℕ → E) (H : ℕ → E →L[ℝ] E) (i : ℕ → ℕ),
      ContDiff ℝ 1 F ∧ IsNonlinearSolution F a ∧
      IsLinearApproximationAt (fischerBurmeisterResidual F) T a ∧
      StrongApproximationAt (fischerBurmeisterResidual F)
        (fun y ↦ (fun A : E →L[ℝ] E ↦ (A : E → E)) '' T y) a ∧
      (∀ A ∈ T a, Function.Injective A) ∧
      algorithm_9_1_42 F T id (1 / 2) x d H i ∧
      Tendsto x atTop (𝓝 a) ∧ ¬ ConvergesSuperlinearly x a := by
  let z := lmErrorSequence
  let x k := lmPoint + z k
  let d k := lmDisplacement (z k)
  let H k := lmShear (z k)
  let i (_ : ℕ) : ℕ := 0
  have hsol : IsNonlinearSolution lmField lmPoint :=
    (isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero _ _).mpr
      (by rw [lmField_residual, sub_self])
  have hz (k : ℕ) : z k ≠ 0 := (norm_pos_iff.mp (lmErrorSequence_bounds k).1)
  have hnext (k : ℕ) : x (k + 1) = x k + d k := by
    change lmPoint + (z k + lmDisplacement (z k)) = _
    simp only [x, d, add_assoc]
  have hθ (k : ℕ) : fischerBurmeisterMerit lmField (x k) = lmLambda (z k) := by
    rw [lmField_merit]
    change ‖lmPoint + z k - lmPoint‖ ^ 2 / 2 = _
    rw [add_sub_cancel_left]
    rfl
  refine ⟨lmField, lmFamily, lmPoint, x, d, H, i, lmField_contDiff, hsol,
    lmFamily_newton, lmFamily_strong, lmFamily_injective, ?_, ?_, ?_⟩
  · refine ⟨fun k j ↦ (lmPoint_feasible_of_small (lmErrorSequence_small k) j).le,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro k hn
      have hg : gradient (fischerBurmeisterMerit lmField) (x k) = z k := by
        apply (ext_iff_inner_right (𝕜 := ℝ)).mpr
        intro v
        rw [inner_gradient_left, lmField_merit_fderiv]
        change inner ℝ (lmPoint + z k - lmPoint) v = _
        rw [add_sub_cancel_left]
      apply hz k
      ext j
      have hprod := (isNonlinearSolution_iff.mp hn j).2.2
      rw [hg] at hprod
      exact (mul_eq_zero.mp hprod).resolve_left
        (lmPoint_feasible_of_small (lmErrorSequence_small k) j).ne'
    · intro k
      have hH : ‖H k + 1‖ ≤ 1 / 2 := lmShear_bound (hz k)
      refine ⟨mem_closedBall.mpr ?_, ?_⟩
      · simpa only [dist_eq_norm, sub_neg_eq_add] using hH
      · change H k (lmPoint + z k - lmPoint) = _
        rw [add_sub_cancel_left]
        exact lmShear_radial _
    · intro k
      change DirectionalQuadraticMinimizer _ (quadratic_9_1_60 (H k)
        (fischerBurmeisterMerit lmField (x k))) K (x k) (d k)
      rw [hθ]
      exact lmDisplacement_minimizes (hz k)
        (fun j ↦ (lmPoint_feasible_of_small (lmErrorSequence_small (k + 1)) j).le)
    · intro k
      have hh := (lmAdvance_bounds (hz k) (lmErrorSequence_small k)).2
      have ht : fischerBurmeisterMerit lmField (x k + d k) ≤
          (1 / 2 : ℝ) * fischerBurmeisterMerit lmField (x k) := by
        rw [← hnext, hθ, hθ]
        have hsq := pow_le_pow_left₀ (norm_nonneg (z (k + 1))) hh 2
        unfold lmLambda
        nlinarith only [hsq, sq_nonneg ‖z k‖]
      rw [ite_eq_left ht]
    · intro k
      simpa only [i, dyadicStep, pow_zero, one_smul] using hnext k
  · have hnorm : Tendsto (fun k ↦ ‖z k‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (lmErrorSequence_bounds k).2) ?_
      have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / 4 : ℝ)
      rwa [mul_zero] at hh
    have hz0 := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    simpa only [x, add_zero] using tendsto_const_nhds.add hz0
  · rintro ⟨c, hc, hb⟩
    obtain ⟨k, hk⟩ := (hc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).exists
    have hmul : c k * ‖z k‖ < ‖z k‖ / 8 := by
      have hp := mul_lt_mul_of_pos_right hk (norm_pos_iff.mpr (hz k))
      linarith only [hp]
    have hcauchy := (lmAdvance_bounds (hz k) (lmErrorSequence_small k)).1
    have hrate := hb k
    simp only [x, add_sub_cancel_left] at hrate
    exact hmul.not_ge (hcauchy.trans hrate)

end FacchineiPang.Chapter09
