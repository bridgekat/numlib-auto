/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Products
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.General
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Regularity
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Fin.VecNotation

/-!
# A row-sign counterexample to the printed merit characterization

Source: [facchinei2003finite], Volume II, Exercise 9.5.16, printed page 881.
-/

open Complementarity InnerProductSpace Numlib.Optimization Set

namespace FacchineiPang.Chapter09

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ

private noncomputable def rowMultiplier (p : Pair) : ℝ := (p.1 + p.2 - 4) ^ 2 + 1

private noncomputable def scaledFB (p : Pair) : ℝ :=
  rowMultiplier p * fischerBurmeister p.1 p.2

private theorem rowMultiplier_pos (p : Pair) : 0 < rowMultiplier p :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one

private theorem isComplementarityFunction_scaledFB : IsComplementarityFunction scaledFB := by
  intro a b
  unfold scaledFB
  rw [mul_eq_zero, or_iff_right (rowMultiplier_pos (a, b)).ne', fischerBurmeister_eq_zero_iff]

private theorem contDiff_rowMultiplier : ContDiff ℝ 2 rowMultiplier := by
  unfold rowMultiplier
  fun_prop

private theorem strongSemismooth_of_contDiff_two {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} {x : A} (h : ContDiffAt ℝ 2 f x) : IsStronglySemismoothAt f x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x := h.fderiv_right (by norm_num)
  obtain ⟨_, _, hV, hD⟩ := hd.exists_lipschitzOnWith
  exact (h.of_le (by norm_num)).isStronglySemismoothAt_of_lipschitzOnWith_fderiv hV hD

private theorem isStronglySemismoothAt_scaledFB (p : Pair) : IsStronglySemismoothAt scaledFB p := by
  let mul : Pair → ℝ := fun q ↦ q.1 * q.2
  have hmul : ContDiff ℝ 2 mul := by unfold mul; fun_prop
  have hpair : IsStronglySemismoothAt
      (fun q : Pair ↦ (rowMultiplier q, fischerBurmeister q.1 q.2)) p :=
    (strongSemismooth_of_contDiff_two (contDiff_rowMultiplier.contDiffAt (x := p))).prodMk
      (isStronglySemismoothAt_fischerBurmeister p)
  have h := (strongSemismooth_of_contDiff_two
    (hmul.contDiffAt (x := (rowMultiplier p, fischerBurmeister p.1 p.2)))).comp
      (g := mul) (f := fun q : Pair ↦ (rowMultiplier q, fischerBurmeister q.1 q.2)) hpair
  exact h

private theorem contDiffAt_scaledFB {p : Pair} (hp : p ≠ 0) : ContDiffAt ℝ 1 scaledFB p :=
  (contDiff_rowMultiplier.contDiffAt.of_le (by norm_num)).mul (contDiffAt_fischerBurmeister hp)

private noncomputable def unitWeight : ℝ := 1 / √(2 : ℝ) - 1

private theorem unitWeight_neg : unitWeight < 0 := by
  have h : (1 : ℝ) < √(2 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
  exact sub_neg.mpr ((div_lt_one (zero_lt_one.trans h)).mpr h)

private theorem fb_pos_diagonal {r : ℝ} (hr : 0 < r) :
    fischerBurmeister r r = 2 * unitWeight * r ∧
      fischerBurmeisterWeights (r, r) = (unitWeight, unitWeight) := by
  have hrad : fischerBurmeisterRadius (r, r) = √(2 : ℝ) * r := by
    change √(r ^ 2 + r ^ 2) = _
    rw [← two_mul, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_sq_eq_abs,
      abs_of_pos hr]
  constructor
  · change fischerBurmeisterRadius (r, r) - r - r = _
    rw [hrad]
    unfold unitWeight
    have hsq := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    field_simp
    nlinarith only [hsq]
  · unfold fischerBurmeisterWeights unitWeight
    rw [hrad]
    simp only
    congr 1 <;> field_simp

private noncomputable def scalarSum : Row :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem hasFDerivAt_scaledFB_diag {r : ℝ} (hr : 0 < r) :
    HasFDerivAt scaledFB
      ((((2 * r - 4) ^ 2 + 1) * unitWeight +
        (2 * unitWeight * r) * (2 * (2 * r - 4))) • scalarSum) (r, r) := by
  have hp : (r, r) ≠ 0 := fun h ↦ hr.ne' (congrArg Prod.fst h)
  have hFB := hasFDerivAt_fischerBurmeister hp
  have hH := ((scalarSum.hasFDerivAt (x := (r, r))).sub_const 4).pow 2 |>.add_const 1
  have h := hH.mul hFB
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    rw [(fb_pos_diagonal hr).1, (fb_pos_diagonal hr).2]
    simp only [scalarSum, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul, fischerBurmeisterLinear_apply]
    ring

private theorem scaledFB_at_one : scaledFB (1, 1) = 10 * unitWeight := by
  unfold scaledFB rowMultiplier
  rw [(fb_pos_diagonal zero_lt_one).1]
  norm_num
  ring

private theorem scaledFB_at_two : scaledFB (2, 2) = 4 * unitWeight := by
  unfold scaledFB rowMultiplier
  rw [(fb_pos_diagonal (by norm_num : 0 < (2 : ℝ))).1]
  norm_num
  ring

private noncomputable def swapDerivative : E →L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![(2 / 15 : ℝ) • EuclideanSpace.proj 1,
      (15 / 2 : ℝ) • EuclideanSpace.proj 0])

private theorem swapDerivative_zero (x : E) : swapDerivative x 0 = 2 / 15 * x 1 := rfl
private theorem swapDerivative_one (x : E) : swapDerivative x 1 = 15 / 2 * x 0 := rfl

/-- The pairwise nonnegative products in Exercise 9.5.16 do not force
the sign agreement with the Fischer–Burmeister rows used by regularity.
The exercise's hypotheses all hold for a stationary regular nonsolution. -/
theorem exercise_9_5_16_counterexample :
    ∃ (ψ : Pair → ℝ) (F : E → E) (x : E),
      IsComplementarityFunction ψ ∧
      (∀ p, IsSemismoothAt ψ p) ∧ (∀ p, ψ p ≠ 0 → DifferentiableAt ℝ ψ p) ∧
      ContDiff ℝ 1 F ∧ gradient (euclideanResidualMerit ψ F) x = 0 ∧
      (∀ i, ∃ J : Row, J ∈ clarkeJacobianWithin ψ univ (x i, F x i) ∧
        0 ≤ J (1, 0) * J (0, 1) ∧ (J (1, 0) * J (0, 1) = 0 → ψ (x i, F x i) = 0)) ∧
      IsFischerBurmeisterRegular F x ∧ ¬ IsNonlinearSolution F x := by
  let x : E := WithLp.toLp 2 ![1, 2]
  let F := fun y : E ↦ x + swapDerivative (y - x)
  have hFx : F x = x := by simp [F]
  have hF : ContDiff ℝ 1 F :=
    contDiff_const.add (swapDerivative.contDiff.comp (contDiff_id.sub contDiff_const))
  have hDF : HasFDerivAt F swapDerivative x := by
    convert ((swapDerivative.hasFDerivAt (x := x)).sub_const (swapDerivative x)).const_add x using 1
    funext y
    simp [F, map_sub]
  have hd0 : HasFDerivAt scaledFB ((-3 * unitWeight) • scalarSum) (1, 1) := by
    convert hasFDerivAt_scaledFB_diag zero_lt_one using 1
    congr 1
    ring
  have hd1 : HasFDerivAt scaledFB (unitWeight • scalarSum) (2, 2) := by
    convert hasFDerivAt_scaledFB_diag (by norm_num : 0 < (2 : ℝ)) using 1
    congr 1
    ring
  refine ⟨scaledFB, F, x, isComplementarityFunction_scaledFB,
    fun p ↦ (isStronglySemismoothAt_scaledFB p).isSemismoothAt, ?_, hF, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have he : p ≠ 0 := fun h ↦ hp (by simp [h, scaledFB, fischerBurmeister])
    exact (contDiffAt_scaledFB he).differentiableAt one_ne_zero
  · let P (i : Fin 2) : E →L[ℝ] Pair :=
      (EuclideanSpace.proj i).prod ((EuclideanSpace.proj i).comp swapDerivative)
    let R (i : Fin 2) : Row := if i = 0 then (-3 * unitWeight) • scalarSum
      else unitWeight • scalarSum
    have hP (i : Fin 2) : HasFDerivAt (fun y ↦ (y i, F y i)) (P i) x :=
      (EuclideanSpace.proj i).hasFDerivAt.prodMk ((EuclideanSpace.proj i).hasFDerivAt.comp x hDF)
    have hR (i : Fin 2) : HasFDerivAt scaledFB (R i) (x i, F x i) := by
      rw [hFx]
      fin_cases i
      · exact hd0
      · exact hd1
    have hD (i : Fin 2) : HasFDerivAt (fun y ↦ scaledFB (y i, F y i) ^ 2 / 2)
        ((scaledFB (x i, F x i) • R i).comp (P i)) x := by
      have h := ((((hR i).comp (f := fun y : E ↦ (y i, F y i))
        (g := scaledFB) x (hP i)).pow 2).const_mul (1 / 2 : ℝ))
      convert h using 1
      · funext v
        simp
        ring
      · apply ContinuousLinearMap.ext
        intro v
        simp [smul_eq_mul]
        ring
    have hDsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hD i
    have he : euclideanResidualMerit scaledFB F =
        ∑ i : Fin 2, fun y ↦ scaledFB (y i, F y i) ^ 2 / 2 := by
      funext y
      rw [Finset.sum_apply]
      exact euclideanResidualMerit_eq_sum _ _ _
    have hg : HasGradientAt (euclideanResidualMerit scaledFB F) 0 x := by
      change HasFDerivAt (euclideanResidualMerit scaledFB F) _ x
      rw [he, map_zero]
      convert hDsum using 1
      apply ContinuousLinearMap.ext
      intro v
      rw [sum_apply, hFx, Fin.sum_univ_two]
      change 0 = (scaledFB (1, 1) • ((-3 * unitWeight) • scalarSum)) ((P 0) v) +
        (scaledFB (2, 2) • (unitWeight • scalarSum)) ((P 1) v)
      rw [scaledFB_at_one, scaledFB_at_two]
      simp [P, scalarSum, smul_eq_mul, swapDerivative_zero, swapDerivative_one]
      ring
    exact hg.gradient
  · intro i
    rw [hFx]
    fin_cases i
    · have hC := contDiffAt_scaledFB (p := (1, 1)) (by norm_num [Prod.ext_iff])
      refine ⟨(-3 * unitWeight) • scalarSum, ?_, ?_, ?_⟩
      · change _ ∈ clarkeJacobianWithin scaledFB univ (1, 1)
        rw [hC.clarkeJacobianWithin_eq_singleton (mem_univ _), mem_singleton_iff, hd0.fderiv]
      · simpa [scalarSum, smul_eq_mul, pow_two] using sq_nonneg (-3 * unitWeight)
      · simp [scalarSum, unitWeight_neg.ne]
    · have hC := contDiffAt_scaledFB (p := (2, 2)) (by norm_num [Prod.ext_iff])
      refine ⟨unitWeight • scalarSum, ?_, ?_, ?_⟩
      · change _ ∈ clarkeJacobianWithin scaledFB univ (2, 2)
        rw [hC.clarkeJacobianWithin_eq_singleton (mem_univ _), mem_singleton_iff, hd1.fderiv]
      · simpa [scalarSum, smul_eq_mul, pow_two] using sq_nonneg unitWeight
      · simp [scalarSum, unitWeight_neg.ne]
  · apply IsFischerBurmeisterSignedSZero.isFischerBurmeisterRegular
    have hneg (i : Fin 2) : fischerBurmeisterResidual F x i < 0 := by
      rw [fischerBurmeisterResidual_apply, hFx, fischerBurmeister_neg_iff]
      fin_cases i <;> norm_num [x]
    refine ⟨WithLp.toLp 2 ![1, 1], ?_, ?_, ?_, ?_⟩
    · intro h
      have hn := congrArg (fun y : E ↦ y 0) h
      norm_num at hn
    · exact fun i hz ↦ ((hneg i).ne hz).elim
    · intro i _
      rw [hDF.fderiv]
      fin_cases i
      · change 0 ≤ (1 : ℝ) ∧ 0 ≤ swapDerivative (WithLp.toLp 2 ![1, 1]) 0
        rw [swapDerivative_zero]
        norm_num
      · change 0 ≤ (1 : ℝ) ∧ 0 ≤ swapDerivative (WithLp.toLp 2 ![1, 1]) 1
        rw [swapDerivative_one]
        norm_num
    · exact fun i hi ↦ ((hneg i).not_gt hi).elim
  · intro h
    have h0 := (isNonlinearSolution_iff.mp h 0).2.2
    rw [hFx] at h0
    norm_num [x] at h0

end FacchineiPang.Chapter09
