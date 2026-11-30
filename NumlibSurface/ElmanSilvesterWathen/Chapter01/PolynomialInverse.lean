/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.FiniteElement.Interpolation.PolynomialInverse
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section05

/-!
# Elman, Silvester and Wathen, Chapter 1: Local polynomial inverse estimates for Poisson elements

Lemma 1.27 of [elman2014finite] bounds the element gradient of a rectilinear polynomial of fixed
degree by its element volume norm times the inverse longest edge length. The constants retain the
triangle angle or rectangle aspect ratio.
-/

namespace ElmanSilvesterWathen.Chapter01

open MeasureTheory TopologicalSpace SobolevMultiIndex Set EuclideanSpace
open scoped ENNReal

local notation "V" => FlowSpace 2
local notation "Cell" => Affine.Simplex ℝ V 2
local notation "B" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)

private theorem reference_polynomial_inverse {D : Opens V}
    (hD : Bornology.IsBounded (D : Set V)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ k →
      let f := fun x : V => MvPolynomial.eval (fun i => x i) p
      sobolevSeminorm f 1 2 D volume ≤ ENNReal.ofReal C * sobolevSeminorm f 0 2 D volume := by
  obtain ⟨S, hS, hpolys⟩ := SobolevEuclidean.exists_polynomialSubspace hD k
  letI := hS
  obtain ⟨C, hC, hinv⟩ := SobolevEuclidean.exists_gradNorm_le_norm_fnL_of_finiteDimensional S
  refine ⟨C, hC, fun p hp => ?_⟩
  dsimp only
  obtain ⟨u, hu⟩ := hpolys p hp
  rw [← sobolevSeminorm_congr_ae (k := 1) hu, ← sobolevSeminorm_congr_ae (k := 0) hu]
  let v := fn u.val
  let s₁ := sobolevSeminorm v 1 2 D volume
  let s₀ := sobolevSeminorm v 0 2 D volume
  have h₁ : s₁.toReal ^ 2 = gradNorm u.val ^ 2 := poissonTriangleDerivativeSq_one u.val
  have h₀ : s₀.toReal ^ 2 = ‖fnL ℝ B 1 2 D volume u.val‖ ^ 2 := by
    have h := poissonTriangleDerivativeSq_zero
      ((memSobolev_fn u.val).mono_order (by decide : (0 : ℕ∞) ≤ 1))
    change poissonTriangleDerivativeSq D 0 (fn u.val) = _
    simpa only [Lp.norm_def, fnL_apply] using h
  have h₁' := (sq_eq_sq₀ ENNReal.toReal_nonneg (gradNorm_nonneg u.val)).1 h₁
  have h₀' := (sq_eq_sq₀ ENNReal.toReal_nonneg (norm_nonneg _)).1 h₀
  have hg : s₁.toReal ≤ C * s₀.toReal := by rw [h₁', h₀']; exact hinv u
  have hs₁ := (memSobolev_fn u.val).sobolevSeminorm_ne_top
  have hs₀ := ((memSobolev_fn u.val).mono_order (by decide : (0 : ℕ∞) ≤ 1)).sobolevSeminorm_ne_top
  have hg' := ENNReal.ofReal_le_ofReal hg
  rwa [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hs₁, ENNReal.ofReal_toReal hs₀] at hg'

private theorem polynomial_inverse_of_affine_reference {Khat K : Opens V}
    (hb : Bornology.IsBounded (Khat : Set V))
    (T : V ≃L[ℝ] V) (c : V) (hK : (fun x => T x + c) '' (Khat : Set V) = K)
    {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hRef : ∀ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ k →
      let f := fun x : V => MvPolynomial.eval (fun i => x i) p
      sobolevSeminorm f 1 2 Khat volume ≤ ENNReal.ofReal C * sobolevSeminorm f 0 2 Khat volume)
    (p : MvPolynomial (Fin 2) ℝ) (hp : p.totalDegree ≤ k) :
    let f := fun x : V => MvPolynomial.eval (fun i => x i) p
    sobolevSeminorm f 1 2 K volume ≤
      ENNReal.ofReal (C * ‖(T.symm : V →L[ℝ] V)‖) * sobolevSeminorm f 0 2 K volume := by
  dsimp only
  let e := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  let A := e.toLinearMap.comp (T.toLinearEquiv.toLinearMap.comp e.symm.toLinearMap)
  let pRef := MvPolynomial.bind₁ (Quadrature.affinePoly A (e c)) p
  have hpRef : pRef.totalDegree ≤ k :=
    (MvPolynomial.totalDegree_bind₁_le_of_totalDegree_le_one
      (Quadrature.totalDegree_affinePoly_le A (e c)) p).trans hp
  have hf : (fun x : V => MvPolynomial.eval (fun i => (T x + c) i) p) =
      (fun x : V => MvPolynomial.eval (fun i => x i) pRef) := by
    funext x
    exact Quadrature.eval_add_eq_eval_bind₁ A (e c) p (e x)
  have hbounded : Bornology.IsBounded (K : Set V) :=
    hK ▸ isBounded_image_affine T c hb
  have hCdiff : ContDiff ℝ 1 (fun x : V => MvPolynomial.eval (fun i => x i) p) := by
    have h : ContDiff ℝ 1 (MvPolynomial.evalBasis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis p) :=
      (MvPolynomial.contDiff_evalBasis _ p).of_le (by simp)
    have he := funext (MvPolynomial.evalBasis_basisFun p)
    exact he ▸ h
  refine sobolevSeminorm_one_le_of_affine_reference T c hK
    (hCdiff.memSobolev_of_isBounded hbounded 2) hC ?_
  rw [hf]
  exact hRef pRef hpRef

private theorem poissonTriangleSize_pos (K : Cell) : 0 < poissonTriangleSize K := by
  have h0 : 0 ≤ poissonTriangleSize K := Metric.diam_nonneg
  by_contra hn
  have he : poissonTriangleSize K = 0 := le_antisymm (le_of_not_gt hn) h0
  have h := (proposition_1_14 K).2
  rw [he, zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul] at h
  exact (not_lt_of_ge h) (poissonTriangleArea_pos K)

private theorem poissonTriangle_inverseNorm_le (K : Cell) :
    ‖((poissonTriangleLinearPart K).symm : V →L[ℝ] V)‖ ≤
      4 / (poissonTriangleSize K * Real.sin (poissonTriangleMinAngle K)) := by
  let h := poissonTriangleSize K
  let a := poissonTriangleArea K
  let s := Real.sin (poissonTriangleMinAngle K)
  have hh : 0 < h := poissonTriangleSize_pos K
  have ha : 0 < a := poissonTriangleArea_pos K
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (poissonTriangleMinAngle_pos K)
    ((poissonTriangleMinAngle_le_pi_div_three K).trans_lt (by linarith [Real.pi_pos]))
  have harea : h ^ 2 * s ≤ 4 * a := by linarith [(proposition_1_14 K).1]
  have hM : ‖((poissonTriangleLinearPart K).symm : V →L[ℝ] V)‖ ≤ h / a := by
    apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg hh.le ha.le)).mp
    refine (poissonTriangle_affine_norm_bounds K).2.trans ?_
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos (by positivity : 0 < 2 * a))
      (sq_pos_of_pos ha)]
    nlinarith [sq_nonneg h, sq_nonneg a, mul_nonneg (sq_nonneg h) (sq_nonneg a)]
  exact hM.trans ((div_le_div_iff₀ ha (mul_pos hh hs)).2 (by linear_combination harea))

private theorem poissonRectangle_inverseNorm_le (K : PoissonRectangle) :
    ‖(K.linearPart.symm : V →L[ℝ] V)‖ ≤ 2 * K.aspect / K.size := by
  have hx := K.width_pos
  have hy := K.height_pos
  refine (rectangle_norm_symm_le K).trans (max_le ?_ ?_)
  · apply (div_le_div_iff₀ hx (hx.trans_le (le_max_left _ _))).2
    change 2 * max K.width K.height ≤ 2 * K.aspect * K.width
    have h := (div_le_iff₀ hx).1 (le_max_right (K.width / K.height) (K.height / K.width))
    have h' : K.width ≤ K.aspect * K.width :=
      le_mul_of_one_le_left hx.le K.one_le_aspect
    exact (mul_le_mul_of_nonneg_left (max_le h' h) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (mul_assoc 2 K.aspect K.width).symm
  · apply (div_le_div_iff₀ hy (hy.trans_le (le_max_right _ _))).2
    change 2 * max K.width K.height ≤ 2 * K.aspect * K.height
    have h := (div_le_iff₀ hy).1 (le_max_left (K.width / K.height) (K.height / K.width))
    have h' : K.height ≤ K.aspect * K.height :=
      le_mul_of_one_le_left hy.le K.one_le_aspect
    exact (mul_le_mul_of_nonneg_left (max_le h h') (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (mul_assoc 2 K.aspect K.height).symm

/-- **Lemma 1.27**, triangular case. The inverse constant can be taken as a
degree-dependent constant divided by the sine of the smallest interior angle. -/
theorem lemma_1_27_triangle (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Cell) (p : MvPolynomial (Fin 2) ℝ), p.totalDegree ≤ k →
      let f := fun x : V => MvPolynomial.eval (fun i => x i) p
      sobolevSeminorm f 1 2 (poissonTriangleOpen K) volume ≤
        ENNReal.ofReal (C / (poissonTriangleSize K * Real.sin (poissonTriangleMinAngle K))) *
          sobolevSeminorm f 0 2 (poissonTriangleOpen K) volume := by
  obtain ⟨C, hC, hRef⟩ := reference_polynomial_inverse isBounded_referenceTriangle k
  refine ⟨C * 4, by positivity, fun K p hp => ?_⟩
  have hK : (fun x => poissonTriangleLinearPart K x + K.points 0) ''
      (referenceTriangle : Set V) = poissonTriangleOpen K :=
    by
      unfold poissonTriangleLinearPart poissonTriangleOpen
      exact (openTriangle_eq_image _ _ _ _).symm
  refine (polynomial_inverse_of_affine_reference isBounded_referenceTriangle
    (poissonTriangleLinearPart K) (K.points 0) hK hC hRef p hp).trans ?_
  apply mul_le_mul_of_nonneg_right _ zero_le
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (poissonTriangle_inverseNorm_le K) hC

/-- **Lemma 1.27**, rectangular case. On an axis-aligned rectangle, the inverse
constant grows at most linearly with the aspect ratio. -/
theorem lemma_1_27_rectangle (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : PoissonRectangle) (p : MvPolynomial (Fin 2) ℝ),
      p.totalDegree ≤ k →
      let f := fun x : V => MvPolynomial.eval (fun i => x i) p
      sobolevSeminorm f 1 2 K.cell volume ≤
        ENNReal.ofReal (C * K.aspect / K.size) * sobolevSeminorm f 0 2 K.cell volume := by
  have hb : Bornology.IsBounded (poissonReferenceSquare : Set V) :=
    Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)
  obtain ⟨C, hC, hRef⟩ := reference_polynomial_inverse hb k
  refine ⟨C * 2, by positivity, fun K p hp => ?_⟩
  refine (polynomial_inverse_of_affine_reference hb K.linearPart K.center K.image_ref
    hC hRef p hp).trans ?_
  apply mul_le_mul_of_nonneg_right _ zero_le
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (poissonRectangle_inverseNorm_le K) hC

end ElmanSilvesterWathen.Chapter01
