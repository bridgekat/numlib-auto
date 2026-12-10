/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotonicityDerivative
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.KKTBlocks
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.KKTCoercivity
import Numlib.Optimization.Subproblem.Model
import Mathlib.Analysis.Convex.Extreme

/-!
# Positive-definiteness criteria for the KKT derivative
-/

open Set Bornology InnerProductSpace
open Complementarity.InteriorPoint
open scoped Gradient RealInnerProductSpace

namespace FacchineiPang.Chapter11

variable {ι X U : Type*} [Fintype ι]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
local notation "V" => EuclideanSpace ℝ ι

/-- The coordinate derivatives of the inequality functions, as one Jacobian. -/
noncomputable def kktInequalityJacobian (g : ι → X → ℝ) (x : X) : X →ₗ[ℝ] V :=
  (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi fun i => (fderiv ℝ (g i) x).toLinearMap)

/-- The polyhedron obtained by keeping the affine inequality functions
and the full affine equality constraint. -/
def affineConstraintPolyhedron (g : ι → X → ℝ) (A : X →ₗ[ℝ] U) (b : U) : Set X :=
  {x | (∀ i, ∀ a : X →ᵃ[ℝ] ℝ, (∀ y, g i y = a y) → g i x ≤ 0) ∧ A x + b = 0}

private theorem gradientDifferentiable {f : X → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (gradient f) := by
  change Differentiable ℝ ((toDual ℝ X).symm ∘ fderiv ℝ f)
  exact (toDual ℝ X).symm.differentiable.comp
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)

private theorem convexGradient_monotone {f : X → ℝ} (hf : ConvexOn ℝ univ f)
    (hd : Differentiable ℝ f) : IsMonotoneOperatorOn (gradient f) univ := by
  rw [isMonotoneOperatorOn_iff]
  intro x hx y hy
  have h₁ := LinearizedGap.affine_le_of_convexOn hf hx hy (hd x).hasFDerivAt
  have h₂ := LinearizedGap.affine_le_of_convexOn hf hy hx (hd y).hasFDerivAt
  rw [← inner_gradient_left, ← neg_sub x y, inner_neg_right] at h₁
  rw [← inner_gradient_left] at h₂
  rw [inner_sub_left]
  linarith only [h₁, h₂]

omit [FiniteDimensional ℝ X] in
private theorem quadraticForm_fderiv_nonneg {T : X → X} (hd : Differentiable ℝ T)
    (hm : IsMonotoneOperatorOn T univ) (x d : X) :
    0 ≤ ⟪d, fderiv ℝ T x d⟫ := by
  rw [real_inner_comm (fderiv ℝ T x d) d]
  exact (isMonotoneOperatorOn_iff_fderiv_nonneg isOpen_univ convex_univ hd.differentiableOn).mp
    hm x (mem_univ _) d

private theorem lagrangianDerivative_pairing {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (hF : Differentiable ℝ F) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (l : V) (u : U) (x d : X) :
    ⟪d, fderiv ℝ (fun z => lagrangianField F g A l z u) x d⟫ =
      ⟪d, fderiv ℝ F x d⟫ + ∑ i, l i * ⟪d, fderiv ℝ (gradient (g i)) x d⟫ := by
  have hd := ((hF x).hasFDerivAt.add (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (((gradientDifferentiable (hg i)) x).hasFDerivAt).const_smul (l i)))).add_const
      (A.adjoint u)
  change HasFDerivAt (fun z => lagrangianField F g A l z u) _ x at hd
  rw [hd.fderiv]
  simp only [add_apply, sum_apply, smul_apply, inner_add_right, inner_sum, real_inner_smul_right]

private theorem lagrangianDerivative_nonneg {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (hF : Differentiable ℝ F) (hm : IsMonotoneOperatorOn F univ)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hd : ∀ i, ContDiff ℝ 2 (g i))
    {l : V} (hl : ∀ i, 0 ≤ l i) (u : U) (x d : X) :
    0 ≤ ⟪d, fderiv ℝ (fun z => lagrangianField F g A l z u) x d⟫ := by
  rw [lagrangianDerivative_pairing A hF hd]
  exact add_nonneg (quadraticForm_fderiv_nonneg hF hm x d)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hl i)
      (quadraticForm_fderiv_nonneg (gradientDifferentiable (hd i))
        (convexGradient_monotone (hg i) ((hd i).differentiable (by norm_num))) x d))

/-- Proposition 11.5.9(a) of [facchinei2003finite]. A positive-definite
primal derivative or inequality Hessian suffices at every point. -/
theorem proposition_11_5_9_a {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (hF : ContDiff ℝ 1 F) (hm : IsMonotoneOperatorOn F univ)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hd : ∀ i, ContDiff ℝ 2 (g i))
    (hpos : ∀ x, (∀ d ≠ 0, 0 < ⟪d, fderiv ℝ F x d⟫) ∨
      ∃ i, ∀ d ≠ 0, 0 < ⟪d, fderiv ℝ (gradient (g i)) x d⟫)
    (x : X) (l : V) (u : U) (hl : ∀ i, 0 < l i) :
    KKTPositiveDefiniteness (kktInequalityJacobian g x)
      (fderiv ℝ (fun z => lagrangianField F g A l z u) x).toLinearMap A := by
  have hFd := hF.differentiable one_ne_zero
  apply KKTPositiveDefiniteness.of_nonneg_of_pos
  · exact lagrangianDerivative_nonneg A hFd hm hg hd (fun i => (hl i).le) u x
  · intro d hne
    change 0 < ⟪d, fderiv ℝ (fun z => lagrangianField F g A l z u) x d⟫
    rw [lagrangianDerivative_pairing A hFd hd]
    have hn i : 0 ≤ l i * ⟪d, fderiv ℝ (gradient (g i)) x d⟫ := mul_nonneg (hl i).le
      (quadraticForm_fderiv_nonneg (gradientDifferentiable (hd i))
        (convexGradient_monotone (hg i) ((hd i).differentiable (by norm_num))) x d)
    rcases hpos x with hf | ⟨i, hi⟩
    · exact add_pos_of_pos_of_nonneg (hf d hne) (Finset.sum_nonneg fun j _ => hn j)
    · exact add_pos_of_nonneg_of_pos (quadraticForm_fderiv_nonneg hFd hm x d)
        ((mul_pos (hl i) (hi d hne)).trans_le
          (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)))

private theorem affine_add_smul_of_derivative_eq_zero (a : X →ᵃ[ℝ] ℝ) {x d : X}
    (hd : fderiv ℝ a x d = 0) (y : X) (t : ℝ) : a (y + t • d) = a y := by
  rw [(a.hasFDerivAt_of_finiteDimensional x).fderiv] at hd
  have ha : a.linear d = 0 := hd
  rw [add_comm]
  change a ((t • d) +ᵥ y) = a y
  rw [a.map_vadd, map_smul, ha, smul_zero, zero_vadd]

/-- Proposition 11.5.9(c) of [facchinei2003finite]. A vertex of the
polyhedron of affine constraints makes the common Jacobian kernel trivial. -/
theorem proposition_11_5_9_c {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (b : U) (hF : ContDiff ℝ 1 F) (hm : IsMonotoneOperatorOn F univ)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hd : ∀ i, ContDiff ℝ 2 (g i))
    (hv : ((affineConstraintPolyhedron g A b).extremePoints ℝ).Nonempty)
    (x : X) (l : V) (u : U) (hl : ∀ i, 0 < l i) :
    KKTPositiveDefiniteness (kktInequalityJacobian g x)
      (fderiv ℝ (fun z => lagrangianField F g A l z u) x).toLinearMap A := by
  refine ⟨fun d _ => lagrangianDerivative_nonneg A (hF.differentiable one_ne_zero) hm hg hd
    (fun i => (hl i).le) u x d, ?_⟩
  intro d hAd hG hne
  exfalso
  obtain ⟨v, hv⟩ := hv
  obtain ⟨hv, hext⟩ := mem_extremePoints_iff_left.mp hv
  have hline (t : ℝ) : v + t • d ∈ affineConstraintPolyhedron g A b := by
    refine ⟨?_, by rw [map_add, map_smul, hAd, smul_zero, add_zero]; exact hv.2⟩
    intro i a ha
    have he : g i = a := funext ha
    have hd' : fderiv ℝ (g i) x d = 0 := congrArg (fun w : V => w i) hG
    rw [he] at hd' ⊢
    rw [affine_add_smul_of_derivative_eq_zero a hd' v t]
    exact (ha v).symm ▸ hv.1 i a ha
  have hmid : v ∈ openSegment ℝ (v + (1 : ℝ) • d) (v + (-1 : ℝ) • d) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have he := hext _ (hline 1) _ (hline (-1)) hmid
  exact hne (by simpa only [one_smul, add_eq_left] using he)

private theorem eq_along_line_of_quadModel {f : X → ℝ}
    (c : ℝ) (v : X) (Q : X →L[ℝ] X) (hQ : (Q : X →ₗ[ℝ] X).IsSymmetric)
    (hf : f = fun y => c + Subproblem.quadModel v Q y) (x d : X)
    (hd : fderiv ℝ f x d = 0) (hq : ⟪d, fderiv ℝ (gradient f) x d⟫ = 0) (t : ℝ) :
    f (x + t • d) = f x := by
  have hgrad : gradient f = fun y => v + Q y := by
    funext y
    rw [hf]
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (Subproblem.hasFDerivAt_quadModel (g := v) hQ y).const_add c
  have hH : fderiv ℝ (gradient f) x = Q := by
    rw [hgrad]
    exact (Q.hasFDerivAt.const_add v).fderiv
  have hlinear : ⟪v + Q x, d⟫ = 0 := by
    rw [← congrFun hgrad x, inner_gradient_left]
    exact hd
  rw [hH] at hq
  rw [hf]
  change c + Subproblem.quadModel v Q (x + t • d) = c + Subproblem.quadModel v Q x
  rw [Subproblem.quadModel_add_smul hQ, hlinear, hq, mul_zero, mul_zero, add_zero, add_zero]

/-- Proposition 11.5.9(b) of [facchinei2003finite], adding nonemptiness of
the primal feasible set. Each quadratic is represented by a constant, a
linear term, and a symmetric quadratic term. -/
theorem proposition_11_5_9_b_of_nonempty {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (b : U) (hF : ContDiff ℝ 1 F) (hm : IsMonotoneOperatorOn F univ)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hd : ∀ i, ContDiff ℝ 2 (g i))
    (hquad : ∀ i, ∃ (c : ℝ) (v : X) (Q : X →L[ℝ] X),
      (Q : X →ₗ[ℝ] X).IsSymmetric ∧ g i = fun y => c + Subproblem.quadModel v Q y)
    (hb : IsBounded (relaxedKKTFeasible g A b 0 0)) (hne : (relaxedKKTFeasible g A b 0 0).Nonempty)
    (x : X) (l : V) (u : U) (hl : ∀ i, 0 < l i) :
    KKTPositiveDefiniteness (kktInequalityJacobian g x)
      (fderiv ℝ (fun z => lagrangianField F g A l z u) x).toLinearMap A := by
  have hFd := hF.differentiable one_ne_zero
  have hn := lagrangianDerivative_nonneg A hFd hm hg hd (fun i => (hl i).le) u x
  refine ⟨fun d _ => hn d, ?_⟩
  intro d hAd hG hdne
  change 0 < ⟪d, fderiv ℝ (fun z => lagrangianField F g A l z u) x d⟫
  by_contra! hz
  have hsum : ⟪d, fderiv ℝ F x d⟫ + ∑ i, l i * ⟪d, fderiv ℝ (gradient (g i)) x d⟫ = 0 := by
    rw [← lagrangianDerivative_pairing A hFd hd]
    exact le_antisymm hz (hn d)
  have hqnon i : 0 ≤ ⟪d, fderiv ℝ (gradient (g i)) x d⟫ :=
    quadraticForm_fderiv_nonneg (gradientDifferentiable (hd i))
      (convexGradient_monotone (hg i) ((hd i).differentiable (by norm_num))) x d
  have hquadzero i : ⟪d, fderiv ℝ (gradient (g i)) x d⟫ = 0 := by
    have hi := Finset.single_le_sum (s := Finset.univ)
      (fun j _ => mul_nonneg (hl j).le (hqnon j)) (Finset.mem_univ i)
    have hnn := quadraticForm_fderiv_nonneg hFd hm x d
    have hle : l i * ⟪d, fderiv ℝ (gradient (g i)) x d⟫ ≤ l i * 0 := by
      linarith only [hi, hnn, hsum]
    exact le_antisymm (le_of_mul_le_mul_left hle (hl i)) (hqnon i)
  have hline (t : ℝ) : x + t • d ∈ relaxedKKTFeasible g A b (fun i => g i x) ‖A x + b‖ := by
    refine ⟨fun i => ?_, by rw [map_add, map_smul, hAd, smul_zero, add_zero]⟩
    obtain ⟨c, v, Q, hQ, he⟩ := hquad i
    have hrow : fderiv ℝ (g i) x d = 0 := congrArg (fun w : V => w i) hG
    exact (eq_along_line_of_quadModel c v Q hQ he x d hrow (hquadzero i) t).le
  obtain ⟨M, hM⟩ := (isBounded_relaxedKKTFeasible_of_isBounded g A b
    (fun i => (hd i).continuous) hg hb hne (fun i => g i x) ‖A x + b‖).exists_norm_le
  let t := (M + ‖x‖ + 1) / ‖d‖
  have ht : 0 ≤ t := by
    have hMx : ‖x‖ ≤ M := by simpa using hM _ (hline 0)
    exact div_nonneg (by linarith only [hMx, norm_nonneg x]) (norm_nonneg _)
  have hbound := (norm_sub_le (x + t • d) x).trans (add_le_add_left (hM _ (hline t)) ‖x‖)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at hbound
  have hval : t * ‖d‖ = M + ‖x‖ + 1 :=
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hdne)
  linarith only [hbound, hval]

end FacchineiPang.Chapter11
