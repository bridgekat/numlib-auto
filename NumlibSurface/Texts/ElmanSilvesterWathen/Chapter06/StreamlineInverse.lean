/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PlanarStiffness

/-!
# Elman, Silvester and Wathen, Chapter 6: Geometric inverse estimate for the broken Laplacian

This module accompanies Chapter 6 of [elman2014finite]. Problem 6.5. The physical broken Laplacian
has an inverse bound with a degree-dependent constant on triangles and axis-aligned rectangles. The
geometric factors are the reciprocal of the minimum-angle sine and the aspect ratio, respectively.
-/

open EuclideanSpace MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter06

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H₁[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T
local notation "μ[" T "]" => volume.restrict (T : Set V)
local notation "P" => MvPolynomial (Fin 2) ℝ
local notation "e₂" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)
local notation "evalP" => fun p : P => fun x : V => MvPolynomial.eval (fun i => x i) p
local notation "lower" => fun {T : Opens V} => toLowerOrderL ℝ e₂ 2 T volume (by decide : 1 ≤ 2)

private def cellPartial {T : Opens V} (U : H₂[T]) (i : Fin 2) : H₁[T] :=
  partialDeriv ℝ e₂ 2 T volume i U

set_option maxHeartbeats 800000 in
-- Match the first weak derivative in the order-one and order-two realizations.
private theorem cellPartial_polynomial {T : Opens V} (U : H₂[T]) (p : P)
    (hU : fn (lower U) =ᵐ[μ[T]] evalP p) (i : Fin 2) :
    fn (cellPartial U i) =ᵐ[μ[T]] evalP (MvPolynomial.pderiv i p) := by
  have hp : fn (lower U) =ᵐ[μ[T]] MvPolynomial.evalBasis e₂ p :=
    hU.mono fun x hx => hx.trans (MvPolynomial.evalBasis_basisFun p x).symm
  have h := SobolevEuclidean.weakDeriv_single_ae_eq_fderiv (lower U)
    ((MvPolynomial.contDiff_evalBasis e₂ p).of_le (by simp)) hp i
  rw [cellPartial, fn_partialDeriv]
  refine h.mono (fun x hx => ?_)
  have he : weakDeriv (lower U) (MultiIndexLE.single i) = weakDeriv U (MultiIndexLE.singleLE i) :=
    rfl
  rw [he] at hx
  refine hx.trans ?_
  change fderiv ℝ (MvPolynomial.evalBasis e₂ p) x (single i 1) =
    MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv i p)
  rw [show single i (1 : ℝ) = e₂ i from (basisFun_toBasis_apply _).symm,
    MvPolynomial.fderiv_evalBasis_apply_basis]
  exact MvPolynomial.evalBasis_basisFun (MvPolynomial.pderiv i p) x

set_option maxHeartbeats 1200000 in
-- Apply the scalar inverse estimate to both physical weak coordinate derivatives.
private theorem laplacian_inverse_of_polynomial_derivatives {T : Opens V} (U : H₂[T]) (p : P)
    (hU : fn (lower U) =ᵐ[μ[T]] evalP p) {k : ℕ} (hk : p.totalDegree ≤ k)
    {c : ℝ} (hc : 0 ≤ c)
    (hinv : ∀ q : P, q.totalDegree ≤ k →
      sobolevSeminorm (evalP q) 1 2 T volume ≤
        ENNReal.ofReal c * sobolevSeminorm (evalP q) 0 2 T volume) :
    ‖sobolevLaplacianL T U‖ ≤ (2 * c) * gradNorm (lower U) := by
  have hgrad (i : Fin 2) : gradNorm (cellPartial U i) ≤
      c * ‖weakDeriv (lower U) (MultiIndexLE.single i)‖ := by
    have hd : (MvPolynomial.pderiv i p).totalDegree ≤ k :=
      ((MvPolynomial.totalDegree_pderiv_le i p).trans (Nat.sub_le _ _)).trans hk
    have hb := poissonGradNorm_le_of_seminorm_inverse (cellPartial U i)
      (cellPartial_polynomial U p hU i) hc (hinv _ hd)
    have hvalue : poissonVolumeValue (cellPartial U i) =
        weakDeriv (lower U) (MultiIndexLE.single i) := by
      change weakDeriv U (MultiIndexLE.addSingle i (0 : MultiIndexLE (Fin 2) 1)) = _
      rw [MultiIndexLE.addSingle_zero]
      rfl
    simpa only [hvalue] using hb
  rw [sobolevLaplacianL_apply]
  calc
    _ ≤ ∑ i : Fin 2, ‖weakDeriv U (MultiIndexLE.addSingle i (MultiIndexLE.single i))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin 2, c * gradNorm (lower U) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      change ‖weakDeriv (cellPartial U i) (MultiIndexLE.single i)‖ ≤ _
      exact (norm_weakDeriv_single_le_gradNorm (cellPartial U i) i).trans
        ((hgrad i).trans (mul_le_mul_of_nonneg_left
          (norm_weakDeriv_single_le_gradNorm (lower U) i) hc))
    _ = _ := by rw [Fin.sum_univ_two]; ring

set_option maxHeartbeats 1400000 in
-- The two element estimates use the same polynomial degree and distinct geometric scales.
/-- Problem 6.5. The physical broken Laplacian has an inverse bound with
a degree-dependent constant on triangles and axis-aligned rectangles.
The geometric factors are the reciprocal of the minimum-angle sine
and the aspect ratio, respectively. -/
theorem streamlineDiffusion_geometricInverseEstimate (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (T : Affine.Simplex ℝ V 2) (U : H₂[poissonTriangleOpen T]) (p : P),
        p.totalDegree ≤ k → fn (lower U) =ᵐ[μ[poissonTriangleOpen T]] evalP p →
        ‖sobolevLaplacianL (poissonTriangleOpen T) U‖ ≤
          (C / (poissonTriangleSize T * Real.sin (poissonTriangleMinAngle T))) *
            gradNorm (lower U)) ∧
      (∀ (T : PoissonRectangle) (U : H₂[T.cell]) (p : P),
        p.totalDegree ≤ k → fn (lower U) =ᵐ[μ[T.cell]] evalP p →
        ‖sobolevLaplacianL T.cell U‖ ≤ (C * T.aspect / T.size) * gradNorm (lower U)) := by
  obtain ⟨Ct, hCt, ht⟩ := lemma_1_27_triangle k
  obtain ⟨Cr, hCr, hr⟩ := lemma_1_27_rectangle k
  let C := 2 * max Ct Cr + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have htC : 2 * Ct ≤ C := by
    dsimp [C]
    linarith only [le_max_left Ct Cr]
  have hrC : 2 * Cr ≤ C := by
    dsimp [C]
    linarith only [le_max_right Ct Cr]
  refine ⟨C, hC, ?_, ?_⟩
  · intro T U p hp hU
    let d := poissonTriangleSize T * Real.sin (poissonTriangleMinAngle T)
    have hd : 0 ≤ d := by
      refine mul_nonneg ?_ (Real.sin_nonneg_of_nonneg_of_le_pi
        (poissonTriangleMinAngle_pos T).le ?_)
      · unfold poissonTriangleSize
        positivity
      · exact (poissonTriangleMinAngle_le_pi_div_three T).trans (by linarith [Real.pi_pos])
    have h := laplacian_inverse_of_polynomial_derivatives U p hU hp
      (div_nonneg hCt hd) (ht T)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (gradNorm_nonneg _))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right htC hd
  · intro T U p hp hU
    have hsize : 0 ≤ T.size := T.width_pos.le.trans (le_max_left _ _)
    have haspect := zero_le_one.trans T.one_le_aspect
    have h := laplacian_inverse_of_polynomial_derivatives U p hU hp
      (div_nonneg (mul_nonneg hCr haspect) hsize) (hr T)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (gradNorm_nonneg _))
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrC haspect) hsize

end
end ElmanSilvesterWathen.Chapter06
