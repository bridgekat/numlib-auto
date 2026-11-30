/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Approximation.Quadrature.CompositeQuadrature
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleEdgeBubbleBounds

/-!
# Elman, Silvester and Wathen, Chapter 1: Exact tensor Simpson quadrature on a physical rectangle

This module accompanies Chapter 1 of [elman2014finite]. The Simpson nodes in one reference
coordinate of the rectangle.
-/

namespace ElmanSilvesterWathen.Chapter01

open EuclideanSpace MeasureTheory Set

noncomputable section

local notation "V" => FlowSpace 2

/-- The Simpson nodes in one reference coordinate of the rectangle. -/
def rectangleSimpsonNode : Fin 3 → ℝ := ![-1, 0, 1]

/-- The integer weights of the reference Simpson rule. -/
def rectangleSimpsonWeight : Fin 3 → ℝ := ![1, 4, 1]

private theorem polynomialReferenceSimpson {p : Polynomial ℝ} (hp : p.natDegree ≤ 3) :
    (∫ t in Ioo (-1 : ℝ) 1, p.eval t) =
      (1 / 3 : ℝ) * ∑ i, rectangleSimpsonWeight i * p.eval (rectangleSimpsonNode i) := by
  have h := Quadrature.integral_eq_simpson_of_natDegree_le
    (by norm_num : (-1 : ℝ) ≤ 1) hp
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at h
  rw [h]
  norm_num [rectangleSimpsonNode, rectangleSimpsonWeight, Fin.sum_univ_succ]
  ring

/-- The tensor Simpson rule used for the rectangular divergence rows
is exact for every product of two cubics in the reference coordinates. -/
theorem poissonRectangle_integral_separable_simpson (T : PoissonRectangle)
    {f g : Polynomial ℝ} (hf : f.natDegree ≤ 3) (hg : g.natDegree ≤ 3) :
    (∫ x in (T.cell : Set V),
      f.eval (T.linearPart.symm (x - T.center) 0) * g.eval (T.linearPart.symm (x - T.center) 1)) =
      T.width * T.height / 36 *
        ∑ i, ∑ j, (rectangleSimpsonWeight i * rectangleSimpsonWeight j) *
          (f.eval (rectangleSimpsonNode i) * g.eval (rectangleSimpsonNode j)) := by
  rw [poissonRectangle_integral_separable T (fun t => f.eval t) (fun t => g.eval t),
    polynomialReferenceSimpson hf, polynomialReferenceSimpson hg]
  have hinner (i : Fin 3) :
      (∑ j, (rectangleSimpsonWeight i * rectangleSimpsonWeight j) *
          (f.eval (rectangleSimpsonNode i) * g.eval (rectangleSimpsonNode j))) =
        (rectangleSimpsonWeight i * f.eval (rectangleSimpsonNode i)) *
          ∑ j, rectangleSimpsonWeight j * g.eval (rectangleSimpsonNode j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hinner, ← Finset.sum_mul]
  ring

/-- Tensor Simpson quadrature is exact for finite sums of products of
cubics, hence for tensor polynomials of coordinate degree at most three. -/
theorem poissonRectangle_integral_tensor_simpson (T : PoissonRectangle) {K : Type*} [Fintype K]
    (f g : K → Polynomial ℝ) (hf : ∀ k, (f k).natDegree ≤ 3)
    (hg : ∀ k, (g k).natDegree ≤ 3) :
    (∫ x in (T.cell : Set V), ∑ k,
      (f k).eval (T.linearPart.symm (x - T.center) 0) *
        (g k).eval (T.linearPart.symm (x - T.center) 1)) =
      T.width * T.height / 36 *
        ∑ i, ∑ j, (rectangleSimpsonWeight i * rectangleSimpsonWeight j) *
          ∑ k, (f k).eval (rectangleSimpsonNode i) * (g k).eval (rectangleSimpsonNode j) := by
  let H (k : K) (x : V) :=
    (f k).eval (T.linearPart.symm (x - T.center) 0) *
      (g k).eval (T.linearPart.symm (x - T.center) 1)
  let W (i j : Fin 3) := rectangleSimpsonWeight i * rectangleSimpsonWeight j
  let P (i j : Fin 3) (k : K) :=
    (f k).eval (rectangleSimpsonNode i) * (g k).eval (rectangleSimpsonNode j)
  have hI (k : K) : IntegrableOn (H k) (T.cell : Set V) := by
    have hC (i : Fin 2) : Continuous (fun x : V => T.linearPart.symm (x - T.center) i) := by
      exact (EuclideanSpace.proj i).continuous.comp
        (T.linearPart.symm.continuous.comp (continuous_id.sub continuous_const))
    have hH : Continuous (H k) := ((f k).continuous.comp (hC 0)).mul
      ((g k).continuous.comp (hC 1))
    exact memLp_one_iff_integrable.1 (hH.memLp_restrict_of_isBounded
      (Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)) 1)
  change (∫ x in (T.cell : Set V), ∑ k, H k x) =
    T.width * T.height / 36 * ∑ i, ∑ j, W i j * ∑ k, P i j k
  calc
    _ = ∑ k, ∫ x in (T.cell : Set V), H k x :=
      integral_finsetSum _ (fun k _ => hI k)
    _ = ∑ k, (T.width * T.height / 36) * ∑ i, ∑ j, W i j * P i j k :=
      Finset.sum_congr rfl fun k _ => poissonRectangle_integral_separable_simpson T (hf k) (hg k)
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      calc
        _ = ∑ i, ∑ k, ∑ j, W i j * P i j k := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k, W i j * P i j k :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          (Finset.mul_sum _ _ _).symm

private theorem referenceCenterPolynomial_degree :
    ((1 - Polynomial.X ^ 2 : Polynomial ℝ)).natDegree ≤ 2 := by
  have h₁ : (1 : Polynomial ℝ).natDegree ≤ 2 := by simp
  have h₂ : ((Polynomial.X : Polynomial ℝ) ^ 2).natDegree ≤ 2 := by simp
  exact Polynomial.natDegree_sub_le_of_le h₁ h₂

/-- The center bubble integrates an affine coordinate function to its
value at the cell center times the bubble mass. -/
theorem poissonRectangleBubble_center_mul_affineCoordinate (T : PoissonRectangle)
    (i : Fin 2) (a b : ℝ) :
    (∫ x in (T.cell : Set V),
      poissonRectangleBubble T none x * (a + b * T.linearPart.symm (x - T.center) i)) =
      4 / 9 * (T.width * T.height) * a := by
  let P : Polynomial ℝ := 1 - Polynomial.X ^ 2
  let G : Polynomial ℝ := P * (Polynomial.C a + Polynomial.C b * Polynomial.X)
  have hP : P.natDegree ≤ 2 := referenceCenterPolynomial_degree
  have h₁ : (Polynomial.C a).natDegree ≤ 1 := by simp
  have h₂ : (Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
    simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le b 1
  have hG : G.natDegree ≤ 3 :=
    Polynomial.natDegree_mul_le_of_le hP (Polynomial.natDegree_add_le_of_degree_le h₁ h₂)
  fin_cases i
  · have h := poissonRectangle_integral_separable_simpson T (f := G) (g := P)
      hG (hP.trans (by decide))
    calc
      _ = ∫ x in (T.cell : Set V),
          G.eval (T.linearPart.symm (x - T.center) 0) *
            P.eval (T.linearPart.symm (x - T.center) 1) := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp [poissonRectangleBubble_center_apply, G, P]
        ring
      _ = _ := by
        rw [h]
        norm_num [G, P, rectangleSimpsonWeight, rectangleSimpsonNode, Fin.sum_univ_succ]
        ring
  · have h := poissonRectangle_integral_separable_simpson T (f := P) (g := G)
      (hP.trans (by decide)) hG
    calc
      _ = ∫ x in (T.cell : Set V),
          P.eval (T.linearPart.symm (x - T.center) 0) *
            G.eval (T.linearPart.symm (x - T.center) 1) := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp [poissonRectangleBubble_center_apply, G, P]
        ring
      _ = _ := by
        rw [h]
        norm_num [G, P, rectangleSimpsonWeight, rectangleSimpsonNode, Fin.sum_univ_succ]
        ring

set_option maxHeartbeats 3000000 in
-- Evaluate the cubic factor at the endpoint sign of the side.
/-- A side bubble integrates an affine normal-coordinate
function to its value at the side midpoint times the bubble mass. -/
theorem poissonRectangleBubble_side_mul_affineNormalCoordinate
    (T : PoissonRectangle) (e : Fin 4) (a b : ℝ) :
    (∫ x in (T.cell : Set V),
      poissonRectangleBubble T (some e) x *
        (a + b * T.linearPart.symm (x - T.center)
          ((![1, 0] : Fin 2 → Fin 2) (poissonRectangleSideTangent e)))) =
      1 / 9 * (T.width * T.height) * (a + b * poissonRectangleSideNormalSign e) := by
  let σ := poissonRectangleSideNormalSign e
  let P : Polynomial ℝ := 1 - Polynomial.X ^ 2
  let E : Polynomial ℝ := Polynomial.C (1 / 2) *
    (Polynomial.X * (Polynomial.X + Polynomial.C σ))
  let G : Polynomial ℝ := E * (Polynomial.C a + Polynomial.C b * Polynomial.X)
  have hP : P.natDegree ≤ 2 := referenceCenterPolynomial_degree
  have hσ : (Polynomial.C σ).natDegree ≤ 1 := by simp
  have hS : (Polynomial.X + Polynomial.C σ).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le_of_degree_le Polynomial.natDegree_X_le hσ
  have hC : (Polynomial.C (1 / 2 : ℝ)).natDegree ≤ 0 := by simp
  have hE : E.natDegree ≤ 2 := Polynomial.natDegree_mul_le_of_le hC
    (Polynomial.natDegree_mul_le_of_le Polynomial.natDegree_X_le hS)
  have h₁ : (Polynomial.C a).natDegree ≤ 1 := by simp
  have h₂ : (Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
    simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le b 1
  have hG : G.natDegree ≤ 3 :=
    Polynomial.natDegree_mul_le_of_le hE (Polynomial.natDegree_add_le_of_degree_le h₁ h₂)
  have hsign : σ = 1 ∨ σ = -1 := by
    fin_cases e <;> norm_num [σ, poissonRectangleSideNormalSign]
  have hPmom : (∫ t in Ioo (-1 : ℝ) 1, P.eval t) = 4 / 3 := by
    rw [polynomialReferenceSimpson (hP.trans (by decide))]
    norm_num [P, rectangleSimpsonNode, rectangleSimpsonWeight, Fin.sum_univ_succ]
  have hGmom : (∫ t in Ioo (-1 : ℝ) 1, G.eval t) = (1 / 3) * (a + b * σ) := by
    rw [polynomialReferenceSimpson hG]
    rcases hsign with hPos | hNeg
    · norm_num [G, E, P, hPos, rectangleSimpsonWeight, rectangleSimpsonNode, Fin.sum_univ_succ]
    · norm_num [G, E, P, hNeg, rectangleSimpsonWeight, rectangleSimpsonNode, Fin.sum_univ_succ]
  by_cases he : poissonRectangleSideTangent e = 0
  · have hb (x : V) : poissonRectangleBubble T (some e) x =
        (1 - (T.linearPart.symm (x - T.center) 0) ^ 2) *
          sideBubbleEndpointFactor σ (T.linearPart.symm (x - T.center) 1) := by
      simpa [poissonRectangleReferenceAffineEdgeBubble, affineSideBubbleFactor, he, σ] using
        poissonRectangleReferenceAffineEdgeBubble_factor T e 1 0 x
    calc
      _ = ∫ x in (T.cell : Set V),
          P.eval (T.linearPart.symm (x - T.center) 0) *
            G.eval (T.linearPart.symm (x - T.center) 1) := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp [hb, he, G, E, P, sideBubbleEndpointFactor]
        ring
      _ = _ := by
        rw [poissonRectangle_integral_separable T (fun t => P.eval t) (fun t => G.eval t),
          hPmom, hGmom]
        change _ = 1 / 9 * (T.width * T.height) * (a + b * σ)
        ring
  · have he₁ : poissonRectangleSideTangent e = 1 := Fin.eq_one_of_ne_zero _ he
    have hb (x : V) : poissonRectangleBubble T (some e) x =
        sideBubbleEndpointFactor σ (T.linearPart.symm (x - T.center) 0) *
          (1 - (T.linearPart.symm (x - T.center) 1) ^ 2) := by
      simpa [poissonRectangleReferenceAffineEdgeBubble, affineSideBubbleFactor, he₁, σ] using
        poissonRectangleReferenceAffineEdgeBubble_factor T e 1 0 x
    calc
      _ = ∫ x in (T.cell : Set V),
          G.eval (T.linearPart.symm (x - T.center) 0) *
            P.eval (T.linearPart.symm (x - T.center) 1) := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp [hb, he₁, G, E, P, sideBubbleEndpointFactor]
        ring
      _ = _ := by
        rw [poissonRectangle_integral_separable T (fun t => G.eval t) (fun t => P.eval t),
          hGmom, hPmom]
        change _ = 1 / 9 * (T.width * T.height) * (a + b * σ)
        ring

/-- The normal-coordinate moment for a vertical side bubble. -/
theorem poissonRectangleBubble_verticalSide_mul_affineCoordinate
    (T : PoissonRectangle) (e : Fin 4) (he : poissonRectangleSideTangent e = 1) (a b : ℝ) :
    (∫ x in (T.cell : Set V),
      poissonRectangleBubble T (some e) x * (a + b * T.linearPart.symm (x - T.center) 0)) =
      1 / 9 * (T.width * T.height) * (a + b * poissonRectangleSideNormalSign e) := by
  simpa only [he, Matrix.cons_val_one, Matrix.cons_val_zero] using
    poissonRectangleBubble_side_mul_affineNormalCoordinate T e a b

/-- The normal-coordinate moment for a horizontal side bubble. -/
theorem poissonRectangleBubble_horizontalSide_mul_affineCoordinate
    (T : PoissonRectangle) (e : Fin 4) (he : poissonRectangleSideTangent e = 0) (a b : ℝ) :
    (∫ x in (T.cell : Set V),
      poissonRectangleBubble T (some e) x * (a + b * T.linearPart.symm (x - T.center) 1)) =
      1 / 9 * (T.width * T.height) * (a + b * poissonRectangleSideNormalSign e) := by
  simpa only [he, Matrix.cons_val_zero] using
    poissonRectangleBubble_side_mul_affineNormalCoordinate T e a b

end
end ElmanSilvesterWathen.Chapter01
