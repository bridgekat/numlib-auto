/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleEfficiency
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularMixedClement
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleSideOscillation

/-!
# Elman, Silvester and Wathen, Chapter 1: Reliability of the rectangular bubble estimator

The volume and side comparisons bound the explicit residual estimator by the local corrections and
physical oscillation terms. Constant side residuals give the form in (1.101). This material
accompanies Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open Chapter06 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "L²[" Ω "]" => Lp ℝ 2 (volume.restrict (Ω : Set V))

private theorem square_le_twice_square_add_square {x y z : ℝ} (hx : 0 ≤ x) (h : x ≤ y + z) :
    x ^ 2 ≤ 2 * y ^ 2 + 2 * z ^ 2 := by
  calc
    _ ≤ (y + z) ^ 2 := pow_le_pow_left₀ hx h _
    _ ≤ _ := by nlinarith [sq_nonneg (y - z)]

variable {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))

local notation "ΓD" => M.essentialSides D
local notation "ΓN" => frontier (Ω : Set V) \ ΓD
local notation "λ[" e "]" => poissonRectangleSideMeasure M e

omit [Fintype I] in
/-- The actual volume residual is controlled by the projected volume
recovery and the (L^2) cell oscillation. -/
theorem poissonRectangleBubbleEstimator_controls_volume_with_oscillation
    (f : L²[Ω]) (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (uh : M.q1Space) (i : I) :
    (M.cells i).size * ‖poissonRectangleCellResidual M f i‖ ≤
      (9 / 4 * Real.sqrt (256 / 45)) * (M.cells i).aspect *
        poissonBubbleEstimator M D R f gN uh i +
      (M.cells i).size * poissonRectangleResidualOscillation M f i := by
  let T := M.cells i
  let μ := volume.restrict (T.cell : Set V)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (Metric.isBounded_closedBall.subset
      (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne
  let r := poissonRectangleCellResidual M f i
  let m := poissonRectangleResidualMean M f i
  let p := Lp.const 2 μ m
  have hp : ‖p‖ = Real.sqrt (T.width * T.height) * |m| := by
    dsimp only [p]
    rw [Lp.norm_const' _ _ _ (by norm_num) (by norm_num), poissonRectangle_measureReal_cell,
      Real.norm_eq_abs, mul_comm]
    norm_num [Real.sqrt_eq_rpow]
  have h := poissonRectangleBubbleEstimator_controls_volume M R D f gN uh i
  let η := poissonBubbleEstimator M D R f gN uh i
  have hs : 0 ≤ T.size := T.width_pos.le.trans (le_max_left _ _)
  change T.size * ‖r‖ ≤ (9 / 4 * Real.sqrt (256 / 45)) * T.aspect * η +
    T.size * ‖r - p‖
  calc
    _ ≤ T.size * (‖p‖ + ‖r - p‖) := by
      apply mul_le_mul_of_nonneg_left _ hs
      simpa only [add_sub_cancel] using norm_add_le p (r - p)
    _ = (T.size * Real.sqrt (T.width * T.height) * |m|) + T.size * ‖r - p‖ := by
      rw [mul_add, hp, mul_assoc]
    _ ≤ _ := add_le_add h le_rfl

omit [Fintype I] in
private theorem poissonRectangleEdgeResidualLp_eq_zero_of_essential
    (hD : PoissonRectangleEssentialBoundary M R D)
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) (uh : M.q1Space)
    (e : I × Fin 4) (he : e ∈ D) :
    poissonRectangleEdgeResidualLp M R D gN uh e = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  refine ((poissonRectangleEdgeResidual_memLp M R D gN uh e).coeFn_toLp).trans ?_
  rw [poissonRectangleEdgeResidual, dite_eq_left (hD e he)]
  filter_upwards [ae_mem_segment ((M.cells e.1).vertex (PoissonRectangle.edgeStart e.2))
    ((M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2))] with x hx
  have hΓ : x ∈ ΓD := mem_iUnion₂.mpr ⟨e, he, hx⟩
  exact indicator_of_notMem (fun h : x ∈ ΓN => h.2 hΓ) _

/-- On a cell the explicit estimator is bounded by the solved midpoint
correction and the separately scaled oscillations of volume and side data. -/
theorem poissonRectangleExplicitEstimatorSq_le_bubbles_oscillation
    (hD : PoissonRectangleEssentialBoundary M R D) {ρ : ℝ}
    (f : L²[Ω]) (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (uh : M.q1Space) (i : I) (ha : (M.cells i).aspect ≤ ρ) :
    let A := max ((9 / 4 * Real.sqrt (256 / 45)) * ρ) ((9 / 2) * Real.sqrt ρ)
    let T := M.cells i
    poissonRectangleExplicitEstimatorSq M R D f gN uh i ≤
      10 * A ^ 2 * poissonBubbleEstimator M D R f gN uh i ^ 2 +
        2 * ((T.size * poissonRectangleResidualOscillation M f i) ^ 2 +
          ∑ a : Fin 4, poissonRectangleSideLength T a *
            poissonRectangleEdgeResidualOscillation M R D gN uh (i, a) ^ 2) := by
  classical
  intro A T
  let η := poissonBubbleEstimator M D R f gN uh i
  have hη : 0 ≤ η := gradNorm_nonneg _
  have hA : 0 ≤ A := (show 0 ≤ 9 / 2 * Real.sqrt ρ by positivity).trans (le_max_right _ _)
  let r := poissonRectangleCellResidual M f i
  let o := poissonRectangleResidualOscillation M f i
  let l (a : Fin 4) := poissonRectangleSideLength T a
  let s (a : Fin 4) := poissonRectangleEdgeResidualLp M R D gN uh (i, a)
  let p (a : Fin 4) := poissonRectangleEdgeResidualOscillation M R D gN uh (i, a)
  have hV : T.size * ‖r‖ ≤ A * η + T.size * o := by
    apply (poissonRectangleBubbleEstimator_controls_volume_with_oscillation M R D f gN uh i).trans
    exact add_le_add (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left ha (by positivity)).trans (le_max_left _ _)) hη) le_rfl
  have hE (a : Fin 4) : Real.sqrt (l a) * ‖s a‖ ≤ A * η + Real.sqrt (l a) * p a := by
    by_cases h : a ∈ poissonRectangleActiveBubbleSides D i
    · have h' :=
        poissonRectangleBubbleEstimator_controls_side_with_oscillation M R D f gN uh i a h
      apply h'.trans
      exact add_le_add (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha) (by norm_num)).trans (le_max_right _ _))
        hη) le_rfl
    · have he : (i, a) ∈ D := by simpa [poissonRectangleActiveBubbleSides] using h
      change Real.sqrt (l a) * ‖poissonRectangleEdgeResidualLp M R D gN uh (i, a)‖ ≤ _
      rw [poissonRectangleEdgeResidualLp_eq_zero_of_essential M R D hD gN uh (i, a) he,
        norm_zero, mul_zero]
      exact add_nonneg (mul_nonneg hA hη) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hvolume : T.size ^ 2 * ‖r‖ ^ 2 ≤ 2 * (A * η) ^ 2 + 2 * (T.size * o) ^ 2 := by
    rw [← mul_pow]
    exact square_le_twice_square_add_square
      (mul_nonneg (T.width_pos.le.trans (le_max_left _ _)) (norm_nonneg _)) hV
  have hside (a : Fin 4) : l a * ‖s a‖ ^ 2 ≤ 2 * (A * η) ^ 2 + 2 * (l a * p a ^ 2) := by
    have h := square_le_twice_square_add_square
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (hE a)
    have hl : 0 ≤ l a := (poissonRectangleSideLength_pos T a).le
    simpa only [mul_pow, Real.sq_sqrt hl] using h
  calc
    _ = T.size ^ 2 * ‖r‖ ^ 2 + ∑ a : Fin 4, l a * ‖s a‖ ^ 2 := rfl
    _ ≤ (2 * (A * η) ^ 2 + 2 * (T.size * o) ^ 2) +
        ∑ a : Fin 4, (2 * (A * η) ^ 2 + 2 * (l a * p a ^ 2)) :=
      add_le_add hvolume (Finset.sum_le_sum fun a _ => hside a)
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]
      change _ = 10 * A ^ 2 * η ^ 2 + 2 * ((T.size * o) ^ 2 + ∑ a : Fin 4, l a * p a ^ 2)
      ring

/-- **Theorem 1.24** of [elman2014finite] with a side oscillation term for
the physical midpoint-only correction. The edge term vanishes when the
side residuals are constant, and the two oscillations carry the physical
cell and edge weights of the explicit indicator. -/
theorem theorem_1_24_rectangular_with_sideOscillation (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset) (D : Finset (I × Fin 4)),
      (∀ e ∈ D, poissonRectangleIsBoundarySide M R e) →
      PoissonRectangleNoPinchedVertices M →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ (f : L²[Ω])
        (gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (M.essentialSides D)))
        (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict
          (frontier (Ω : Set V) \ M.essentialSides D)))
        {u : H[Ω]} (uh : M.q1Space) (lift : H[Ω]),
      let T_D : H[Ω] →L[ℝ] Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (M.essentialSides D)) :=
        poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides D)
      let T_N := poissonBoundaryTrace (M.triangulation.traceFamily hI)
        (frontier (Ω : Set V) \ M.essentialSides D)
      T_D lift = gD →
      isWeakPoissonSolution Ω T_D T_N gD gN f u →
      isPoissonGalerkinSolution (M.q1TestSpace (M.triangulation.traceFamily hI) D)
        lift (poissonLoad T_N f gN) uh →
      gradNorm (u - (uh : H[Ω])) ≤
        C * Real.sqrt (∑ i, (poissonBubbleEstimator M D R f gN uh i ^ 2 +
          (((M.cells i).size * poissonRectangleResidualOscillation M f i) ^ 2 +
            ∑ a : Fin 4, poissonRectangleSideLength (M.cells i) a *
              poissonRectangleEdgeResidualOscillation M R D gN uh (i, a) ^ 2))) := by
  obtain ⟨C, hC, h⟩ := remark_1_28 ρ hρ
  let A := max ((9 / 4 * Real.sqrt (256 / 45)) * ρ) ((9 / 2) * Real.sqrt ρ)
  let B := max (10 * A ^ 2) (2 : ℝ)
  have hB : 0 ≤ B := (by norm_num : 0 ≤ (2 : ℝ)).trans (le_max_right _ _)
  refine ⟨C * Real.sqrt B, mul_nonneg hC (Real.sqrt_nonneg _), ?_⟩
  intro Ω I _ M R hI D hD hgeometry ha f gD gN u uh lift T_D T_N hlift hu huh
  let x (i : I) := poissonBubbleEstimator M D R f gN uh i ^ 2
  let o (i : I) := ((M.cells i).size * poissonRectangleResidualOscillation M f i) ^ 2 +
    ∑ a : Fin 4, poissonRectangleSideLength (M.cells i) a *
      poissonRectangleEdgeResidualOscillation M R D gN uh (i, a) ^ 2
  have hbound (i : I) : poissonRectangleExplicitEstimatorSq M R D f gN uh i ≤ B * (x i + o i) := by
    have hlocal := poissonRectangleExplicitEstimatorSq_le_bubbles_oscillation M R D hD
      f gN uh i (ha i)
    have hO : 0 ≤ o i :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ =>
        mul_nonneg (poissonRectangleSideLength_pos _ _).le (sq_nonneg _))
    calc
      _ ≤ 10 * A ^ 2 * x i + 2 * o i := hlocal
      _ ≤ B * x i + B * o i := add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hO)
      _ = _ := (mul_add B (x i) (o i)).symm
  refine (h M R hI D hD hgeometry ha f gD gN uh lift hlift hu huh).trans ?_
  have hsum : (∑ i, poissonRectangleExplicitEstimatorSq M R D f gN uh i) ≤
      ∑ i, B * (x i + o i) := Finset.sum_le_sum fun i _ => hbound i
  change C * Real.sqrt (∑ i, poissonRectangleExplicitEstimatorSq M R D f gN uh i) ≤
    C * Real.sqrt B * Real.sqrt (∑ i, (x i + o i))
  rw [mul_assoc, ← Real.sqrt_mul hB]
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) hC
  rw [Finset.mul_sum]
  exact hsum

/-- **Equation (1.101)** of [elman2014finite] under the constant-side-residual
condition used in its proof. The parameter (h) bounds the longest cell edge. -/
theorem theorem_1_24_rectangular_of_constant_side_residuals (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset) (D : Finset (I × Fin 4)),
      (∀ e ∈ D, poissonRectangleIsBoundarySide M R e) →
      PoissonRectangleNoPinchedVertices M →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ (h : ℝ), 0 ≤ h → (∀ i, (M.cells i).size ≤ h) →
      ∀ (f : L²[Ω])
        (gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (M.essentialSides D)))
        (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict
          (frontier (Ω : Set V) \ M.essentialSides D)))
        {u : H[Ω]} (uh : M.q1Space) (lift : H[Ω]),
      (∀ e : I × Fin 4, ∃ c : ℝ,
        poissonRectangleEdgeResidual M R (M.essentialSides D) gN uh e
          =ᵐ[poissonRectangleSideMeasure M e] fun _ => c) →
      let T_D : H[Ω] →L[ℝ] Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (M.essentialSides D)) :=
        poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides D)
      let T_N := poissonBoundaryTrace (M.triangulation.traceFamily hI)
        (frontier (Ω : Set V) \ M.essentialSides D)
      T_D lift = gD →
      isWeakPoissonSolution Ω T_D T_N gD gN f u →
      isPoissonGalerkinSolution (M.q1TestSpace (M.triangulation.traceFamily hI) D)
        lift (poissonLoad T_N f gN) uh →
      gradNorm (u - (uh : H[Ω])) ≤
        C * Real.sqrt ((∑ i, poissonBubbleEstimator M D R f gN uh i ^ 2) +
          h ^ 2 * ∑ i, poissonRectangleResidualOscillation M f i ^ 2) := by
  obtain ⟨C, hC, h⟩ := theorem_1_24_rectangular_with_sideOscillation ρ hρ
  refine ⟨C, hC, ?_⟩
  intro Ω I _ M R hI D hD hgeom ha s _ hsize f gD gN u uh lift hconst T_D T_N hlift hu huh
  refine (h M R hI D hD hgeom ha f gD gN uh lift hlift hu huh).trans ?_
  have hside (e : I × Fin 4) : poissonRectangleEdgeResidualOscillation M R D gN uh e = 0 := by
    obtain ⟨c, hc⟩ := hconst e
    exact poissonRectangleEdgeResidualOscillation_eq_zero_of_const M R D gN uh e c hc
  simp only [hside, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero, add_zero]
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) hC
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ((M.cells i).width_pos.le.trans (le_max_left _ _)) (hsize i) 2)
    (sq_nonneg _)

end
end ElmanSilvesterWathen.Chapter01
