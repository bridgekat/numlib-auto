/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleResidualReliability
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularClement

/-! # A physical weighted dual bound for fitted rectangular residuals -/

namespace ElmanSilvesterWathen.Chapter01

open EuclideanSpace MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D

variable {D : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh D I)
  (R : PoissonRectangleSideRefinement M)

local notation "L²[" i "]" =>
  Lp ℝ 2 (volume.restrict (PoissonRectangle.cell (M.cells i) : Set V))
local notation "σ[" e "]" => poissonRectangleSideMeasure M e

/-- The volume and arclength residuals give a continuous scalar load on conforming tests. -/
def poissonRectangleVolumeSideDual (r : ∀ i, L²[i])
    (s : ∀ e : I × Fin 4, Lp ℝ 2 σ[e]) : H[D] →L[ℝ] ℝ :=
  ∑ i, ((innerSL ℝ (r i)).comp
    ((weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 (M.cells i).cell volume 0).comp
      (restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.cell_le i))) -
    ∑ a, (innerSL ℝ (s (i, a))).comp (poissonRectangleSideTraceL M R (i, a)))

/-- Evaluate the assembled dual load on a physical test. -/
theorem poissonRectangleVolumeSideDual_apply (r : ∀ i, L²[i])
    (s : ∀ e : I × Fin 4, Lp ℝ 2 σ[e]) (v : H[D]) :
    poissonRectangleVolumeSideDual M R r s v =
      ∑ i, (⟪r i, weakDeriv (poissonRectangleRestrictH1 M i v) 0⟫_ℝ -
        ∑ a, ⟪s (i, a), poissonRectangleSideTraceL M R (i, a) v⟫_ℝ) := by
  simp only [poissonRectangleVolumeSideDual, sum_apply, sub_apply]
  rfl

/-- The cell and side data weighted by the longest edge and the physical side lengths. -/
def poissonRectangleVolumeSideWeightedSq (r : ∀ i, L²[i])
    (s : ∀ e : I × Fin 4, Lp ℝ 2 σ[e]) : ℝ :=
  ∑ i, ((M.cells i).size ^ 2 * ‖r i‖ ^ 2 +
    ∑ a, poissonRectangleSideLength (M.cells i) a * ‖s (i, a)‖ ^ 2)

/-- The weighted contributions are nonnegative. -/
theorem poissonRectangleVolumeSideWeightedSq_nonneg (r : ∀ i, L²[i])
    (s : ∀ e : I × Fin 4, Lp ℝ 2 σ[e]) :
    0 ≤ poissonRectangleVolumeSideWeightedSq M r s := by
  unfold poissonRectangleVolumeSideWeightedSq
  exact Finset.sum_nonneg fun i _ => add_nonneg (by positivity)
    (Finset.sum_nonneg fun a _ =>
      mul_nonneg (poissonRectangleSideLength_pos (M.cells i) a).le (sq_nonneg _))

/-- The fitted Clément interpolant gives a uniform dual estimate on the
part of a homogeneous Sobolev test left after averaging onto the coarse space. -/
theorem poissonRectangleVolumeSideDual_bound_sub_averaging_of_sideChains (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh D I) (R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset) (B : Finset (I × Fin 4)),
      (∀ e ∈ B, poissonRectangleIsBoundarySide M R e) →
      (∀ i a, PoissonRectangleAveragingSideChain M R B i a) →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ (r : ∀ i, Lp ℝ 2 (volume.restrict ((M.cells i).cell : Set V)))
        (s : ∀ e : I × Fin 4, Lp ℝ 2 (poissonRectangleSideMeasure M e)),
      ∀ v : H[D],
      poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides B) v = 0 →
      let w := poissonRectangleAveragingInterpolant M B (fn v)
      w ∈ M.q1TestSpace (M.triangulation.traceFamily hI) B ∧
      |poissonRectangleVolumeSideDual M R r s (v - w)| ≤
        C * gradNorm v * Real.sqrt (poissonRectangleVolumeSideWeightedSq M r s) := by
  obtain ⟨C₁, C₂, h₁, _, hC⟩ := lemma_1_26_rectangular_of_sideChains ρ hρ
  let A := max C₁ C₂
  have hA : 0 < A := h₁.trans_le (le_max_left _ _)
  refine ⟨4 * A * Real.sqrt 5, by positivity, ?_⟩
  intro D I _ M R hI B hB hchains ha r s v hv
  let K (i : I) := Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i,
    gradNorm (poissonRectangleRestrictH1 M j v) ^ 2)
  let w := poissonRectangleAveragingInterpolant M B (fn v)
  obtain ⟨hw, hvV, hvE⟩ := hC M R hI B hB hchains ha v hv
  have hvV' (i : I) : ‖weakDeriv (poissonRectangleRestrictH1 M i (v - w)) 0‖ ≤
      A * (M.cells i).size * K i :=
    (hvV i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ((M.cells i).width_pos.le.trans
        (le_max_left _ _))) (Real.sqrt_nonneg _))
  have hvE' (i : I) (a : Fin 4) : ‖poissonRectangleSideTraceL M R (i, a) (v - w)‖ ≤
      A * Real.sqrt (poissonRectangleSideLength (M.cells i) a) * K i :=
    (hvE i a).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hpatch : Real.sqrt (∑ i, K i ^ 2) ≤ 4 * gradNorm v := by
    apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero
      (mul_nonneg (by norm_num) (gradNorm_nonneg v))
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow]
    let G (i : I) := gradNorm (poissonRectangleRestrictH1 M i v) ^ 2
    have hsum (i : I) : K i ^ 2 = ∑ j ∈ poissonRectangleVertexPatch M i, G j :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [hsum]
    have h := poissonRectangle_vertexPatch_energy_sum_le M G (fun _ => sq_nonneg _)
    change (∑ i, ∑ j ∈ poissonRectangleVertexPatch M i, G j) ≤
      (4 : ℝ) ^ 2 * gradNorm v ^ 2
    rw [← poissonRectanglePartition_gradNorm_sq_sum M.toPoissonRectanglePartition v]
    norm_num at h ⊢
    exact h
  have hbound := poissonRectangleVolumeSideAction_abs_le M R r s (v - w) K
    (fun _ => Real.sqrt_nonneg _) hA.le hvV' hvE'
  refine ⟨hw, ?_⟩
  rw [poissonRectangleVolumeSideDual_apply]
  refine hbound.trans ?_
  calc
    _ ≤ A * Real.sqrt 5 * (4 * gradNorm v) *
        Real.sqrt (poissonRectangleVolumeSideWeightedSq M r s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpatch (by positivity))
        (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- The Clément interpolant and bounded vertex overlap give a dual bound for
any physical volume and side residual that vanishes on the homogeneous
conforming rectangular Q₁ tests. -/
theorem poissonRectangleVolumeSideDual_bound_of_sideChains (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh D I) (R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset) (B : Finset (I × Fin 4)),
      (∀ e ∈ B, poissonRectangleIsBoundarySide M R e) →
      (∀ i a, PoissonRectangleAveragingSideChain M R B i a) →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ (r : ∀ i, Lp ℝ 2 (volume.restrict ((M.cells i).cell : Set V)))
        (s : ∀ e : I × Fin 4, Lp ℝ 2 (poissonRectangleSideMeasure M e)),
      (∀ w ∈ M.q1TestSpace (M.triangulation.traceFamily hI) B,
        poissonRectangleVolumeSideDual M R r s w = 0) →
      ∀ v : H[D],
      poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides B) v = 0 →
      |poissonRectangleVolumeSideDual M R r s v| ≤
        C * gradNorm v * Real.sqrt (poissonRectangleVolumeSideWeightedSq M r s) := by
  obtain ⟨C, hC, h⟩ := poissonRectangleVolumeSideDual_bound_sub_averaging_of_sideChains ρ hρ
  refine ⟨C, hC, ?_⟩
  intro D I _ M R hI B hB hchains ha r s horth v hv
  let w := poissonRectangleAveragingInterpolant M B (fn v)
  obtain ⟨hw, hest⟩ := h M R hI B hB hchains ha r s v hv
  have he : poissonRectangleVolumeSideDual M R r s (v - w) =
      poissonRectangleVolumeSideDual M R r s v := by
    rw [map_sub, horth w hw, sub_zero]
  exact he ▸ hest

end
end ElmanSilvesterWathen.Chapter01
