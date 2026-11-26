/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ParallelogramBubbleTestAssembly

/-! # Physical volume and side weights on affine parallelogram meshes -/

namespace ElmanSilvesterWathen.Chapter01

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)

local notation "K[" i "]" => quadrilateralOpenCell (M.vertex i)
local notation "λ[" i "," a "]" => poissonParallelogramSideMeasure M (i, a)
local notation "L²[" i "]" => Lp ℝ 2 μ[K[i]]
local notation "L²∂[" i "," a "]" => Lp ℝ 2 λ[i,a]

/-- The physical cell length scale is the norm of the affine reference chart. -/
def poissonParallelogramCellScale (i : I) : ℝ :=
  ‖(parallelogramLinearPart (M.strictConvex i) : V →L[ℝ] V)‖

theorem poissonParallelogramCellScale_pos (i : I) : 0 < poissonParallelogramCellScale M i := by
  rw [poissonParallelogramCellScale, norm_pos_iff]
  intro h
  let A := parallelogramLinearPart (M.strictConvex i)
  have he : A (EuclideanSpace.single 0 (1 : ℝ)) = A 0 := by
    change (A : V →L[ℝ] V) _ = (A : V →L[ℝ] V) _
    rw [show (A : V →L[ℝ] V) = 0 from h]
    rfl
  have := congrArg (fun x : V => x 0) (A.injective he)
  simp at this

/-- The physical arclength of a side incidence. -/
def poissonParallelogramSideLength (i : I) (a : Fin 4) : ℝ :=
  ‖M.vertex i (a + 1) - M.vertex i a‖

theorem poissonParallelogramSideLength_pos (i : I)
    (hp : M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3) (a : Fin 4) :
    0 < poissonParallelogramSideLength M i a :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (poissonParallelogramSide_vertices_ne M i hp a))

/-- Restriction of the physical scalar Sobolev test to a cell. -/
abbrev poissonParallelogramRestrictH1 (i : I) : H[Ω] →L[ℝ] H[K[i]] :=
  restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.cell_le i)

variable {BT : ∀ i, BoundaryData (quadrilateralOpenCell (M.vertex i))}

theorem poissonParallelogramSideMeasure_le
    (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, poissonParallelogramSideMeasure M (i, a))
    (i : I) (a : Fin 4) : poissonParallelogramSideMeasure M (i, a) ≤ (BT i).σ := by
  rw [hσT i]
  exact @Finset.single_le_sum (Fin 4) (Measure V) _ _
    (fun b => poissonParallelogramSideMeasure M (i, b)) Finset.univ _
    (fun _ _ => bot_le) a (Finset.mem_univ a)

variable (t : ∀ i, (BT i).TraceFamily)
  (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, poissonParallelogramSideMeasure M (i, a))

/-- The cell's actual Sobolev trace restricted to physical side arclength. -/
def poissonParallelogramCellSideTraceL (i : I) (a : Fin 4) : H[K[i]] →L[ℝ] L²∂[i,a] :=
  (Lp.monoMeasureL (poissonParallelogramSideMeasure_le M hσT i a)).comp ((t i).traceL 2 p₂)

theorem poissonParallelogramCellSideTraceL_ae_eq (i : I) (a : Fin 4) (v : H[K[i]]) :
    (poissonParallelogramCellSideTraceL M t hσT i a v : V → ℝ) =ᵐ[λ[i,a]]
      (t i).traceL 2 p₂ v :=
  Lp.coeFn_monoMeasureL (poissonParallelogramSideMeasure_le M hσT i a) _

/-- The side-incidence trace of a physical global test. -/
abbrev poissonParallelogramSideTraceL (i : I) (a : Fin 4) : H[Ω] →L[ℝ] L²∂[i,a] :=
  (poissonParallelogramCellSideTraceL M t hσT i a).comp (poissonParallelogramRestrictH1 M i)

variable [Fintype I]

/-- A scalar momentum row consisting of physical volume and arclength pairings. -/
def poissonParallelogramVolumeSideDual (r : ∀ i, L²[i]) (s : ∀ i a, L²∂[i,a]) :
    H[Ω] →L[ℝ] ℝ :=
  ∑ i, ((Elliptic.load K[i] (r i)).comp (poissonParallelogramRestrictH1 M i) -
    ∑ a, (innerSL ℝ (s i a)).comp (poissonParallelogramSideTraceL M t hσT i a))

theorem poissonParallelogramVolumeSideDual_apply (r : ∀ i, L²[i]) (s : ∀ i a, L²∂[i,a]) (v : H[Ω]) :
    poissonParallelogramVolumeSideDual M t hσT r s v =
      ∑ i, (⟪r i, weakDeriv (poissonParallelogramRestrictH1 M i v) 0⟫_ℝ -
        ∑ a, ⟪s i a, poissonParallelogramSideTraceL M t hσT i a v⟫_ℝ) := by
  simp only [poissonParallelogramVolumeSideDual, sum_apply, sub_apply,
    ContinuousLinearMap.comp_apply, Elliptic.load_apply_inner, innerSL_apply_apply]

/-- The cell-volume and side-arclength contributions to the squared estimator. -/
def poissonParallelogramWeightedResidualSq (r : ∀ i, L²[i]) (s : ∀ i a, L²∂[i,a]) : ℝ :=
  ∑ i, (poissonParallelogramCellScale M i ^ 2 * ‖r i‖ ^ 2 +
    ∑ a, poissonParallelogramSideLength M i a * ‖s i a‖ ^ 2)

theorem poissonParallelogramWeightedResidualSq_nonneg (r : ∀ i, L²[i]) (s : ∀ i a, L²∂[i,a]) :
    0 ≤ poissonParallelogramWeightedResidualSq M r s :=
  Finset.sum_nonneg fun i _ => add_nonneg (by positivity)
    (Finset.sum_nonneg fun a _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))

/-- The physical squared norm dual to the volume and side residual weights. -/
def poissonParallelogramWeightedDefectSq (v : H[Ω]) : ℝ :=
  ∑ i, ((‖weakDeriv (poissonParallelogramRestrictH1 M i v) 0‖ /
      poissonParallelogramCellScale M i) ^ 2 +
    ∑ a, (‖poissonParallelogramSideTraceL M t hσT i a v‖ /
      Real.sqrt (poissonParallelogramSideLength M i a)) ^ 2)

/-- A single conforming, homogeneous-essential Q₁ interpolant must control
both the physical volume and side defects with the same constant. -/
def PoissonParallelogramQ1WeightedApproximation {B : BoundaryData Ω} (tg : B.TraceFamily)
    (D : M.EssentialBoundarySides) (C : ℝ) : Prop :=
  ∀ v : H[Ω], poissonBoundaryTrace tg D.carrier v = 0 →
    ∃ w : M.q1EssentialTestSpace D,
      poissonParallelogramWeightedDefectSq M t hσT (v - (w : H[Ω])) ≤ (C * gradNorm v) ^ 2

set_option maxHeartbeats 2100000 in
-- Weighted Cauchy–Schwarz uses the dependent cell and arclength spaces.
theorem poissonParallelogramVolumeSideDual_abs_le
    (hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (r : ∀ i, L²[i]) (s : ∀ i a, L²∂[i,a]) (v : H[Ω]) :
    |poissonParallelogramVolumeSideDual M t hσT r s v| ≤
      Real.sqrt (poissonParallelogramWeightedResidualSq M r s) *
        Real.sqrt (poissonParallelogramWeightedDefectSq M t hσT v) := by
  let h (i : I) := poissonParallelogramCellScale M i
  let l (i : I) (a : Fin 4) := Real.sqrt (poissonParallelogramSideLength M i a)
  let r₀ (i : I) := h i * ‖r i‖
  let v₀ (i : I) := ‖weakDeriv (poissonParallelogramRestrictH1 M i v) 0‖ / h i
  let r₁ (i : I) (a : Fin 4) := l i a * ‖s i a‖
  let v₁ (i : I) (a : Fin 4) := ‖poissonParallelogramSideTraceL M t hσT i a v‖ / l i a
  let R (e : I × Option (Fin 4)) := e.2.elim (r₀ e.1) (r₁ e.1)
  let E (e : I × Option (Fin 4)) := e.2.elim (v₀ e.1) (v₁ e.1)
  have hres : (∑ e, R e ^ 2) = poissonParallelogramWeightedResidualSq M r s := by
    simp only [Fintype.sum_prod_type, Fintype.sum_option, R, Option.elim_none, Option.elim_some,
      r₀, r₁, h, l, mul_pow, poissonParallelogramWeightedResidualSq,
      Real.sq_sqrt (poissonParallelogramSideLength_pos M _ (hpar _) _).le]
  have hdef : (∑ e, E e ^ 2) = poissonParallelogramWeightedDefectSq M t hσT v := by
    simp only [Fintype.sum_prod_type, Fintype.sum_option, E, Option.elim_none,
        Option.elim_some]
    rfl
  rw [poissonParallelogramVolumeSideDual_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, (r₀ i * v₀ i + ∑ a, r₁ i a * v₁ i a) := by
      refine Finset.sum_le_sum fun i _ => (abs_sub _ _).trans (add_le_add ?_ ?_)
      · have hz : h i ≠ 0 := (poissonParallelogramCellScale_pos M i).ne'
        dsimp only [r₀, v₀]
        calc
          _ ≤ ‖r i‖ * ‖weakDeriv (poissonParallelogramRestrictH1 M i v) 0‖ :=
            abs_real_inner_le_norm _ _
          _ = _ := by field_simp [hz]
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        have hz : l i a ≠ 0 :=
          (Real.sqrt_pos.2 (poissonParallelogramSideLength_pos M i (hpar i) a)).ne'
        dsimp only [r₁, v₁]
        calc
          _ ≤ ‖s i a‖ * ‖poissonParallelogramSideTraceL M t hσT i a v‖ :=
            abs_real_inner_le_norm _ _
          _ = _ := by field_simp [hz]
    _ = ∑ e, R e * E e := by
      simp only [Fintype.sum_prod_type, Fintype.sum_option, R, E, Option.elim_none,
        Option.elim_some]
    _ ≤ _ := by simpa only [hres, hdef] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ R E

/-- With weighted approximation, the scalar momentum row is controlled by
the weighted data whenever it vanishes on the homogeneous-essential Q₁ tests. -/
theorem poissonParallelogramVolumeSideDual_bound
    (hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    {B : BoundaryData Ω} (tg : B.TraceFamily) (D : M.EssentialBoundarySides)
    {C : ℝ} (hC : 0 ≤ C) (happrox : PoissonParallelogramQ1WeightedApproximation M t hσT tg D C)
    (r : ∀ i, L²[i]) (s : ∀ i a, L²∂[i,a])
    (horth : ∀ w : M.q1EssentialTestSpace D,
      poissonParallelogramVolumeSideDual M t hσT r s w = 0)
    (v : H[Ω]) (hv : poissonBoundaryTrace tg D.carrier v = 0) :
    |poissonParallelogramVolumeSideDual M t hσT r s v| ≤
      C * gradNorm v * Real.sqrt (poissonParallelogramWeightedResidualSq M r s) := by
  obtain ⟨w, hw⟩ := happrox v hv
  have hd := (Real.sqrt_le_sqrt hw).trans_eq
    (Real.sqrt_sq (mul_nonneg hC (gradNorm_nonneg v)))
  have he : poissonParallelogramVolumeSideDual M t hσT r s (v - (w : H[Ω])) =
      poissonParallelogramVolumeSideDual M t hσT r s v := by
    rw [map_sub, horth w, sub_zero]
  rw [← he]
  exact (poissonParallelogramVolumeSideDual_abs_le M t hσT hpar r s _).trans
    ((mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))

end
end ElmanSilvesterWathen.Chapter01
