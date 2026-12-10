/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleQ1VertexHat
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleSideMeans

/-!
# Elman, Silvester and Wathen, Chapter 1: Normalized rectangular interface tests

The physical interface hat has positive integrated trace when at least one side meets its vertex.
Normalize the trace to unit total integral. The flux defect of a nodal interpolant is controlled by
the side mean and the discrepancy of its endpoint data from the cell mean. This material accompanies
Chapter 1 of [elman2014finite].
-/

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

variable {Ω : Opens V} {I : Type*} [Finite I]
  (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)

omit [Finite I] in
/-- A side's length is the distance between its physical endpoints. -/
theorem poissonRectangleSideMeasure_real_univ_eq (e : I × Fin 4) :
    (poissonRectangleSideMeasure M e).real univ =
      ‖(poissonRectangleSideEndpoints M e).2 - (poissonRectangleSideEndpoints M e).1‖ := by
  let P := (poissonRectangleSideEndpoints M e).1
  let Q := (poissonRectangleSideEndpoints M e).2
  change (edgeMeasure P Q).real univ = ‖Q - P‖
  rw [measureReal_def, edgeMeasure_apply P Q MeasurableSet.univ]
  simp only [preimage_univ, univ_inter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    mul_one, ENNReal.toReal_ofReal (norm_nonneg _)]

/-- The integral of a nodal hat over a finite set of physical sides. -/
def poissonRectangleInterfaceHatIntegral (F : Finset (I × Fin 4)) (a : M.Vertex) : ℝ :=
  ∑ e ∈ F, ∫ x, poissonRectangleSideTrace M R e
    (poissonRectangleQ1VertexHat M a : H[Ω]) x ∂poissonRectangleSideMeasure M e

/-- If the sides include an endpoint at the chosen vertex, the nodal
hat's total integral is strictly positive. -/
theorem poissonRectangleInterfaceHatIntegral_pos (F : Finset (I × Fin 4)) (a : M.Vertex)
    (he : ∃ e ∈ F, (poissonRectangleSideEndpoints M e).1 = a.val ∨
      (poissonRectangleSideEndpoints M e).2 = a.val) :
    0 < poissonRectangleInterfaceHatIntegral M R F a := by
  let h (e : I × Fin 4) := ∫ x, poissonRectangleSideTrace M R e
    (poissonRectangleQ1VertexHat M a : H[Ω]) x ∂poissonRectangleSideMeasure M e
  have hh (e : I × Fin 4) : h e =
      (poissonRectangleSideMeasure M e).real univ / 2 *
        ((if (poissonRectangleSideEndpoints M e).1 = a.val then 1 else 0) +
          (if (poissonRectangleSideEndpoints M e).2 = a.val then 1 else 0)) := by
    rw [poissonRectangleSideMeasure_real_univ_eq]
    exact poissonRectangleQ1VertexHat_side_integral M R a e
  have hnon (e : I × Fin 4) : 0 ≤ h e := by
    rw [hh]
    positivity
  obtain ⟨e, hmem, ha⟩ := he
  have hpos : 0 < h e := by
    rw [hh]
    have hl := poissonRectangleSideMeasure_real_pos M e
    rcases ha with ha | ha
    · rw [ite_eq_left ha]
      split_ifs <;> positivity
    · rw [ite_eq_left ha]
      split_ifs <;> positivity
  exact hpos.trans_le (Finset.single_le_sum (fun e _ => hnon e) hmem)

/-- A normalized fitted nodal hat has unit total side integral on its
interface. Sides missing the chosen vertex have zero integral. -/
theorem exists_poissonRectangleInterface_normalizedHat
    (F : Finset (I × Fin 4)) (a : M.Vertex)
    (he : ∃ e ∈ F, (poissonRectangleSideEndpoints M e).1 = a.val ∨
      (poissonRectangleSideEndpoints M e).2 = a.val) :
    ∃ v : M.q1Space,
      (∑ e ∈ F, ∫ x, poissonRectangleSideTrace M R e (v : H[Ω]) x
        ∂poissonRectangleSideMeasure M e) = 1 ∧
      ∀ e, (poissonRectangleSideEndpoints M e).1 ≠ a.val →
        (poissonRectangleSideEndpoints M e).2 ≠ a.val →
        (∫ x, poissonRectangleSideTrace M R e (v : H[Ω]) x ∂poissonRectangleSideMeasure M e) =
        0 := by
  let L := poissonRectangleInterfaceHatIntegral M R F a
  have hL : 0 < L := poissonRectangleInterfaceHatIntegral_pos M R F a he
  let f (x : V) := if x = a.val then (1 : ℝ) else 0
  let g (x : V) := L⁻¹ * f x
  let v : M.q1Space := ⟨M.q1Interp g, M.q1Interp_mem g⟩
  have h (e : I × Fin 4) :
      (∫ x, poissonRectangleSideTrace M R e (v : H[Ω]) x ∂poissonRectangleSideMeasure M e) =
        L⁻¹ * (∫ x, poissonRectangleSideTrace M R e (poissonRectangleQ1VertexHat M a : H[Ω]) x
          ∂poissonRectangleSideMeasure M e) := by
    change (∫ x, poissonRectangleSideTrace M R e
      (M.q1Interp g) x ∂poissonRectangleSideMeasure M e) =
      L⁻¹ * ∫ x, poissonRectangleSideTrace M R e (M.q1Interp f) x ∂poissonRectangleSideMeasure M e
    rw [poissonRectangle_q1Interp_side_integral, poissonRectangle_q1Interp_side_integral]
    dsimp only [g]
    ring
  refine ⟨v, ?_, ?_⟩
  · simp_rw [h]
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hL.ne'
  · intro e hP hQ
    let P := (poissonRectangleSideEndpoints M e).1
    let Q := (poissonRectangleSideEndpoints M e).2
    change P ≠ a.val at hP
    change Q ≠ a.val at hQ
    rw [h]
    have h₀ : (∫ x, poissonRectangleSideTrace M R e (poissonRectangleQ1VertexHat M a : H[Ω]) x
        ∂poissonRectangleSideMeasure M e) = 0 := by
      rw [poissonRectangleQ1VertexHat_side_integral]
      change ‖Q - P‖ / 2 * ((if P = a.val then 1 else 0) + (if Q = a.val then 1 else 0)) = 0
      simp [hP, hQ]
    rw [h₀, mul_zero]

/-- The side flux defect of a fitted nodal interpolant is bounded by
the physical side length times the normal derivative contribution and
the maximum discrepancy of the two endpoint data from the cell mean. -/
theorem poissonRectangle_q1Interp_side_flux_defect_le
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) (g : V → ℝ) (e : I × Fin 4) {E : ℝ}
    (hP : ‖g (poissonRectangleSideEndpoints M e).1 -
      poissonRectangleCellMean (M.cells e.1) f‖ ≤ E)
    (hQ : ‖g (poissonRectangleSideEndpoints M e).2 -
      poissonRectangleCellMean (M.cells e.1) f‖ ≤ E) :
    ‖(∫ p, f p ∂poissonRectangleSideMeasure M e) -
      (∫ p, poissonRectangleSideTrace M R e (M.q1Interp g) p ∂poissonRectangleSideMeasure M e)‖ ≤
      ‖(poissonRectangleSideEndpoints M e).2 - (poissonRectangleSideEndpoints M e).1‖ *
      (Real.sqrt (M.cells e.1).aspect * Real.sqrt (∫ p in ((M.cells e.1).cell : Set V),
        (fderiv ℝ f p (EuclideanSpace.single (![1, 0, 1, 0] e.2) 1)) ^ 2) + E) := by
  let P := (poissonRectangleSideEndpoints M e).1
  let Q := (poissonRectangleSideEndpoints M e).2
  let l := ‖Q - P‖
  let T := M.cells e.1
  let u := poissonRectangleCellMean T f
  have hl : 0 < l := by
    change 0 < ‖Q - P‖
    rw [← poissonRectangleSideMeasure_real_univ_eq M e]
    exact poissonRectangleSideMeasure_real_pos M e
  have hmean : ‖(g P + g Q) / 2 - u‖ ≤ E := by
    rw [show (g P + g Q) / 2 - u = ((g P - u) + (g Q - u)) / 2 from by ring,
      norm_div, show ‖(2 : ℝ)‖ = 2 by norm_num, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact (norm_add_le _ _).trans ((add_le_add hP hQ).trans_eq (by ring))
  have hside := poissonRectangle_sideMean_sub_cellMean_le T e.2 hf
  change ‖(∫ p, f p ∂poissonRectangleSideMeasure M e) / l - u‖ ≤ _ at hside
  rw [poissonRectangle_q1Interp_side_integral]
  change ‖(∫ p, f p ∂poissonRectangleSideMeasure M e) - l * ((g P + g Q) / 2)‖ ≤ l * _
  rw [show (∫ p, f p ∂poissonRectangleSideMeasure M e) - l * ((g P + g Q) / 2) =
      l * (((∫ p, f p ∂poissonRectangleSideMeasure M e) / l) - ((g P + g Q) / 2)) from by
        field_simp [hl.ne'],
    norm_mul, Real.norm_of_nonneg hl.le]
  apply mul_le_mul_of_nonneg_left _ hl.le
  have htri := dist_triangle ((∫ p, f p ∂poissonRectangleSideMeasure M e) / l) u
    ((g P + g Q) / 2)
  simp only [dist_eq_norm] at htri
  apply htri.trans
  apply add_le_add hside
  rwa [norm_sub_rev]

end
end ElmanSilvesterWathen.Chapter01
