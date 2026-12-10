/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleInterfaceHat
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleNodalEnergy

/-!
# Elman, Silvester and Wathen, Chapter 1: Energy of rectangular interface corrections

This module accompanies Chapter 1 of [elman2014finite]. A side at the selected node contributes at
least half its length to the integral of the interface hat.
-/

open MeasureTheory Set SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

variable {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M)

/-- A side at the selected node contributes at least half its length
to the integral of the interface hat. -/
theorem poissonRectangleInterfaceHatIntegral_ge_half_side
    (F : Finset (I × Fin 4)) (a : M.Vertex) (e : I × Fin 4) (he : e ∈ F)
    (ha : (poissonRectangleSideEndpoints M e).1 = a.val ∨
      (poissonRectangleSideEndpoints M e).2 = a.val) :
    (poissonRectangleSideMeasure M e).real univ / 2 ≤
      poissonRectangleInterfaceHatIntegral M R F a := by
  classical
  let h (g : I × Fin 4) := ∫ x, poissonRectangleSideTrace M R g
    (poissonRectangleQ1VertexHat M a : H[Ω]) x ∂poissonRectangleSideMeasure M g
  have hh (g : I × Fin 4) : h g =
      (poissonRectangleSideMeasure M g).real univ / 2 *
        ((if (poissonRectangleSideEndpoints M g).1 = a.val then 1 else 0) +
          (if (poissonRectangleSideEndpoints M g).2 = a.val then 1 else 0)) := by
    rw [poissonRectangleSideMeasure_real_univ_eq]
    exact poissonRectangleQ1VertexHat_side_integral M R a g
  have hnon (g : I × Fin 4) : 0 ≤ h g := by rw [hh]; positivity
  have hle : (poissonRectangleSideMeasure M e).real univ / 2 ≤ h e := by
    rw [hh]
    apply le_mul_of_one_le_right (by positivity)
    rcases ha with hP | hQ
    · rw [ite_eq_left hP]
      split_ifs <;> norm_num
    · rw [ite_eq_left hQ]
      split_ifs <;> norm_num
  exact hle.trans (Finset.single_le_sum (f := h) (fun g _ => hnon g) he)

/-- Scale the nodal hat by a prescribed total interface flux. -/
def poissonRectangleInterfaceCorrection (F : Finset (I × Fin 4)) (a : M.Vertex)
    (d : ℝ) : M.q1Space :=
  (d / poissonRectangleInterfaceHatIntegral M R F a) • poissonRectangleQ1VertexHat M a

/-- The integrated trace of the correction is its requested flux. -/
theorem poissonRectangleInterfaceCorrection_integral
    (F : Finset (I × Fin 4)) (a : M.Vertex) (d : ℝ)
    (ha : ∃ e ∈ F, (poissonRectangleSideEndpoints M e).1 = a.val ∨
      (poissonRectangleSideEndpoints M e).2 = a.val) :
    (∑ e ∈ F, ∫ x, poissonRectangleSideTrace M R e
      (poissonRectangleInterfaceCorrection M R F a d : H[Ω]) x
        ∂poissonRectangleSideMeasure M e) = d := by
  classical
  let L := poissonRectangleInterfaceHatIntegral M R F a
  let v (x : V) := if x = a.val then (1 : ℝ) else 0
  have hs : (poissonRectangleInterfaceCorrection M R F a d : H[Ω]) =
      M.q1Interp ((d / L) • v) := by
    change (d / L) • M.q1Interp v = M.q1Interp ((d / L) • v)
    exact (M.q1InterpLinear.map_smul (d / L) v).symm
  have h (e : I × Fin 4) : (∫ x, poissonRectangleSideTrace M R e
      (poissonRectangleInterfaceCorrection M R F a d : H[Ω]) x
        ∂poissonRectangleSideMeasure M e) =
      (d / L) * ∫ x, poissonRectangleSideTrace M R e
        (poissonRectangleQ1VertexHat M a : H[Ω]) x ∂poissonRectangleSideMeasure M e := by
    rw [hs]
    change (∫ x, poissonRectangleSideTrace M R e (M.q1Interp ((d / L) • v)) x
      ∂poissonRectangleSideMeasure M e) =
      (d / L) * ∫ x,
      poissonRectangleSideTrace M R e (M.q1Interp v) x ∂poissonRectangleSideMeasure M e
    rw [poissonRectangle_q1Interp_side_integral, poissonRectangle_q1Interp_side_integral]
    dsimp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum]
  change d / L * L = d
  exact div_mul_cancel₀ _ (poissonRectangleInterfaceHatIntegral_pos M R F a ha).ne'

/-- If a flux defect is bounded by a side length times (E), its
correction has gradient bounded by (2E) times the nodal hat bound. -/
theorem poissonRectangleInterfaceCorrection_gradNorm_le
    (F : Finset (I × Fin 4)) (a : M.Vertex) (e : I × Fin 4) (he : e ∈ F)
    (ha : (poissonRectangleSideEndpoints M e).1 = a.val ∨
      (poissonRectangleSideEndpoints M e).2 = a.val) {d E ρ : ℝ}
    (hE : 0 ≤ E) (hρ : 0 ≤ ρ) (hshape : ∀ i, (M.cells i).aspect ≤ ρ)
    (hd : ‖d‖ ≤ (poissonRectangleSideMeasure M e).real univ * E) :
    gradNorm (poissonRectangleInterfaceCorrection M R F a d : H[Ω]) ≤
      2 * E * Real.sqrt ((8 / 3) * ρ) := by
  let L := poissonRectangleInterfaceHatIntegral M R F a
  let H := (poissonRectangleQ1VertexHat M a : H[Ω])
  have hL : 0 < L := poissonRectangleInterfaceHatIntegral_pos M R F a ⟨e, he, ha⟩
  have hl : (poissonRectangleSideMeasure M e).real univ ≤ 2 * L := by
    have h := poissonRectangleInterfaceHatIntegral_ge_half_side M R F a e he ha
    change (poissonRectangleSideMeasure M e).real univ / 2 ≤ L at h
    linarith
  have hcoef : ‖d / L‖ ≤ 2 * E := by
    rw [norm_div, Real.norm_of_nonneg hL.le, div_le_iff₀ hL]
    exact hd.trans ((mul_le_mul_of_nonneg_right hl hE).trans_eq (by ring))
  have hhat : gradNorm H ≤ Real.sqrt ((8 / 3) * ρ) := by
    apply (sq_le_sq₀ (gradNorm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) hρ)]
    exact poissonRectangleQ1VertexHat_gradNorm_sq_le M hρ hshape a
  change gradNorm ((d / L) • H) ≤ _
  rw [gradNorm_smul]
  exact mul_le_mul hcoef hhat (gradNorm_nonneg _) (by positivity)

end
end ElmanSilvesterWathen.Chapter01
