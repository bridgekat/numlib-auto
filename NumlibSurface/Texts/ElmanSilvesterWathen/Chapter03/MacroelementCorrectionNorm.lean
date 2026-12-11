/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementFluxOverlap
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleHatH1

/-!
# Elman, Silvester and Wathen, Chapter 3: Full Sobolev norm of the interface corrections

This module accompanies Chapter 3 of [elman2014finite]. The correction in a fixed coordinate is
either its signed, normalized vertex hat or zero, according to the physical normal component.
-/

open MeasureTheory SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "normalCoord" => (![1, 0, 1, 0] : Fin 4 → Fin 2)

variable {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)

local notation "Pairs" => (stokesRectangleOrientedMacroelementPairs A)
local notation "sides" => stokesRectangleMacroelementPairSides

omit [Fintype J] in
/-- The correction in a fixed coordinate is either its signed, normalized
vertex hat or zero, according to the physical normal component. -/
theorem StokesRectangleInterfaceNode.q1Interp_nodalData {j k : J}
    (d : StokesRectangleInterfaceNode A j k) (a : Fin 2) :
    M.q1Interp (d.nodalData a) =
      if a = normalCoord d.side then
        (poissonRectangleSideNormalSign d.side /
          poissonRectangleInterfaceHatIntegral M R (sides A j k) d.vertex) •
            (poissonRectangleQ1VertexHat M d.vertex : H[Ω])
      else 0 := by
  classical
  by_cases h : a = normalCoord d.side
  · let w (x : V) := if x = d.vertex.val then (1 : ℝ) else 0
    let c := poissonRectangleSideNormalSign d.side /
      poissonRectangleInterfaceHatIntegral M R (sides A j k) d.vertex
    have hw : d.nodalData a = c • w := by
      funext x
      simp only [StokesRectangleInterfaceNode.nodalData, h, ite_true, Pi.smul_apply, smul_eq_mul]
      rfl
    rw [ite_eq_left h, hw]
    exact M.q1InterpLinear.map_smul c w
  · have hw : d.nodalData a = 0 := by
      funext x
      simp [StokesRectangleInterfaceNode.nodalData, h]
    rw [ite_eq_right h, hw]
    exact M.q1InterpLinear.map_zero

set_option maxHeartbeats 1800000 in
-- The overlap combines the physical nodal norms on the global and cell domains.
/-- The sum of normalized corrections is bounded in the full Sobolev
norm by the squared coefficients, with the uniform corner overlap. -/
theorem stokesRectangleCorrectionSum_norm_sq_le [Nonempty I]
    (nodes : StokesRectangleMacroelementNodes A) (δ : Pairs → ℝ) (a : Fin 2)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ) (hh : M.meshSize ≤ 1) :
    ‖∑ p : Pairs, δ p • M.q1Interp ((nodes p).nodalData a)‖ ^ 2 ≤
      8 * (4 + (8 / 3) * ρ) * ∑ p : Pairs,
      (δ p / (poissonRectangleInterfaceHatIntegral M R (sides A p.val.1 p.val.2)
      (nodes p).vertex)) ^ 2 := by
  classical
  let w (p : Pairs) := δ p • M.q1Interp ((nodes p).nodalData a)
  let D (p : Pairs) :=
    δ p / (poissonRectangleInterfaceHatIntegral M R (sides A p.val.1 p.val.2) (nodes p).vertex)
  have hs (e : Fin 4) : ‖poissonRectangleSideNormalSign e‖ = 1 := by
    fin_cases e <;> norm_num [poissonRectangleSideNormalSign]
  have hzero (i : I) (p : Pairs) (hp : p ∉ stokesRectangleActiveInterfaceNodes A nodes i) :
      restrictL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.cell_le i) (w p) =
        0 := by
    have hn (j : Fin 4) : (M.cells i).vertex j ≠ (nodes p).vertex.val := fun h =>
      hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, h⟩)
    have he := poissonRectangleQ1VertexHat_restrict_eq_zero_of_not_vertex M i (nodes p).vertex hn
    dsimp only [w]
    rw [(nodes p).q1Interp_nodalData A]
    split_ifs
    · rw [map_smul, map_smul, he, smul_zero, smul_zero]
    · rw [smul_zero, map_zero]
  have hcol (p : Pairs) : ‖w p‖ ^ 2 ≤ (4 + (8 / 3) * ρ) * D p ^ 2 := by
    dsimp only [w]
    rw [(nodes p).q1Interp_nodalData A]
    split_ifs
    · let c :=
        (δ p / (poissonRectangleInterfaceHatIntegral M R (sides A p.val.1 p.val.2)
        (nodes p).vertex)) * poissonRectangleSideNormalSign (nodes p).side
      have hc :
          δ p * (poissonRectangleSideNormalSign (nodes p).side /
          (poissonRectangleInterfaceHatIntegral M R (sides A p.val.1 p.val.2) (nodes p).vertex)) =
          c := by
        dsimp only [c]
        ring
      rw [smul_smul, hc, norm_smul]
      have hN : ‖c‖ ^ 2 = D p ^ 2 := by
        dsimp only [c, D]
        rw [norm_mul, hs, mul_one, Real.norm_eq_abs, sq_abs]
      rw [mul_pow, hN, mul_comm]
      exact mul_le_mul_of_nonneg_right (poissonRectangleQ1VertexHat_norm_sq_le M hρ ha hh _)
        (sq_nonneg _)
    · rw [smul_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
  calc
    _ ≤ (8 : ℝ) * ∑ p : Pairs, ‖w p‖ ^ 2 := by
      exact poissonRectanglePartition_sum_H1_sq_le M.toPoissonRectanglePartition w
        (stokesRectangleActiveInterfaceNodes A nodes)
        (stokesRectangleActiveInterfaceNodes_card_le A nodes) hzero
    _ ≤ (8 : ℝ) * ∑ p : Pairs, (4 + (8 / 3) * ρ) * D p ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hcol p) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum]; ring

end
end ElmanSilvesterWathen.Chapter03
