/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.FiniteElement.Interpolation.AffinePartitionInterpolation
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BrickNodalSpaces

/-!
# Elman, Silvester and Wathen, Chapter 1: Global gradient approximation on affine brick meshes

This module accompanies Chapter 1 of [elman2014finite]. Global gradient accuracy of the affine brick
interpolant under a common diameter bound and shape ratio.
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

universe u

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- Global gradient accuracy of the affine brick interpolant under a
common diameter bound and shape ratio. -/
theorem poissonBrickTensorInterpolate_gradient_bound {k : ℕ} (hk : 1 ≤ k)
    (F : PoissonBrickNodalFamily k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type u} (M : PoissonBrickMesh Ω I) [Finite I]
      (h β : ℝ), 0 ≤ h → 0 ≤ β → ∀ (c : I → V) (ρ : I → ℝ),
      (∀ i, 0 < ρ i) →
      (∀ i, Metric.closedBall (c i) (ρ i / 2) ⊆ M.partition.cell i) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ h) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ β * ρ i) →
      ∀ u : V → ℝ, MemSobolev u (k + 1) 2 Ω volume → ContinuousOn u (closure (Ω : Set V)) →
        (sobolevSeminorm (u - (M.nodalAssembly F).interpolate u) 1 2 Ω volume).toReal ≤
          C * β * h ^ k * (sobolevSeminorm u (k + 1) 2 Ω volume).toReal := by
  obtain ⟨C, hC, hloc⟩ := poissonBrickTensorInterpolate_affine_bound (m := 1) hk
    (by omega) F.axis F.axis_injective F.axis_mem
  refine ⟨C, hC, ?_⟩
  intro Ω I M _ h β hh hβ c ρ hρ hb hd hs u hU hcont
  let E := M.nodalAssembly F
  let g (i : I) := poissonBrickTensorInterpolate (M.linear i) (M.origin i) F.axis u
  refine M.partition.gradient_error_le_of_cell (m := k + 1) (Nat.succ_pos k) hU
    (E.interpolate_memSobolev (by decide) u 2) g
    (fun i => (E.interpolate_eqOn u i).mono subset_closure) (by positivity) fun i => ?_
  have hcell := hloc (M.linear i) (M.origin i) (M.partition.cell i)
    (poissonAffineBrick_image (M.linear i) (M.origin i)) (hρ i) (hb i) u
    (hU.mono_set (M.cell_le i))
    (hcont.mono (closure_mono (SetLike.coe_subset_coe.2 (M.cell_le i))))
  have hfactor := FiniteElement.affineGradientFactor_le (k := k) C h β
    (Metric.diam (M.partition.cell i : Set V)) (ρ i) hC Metric.diam_nonneg
    (hρ i) (hd i) (hs i)
  exact hcell.trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (by simpa only [pow_one] using hfactor)) le_rfl)

end
end ElmanSilvesterWathen.Chapter01
