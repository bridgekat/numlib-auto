/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.FiniteElement.Interpolation.AffinePartitionInterpolation
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedralNodalSpaces

/-!
# Elman, Silvester and Wathen, Chapter 1: Global gradient approximation on affine tetrahedral meshes

This module accompanies Chapter 1 of [elman2014finite]. The global affine tetrahedral $P_1$
interpolant has first-order gradient accuracy under a common diameter bound and shape-ratio bound.
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter01

open Approximation EuclideanSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

namespace PoissonTetrahedralMesh

universe u

variable {Ω : Opens V} {I : Type*}

/-- The global affine tetrahedral $P_1$ interpolant has first-order
gradient accuracy under a common diameter bound and shape-ratio bound. -/
theorem p1Interpolate_gradient_bound_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type u}
      (M : PoissonTetrahedralMesh Ω I) [Fintype I]
      (h β : ℝ), 0 ≤ h → 0 ≤ β → ∀ (c : I → V) (ρ : I → ℝ),
      (∀ i, 0 < ρ i) →
      (∀ i, Metric.closedBall (c i) (ρ i / 2) ⊆ M.partition.cell i) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ h) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ β * ρ i) →
      ∀ u : V → ℝ, MemSobolev u 2 2 Ω volume → ContinuousOn u (closure (Ω : Set V)) →
        (sobolevSeminorm (u - M.p1Interpolate u) 1 2 Ω volume).toReal ≤
          C * β * h * (sobolevSeminorm u 2 2 Ω volume).toReal := by
  obtain ⟨C, hC, h₁⟩ := poissonTetrahedronP1Interpolate_affine_bound (m := 1) (by decide)
  refine ⟨C, hC, ?_⟩
  intro Ω I M _ h β hh hβ c ρ hρ hb hd hs u hu hcont
  let g (i : I) := poissonTetrahedronP1Interpolate (M.linear i) (M.origin i) u
  refine M.partition.gradient_error_le_of_cell (by decide) hu (M.p1Interpolate_memSobolev u 2) g
    (fun i => (M.p1Interpolate_eqOn u i).mono subset_closure) (by positivity) fun i => ?_
  have hloc := h₁ (M.linear i) (M.origin i) (M.partition.cell i)
    (poissonAffineTetrahedron_image (M.linear i) (M.origin i)) (hρ i) (hb i) u
    (hu.mono_set (M.cell_le i))
    (hcont.mono (closure_mono (SetLike.coe_subset_coe.2 (M.cell_le i))))
  have hcoef := FiniteElement.affineGradientFactor_le (k := 1) C h β
    (Metric.diam (M.partition.cell i : Set V))
    (ρ i) hC Metric.diam_nonneg (hρ i) (hd i) (hs i)
  exact hloc.trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (by simpa only [pow_one] using hcoef)) le_rfl)

/-- The first-order tetrahedral interpolation estimate for one fixed mesh index type. -/
theorem p1Interpolate_gradient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : PoissonTetrahedralMesh Ω I) [Fintype I]
      (h β : ℝ), 0 ≤ h → 0 ≤ β → ∀ (c : I → V) (ρ : I → ℝ),
      (∀ i, 0 < ρ i) →
      (∀ i, Metric.closedBall (c i) (ρ i / 2) ⊆ M.partition.cell i) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ h) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ β * ρ i) →
      ∀ u : V → ℝ, MemSobolev u 2 2 Ω volume → ContinuousOn u (closure (Ω : Set V)) →
        (sobolevSeminorm (u - M.p1Interpolate u) 1 2 Ω volume).toReal ≤
          C * β * h * (sobolevSeminorm u 2 2 Ω volume).toReal := by
  obtain ⟨C, hC, h⟩ := p1Interpolate_gradient_bound_uniform
  exact ⟨C, hC, fun M _ => h M⟩

/-- The global affine tetrahedral $P_2$ interpolant has second-order
gradient accuracy under a common diameter bound and shape-ratio bound. -/
theorem p2Interpolate_gradient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : PoissonTetrahedralMesh Ω I) [Fintype I]
      (h β : ℝ), 0 ≤ h → 0 ≤ β → ∀ (c : I → V) (ρ : I → ℝ),
      (∀ i, 0 < ρ i) →
      (∀ i, Metric.closedBall (c i) (ρ i / 2) ⊆ M.partition.cell i) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ h) →
      (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ β * ρ i) →
      ∀ u : V → ℝ, MemSobolev u 3 2 Ω volume → ContinuousOn u (closure (Ω : Set V)) →
        (sobolevSeminorm (u - M.p2Interpolate u) 1 2 Ω volume).toReal ≤
          C * β * h ^ 2 * (sobolevSeminorm u 3 2 Ω volume).toReal := by
  obtain ⟨C, hC, h₁⟩ := poissonTetrahedronP2Interpolate_affine_bound (m := 1) (by decide)
  refine ⟨C, hC, ?_⟩
  intro M _ h β hh hβ c ρ hρ hb hd hs u hu hcont
  let g (i : I) := poissonTetrahedronP2Interpolate (M.linear i) (M.origin i) u
  refine M.partition.gradient_error_le_of_cell (by decide) hu (M.p2Interpolate_memSobolev u 2) g
    (fun i => (M.p2Interpolate_eqOn u i).mono subset_closure) (by positivity) fun i => ?_
  have hloc := h₁ (M.linear i) (M.origin i) (M.partition.cell i)
    (poissonAffineTetrahedron_image (M.linear i) (M.origin i)) (hρ i) (hb i) u
    (hu.mono_set (M.cell_le i))
    (hcont.mono (closure_mono (SetLike.coe_subset_coe.2 (M.cell_le i))))
  have hcoef := FiniteElement.affineGradientFactor_le (k := 2) C h β
    (Metric.diam (M.partition.cell i : Set V))
    (ρ i) hC Metric.diam_nonneg (hρ i) (hd i) (hs i)
  exact hloc.trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (by simpa only [pow_one] using hcoef)) le_rfl)

end PoissonTetrahedralMesh

end
end ElmanSilvesterWathen.Chapter01
