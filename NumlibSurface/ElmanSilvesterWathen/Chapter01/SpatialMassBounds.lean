/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BrickMass
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedralMass

/-!
# Elman, Silvester and Wathen, Chapter 1: Uniform mass bounds on three-dimensional finite element families

This module accompanies Chapter 1 of [elman2014finite]. An upper mesh diameter and a common
inscribed diameter fraction.
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation Matrix MeasureTheory Set TopologicalSpace
open scoped Matrix

noncomputable section

universe u

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- An upper mesh diameter and a common inscribed diameter fraction. -/
structure SpatialMeshScale {Ω : Opens V} {I S : Type*} (P : AffineCellPartition Ω I S)
    (θ h : ℝ) : Prop where
  positive : 0 < h
  inball : ∀ i, ∃ z : V, Metric.closedBall z (θ * h / 2) ⊆ P.cell i
  diameter_le : ∀ i, Metric.diam (P.cell i : Set V) ≤ h

/-- The three-dimensional mass quadratic form is equivalent to the scaled coefficient norm. -/
def SpatialMassBounds {N : Type*} [Fintype N] (c C h : ℝ) (Q : Matrix N N ℝ) : Prop :=
  ∀ a : N → ℝ, c * h ^ 3 * (a ⬝ᵥ a) ≤ a ⬝ᵥ (Q *ᵥ a) ∧
    a ⬝ᵥ (Q *ᵥ a) ≤ C * h ^ 3 * (a ⬝ᵥ a)

private theorem SpatialMassBounds.mono {N : Type*} [Fintype N] {c C c' C' h : ℝ}
    {Q : Matrix N N ℝ} (hb : SpatialMassBounds c C h Q)
    (hh : 0 ≤ h) (hc : c' ≤ c) (hC : C ≤ C') : SpatialMassBounds c' C' h Q := by
  intro a
  obtain ⟨hl, hu⟩ := hb a
  have hnonneg : 0 ≤ a ⬝ᵥ a := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
  have hp := pow_nonneg hh 3
  exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hp) hnonneg).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hp) hnonneg)⟩

/-- Equation (1.117) of [elman2014finite] for the conforming linear and
quadratic tetrahedral and brick spaces on shape-regular quasi-uniform meshes. -/
theorem quasiUniformMassBounds_spatial {θ : ℝ} (hθ : 0 < θ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ {Ω : Opens V} {I : Type u} (M : PoissonTetrahedralMesh Ω I) [Fintype I]
        [Fintype (M.freeNodes SimplexLagrange.p1Node)]
        [Fintype (M.freeNodes SimplexLagrange.p2Node)] {h : ℝ},
        SpatialMeshScale M.partition θ h →
          SpatialMassBounds c C h M.p1MassMatrix ∧ SpatialMassBounds c C h M.p2MassMatrix) ∧
      (∀ {Ω : Opens V} {I : Type u} (M : PoissonBrickMesh Ω I) [Finite I]
        [Fintype (M.nodalAssembly poissonQ1BrickFamily).freeNodes]
        [Fintype (M.nodalAssembly poissonQ2BrickFamily).freeNodes] {h : ℝ},
        SpatialMeshScale M.partition θ h →
          SpatialMassBounds c C h (M.massMatrix poissonQ1BrickFamily) ∧
            SpatialMassBounds c C h (M.massMatrix poissonQ2BrickFamily)) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ :=
    PoissonTetrahedralMesh.quasiUniformMassBounds_tetrahedralP1.{u} hθ
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ :=
    PoissonTetrahedralMesh.quasiUniformMassBounds_tetrahedralP2.{u} hθ
  obtain ⟨c₃, C₃, hc₃, hC₃, h₃⟩ := quasiUniformMassBounds_brick.{u} poissonQ1BrickFamily hθ
  obtain ⟨c₄, C₄, hc₄, hC₄, h₄⟩ := quasiUniformMassBounds_brick.{u} poissonQ2BrickFamily hθ
  let c := min (min c₁ c₂) (min c₃ c₄)
  let C := max (max C₁ C₂) (max C₃ C₄)
  refine ⟨c, C, lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄),
    hC₁.trans_le ((le_max_left C₁ C₂).trans (le_max_left _ _)), ?_, ?_⟩
  · intro Ω I M _ _ _ h hscale
    choose z hz using hscale.inball
    have hb₁ : SpatialMassBounds c₁ C₁ h M.p1MassMatrix :=
      h₁ M h hscale.positive z (fun _ => θ * h) (fun _ => le_rfl) hz hscale.diameter_le
    have hb₂ : SpatialMassBounds c₂ C₂ h M.p2MassMatrix :=
      h₂ M h hscale.positive z (fun _ => θ * h) (fun _ => le_rfl) hz hscale.diameter_le
    exact ⟨hb₁.mono hscale.positive.le ((min_le_left _ _).trans (min_le_left _ _))
        ((le_max_left _ _).trans (le_max_left _ _)),
      hb₂.mono hscale.positive.le ((min_le_left _ _).trans (min_le_right _ _))
        ((le_max_right _ _).trans (le_max_left _ _))⟩
  · intro Ω I M _ _ _ h hscale
    have hb₃ : SpatialMassBounds c₃ C₃ h (M.massMatrix poissonQ1BrickFamily) :=
      h₃ M h hscale.positive hscale.inball hscale.diameter_le
    have hb₄ : SpatialMassBounds c₄ C₄ h (M.massMatrix poissonQ2BrickFamily) :=
      h₄ M h hscale.positive hscale.inball hscale.diameter_le
    exact ⟨hb₃.mono hscale.positive.le ((min_le_right _ _).trans (min_le_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _)),
      hb₄.mono hscale.positive.le ((min_le_right _ _).trans (min_le_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))⟩

end
end ElmanSilvesterWathen.Chapter01
