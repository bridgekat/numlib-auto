/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.IdealLinearApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularVelocityApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PressureApproximation

/-!
# Elman, Silvester and Wathen, Chapter 8: Best approximation bounds for the gauged mixed pair

This module accompanies Chapter 8 of [elman2014finite]. The relative best pressure error in the
mean-zero gauge is bounded by the best (L^2) approximation error given by the coarse projection.
-/

open MeasureTheory SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03
open scoped Chapter08

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]
  {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Qc" => stokesRectangleCoarseMeanZero A

omit [Nonempty I] in
/-- The relative best pressure error in the mean-zero gauge is bounded
by the best (L^2) approximation error given by the coarse projection. -/
theorem stokesRectangleCoarseMeanZero_infDist_le (p : Q) :
    Metric.infDist p (Set.range (Submodule.inclusion (show Qc ≤ Q from inf_le_right))) ≤
      ‖(p : P) - stokesRectangleMacroelementProjection A (p : P)‖ := by
  let y := stokesRectangleMacroelementProjection A (p : P)
  let q : Qc := ⟨y, (stokesRectangleMacroelementPressureSpace A).starProjection_apply_mem _,
    stokesRectangleMacroelementProjection_mem_meanZero A p.property⟩
  let inc := Submodule.inclusion (show Qc ≤ Q from inf_le_right)
  have h := Metric.infDist_le_dist_of_mem (x := p) (Set.mem_range_self (f := inc) q)
  rw [dist_eq_norm] at h
  exact h

/-- The best velocity error is bounded by the first-order estimate
for the admissible fitted nodal interpolant. -/
theorem exists_stokesRectangleVelocity_inclusion_infDist_le :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I)
      {X Xh : Submodule ℝ (StokesVelocity Ω)} (hX : Xh ≤ X)
      (u : Fin 2 → SobolevEuclidean 2 2 2 Ω) (hu : stokesVelocityOfH2 Ω u ∈ X)
      (v : Fin 2 → V → ℝ) (_hI : stokesRectangleQ1VelocityInterpolant M v ∈ Xh)
      (_hr : ∀ k, fn (u k) =ᵐ[volume.restrict (Ω : Set V)] v k)
      (_hc : ∀ k, ContinuousOn (v k) (closure (Ω : Set V)))
      {ρ : ℝ} (_hρ : 1 ≤ ρ) (_hh : M.meshSize ≤ 1) (_ha : ∀ i, (M.cells i).aspect ≤ ρ),
      Metric.infDist (⟨stokesVelocityOfH2 Ω u, hu⟩ : X) (Set.range (Submodule.inclusion hX)) ≤
        C * ρ * M.meshSize * Real.sqrt (∑ k : Fin 2, poissonHessianSq (u k)) := by
  obtain ⟨C, hC, happ⟩ := exists_stokesRectangleQ1VelocityInterpolant_error_le
  refine ⟨C, hC, ?_⟩
  intro Ω I _ _ M X Xh hX u hu v hI hr hc ρ hρ hh ha
  let x : X := ⟨stokesVelocityOfH2 Ω u, hu⟩
  let y : Xh := ⟨stokesRectangleQ1VelocityInterpolant M v, hI⟩
  have h := Metric.infDist_le_dist_of_mem (x :=
    x) (Set.mem_range_self (f := Submodule.inclusion hX) y)
  rw [dist_eq_norm] at h
  exact h.trans (happ M u v hr hc ρ hρ hh ha)

end
end ElmanSilvesterWathen.Chapter08
