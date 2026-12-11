/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.IdealStokesStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularCoarsePressureStability

/-!
# Elman, Silvester and Wathen, Chapter 8: Mixed stability from physical interface velocity nodes

This module accompanies Chapter 8 of [elman2014finite]. The physical conservative transfer and jump
coercivity yield uniform mixed stability for the ideally stabilized fitted (Q_1)–(P_0) method with
four-cell macroelements and homogeneous exterior trace.
-/

open MeasureTheory Module Set SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03
open scoped Chapter08

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω

set_option maxHeartbeats 5200000 in
-- The uniform test on each fine-pressure space is assembled across dependent mesh levels.
/-- The physical conservative transfer and jump coercivity yield
uniform mixed stability for the ideally stabilized fitted (Q_1)–(P_0)
method with four-cell macroelements and homogeneous exterior trace. -/
theorem exists_stokesRectangleIdeal_bStable_of_macroelement_nodes
    {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, LinearOrder (J n)] [∀ n, Nonempty (I n)]
    (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n))
    (R : ∀ n, PoissonRectangleSideRefinement (M n))
    (A : ∀ n, StokesRectangleMacroelementPartition (J := J n) (M n) (R n))
    (nodes : ∀ n, StokesRectangleMacroelementNodes (A n))
    (refs : ∀ n (j : J n), StokesRectangleMacroelementReference
      (id : Fin 4 → Fin 4) (fun a => a + 1) (A n) j)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ)
    (hh : ∀ n, (M n).meshSize ≤ 1)
    (X : Submodule ℝ U) (Xh : ℕ → Submodule ℝ U)
    {B : BoundaryData Ω} (tr : B.TraceFamily)
    (hmem : ∀ n (v : U),
      (∀ a, v a ∈ (M n).q1TestSpace tr (poissonRectangleDirichletSides (M n) (R n))) → v ∈ Xh n)
    (D : Set X) (hdense : Dense D)
    (hSmooth : ∀ u ∈ D, ∃ f : Fin 2 → V → ℝ,
      (∀ a, ContDiff ℝ 1 (f a)) ∧
      (∀ a, fn ((u : U) a) =ᵐ[volume.restrict (Ω : Set V)] f a) ∧
      ∀ n a e, e ∈ poissonRectangleDirichletSides (M n) (R n) →
        Set.EqOn (f a) 0 (((M n).cells e.1).edge e.2))
    {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L)
    (hcoercive : ∀ n (u : Xh n), α * ‖u‖ ^ 2 ≤ stokesVelocityForm Ω u u)
    (hdiv : ∀ q : stokesMeanZeroPressure Ω, ∃ u : X,
      ‖u‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : P) u) :
    ∃ γ > 0, ∀ n (z : StokesDiscretePair Ω (Xh n) (stokesRectanglePZeroMeanZero (M n))),
      γ * ‖z‖ ≤ ‖(stokesDiscreteMixedForm Ω (Xh n) (stokesRectanglePZeroMeanZero (M n)) -
        scaledIdealNavierStokesPressurePenalty Ω (Xh n) (stokesRectanglePZeroMeanZero (M n))
          (A n)) z‖ := by
  obtain ⟨C, hC, htest⟩ :=
    exists_stokesRectangle_coarseDivergenceTest_of_macroelement_nodes ρ L hρ hL
  apply exists_stokesRectangleIdeal_bStable M R A (fun n j => ⟨refs n j⟩)
    Xh hα hC.le hcoercive
  intro n p
  apply htest (A n) (nodes n) (refs n) (ha n) (hh n) X (Xh n) tr (hmem n) D hdense _ hdiv p
  intro u hu
  obtain ⟨f, hf, huF, hz⟩ := hSmooth u hu
  exact ⟨f, hf, huF, hz n⟩

end
end ElmanSilvesterWathen.Chapter08
