/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealStokesStabilityOfNodes
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealLinearRate

/-!
# Elman, Silvester and Wathen, Chapter 8: First-order convergence for homogeneous rectangular Stokes flow

This module accompanies Chapter 8 of [elman2014finite]. The ideally stabilized Stokes approximation
on a fitted rectangular family with homogeneous exterior trace. The exact and discrete mixed fields
use the same pressure gauge. The error is first order in the longest fine edge for regular velocity
and pressure data.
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
local notation "Q" => stokesMeanZeroPressure Ω

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 240000 in
-- The proof transports the coarse test through the dependent family of gauged mixed spaces.
/-- The ideally stabilized Stokes approximation on a fitted rectangular
family with homogeneous exterior trace. The exact and discrete mixed
fields use the same pressure gauge. The error is first order in the
longest fine edge for regular velocity and pressure data. -/
theorem theorem_3_11_homogeneous_rectangles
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
      ‖u‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : P) u)
    (G : ∀ n, StokesRectangleMacroelementGeometry (A n))
    [∀ n, FiniteDimensional ℝ (Xh n)] (hX : ∀ n, Xh n ≤ X)
    (u : Fin 2 → SobolevEuclidean 2 2 2 Ω) (pu : SobolevEuclidean 2 1 2 Ω)
    (f : Fin 2 → V → ℝ)
    (hf : ∀ a, fn (u a) =ᵐ[volume.restrict (Ω : Set V)] f a)
    (hcont : ∀ a, ContinuousOn (f a) (closure (Ω : Set V)))
    (hI : ∀ n, stokesRectangleQ1VelocityInterpolant (M n) f ∈ Xh n)
    (hu : stokesVelocityOfH2 Ω u ∈ X) (hp : weakDeriv pu 0 ∈ Q) :
    ∃ C₁ > 0, ∀ n,
      let Qh := stokesRectanglePZeroMeanZero (M n)
      let x : StokesDiscretePair Ω X Q := WithLp.toLp 1
        (⟨stokesVelocityOfH2 Ω u, hu⟩, ⟨weakDeriv pu 0, hp⟩)
      let i := stokesConformingPair Ω (hX n) (show Qh ≤ Q from inf_le_right)
      ∃ y : StokesDiscretePair Ω (Xh n) Qh,
        (∀ z : StokesDiscretePair Ω (Xh n) Qh,
          stokesDiscreteMixedForm Ω (Xh n) Qh y z -
            scaledIdealNavierStokesPressurePenalty Ω (Xh n) Qh (A n) y z =
          stokesDiscreteMixedForm Ω X Q x (i z)) ∧
        ‖i y - x‖ ≤ C₁ * (M n).meshSize *
          (Real.sqrt (∑ a : Fin 2, poissonHessianSq (u a)) + gradNorm pu) := by
  obtain ⟨γ, hγ, hb⟩ := exists_stokesRectangleIdeal_bStable_of_macroelement_nodes
    M R A nodes refs hρ ha hh X Xh tr hmem D hdense hSmooth hα hL hcoercive hdiv
  obtain ⟨C, hC, hRate⟩ := exists_stokesRectangleIdeal_linear_error_le
  let C₁ := (1 + ‖stokesDiscreteMixedForm Ω X Q‖ / γ) * C * ρ
  have hC₁ : 0 < C₁ := by
    dsimp only [C₁]
    positivity
  refine ⟨C₁, hC₁, ?_⟩
  intro n
  have hcard (j : J n) : (stokesRectangleMacroelementCells (A n) j).card ≤ 4 := by
    have hc := Fintype.card_congr (refs n j).cells
    simpa only [Fintype.card_fin, Fintype.card_coe] using hc.ge
  exact hRate (A n) (G n) hcard (hX n) hγ (hb n) hρ (ha n) (hh n) u pu f hf hcont (hI n) hu hp

end
end ElmanSilvesterWathen.Chapter08
