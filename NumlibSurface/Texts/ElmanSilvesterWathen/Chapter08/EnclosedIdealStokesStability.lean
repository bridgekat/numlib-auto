/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Polygon.RegularOpenTriangulation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.EnclosedQ1Velocity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesLipschitzDivergence
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.IdealStokesStabilityOfNodes

/-!
# Elman, Silvester and Wathen, Chapter 8: Enclosed stability of the ideal four-cell pressure jump

This module accompanies Chapter 8 of [elman2014finite]. The ideally stabilized fitted four-cell pair
is uniformly stable on an enclosure. The homogeneous trace and the coarse divergence tests are those
of the physical bilinear velocity space.
-/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]

set_option maxHeartbeats 8500000 in
-- The weak pressure test and the physical trace use the same meshwise velocity carrier.
/-- The ideally stabilized fitted four-cell pair is uniformly stable
on an enclosure. The homogeneous trace and the coarse divergence tests
are those of the physical bilinear velocity space. -/
theorem stokesRectangleQ1PZero_enclosed_uniform_bStable
    {I J : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
    [∀ k, LinearOrder (J k)] [∀ k, Nonempty (I k)]
    (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (hc : IsConnected (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (M : ∀ k, PoissonRectangleQ1Mesh Ω (I k))
    (R : ∀ k, PoissonRectangleSideRefinement (M k))
    (D : ∀ k, StokesRectangleMacroelementPartition (J := J k) (M k) (R k))
    (nodes : ∀ k, StokesRectangleMacroelementNodes (D k))
    (refs : ∀ k j, StokesRectangleMacroelementReference (id : Fin 4 → Fin 4)
      (fun a => a + 1) (D k) j)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ k i, ((M k).cells i).aspect ≤ ρ)
    (hh : ∀ k, (M k).meshSize ≤ 1) :
    let hI := fun k => (M k).triangulation.interiorEdgesSubset_of_regularOpen hreg
    let X := fun k => stokesRectangleQ1VelocityTestSpace (M k) (R k) (hI k)
    let Y := fun k => stokesRectanglePZeroMeanZero (M k)
    ∃ c > 0, ∀ k (z : StokesDiscretePair Ω (X k) (Y k)),
      c * ‖z‖ ≤ ‖(stokesDiscreteMixedForm Ω (X k) (Y k) -
        Chapter08.scaledIdealNavierStokesPressurePenalty Ω (X k) (Y k) (D k)) z‖ := by
  dsimp only
  let hI := fun k => (M k).triangulation.interiorEdgesSubset_of_regularOpen hreg
  let X := fun k => stokesRectangleQ1VelocityTestSpace (M k) (R k) (hI k)
  have hcover (k : ℕ) : frontier (Ω : Set V) ⊆
      (M k).essentialSides (poissonRectangleDirichletSides (M k) (R k)) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      (M k).triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    rfl
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoercive⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr.le hball
  obtain ⟨Ldiv, hL, G, hGnorm, hG⟩ :=
    exists_stokesDivergenceRightInverse_lipschitzDomain hLipschitz hb hc
  have hdiv (q : stokesMeanZeroPressure Ω) : ∃ v : stokesZeroBoundaryVelocity Ω,
      ‖v‖ ≤ Ldiv * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : StokesPressure Ω) v := by
    refine ⟨G q, (G.le_opNorm q).trans (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg _)), ?_⟩
    change ‖q‖ ^ 2 ≤ ⟪(q : StokesPressure Ω), stokesDivergence Ω (G q)⟫_ℝ
    have he : stokesDivergence Ω (G q) = (q : StokesPressure Ω) := congrArg Subtype.val (hG q)
    rw [he]
    exact (real_inner_self_eq_norm_sq (q : StokesPressure Ω)).ge
  obtain ⟨C, hC, htest⟩ := exists_stokesRectangle_coarseDivergenceTest_of_macroelement_nodes
    ρ Ldiv hρ hL.le
  apply Chapter08.exists_stokesRectangleIdeal_bStable M R D (fun k j => ⟨refs k j⟩) X hα hC.le
  · intro k v
    exact hcoercive v (stokesRectangleQ1VelocityTestSpace_le_zeroBoundary
      (M k) (R k) (hI k) (hcover k) v.property)
  · intro k p
    apply htest (D k) (nodes k) (refs k) (ha k) (hh k) (stokesZeroBoundaryVelocity Ω) (X k)
      ((M k).triangulation.traceFamily (hI k)) (fun _ hv => hv)
      (stokesSmoothZeroBoundaryVelocities Ω)
      (dense_stokesSmoothZeroBoundaryVelocities Ω) _ hdiv p
    intro v hv
    obtain ⟨g, hg, hrep, hzero⟩ :=
      stokesSmoothZeroBoundaryVelocities_hasRepresentative Ω v hv
    have hSides := poissonRectangleEssentialSides_subset_frontier (M k) (R k)
      (poissonRectangleDirichletSides (M k) (R k)) (fun e he => by
        simpa only [poissonRectangleDirichletSides, Finset.mem_filter, Finset.mem_univ, true_and]
          using he)
    exact ⟨g, hg, hrep, fun a e he x hx => hzero a (hSides (Set.mem_iUnion₂.mpr ⟨e, he, hx⟩))⟩

end

end ElmanSilvesterWathen.Chapter08
