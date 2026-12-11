/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularTaylorHoodRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2Q1Connected
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesLipschitzDivergence

/-!
# Elman, Silvester and Wathen, Chapter 3: The enclosed rectangular Taylor–Hood a priori estimate

This module accompanies Chapter 3 of [elman2014finite]. The mesh-uniform second-order error property
of the physical enclosed Taylor–Hood pair, with velocity and pressure in their matching weak spaces.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "H3to1" => navierStokesVelocityToH1 _ (by decide : 1 ≤ 3)

/-- The mesh-uniform second-order error property of the physical enclosed
Taylor–Hood pair, with velocity and pressure in their matching weak spaces. -/
def stokesEnclosedTaylorHoodSecondOrder (Ω : Opens V) [IsFiniteMeasure μ[Ω]] (ρ : ℝ) : Prop :=
    ∃ C > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ (u : Fin 2 → H[3,Ω]) (p : H[2,Ω])
        (f : Fin 2 → V → ℝ) (g : V → ℝ),
      H3to1 (WithLp.toLp 2 u) ∈ stokesZeroBoundaryVelocity Ω →
      weakDeriv p 0 ∈ stokesMeanZeroPressure Ω →
      (∀ a, fn (u a) =ᵐ[μ[Ω]] f a) → fn p =ᵐ[μ[Ω]] g →
      (∀ a, ContinuousOn (f a) (closure (Ω : Set V))) →
      ContinuousOn g (closure (Ω : Set V)) →
      (∀ a, EqOn (f a) 0 (frontier (Ω : Set V))) →
      ∀ ℓ : StokesVelocity Ω →L[ℝ] ℝ,
      (∀ (v : stokesZeroBoundaryVelocity Ω) (q : stokesMeanZeroPressure Ω),
        stokesMixedForms Ω (H3to1 (WithLp.toLp 2 u), weakDeriv p 0) (v, q) = ℓ v) →
      ∃! y : StokesDiscretePair Ω (stokesRectangleQ2ZeroBoundarySpace M)
          (stokesRectangleQ1MeanZero M),
        (∀ z : StokesDiscretePair Ω (stokesRectangleQ2ZeroBoundarySpace M)
            (stokesRectangleQ1MeanZero M),
          stokesMixedForms Ω (y.fst, y.snd) (z.fst, z.snd) = ℓ z.fst) ∧
        stokesVelocityGradientNorm (H3to1 (WithLp.toLp 2 u) - y.fst.val) +
          ‖weakDeriv p 0 - (y.snd : StokesPressure Ω)‖ ≤ C * M.meshSize ^ 2 *
            (Real.sqrt (∑ a : Fin 2, poissonTopDerivativeSq (u a)) +
              Real.sqrt (poissonHessianSq p))

set_option maxHeartbeats 4500000 in
-- The stability and rate carriers use different presentations of the assembled velocity space.
/-- **Theorem 3.6** of [elman2014finite] for enclosed flow on connected
regular-open bounded planar domains, using the domain's continuous divergence
bound and fitted whole-side meshes with at least two cells. -/
theorem theorem_3_6_enclosed
    {Ω : Opens V} [IsFiniteMeasure μ[Ω]]
    (hbounded : Bornology.IsBounded (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hconn : IsPreconnected (Ω : Set V))
    {ρ L : ℝ} (hρ : 1 ≤ ρ) (hL : 0 ≤ L)
    (hdiv : ∀ q : stokesMeanZeroPressure Ω, ∃ v : stokesZeroBoundaryVelocity Ω,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : StokesPressure Ω) v) :
    stokesEnclosedTaylorHoodSecondOrder Ω ρ := by
  unfold stokesEnclosedTaylorHoodSecondOrder
  obtain ⟨β, hβ, hstable⟩ := stokesRectQ2Q1UniformInfSup_connected Ω
    hbounded hreg hconn hρ hL hdiv
  obtain ⟨r, hr, hΩ⟩ := hbounded.subset_ball_lt 0 (0 : V)
  obtain ⟨C, hC, hRate⟩ := theorem_3_6_enclosed_of_infSup hr.le hΩ hρ hβ
  refine ⟨C, hC, ?_⟩
  intro I _ _ M R ha
  have hcover : frontier (Ω : Set V) ⊆
      M.essentialSides (poissonRectangleDirichletSides M R) := by
    refine (show frontier (Ω : Set V) = M.essentialSides (poissonRectangleDirichletSides M R)
      from ?_).le
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      M.triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    rfl
  exact hRate M R ha hcover (hstable M R ha)

/-- **Theorem 3.6** on a bounded connected regular-open planar Lipschitz
enclosure. The Lipschitz divergence right inverse supplies the continuous
pressure stability used by the fitted Taylor–Hood error estimate. -/
theorem theorem_3_6_enclosed_lipschitz
    {Ω : Opens V} [IsFiniteMeasure μ[Ω]]
    (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hbounded : Bornology.IsBounded (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hconnected : IsConnected (Ω : Set V))
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    stokesEnclosedTaylorHoodSecondOrder Ω ρ := by
  obtain ⟨L, hL, G, hGnorm, hG⟩ :=
    exists_stokesDivergenceRightInverse_lipschitzDomain hLipschitz hbounded hconnected
  apply theorem_3_6_enclosed hbounded hreg hconnected.isPreconnected hρ hL.le
  intro q
  let v := G q
  refine ⟨v, (G.le_opNorm q).trans (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg _)), ?_⟩
  change ‖q‖ ^ 2 ≤ ⟪(q : StokesPressure Ω), stokesDivergence Ω v⟫_ℝ
  have hdiv : stokesDivergence Ω v = (q : StokesPressure Ω) := congrArg Subtype.val (hG q)
  rw [hdiv]
  exact (real_inner_self_eq_norm_sq (q : StokesPressure Ω)).ge

end
end ElmanSilvesterWathen.Chapter03
