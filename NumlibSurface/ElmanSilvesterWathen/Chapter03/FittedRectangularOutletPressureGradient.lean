/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1RectangularOutletFlux
import NumlibSurface.ElmanSilvesterWathen.Chapter03.GradientPressureSupremum

/-!
# Lemma 3.15 for fitted mixed rectangular outlets

Use the enclosed weak pressure test for the volume mean-free part.
A separate physical Q₁ outlet test bounds the pressure constant through
its outward flux.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 ContinuousLinearMap EuclideanSpace MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

section Rectangle

local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R

local instance mixedPressureRectangleMeasureFinite (R : PoissonRectangle) :
    IsFiniteMeasure (volume.restrict (R.cell : Set V)) :=
  (B[R]).isFiniteMeasure_volume_restrict

private theorem rectangle_cell_connected (R : PoissonRectangle) :
    IsConnected (R.cell : Set V) := by
  refine ⟨⟨R.center, ?_⟩, R.convex_cell.isPreconnected⟩
  rw [R.mem_cell_iff_coords]
  intro k
  fin_cases k <;> dsimp [PoissonRectangle.coordLower, PoissonRectangle.coordUpper, mem_Ioo] <;>
    constructor <;> linarith [R.width_pos, R.height_pos]

set_option maxHeartbeats 6500000 in
-- Both pressure tests use the physical rectangular boundary data and Sobolev spaces.
/-- The full-pressure form of **Lemma 3.15** of [elman2014finite] for
graded fitted rectangles with a fixed natural outlet interval. The
defect is weighted by each physical cell's longest edge. The quotient
uses the signed textbook divergence form and the physical gradient
denominator. The entire side is obtained by taking both side endpoints. -/
theorem lemma_3_15_rectangularOutletSubinterval_locally_weighted
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    ∃ ε > 0, ε ≤ 1 ∧ ∃ c₁ > 0, ∃ c₂ > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∀ p : H[R.cell],
        let X := stokesRectangleQ1MixedTestSpace M T[R] Γ
        c₁ * ‖weakDeriv p 0‖ - c₂ * stokesRectangleWeightedPressureGradient M p ≤
          ⨆ v : X, -stokesPressureForm R.cell (weakDeriv p 0) v /
            Real.sqrt (stokesVelocityForm R.cell v v) := by
  let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
  obtain ⟨ε, hε, hε₁, K, hK, δ, hδ, hflux⟩ :=
    stokesRectangleOutletSubintervalQ1_exists_uniform_fluxLift R k upper ha hab hb hρ
  have hpos : 0 < (B[R]).σ Γ :=
    (stokesRectangleOutlet_compl_measure_pos R k upper).trans_le
      (measure_mono (compl_subset_compl.mpr inter_subset_left))
  obtain ⟨α, hα, hcoer⟩ := stokesRectangleEnclosure_mixedVelocity_coercive R hpos.ne'
  have hbounded := (B[R]).isBounded
  obtain ⟨r, hr, hball⟩ := hbounded.subset_ball_lt 0 (0 : V)
  obtain ⟨L, hL, G, hGnorm, hG⟩ := exists_stokesDivergenceRightInverse_lipschitzDomain
    R.isLipschitzDomain_cell hbounded (rectangle_cell_connected R)
  have hdiv (p : stokesMeanZeroPressure R.cell) : ∃ v : stokesZeroBoundaryVelocity R.cell,
      ‖v‖ ≤ L * ‖p‖ ∧ ‖p‖ ^ 2 ≤ stokesPressureForm R.cell (p : StokesPressure R.cell) v := by
    refine ⟨G p, (G.le_opNorm p).trans (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg _)), ?_⟩
    change ‖p‖ ^ 2 ≤ ⟪(p : StokesPressure R.cell), stokesDivergence R.cell (G p)⟫_ℝ
    rw [show stokesDivergence R.cell (G p) = (p : StokesPressure R.cell) from
      congrArg Subtype.val (hG p)]
    exact (real_inner_self_eq_norm_sq (p : StokesPressure R.cell)).ge
  obtain ⟨c₁, hc₁, c₂, hc₂, hdual⟩ :=
    exists_lemma_3_15_mixed_dual_norm_locally_weighted_of_flux T[R] Γ R.regularOpen_cell
      (zero_le_one.trans hρ) hL.le hr.le hball hK hδ hdiv
  refine ⟨ε, hε, hε₁, c₁, hc₁, c₂, hc₂, ?_⟩
  intro I _ _ M S hshape hfit hm p X
  refine (hdual M S hshape (hflux M hshape hfit hm) p).trans ?_
  let F := (stokesPressureForm R.cell (weakDeriv p 0)).comp X.subtypeL
  have hcoerX (v : X) : α * ‖v‖ ^ 2 ≤ stokesVelocityForm R.cell v v :=
    hcoer ⟨v, v.property.2⟩
  simpa only [norm_neg, neg_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, F]
    using dualNorm_le_stokesGradientSupremum X hα hcoerX (-F)

set_option maxHeartbeats 2300000 in
-- Specialization evaluates the local weights and the dependent mixed velocity quotient.
/-- The maximum-edge form of (3.137) for a fixed fitted rectangular
outlet, including the constant pressure mode. -/
theorem lemma_3_15_rectangularOutletSubinterval
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    ∃ ε > 0, ε ≤ 1 ∧ ∃ c₁ > 0, ∃ c₂ > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∀ p : H[R.cell],
        let X := stokesRectangleQ1MixedTestSpace M T[R] Γ
        c₁ * ‖weakDeriv p 0‖ - c₂ * M.meshSize * gradNorm p ≤
          ⨆ v : X, -stokesPressureForm R.cell (weakDeriv p 0) v /
            Real.sqrt (stokesVelocityForm R.cell v v) := by
  obtain ⟨ε, hε, hε₁, c₁, hc₁, c₂, hc₂, h⟩ :=
    lemma_3_15_rectangularOutletSubinterval_locally_weighted R k upper ha hab hb hρ
  refine ⟨ε, hε, hε₁, c₁, hc₁, c₂, hc₂, ?_⟩
  intro I _ _ M S hshape hfit hm p X
  refine le_trans ?_ (h M S hshape hfit hm p)
  have hW := mul_le_mul_of_nonneg_left
    (stokesRectangleWeightedPressureGradient_le_meshSize_mul M p) hc₂.le
  rw [mul_assoc]
  linarith only [hW]

end Rectangle

end
end ElmanSilvesterWathen.Chapter03
