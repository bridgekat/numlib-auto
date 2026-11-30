/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1RectangularOutletTrace

/-!
# Elman, Silvester and Wathen, Chapter 3: Uniform physical Q₁ flux and full-pressure stability on rectangular outlets

A fixed smooth field with positive outward flux has a conforming nodal interpolant on each
essential-fitted mesh. First-order velocity interpolation controls the flux perturbation on
sufficiently fine meshes. This material accompanies Chapter 3 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "U[" R "]" => StokesVelocity (PoissonRectangle.cell R)

local instance rectQ1OutletMeasureFinite (R : PoissonRectangle) :
    IsFiniteMeasure (volume.restrict (R.cell : Set V)) :=
  (B[R]).isFiniteMeasure_volume_restrict

/-- Taking the tangential endpoints of the rectangle recovers its entire
open natural side. -/
theorem stokesRectangleOutletSubinterval_full (R : PoissonRectangle)
    (k : Fin 2) (upper : Bool) :
    stokesRectangleOutletSubinterval R k upper (R.coordLower (k + 1)) (R.coordUpper (k + 1)) =
      stokesRectangleOutlet R k upper :=
  inter_eq_left.mpr fun _ hx => hx.2

set_option maxHeartbeats 6500000 in
-- The fixed physical pressure row controls the change in boundary flux.
/-- A fixed H² velocity with positive physical flux and vanishing fitted
essential data gives uniformly bounded Q₁ outlet lifts on fine meshes. -/
theorem stokesQ1_exists_uniform_fluxLift_of_smoothField
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    {Γ : Set V} (hΓ : MeasurableSet Γ) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (u : Fin 2 → SobolevEuclidean 2 2 2 Ω) (f : Fin 2 → V → ℝ)
    (hf : ∀ i, fn (u i) =ᵐ[volume.restrict (Ω : Set V)] f i)
    (hcont : ∀ i, ContinuousOn (f i) (closure (Ω : Set V)))
    (hzero : ∀ i, EqOn (f i) 0 (frontier (Ω : Set V) ∩ Γ))
    (hflux : 0 < stokesBoundaryFlux Ω B T (stokesVelocityOfH2 Ω u)) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ K ≥ 0, ∃ δ > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∃ w : stokesRectangleQ1MixedTestSpace M T Γ,
        ‖w‖ ≤ K ∧ δ ≤ stokesBoundaryFlux Ω B T (w : StokesVelocity Ω) := by
  let := B.isFiniteMeasure_volume_restrict
  obtain ⟨C, hC, happ⟩ := exists_stokesRectangleQ1VelocityInterpolant_error_le
  let U := stokesVelocityOfH2 Ω u
  let F := stokesPressureForm Ω (stokesConstantPressure Ω)
  let δ := stokesBoundaryFlux Ω B T U / 2
  let L := C * ρ * Real.sqrt (∑ i, poissonHessianSq (u i))
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg hC.le (zero_le_one.trans hρ)) (Real.sqrt_nonneg _)
  have hδ : 0 < δ := div_pos hflux (by norm_num)
  let D := (‖F‖ + 1) * (L + 1)
  have hD : 0 < D := mul_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)
    (add_pos_of_nonneg_of_pos hL zero_lt_one)
  let ε := min 1 (δ / D)
  refine ⟨ε, lt_min zero_lt_one (div_pos hδ hD), min_le_left _ _, ‖U‖ + L,
    add_nonneg (norm_nonneg _) hL, δ, hδ, ?_⟩
  intro I _ _ M hshape hfit hm
  let W := stokesRectangleQ1VelocityInterpolant M f
  have hW : W ∈ stokesRectangleQ1MixedTestSpace M T Γ :=
    stokesRectangleQ1VelocityInterpolant_mem_mixed_of_fitted M T hΓ hfit f hzero
  have hm₁ : M.meshSize ≤ 1 := hm.trans (min_le_left _ _)
  have hm₀ : 0 ≤ M.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)
  have he : ‖U - W‖ ≤ L * M.meshSize :=
    (happ M u f hf hcont ρ hρ hm₁ hshape).trans_eq (by dsimp only [L]; ring)
  have he₁ : ‖U - W‖ ≤ L := he.trans
    ((mul_le_mul_of_nonneg_left hm₁ hL).trans_eq (mul_one L))
  have heflux : ‖F (U - W)‖ ≤ δ := calc
    _ ≤ ‖F‖ * ‖U - W‖ := F.le_opNorm _
    _ ≤ ‖F‖ * (L * M.meshSize) := mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ = (‖F‖ * L) * M.meshSize := by ring
    _ ≤ D * M.meshSize := mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)
        hL (add_nonneg (norm_nonneg _) zero_le_one)) hm₀
    _ ≤ δ := (le_div_iff₀' hD).mp (hm.trans (min_le_right _ _))
  have hpair (v : StokesVelocity Ω) : F v = stokesBoundaryFlux Ω B T v :=
    stokesPressureForm_one_eq_boundaryFlux Ω B T (stokesConstantPressure Ω)
      (memLp_const (1 : ℝ)).coeFn_toLp v
  refine ⟨⟨W, hW⟩, ?_, ?_⟩
  · change ‖W‖ ≤ ‖U‖ + L
    rw [show W = U - (U - W) by abel]
    exact (norm_sub_le U (U - W)).trans (add_le_add le_rfl he₁)
  · change δ ≤ stokesBoundaryFlux Ω B T W
    have h := (le_abs_self (F (U - W))).trans (by simpa only [Real.norm_eq_abs] using heflux)
    rw [map_sub, hpair U, hpair W] at h
    dsimp only [δ] at h ⊢
    linarith only [h]

set_option maxHeartbeats 6500000 in
-- The velocity interpolation compares the lifted Sobolev representatives.
/-- A fixed nontrivial outlet admits a conforming physical Q₁ test of
uniformly positive outward flux and uniformly bounded H¹ norm. The
threshold is the minimum of 1 and half the smooth test's outward flux
divided by $(‖F‖+1)(L+1)$, where $F$ is the constant-pressure row and $Lh$
bounds the H¹ interpolation error of that fixed test. -/
theorem stokesRectangleOutletSubintervalQ1_exists_uniform_fluxLift
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    ∃ ε > 0, ε ≤ 1 ∧ ∃ K ≥ 0, ∃ δ > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh R.cell I),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∃ w : stokesRectangleQ1MixedTestSpace M T[R] Γ,
        ‖w‖ ≤ K ∧ δ ≤ stokesBoundaryFlux R.cell B[R] T[R] (w : U[R]) := by
  let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
  have hΓ : MeasurableSet Γ :=
    (measurableSet_stokesRectangleOutletSubinterval R k upper a b).compl
  obtain ⟨u, f, hf, hcont, hzero, hflux⟩ :=
    exists_stokesRectangleOutletSubinterval_H2_fluxTest R k upper ha hab hb
  exact stokesQ1_exists_uniform_fluxLift_of_smoothField
    T[R] hΓ hρ u f hf hcont hzero hflux

private theorem outletRect_connected (R : PoissonRectangle) : IsConnected (R.cell : Set V) := by
  refine ⟨⟨R.center, ?_⟩, R.convex_cell.isPreconnected⟩
  rw [R.mem_cell_iff_coords]
  intro k
  fin_cases k <;>
    dsimp [PoissonRectangle.coordLower, PoissonRectangle.coordUpper, mem_Ioo] <;>
    constructor <;> linarith [R.width_pos, R.height_pos]

set_option maxHeartbeats 6500000 in
-- The uniform flux and the enclosed divergence lift act in the physical square-integrable spaces.
/-- On an axis-aligned rectangle with a fixed natural outlet interval,
projection-stabilized Q₁–Q₁ is uniformly B-stable in the full pressure
space on sufficiently fine aspect-bounded meshes fitted to the essential
frontier. The whole side is obtained by choosing the two tangential
endpoints of the rectangle. -/
theorem stokesRectangleOutletSubintervalQ1Q1_uniform_bStable
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    ∃ ε > 0, ε ≤ 1 ∧ ∃ γ > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      let X := stokesRectangleQ1MixedTestSpace M T[R] Γ
      let Q := stokesRectangleQ1PressureSpace M
      ∀ z : StokesDiscretePair R.cell X Q,
        γ * ‖z‖ ≤ ‖(stokesDiscreteMixedForm R.cell X Q -
          stokesRectanglePressureProjectionPenalty M X Q) z‖ := by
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
    R.isLipschitzDomain_cell hbounded (outletRect_connected R)
  have hdiv (p : stokesMeanZeroPressure R.cell) : ∃ v : stokesZeroBoundaryVelocity R.cell,
      ‖v‖ ≤ L * ‖p‖ ∧ ‖p‖ ^ 2 ≤ stokesPressureForm R.cell (p : StokesPressure R.cell) v := by
    refine ⟨G p, (G.le_opNorm p).trans (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg _)), ?_⟩
    change ‖p‖ ^ 2 ≤ ⟪(p : StokesPressure R.cell), stokesDivergence R.cell (G p)⟫_ℝ
    rw [show stokesDivergence R.cell (G p) = (p : StokesPressure R.cell) from
      congrArg Subtype.val (hG p)]
    exact (real_inner_self_eq_norm_sq (p : StokesPressure R.cell)).ge
  obtain ⟨γ, hγ, hB⟩ := exists_stokesRectangleQ1Projection_mixed_bStable_uniform_of_flux
    T[R] Γ R.regularOpen_cell hρ hL.le hr.le hball hK hδ hα hdiv hcoer
  exact ⟨ε, hε, hε₁, γ, hγ, fun M S ha hfit hm => hB M S ha (hflux M ha hfit hm)⟩

end
end ElmanSilvesterWathen.Chapter03
