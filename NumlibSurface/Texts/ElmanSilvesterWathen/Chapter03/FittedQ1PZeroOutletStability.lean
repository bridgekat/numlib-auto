/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1RectangularOutletFlux
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementNodeGeometry
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularCoarsePressureStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.StabilizedGalerkinForms

/-!
# Elman, Silvester and Wathen, Chapter 3: Full-pressure stability of mixed rectangular Q₁–P₀

The enclosed conservative transfer tests the mean-free macroelement constants. A Q₁ outlet velocity
supplies the missing global flux. The physical jump controls the fine pressure fluctuation. This
material accompanies Chapter 3 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 ContinuousLinearMap EuclideanSpace MeasureTheory Set
  SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "Q[" M "]" => LinearMap.range (stokesRectanglePZeroExpansion M)

section Pressure

variable {Ω : Opens V}

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "X₀" => stokesZeroBoundaryVelocity Ω

private theorem coarsePressure_bound_coefficient (C K F r : ℝ) :
    C * r + K * (r + F * (C * r)) = (C + K * (1 + F * C)) * r := by
  ring

private theorem finePressure_bound_coefficient (D F S p j : ℝ) :
    D * (p + F * (S * j)) + S * j = D * p + ((1 + D * F) * S) * j := by
  ring

private theorem pressure_bound_combine {D E p j : ℝ}
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hp : 0 ≤ p) (hj : 0 ≤ j) :
    D * p + E * j ≤ (p + j) * (D + E) := by
  nlinarith only [mul_nonneg hD hj, mul_nonneg hE hp]

set_option maxHeartbeats 11000000 in
-- The exact macroedge correction is tested in the enclosed velocity subtype.
/-- On a fitted four-cell macroelement mesh, the enclosed flux correction
and a bounded positive-flux outlet test yield uniform full P₀ pressure
control by the mixed divergence dual and the physical jump. -/
theorem exists_stokesRectangleIdeal_fullPressureControl_of_flux
    [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    {B : BoundaryData Ω} (T : B.TraceFamily) (Γ : Set V)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {ρ L K δ : ℝ} (hρ : 1 ≤ ρ) (hL : 0 ≤ L) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hdiv : ∀ q : stokesMeanZeroPressure Ω, ∃ u : X₀,
      ‖u‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : P) u) :
    ∃ β > 0, ∀ {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J] [Nonempty I]
      {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
      (A : StokesRectangleMacroelementPartition (J := J) M R)
      (G : StokesRectangleMacroelementGeometry A), StokesRectangleMacroelementConnectivity G →
      (∀ j, StokesRectangleMacroelementReference
        (id : Fin 4 → Fin 4) (fun a => a + 1) A j) →
      (∀ i, (M.cells i).aspect ≤ ρ) → M.meshSize ≤ 1 →
      (∃ w : stokesRectangleQ1MixedTestSpace M T Γ,
        ‖w‖ ≤ K ∧ δ ≤ stokesBoundaryFlux Ω B T (w : U)) →
      ∀ p : Q[M], β * ‖p‖ ≤
        ‖(stokesPressureForm Ω (p : P)).comp
          (stokesRectangleQ1MixedTestSpace M T Γ).subtypeL‖ +
        Real.sqrt (stokesRectangleMacroelementPressureForm A (1 / 4) p p) := by
  obtain ⟨C, hC, htest⟩ :=
    exists_stokesRectangle_coarseDivergenceTest_of_macroelement_nodes ρ L hρ hL
  obtain ⟨η, hη, hloc⟩ := exists_stokesRectangleMacroelement_reference_coercivity
    (id : Fin 4 → Fin 4) (fun i => i + 1) q1p0FourCellGraph_connected
  let κ := (1 / 4 : ℝ) * η
  have hκ : 0 < κ := mul_pos (by norm_num) hη
  let S₀ := (Real.sqrt κ)⁻¹
  have hS₀ : 0 ≤ S₀ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let F := stokesPressureForm Ω
  let c := stokesConstantPressure Ω
  let K₀ := ‖c‖ * (K / δ)
  have hK₀ : 0 ≤ K₀ := mul_nonneg (norm_nonneg _) (div_nonneg hK hδ.le)
  let D := C + K₀ * (1 + ‖F‖ * C)
  have hD : 0 < D := add_pos_of_pos_of_nonneg hC (mul_nonneg hK₀
    (add_nonneg zero_le_one (mul_nonneg (norm_nonneg _) hC.le)))
  let E := (1 + D * ‖F‖) * S₀
  have hE : 0 ≤ E :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg hD.le (norm_nonneg _))) hS₀
  have hDE : 0 < D + E := add_pos_of_pos_of_nonneg hD hE
  refine ⟨(D + E)⁻¹, inv_pos.mpr hDE, ?_⟩
  intro I J _ _ _ _ M R A G hc refs ha hh hflux p
  let X := stokesRectangleQ1MixedTestSpace M T Γ
  let hI := M.triangulation.interiorEdgesSubset_of_regularOpen hreg
  let Y := stokesRectangleQ1VelocityTestSpace M R hI
  let tr := M.triangulation.traceFamily hI
  have hcover : frontier (Ω : Set V) ⊆
      M.essentialSides (poissonRectangleDirichletSides M R) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      M.triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    rfl
  have hY : Y ≤ X := stokesRectangleQ1VelocityTestSpace_le_mixed M R hI hcover T Γ
  have hY₀ : Y ≤ X₀ := stokesRectangleQ1VelocityTestSpace_le_zeroBoundary M R hI hcover
  have hSides : M.essentialSides (poissonRectangleDirichletSides M R) ⊆
      frontier (Ω : Set V) := by
    refine poissonRectangleEssentialSides_subset_frontier M R
      (poissonRectangleDirichletSides M R) ?_
    intro e he
    simpa only [poissonRectangleDirichletSides, Finset.mem_filter, Finset.mem_univ, true_and]
      using he
  let r := stokesRectangleMacroelementProjection A (p : P)
  let z := stokesPressureMeanZeroProjection Ω r
  let Qc := stokesRectangleMacroelementPressureSpace A
  have hr : r ∈ Qc := Qc.starProjection_apply_mem _
  have hz : z ∈ Qc := by
    change r - (⟪c, r⟫_ℝ / ⟪c, c⟫_ℝ) • c ∈ Qc
    exact Qc.sub_mem hr (Qc.smul_mem _ (stokesRectangleMacroelementPressureSpace_one A))
  let q : stokesRectanglePZeroMeanZero M :=
    ⟨z, stokesRectangleMacroelementPressureSpace_le A hz, stokesPressureMeanZeroProjection_mem Ω r⟩
  have hqfix : stokesRectangleMacroelementGaugedProjection A q = q := by
    apply Subtype.ext
    change Qc.starProjection z = z
    exact Qc.starProjection_eq_self_iff.mpr hz
  have hsmooth (u : X₀) (hu : u ∈ stokesSmoothZeroBoundaryVelocities Ω) :
      ∃ f : Fin 2 → V → ℝ, (∀ a, ContDiff ℝ 1 (f a)) ∧
        (∀ a, fn ((u : U) a) =ᵐ[volume.restrict (Ω : Set V)] f a) ∧
        ∀ a e, e ∈ poissonRectangleDirichletSides M R →
          EqOn (f a) 0 ((M.cells e.1).edge e.2) := by
    obtain ⟨f, hf, hrep, hzero⟩ := stokesSmoothZeroBoundaryVelocities_hasRepresentative Ω u hu
    exact ⟨f, hf, hrep, fun a e he x hx => hzero a (hSides (mem_iUnion₂.mpr ⟨e, he, hx⟩))⟩
  obtain ⟨v, hvN, hvP⟩ := htest A (stokesRectangleMacroelementNodes_of_connectivity G hc)
    refs ha hh X₀ Y tr (fun _ hv => hv) (stokesSmoothZeroBoundaryVelocities Ω)
    (dense_stokesSmoothZeroBoundaryVelocities Ω) hsmooth hdiv q
  rw [hqfix] at hvN hvP
  let vv : X := Submodule.inclusion hY v
  let Fr := (F r).comp X.subtypeL
  have hv0 := (mem_stokesMeanZeroPressure Ω _).mp
    (stokesDivergence_mem_meanZero_of_zeroBoundary ⟨(v : U), hY₀ v.property⟩)
  have hvz : F z (v : U) = F r v := stokesPressureForm_meanZeroProjection_eq Ω r hv0
  have hzle : ‖z‖ ≤ C * ‖Fr‖ := by
    by_cases hz0 : z = 0
    · rw [hz0, norm_zero]
      exact mul_nonneg hC.le (norm_nonneg _)
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have ht : ‖z‖ ^ 2 ≤ Fr vv := by
      change ‖z‖ ^ 2 ≤ F z (v : U) at hvP
      exact hvP.trans_eq hvz
    have hvN' : ‖vv‖ ≤ C * ‖z‖ := hvN
    have h : ‖z‖ ^ 2 ≤ ‖Fr‖ * (C * ‖z‖) :=
      ht.trans ((le_abs_self _).trans ((Fr.le_opNorm vv).trans
        (mul_le_mul_of_nonneg_left hvN' (norm_nonneg _))))
    apply le_of_mul_le_mul_right _ hzpos
    calc
      ‖z‖ * ‖z‖ = ‖z‖ ^ 2 := (pow_two _).symm
      _ ≤ ‖Fr‖ * (C * ‖z‖) := h
      _ = (C * ‖Fr‖) * ‖z‖ :=
        (mul_assoc ‖Fr‖ C ‖z‖).symm.trans (congrArg (· * ‖z‖) (mul_comm ‖Fr‖ C))
  obtain ⟨w, hwN, hwF⟩ := hflux
  have hrle : ‖r‖ ≤ D * ‖Fr‖ := calc
    _ ≤ ‖z‖ + K₀ * (‖Fr‖ + ‖F‖ * ‖z‖) :=
      stokesPressure_norm_le_meanFree_add_flux T hδ w hwN hwF r
    _ ≤ C * ‖Fr‖ + K₀ * (‖Fr‖ + ‖F‖ * (C * ‖Fr‖)) :=
      add_le_add hzle (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hzle (norm_nonneg _))) hK₀)
    _ = _ := coarsePressure_bound_coefficient C K₀ ‖F‖ ‖Fr‖
  let Jp := stokesRectangleMacroelementPressureForm A (1 / 4) p p
  have hJ : κ * ‖(p : P) - r‖ ^ 2 ≤ Jp := by
    apply stokesRectangleMacroelementPressureForm_controls_fluctuation A (by norm_num)
    · intro j
      exact hloc A j (refs j)
    · exact p.property
  have hfl : ‖(p : P) - r‖ ≤ S₀ * Real.sqrt Jp := by
    have h := Real.sqrt_le_sqrt hJ
    rw [Real.sqrt_mul hκ.le, Real.sqrt_sq (norm_nonneg _)] at h
    simpa only [S₀, div_eq_inv_mul] using (le_div_iff₀' (Real.sqrt_pos.mpr hκ)).mpr h
  let Fp := (F (p : P)).comp X.subtypeL
  have hFr : ‖Fr‖ ≤ ‖Fp‖ + ‖F‖ * ‖(p : P) - r‖ := by
    apply opNorm_le_bound _ (by positivity)
    intro v'
    change ‖F r (v' : U)‖ ≤ _
    have hpair : F r (v' : U) = F (p : P) v' - F ((p : P) - r) v' := by
      rw [← sub_apply, ← map_sub, sub_sub_cancel]
    rw [hpair, add_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (Fp.le_opNorm v') (F.le_opNorm₂ ((p : P) - r) (v' : U)))
  have hpn : ‖p‖ ≤ D * ‖Fp‖ + E * Real.sqrt Jp := calc
    _ = ‖r + ((p : P) - r)‖ := congrArg norm (add_sub_cancel r (p : P)).symm
    _ ≤ ‖r‖ + ‖(p : P) - r‖ := norm_add_le _ _
    _ ≤ D * (‖Fp‖ + ‖F‖ * (S₀ * Real.sqrt Jp)) + S₀ * Real.sqrt Jp :=
      add_le_add (hrle.trans (mul_le_mul_of_nonneg_left (hFr.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hfl (norm_nonneg _)))) hD.le)) hfl
    _ = _ := finePressure_bound_coefficient D ‖F‖ S₀ ‖Fp‖ (Real.sqrt Jp)
  change (D + E)⁻¹ * ‖p‖ ≤ ‖Fp‖ + Real.sqrt Jp
  rw [inv_mul_eq_div, div_le_iff₀ hDE]
  exact hpn.trans (pressure_bound_combine hD.le hE (norm_nonneg Fp) (Real.sqrt_nonneg Jp))

set_option maxHeartbeats 5200000 in
-- The ideal pressure bilinear map is transported through the mixed Sobolev inclusion.
/-- The ideal jump and the two physical mixed rows give the stabilized operator. -/
theorem stokesRectangleIdeal_stabilizedMixedForm_eq {I J : Type*} [Fintype I] [Fintype J]
    {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
    (A : StokesRectangleMacroelementPartition (J := J) M R)
    (X : Submodule ℝ U) (Q : Submodule ℝ P) (z : StokesDiscretePair Ω X Q) :
    let a := (stokesVelocityForm Ω).bilinearComp X.subtypeL X.subtypeL
    let b := (stokesPressureForm Ω).bilinearComp Q.subtypeL X.subtypeL
    let c := (stokesRectangleMacroelementPressureForm A (1 / 4)).bilinearComp Q.subtypeL Q.subtypeL
    let e := (WithLp.prodContinuousLinearEquiv 1 ℝ X Q).toContinuousLinearMap
    (NonlinearGalerkin.stabilizedMixedForm a b c).bilinearComp e e z =
      (stokesDiscreteMixedForm Ω X Q - scaledIdealNavierStokesPressurePenalty Ω X Q A) z := by
  intro a b c e
  apply ContinuousLinearMap.ext
  intro w
  change NonlinearGalerkin.stabilizedMixedForm a b c (z.fst, z.snd) (w.fst, w.snd) =
    stokesDiscreteMixedForm Ω X Q z w - scaledIdealNavierStokesPressurePenalty Ω X Q A z w
  rw [NonlinearGalerkin.stabilizedMixedForm_apply, stokesDiscreteMixedForm_apply,
    stokesMixedForms_apply]
  change a z.fst w.fst - b z.snd w.fst - b w.snd z.fst - c z.snd w.snd =
    a z.fst w.fst - b w.snd z.fst - b z.snd w.fst - c z.snd w.snd
  ring

end Pressure

section Rectangle

local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R

local instance rectQ1PZeroOutletMeasureFinite (R : PoissonRectangle) :
    IsFiniteMeasure (volume.restrict (R.cell : Set V)) :=
  (B[R]).isFiniteMeasure_volume_restrict

private theorem rectQ1PZero_cell_connected (R : PoissonRectangle) :
    IsConnected (R.cell : Set V) := by
  refine ⟨⟨R.center, ?_⟩, R.convex_cell.isPreconnected⟩
  rw [R.mem_cell_iff_coords]
  intro k
  fin_cases k <;> dsimp [PoissonRectangle.coordLower, PoissonRectangle.coordUpper, mem_Ioo] <;>
    constructor <;> linarith [R.width_pos, R.height_pos]

set_option maxHeartbeats 10000000 in
-- One uniform flux lift supplies the missing constant-pressure test.
/-- The full pressure is controlled by the mixed weak divergence and four-cell
jump on fine, fitted meshes with a fixed rectangular outlet subinterval. -/
theorem stokesRectangleOutletSubintervalQ1PZero_uniform_pressureControl
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    ∃ ε > 0, ε ≤ 1 ∧ ∃ β > 0,
      ∀ {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J] [Nonempty I]
      {M : PoissonRectangleQ1Mesh R.cell I} {S : PoissonRectangleSideRefinement M}
      (A : StokesRectangleMacroelementPartition (J := J) M S)
      (G : StokesRectangleMacroelementGeometry A), StokesRectangleMacroelementConnectivity G →
      (∀ j, StokesRectangleMacroelementReference
        (id : Fin 4 → Fin 4) (fun i => i + 1) A j) →
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      let X := stokesRectangleQ1MixedTestSpace M T[R] Γ
      ∀ p : Q[M], β * ‖p‖ ≤
        ‖(stokesPressureForm R.cell (p : StokesPressure R.cell)).comp X.subtypeL‖ +
          Real.sqrt (stokesRectangleMacroelementPressureForm A (1 / 4) p p) := by
  let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
  obtain ⟨ε, hε, hε₁, K, hK, δ, hδ, hflux⟩ :=
    stokesRectangleOutletSubintervalQ1_exists_uniform_fluxLift R k upper ha hab hb hρ
  obtain ⟨L, hL, H, hHnorm, hH⟩ := exists_stokesDivergenceRightInverse_lipschitzDomain
    R.isLipschitzDomain_cell (B[R]).isBounded (rectQ1PZero_cell_connected R)
  have hdiv (p : stokesMeanZeroPressure R.cell) : ∃ v : stokesZeroBoundaryVelocity R.cell,
      ‖v‖ ≤ L * ‖p‖ ∧ ‖p‖ ^ 2 ≤ stokesPressureForm R.cell (p : StokesPressure R.cell) v := by
    refine ⟨H p, (H.le_opNorm p).trans (mul_le_mul_of_nonneg_right hHnorm (norm_nonneg _)), ?_⟩
    change ‖p‖ ^ 2 ≤ ⟪(p : StokesPressure R.cell), stokesDivergence R.cell (H p)⟫_ℝ
    rw [show stokesDivergence R.cell (H p) = (p : StokesPressure R.cell) from
      congrArg Subtype.val (hH p)]
    exact (real_inner_self_eq_norm_sq (p : StokesPressure R.cell)).ge
  obtain ⟨β, hβ, hp⟩ := exists_stokesRectangleIdeal_fullPressureControl_of_flux
    T[R] Γ R.regularOpen_cell hρ hL.le hK hδ hdiv
  refine ⟨ε, hε, hε₁, β, hβ, ?_⟩
  intro I J _ _ _ _ M S A G hc refs hshape hfit hm X p
  exact hp A G hc refs hshape (hm.trans hε₁) (hflux M hshape hfit hm) p

set_option maxHeartbeats 10000000 in
-- The fine pressure control supplies the mixed form on the two physical subspaces.
/-- The physical ideally stabilized Q₁–P₀ form with coefficient 1/4 is
uniformly B-stable for a fixed rectangular outlet on sufficiently fine
essential-fitted meshes with admissible four-cell macroelements. -/
theorem stokesRectangleOutletSubintervalQ1PZero_uniform_bStable
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    ∃ ε > 0, ε ≤ 1 ∧ ∃ γ > 0,
      ∀ {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J] [Nonempty I]
      {M : PoissonRectangleQ1Mesh R.cell I} {S : PoissonRectangleSideRefinement M}
      (A : StokesRectangleMacroelementPartition (J := J) M S)
      (G : StokesRectangleMacroelementGeometry A), StokesRectangleMacroelementConnectivity G →
      (∀ j, StokesRectangleMacroelementReference
        (id : Fin 4 → Fin 4) (fun i => i + 1) A j) →
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      let X := stokesRectangleQ1MixedTestSpace M T[R] Γ
      ∀ z : StokesDiscretePair R.cell X Q[M],
        γ * ‖z‖ ≤ ‖(stokesDiscreteMixedForm R.cell X Q[M] -
          scaledIdealNavierStokesPressurePenalty R.cell X Q[M] A) z‖ := by
  let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
  have hpos : 0 < (B[R]).σ Γ :=
    (stokesRectangleOutlet_compl_measure_pos R k upper).trans_le
      (measure_mono (compl_subset_compl.mpr inter_subset_left))
  obtain ⟨α, hα, hcoer⟩ := stokesRectangleEnclosure_mixedVelocity_coercive R hpos.ne'
  obtain ⟨ε, hε, hε₁, β, hβ, hp⟩ :=
    stokesRectangleOutletSubintervalQ1PZero_uniform_pressureControl R k upper ha hab hb hρ
  obtain ⟨γ, hγ, hstab⟩ := NonlinearGalerkin.exists_mixed_bStable_of_pressure_control
    hα hβ (norm_nonneg (stokesVelocityForm R.cell))
  refine ⟨ε, hε, hε₁, γ, hγ, ?_⟩
  intro I J _ _ _ _ M S A G hc refs hshape hfit hm X z
  let Q := Q[M]
  let Vform := (stokesVelocityForm R.cell).bilinearComp X.subtypeL X.subtypeL
  let Pform := (stokesPressureForm R.cell).bilinearComp Q.subtypeL X.subtypeL
  let C := stokesRectangleMacroelementPressureForm A (1 / 4)
  let Jform := C.bilinearComp Q.subtypeL Q.subtypeL
  have hV : ‖Vform‖ ≤ ‖stokesVelocityForm R.cell‖ := by
    apply opNorm_le_bound _ (norm_nonneg _)
    intro u
    apply opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro v
    exact (stokesVelocityForm R.cell).le_opNorm₂ (u : StokesVelocity R.cell)
      (v : StokesVelocity R.cell)
  have hJ (p : Q) : 0 ≤ Jform p p := by
    change 0 ≤ stokesRectangleMacroelementPressureForm A (1 / 4) p p
    rw [stokesRectangleMacroelementPressureForm_apply]
    exact stokesRectangleMacroelementJump_nonneg A (by norm_num) _
  have hα' (u : X) : α * ‖u‖ ^ 2 ≤ Vform u u := hcoer ⟨u, u.property.2⟩
  have hp' (p : Q) : β * ‖p‖ ≤ ‖Pform p‖ + Real.sqrt (Jform p p) :=
    hp A G hc refs hshape hfit hm p
  have hz := hstab Vform Pform Jform hV hα' hJ hp' z
  exact stokesRectangleIdeal_stabilizedMixedForm_eq A X Q z ▸ hz

end Rectangle
end
end ElmanSilvesterWathen.Chapter03
