/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Separation.Connected
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularFortinTransfer

/-! # Continuous affine pressure enriched by constants on each triangle -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V} [IsFiniteMeasure (volume.restrict (D : Set V))]

/-- The hybrid triangular pressure space of Figure 3.19, with the enclosed
mean-zero gauge imposed on the physical sum of the two pressure fields. -/
def stokesTriangleHybridMeanZero (T : Triangulation D) : Submodule ℝ (StokesPressure D) :=
  (stokesTriangleP1Pressure T ⊔ stokesTriangleMacroPressure T id) ⊓ stokesMeanZeroPressure D

set_option maxHeartbeats 1800000 in
-- Continuous representatives identify the physical pressure functions on cell closures.
/-- The two physical pressure spaces in Figure 3.19 share only constants
on a connected triangulated enclosure. -/
theorem stokesTriangleP1_cellConstant_eq_constant (T : Triangulation D)
    (hD : IsConnected (D : Set V)) {p : StokesPressure D}
    (hp₁ : p ∈ stokesTriangleP1Pressure T) (hp₀ : p ∈ stokesTriangleMacroPressure T id) :
    ∃ t : ℝ, p = t • stokesConstantPressure D := by
  obtain ⟨u, hu, hup⟩ := hp₁
  let v : T.polySpace 2 1 := ⟨u, hu⟩
  let f := T.polySpaceRep 2 v
  have hf : ContinuousOn f (closure (D : Set V)) := T.continuousOn_polySpaceRep 2 v
  have hrep : (p : V → ℝ) =ᵐ[volume.restrict (D : Set V)] f := by
    have he : weakDeriv (v : SobolevEuclidean 2 1 2 D) 0 = p := hup
    rw [← he]
    exact T.fn_ae_eq_polySpaceRep 2 v
  obtain ⟨c, hc⟩ := hp₀
  have hcell (i : T.elems) : EqOn f (fun _ => c i) (T.closedK i) := by
    rw [← T.closure_K i]
    apply (hf.mono (closure_mono (T.K_subset i))).eqOn_closure_of_ae_eq (μ := volume)
      (T.isOpen_K i) continuousOn_const
    exact (hrep.filter_mono (ae_mono (Measure.restrict_mono (T.K_subset i) le_rfl))).symm.trans
      (hc ▸ stokesTriangleMacroExpansion_ae T id c i)
  have hsub : f '' (D : Set V) ⊆ range c := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (T.subset_iUnion_closedK hx)
    exact ⟨i, (hcell i hi).symm⟩
  have hfin : (f '' (D : Set V)).Finite := (finite_range c).subset hsub
  have hconn : IsPreconnected (f '' (D : Set V)) :=
    hD.isPreconnected.image f (hf.mono subset_closure)
  have hsingle : (f '' (D : Set V)).Subsingleton := by
    by_contra h
    exact (hconn.infinite_of_nontrivial (not_subsingleton_iff.mp h)) hfin
  obtain ⟨x₀, hx₀⟩ := hD.nonempty
  refine ⟨f x₀, Lp.ext ?_⟩
  have hone : (stokesConstantPressure D : V → ℝ)
      =ᵐ[volume.restrict (D : Set V)] fun _ => 1 :=
    (memLp_const (μ := volume.restrict (D : Set V)) (p := 2) (1 : ℝ)).coeFn_toLp
  filter_upwards [hrep, ae_restrict_mem D.isOpen.measurableSet, hone,
    Lp.coeFn_smul (f x₀) (stokesConstantPressure D)] with x hx hxD h₁ hs
  rw [hx, hs, Pi.smul_apply, smul_eq_mul, h₁, mul_one]
  exact hsingle ⟨x, hxD, rfl⟩ ⟨x₀, hx₀, rfl⟩

/-- The volume constant is a physical continuous affine pressure. -/
theorem stokesConstantPressure_mem_triangleP1 (T : Triangulation D) :
    stokesConstantPressure D ∈ stokesTriangleP1Pressure T := by
  obtain ⟨u, hu⟩ := SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 1) (p := 2)
    T.isBounded (contDiff_const (c := (1 : ℝ)) (E := V))
  have hp : u ∈ T.polySpace 2 1 := by
    refine ⟨fun _ => 1, continuousOn_const, fun _ => ?_, hu⟩
    exact ⟨1, by simp, fun _ _ => by simp⟩
  refine ⟨u, hp, Lp.ext ?_⟩
  change (fn u : V → ℝ) =ᵐ[volume.restrict (D : Set V)] stokesConstantPressure D
  exact hu.trans ((memLp_const (μ := volume.restrict (D : Set V))
    (p := 2) (1 : ℝ)).coeFn_toLp).symm

omit [IsFiniteMeasure (volume.restrict (D : Set V))] in
private theorem macroPressure_le_cellConstants (T : Triangulation D) {A : Type*}
    (owner : T.elems → A) : stokesTriangleMacroPressure T owner ≤
      stokesTriangleMacroPressure T id := by
  rintro _ ⟨c, rfl⟩
  refine ⟨c ∘ owner, ?_⟩
  simp only [stokesTriangleMacroExpansion, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, Function.comp_apply, id_eq]

set_option maxHeartbeats 850000 in
-- The pressure and its residual act on the same velocity subspace.
omit [IsFiniteMeasure (volume.restrict (D : Set V))] in
private theorem pressure_norm_le_of_fluctuation
    (X : Submodule ℝ (StokesVelocity D)) (p q : StokesPressure D)
    {S C : ℝ} (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hr : ‖p - q‖ ≤ S * ‖(stokesPressureForm D p).comp X.subtypeL‖)
    (w : X) (hw : ‖w‖ ≤ C * ‖q‖) (hpair : stokesPressureForm D q w = ‖q‖ ^ 2) :
    ‖p‖ ≤ (S + C * (1 + ‖stokesPressureForm D‖ * S)) *
      ‖(stokesPressureForm D p).comp X.subtypeL‖ := by
  let F := (stokesPressureForm D p).comp X.subtypeL
  let r := p - q
  let B := ‖stokesPressureForm D‖
  have he : r + q = p := sub_add_cancel _ _
  have hq : ‖q‖ ≤ C * (1 + B * S) * ‖F‖ := by
    by_cases hz : ‖q‖ = 0
    · rw [hz]
      positivity
    have hpos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hsub : stokesPressureForm D q w = F w - stokesPressureForm D r w := by
      rw [eq_sub_iff_add_eq', ← add_apply, ← map_add, he]
      rfl
    have hy : ‖q‖ ^ 2 ≤ (‖F‖ + B * ‖r‖) * ‖w‖ := calc
      _ = F w - stokesPressureForm D r w := hpair.symm.trans hsub
      _ ≤ ‖F‖ * ‖w‖ + B * ‖r‖ * ‖w‖ :=
        add_le_add ((le_abs_self _).trans (F.le_opNorm w))
          ((neg_le_abs _).trans ((stokesPressureForm D).le_opNorm₂ r w.val))
      _ = _ := by ring
    have htest : ‖q‖ ^ 2 ≤ (‖F‖ + B * (S * ‖F‖)) * (C * ‖q‖) :=
      hy.trans (mul_le_mul (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hr (show 0 ≤ B from norm_nonneg _)))
        hw (norm_nonneg _) (by positivity))
    apply le_of_mul_le_mul_right _ hpos
    rw [← pow_two]
    exact htest.trans_eq (by ring)
  calc
    ‖p‖ = ‖r + q‖ := congrArg norm he.symm
    _ ≤ ‖r‖ + ‖q‖ := norm_add_le _ _
    _ ≤ S * ‖F‖ + C * (1 + B * S) * ‖F‖ := add_le_add hr hq
    _ = _ := by ring

set_option maxHeartbeats 3500000 in
-- The coarse and hybrid pressure are distinct finite-dimensional subspaces of the volume space.
/-- **Section 3.3.3** of [elman2014finite]. The quadratic velocity pair
with the hybrid affine and cell-constant pressure is uniformly stable on
angle-regular enclosed meshes with the local tangential macroelement cover.
Each cell-constant component is tested by the exact physical coarse lift.
The cover qualifies the stability assertion on printed p. 152. A boundary
leaf has an additional mode, as witnessed by
`ElmanSilvesterWathen.Chapter03.stokesNonagonHybrid_no_infSup`. -/
theorem stokesTriangleP2Hybrid_uniformInfSup_lipschitz
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ ρ σ : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) (hρ : 0 < ρ) (hσ : 0 < σ)
    (N K : ℕ) (hN : 0 < N) (hK : 0 < K) :
    ∃ β > 0, ∀ (T : Triangulation D) (hfront : T.FrontierSubsetEdges)
      {A E : Type*} [Finite A] [Fintype E] (G : StokesTriangleMacroelementCover T A E),
      (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) →
      (∀ e, let s := G.side e
        ‖s.tangent‖ * ‖(T.linearPart s.left).symm.toContinuousLinearMap‖ ≤ ρ ∧
          ‖s.tangent‖ * ‖(T.linearPart s.right).symm.toContinuousLinearMap‖ ≤ ρ) →
      (∀ i j, stokesTriangleTwiceArea T i ≤ σ * (G.side (G.row (i, j))).weight) →
      (∀ i, (G.incidentRows i).card ≤ N) →
      (∀ e, (G.assignedVertices e).card ≤ K) →
      ∀ p : stokesTriangleHybridMeanZero T, β * ‖p‖ ≤
        ‖(stokesPressureForm D p.val).comp (stokesTriangleP2Velocity T hfront).subtypeL‖ := by
  obtain ⟨C, hC, hcoarse⟩ := stokesTriangle_coarseDivergenceTest_lipschitz hD hb hc hθ hθ'
  obtain ⟨R, hR, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hR.le hball
  let S := Real.sqrt ((54 * σ * K) * (N * (512 * ρ ^ 2) / α))
  let L := S + C * (1 + ‖stokesPressureForm D‖ * S)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨L⁻¹, inv_pos.mpr hL, ?_⟩
  intro T hfront A E _ _ G hangle hshape harea hcount hassign p
  let X := stokesTriangleP2Velocity T hfront
  let P₀ := stokesTriangleMacroPressure T id
  let Pm := stokesTriangleMacroPressure T G.owner
  let F := (stokesPressureForm D p.val).comp X.subtypeL
  let q : P₀ := ⟨P₀.starProjection p.val, P₀.starProjection_apply_mem p.val⟩
  obtain ⟨p₁, hp₁, p₀, hp₀, hsplit⟩ := Submodule.mem_sup.mp p.property.1
  obtain ⟨z, hz, hz'⟩ := hp₁
  let f : T.polySpace 2 1 := ⟨z, hz⟩
  have hval : p.val = weakDeriv (f : SobolevEuclidean 2 1 2 D) 0 + p₀ := by
    rw [hsplit.symm]
    exact congrArg (· + p₀) hz'.symm
  have hf : weakDeriv (f : SobolevEuclidean 2 1 2 D) 0 = p₁ := hz'
  have hlocal (e : E) :
      let v := ((G.side e).normalizedTest hfront).val
      stokesPressureForm D (weakDeriv (f : SobolevEuclidean 2 1 2 D) 0) v =
        stokesPressureForm D p.val v := by
    intro v
    rw [hval, map_add, add_apply,
      (G.side e).normalizedTest_cellConstant_pairing_zero hfront ⟨p₀, hp₀⟩, add_zero]
  have hbound : ‖p₁ - Pm.starProjection p₁‖ ≤ S * ‖F‖ := by
    have h := G.fluctuation_le_dual_of_agree hfront f p.val hlocal hρ.le hσ.le hα
      hshape harea N K hcount hassign (fun v =>
        hcoer v.val (stokesTriangleP2Velocity_le_zeroBoundary T hfront v.property))
    simpa only [hf] using h
  have hclosest : ‖p₁ - P₀.starProjection p₁‖ ≤ ‖p₁ - Pm.starProjection p₁‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, P₀.dist_starProjection_eq_infDist,
      Pm.dist_starProjection_eq_infDist]
    exact Metric.infDist_le_infDist_of_subset
      (macroPressure_le_cellConstants T G.owner) ⟨0, Pm.zero_mem⟩
  have hpval : p.val = p₁ + p₀ := hsplit.symm
  have hr : ‖p.val - q.val‖ ≤ S * ‖F‖ := by
    change ‖p.val - P₀.starProjection p.val‖ ≤ _
    rw [hpval, map_add, P₀.starProjection_eq_self_iff.mpr hp₀, add_sub_add_right_eq_sub]
    exact hclosest.trans hbound
  obtain ⟨v, hv, hpair⟩ := hcoarse T hfront hangle id q
    (stokesTriangleMacroPressure_project_meanZero T id ⟨p.val, p.property.2⟩)
  have hnorm := pressure_norm_le_of_fluctuation X p.val q.val hS hC.le hr v hv hpair
  change L⁻¹ * ‖p.val‖ ≤ ‖F‖
  rw [inv_mul_eq_div, div_le_iff₀ hL, mul_comm]
  exact hnorm

set_option maxHeartbeats 2500000 in
-- The physical sum has one pressure gauge while the separate representations each have one.
/-- **Footnote 7 of Section 3.3.3** of [elman2014finite]. Where the hybrid
pair is stable in the physical mean-zero gauge and both fields are stored
separately, the pressure transpose kernel consists of the independent
constant modes of the two fields. -/
theorem stokesTriangleHybrid_annihilator_iff (T : Triangulation D)
    (hfront : T.FrontierSubsetEdges) (hD : IsConnected (D : Set V))
    {β : ℝ} (hβ : 0 < β)
    (hstab : ∀ p : stokesTriangleHybridMeanZero T,
      β * ‖p‖ ≤ ‖(stokesPressureForm D p.val).comp (stokesTriangleP2Velocity T hfront).subtypeL‖)
    (p₁ : stokesTriangleP1Pressure T) (p₀ : stokesTriangleMacroPressure T id) :
    (∀ v : stokesTriangleP2Velocity T hfront, stokesPressureForm D (p₁.val + p₀.val) v.val = 0) ↔
      ∃ a b : ℝ, p₁.val = a • stokesConstantPressure D ∧ p₀.val = b • stokesConstantPressure D := by
  let X := stokesTriangleP2Velocity T hfront
  let Q := stokesTriangleP1Pressure T ⊔ stokesTriangleMacroPressure T id
  let p : StokesPressure D := p₁.val + p₀.val
  let one := stokesConstantPressure D
  have hflux (v : X) : (∫ x in (D : Set V), stokesDivergence D v.val x) = 0 :=
    (mem_stokesMeanZeroPressure D _).mp
      (stokesDivergence_mem_meanZero_of_zeroBoundary
        ⟨v.val, stokesTriangleP2Velocity_le_zeroBoundary T hfront v.property⟩)
  have hone (v : X) : stokesPressureForm D one v.val = 0 :=
    (stokesConstantPressure_inner D (stokesDivergence D v.val)).trans (hflux v)
  constructor
  · intro h
    let a := (∫ x in (D : Set V), p x) / (volume (D : Set V)).toReal
    have hg : stokesPressureMeanZeroProjection D p = p - a • one :=
      stokesPressureMeanZeroProjection_eq_sub_average D p
    have hp : p ∈ Q := Submodule.add_mem_sup p₁.property p₀.property
    have hmem : one ∈ stokesTriangleMacroPressure T id :=
      stokesConstantPressure_mem_triangleMacroPressure T id
    have hQ : stokesPressureMeanZeroProjection D p ∈ Q := by
      rw [hg]
      exact Q.sub_mem hp (Q.smul_mem a (Submodule.mem_sup_right hmem))
    let q : stokesTriangleHybridMeanZero T :=
      ⟨stokesPressureMeanZeroProjection D p, hQ, stokesPressureMeanZeroProjection_mem D p⟩
    have hF : (stokesPressureForm D q.val).comp X.subtypeL = 0 := by
      ext v
      exact (stokesPressureForm_meanZeroProjection_eq D p (hflux v)).trans (h v)
    have hq := hstab q
    change β * ‖q‖ ≤ ‖(stokesPressureForm D q.val).comp X.subtypeL‖ at hq
    rw [hF, norm_zero] at hq
    have hz := norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hq hβ) (norm_nonneg _))
    have hr : stokesPressureMeanZeroProjection D p = 0 := congrArg Subtype.val hz
    have htotal : p = a • one := sub_eq_zero.mp (hg.symm.trans hr)
    have h₁ : p₁.val ∈ stokesTriangleMacroPressure T id := by
      have hp' : p ∈ stokesTriangleMacroPressure T id := htotal ▸
        (stokesTriangleMacroPressure T id).smul_mem a hmem
      simpa only [p, add_sub_cancel_right] using
        (stokesTriangleMacroPressure T id).sub_mem hp' p₀.property
    obtain ⟨b, hb⟩ := stokesTriangleP1_cellConstant_eq_constant T hD p₁.property h₁
    refine ⟨b, a - b, hb, ?_⟩
    have he : p₀.val = p - p₁.val := by dsimp only [p]; abel
    rw [he, htotal, hb, sub_smul]
  · rintro ⟨a, b, h₁, h₀⟩ v
    rw [h₁, h₀, map_add, add_apply, map_smul, map_smul, smul_apply, smul_apply, hone,
      smul_zero, smul_zero, add_zero]

set_option maxHeartbeats 1100000 in
-- Elaborate the linearity of the physical pressure sum in the two subspaces.
/-- The pressure transpose acting on the separately stored continuous affine
and discontinuous constant pressure fields. -/
def stokesTriangleHybridPressureRows (T : Triangulation D) (hfront : T.FrontierSubsetEdges) :
    (stokesTriangleP1Pressure T × stokesTriangleMacroPressure T id) →ₗ[ℝ]
      (stokesTriangleP2Velocity T hfront →L[ℝ] ℝ) where
  toFun p := (stokesPressureForm D (p.1.val + p.2.val)).comp
    (stokesTriangleP2Velocity T hfront).subtypeL
  map_add' p q := by
    ext v
    change stokesPressureForm D ((p.1.val + q.1.val) + (p.2.val + q.2.val)) v.val =
      stokesPressureForm D (p.1.val + p.2.val) v.val +
        stokesPressureForm D (q.1.val + q.2.val) v.val
    rw [add_add_add_comm, map_add, add_apply]
  map_smul' a p := by
    ext v
    change stokesPressureForm D (a • p.1.val + a • p.2.val) v.val =
      a • stokesPressureForm D (p.1.val + p.2.val) v.val
    rw [← smul_add, map_smul, smul_apply]

set_option maxHeartbeats 1800000 in
-- Coefficients of the two volume constants belong to distinct pressure subspaces.
/-- **Footnote 7 of Section 3.3.3** of [elman2014finite]. In the separate
pressure representation the enclosed divergence transpose has a
two-dimensional kernel whenever the physical mean-zero pair is stable. -/
theorem stokesTriangleHybridPressureRows_ker_finrank (T : Triangulation D)
    (hfront : T.FrontierSubsetEdges) (hD : IsConnected (D : Set V))
    {β : ℝ} (hβ : 0 < β)
    (hstab : ∀ p : stokesTriangleHybridMeanZero T,
      β * ‖p‖ ≤ ‖(stokesPressureForm D p.val).comp (stokesTriangleP2Velocity T hfront).subtypeL‖) :
    Module.finrank ℝ (LinearMap.ker (stokesTriangleHybridPressureRows T hfront)) = 2 := by
  let one := stokesConstantPressure D
  let c₁ : stokesTriangleP1Pressure T := ⟨one, stokesConstantPressure_mem_triangleP1 T⟩
  let c₀ : stokesTriangleMacroPressure T id :=
    ⟨one, stokesConstantPressure_mem_triangleMacroPressure T id⟩
  have hne : one ≠ 0 := by
    intro h
    have he : (one : V → ℝ) =ᵐ[volume.restrict (D : Set V)] fun _ => 1 :=
      (memLp_const (μ := volume.restrict (D : Set V)) (p := 2) (1 : ℝ)).coeFn_toLp
    have hI : (0 : ℝ) < ∫ x in (D : Set V), one x := by
      rw [integral_congr_ae he, integral_const, smul_eq_mul, mul_one,
        measureReal_restrict_apply_univ]
      exact ENNReal.toReal_pos (D.isOpen.measure_pos volume hD.nonempty).ne'
        T.isBounded.measure_lt_top.ne
    rw [← stokesConstantPressure_inner] at hI
    simp only [h, inner_zero_right, lt_self_iff_false] at hI
  have hc₁ : c₁ ≠ 0 := fun h => hne (congrArg Subtype.val h)
  have hc₀ : c₀ ≠ 0 := fun h => hne (congrArg Subtype.val h)
  have hk : LinearMap.ker (stokesTriangleHybridPressureRows T hfront) =
      (ℝ ∙ c₁).prod (ℝ ∙ c₀) := by
    ext p
    rw [LinearMap.mem_ker, ContinuousLinearMap.ext_iff]
    change (∀ v : stokesTriangleP2Velocity T hfront,
      stokesPressureForm D (p.1.val + p.2.val) v.val = 0) ↔
      p.1 ∈ ℝ ∙ c₁ ∧ p.2 ∈ ℝ ∙ c₀
    rw [stokesTriangleHybrid_annihilator_iff T hfront hD hβ hstab,
      Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, b, ha, hb⟩
      exact ⟨⟨a, Subtype.ext ha.symm⟩, ⟨b, Subtype.ext hb.symm⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨a, b, congrArg Subtype.val ha.symm, congrArg Subtype.val hb.symm⟩
  rw [hk, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod,
    finrank_span_singleton hc₁, finrank_span_singleton hc₀]

end
end ElmanSilvesterWathen.Chapter03
