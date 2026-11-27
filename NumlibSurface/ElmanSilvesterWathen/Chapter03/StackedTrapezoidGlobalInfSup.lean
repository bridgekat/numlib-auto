/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StackedTrapezoidColumnStability

/-! # Physical Taylor–Hood stability on the stacked trapezoid family -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 ContinuousLinearMap Filter MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "Slope" => Icc (-(1 / 2) : ℝ) (1 / 2)

private theorem mappedQ2_le_zeroBoundary {Ω : Opens V} {I : Type*} [Finite I]
    (P : PoissonConvexQuadrilateralMesh Ω I) :
    stokesQuadrilateralQ2VelocitySpace P ≤ stokesZeroBoundaryVelocity Ω := by
  intro v hv a
  obtain ⟨z, _, hz⟩ := hv a
  change z.val = v a at hz
  exact hz ▸ z.property

private theorem pressureForm_norm_le_two (Ω : Opens V) : ‖stokesPressureForm Ω‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun q => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hd : ‖stokesDivergence Ω u‖ ≤ 2 * ‖u‖ := by
    rw [stokesDivergence_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 2, ‖u‖ := Finset.sum_le_sum fun a _ =>
        (norm_weakDeriv_single_le_gradNorm _ _).trans
          ((gradNorm_le_norm _).trans (PiLp.norm_apply_le u a))
      _ = _ := by rw [Fin.sum_univ_two, two_mul]
  change ‖⟪q, stokesDivergence Ω u⟫_ℝ‖ ≤ _
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm q _).trans
    ((mul_le_mul_of_nonneg_left hd (norm_nonneg q)).trans_eq (by ring))

private theorem norm_le_seven_gradient {Ω : Opens V} (hΩ : (Ω : Set V) ⊆ Metric.ball 0 3)
    (v : stokesZeroBoundaryVelocity Ω) :
    ‖v‖ ≤ 7 * stokesVelocityGradientNorm (v : StokesVelocity Ω) := by
  have hsq : ‖v‖ ^ 2 ≤ 37 * stokesVelocityForm Ω v v := by
    change ‖(v : StokesVelocity Ω)‖ ^ 2 ≤ _
    rw [PiLp.norm_sq_eq_of_L2, stokesVelocityForm_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Elliptic.dirichletForm_self_eq]
    have hk := SobolevEuclideanZero.norm_sq_le_sum_norm_weakDeriv_single_sq (d := 1)
      (by norm_num : (0 : ℝ) ≤ 3) hΩ ⟨(v : StokesVelocity Ω) k, v.property k⟩
    norm_num at hk
    exact hk
  rw [stokesVelocityForm_self_eq_gradientNorm_sq] at hsq
  have hg : 0 ≤ stokesVelocityGradientNorm (v : StokesVelocity Ω) := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hg)).mp
  nlinarith only [hsq, sq_nonneg (stokesVelocityGradientNorm (v : StokesVelocity Ω))]

private theorem integralPressure_norm_le {Ω U : Opens V} [IsFiniteMeasure μ[Ω]]
    (hU : U ≤ Ω) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 3) (q : StokesPressure Ω) :
    ‖∫ x in (U : Set V), q x‖ ≤ Real.sqrt ((volume (Metric.ball (0 : V) 3)).toReal) * ‖q‖ := by
  let p : StokesPressure Ω :=
    indicatorConstLp 2 U.isOpen.measurableSet (measure_lt_top μ[Ω] _).ne 1
  have hp : ‖p‖ ≤ Real.sqrt ((volume (Metric.ball (0 : V) 3)).toReal) := by
    change ‖indicatorConstLp 2 U.isOpen.measurableSet (measure_lt_top μ[Ω] _).ne (1 : ℝ)‖ ≤ _
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp only [Real.norm_eq_abs, abs_one, one_mul, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
    have hμ : μ[Ω] ≤ volume := Measure.restrict_le_self
    have hfin : volume (Metric.ball (0 : V) 3) ≠ ⊤ :=
      (Metric.isBounded_ball (x := (0 : V)) (r := 3)).measure_lt_top.ne
    have hsub : (U : Set V) ⊆ Metric.ball 0 3 := fun _ hx => hΩ (hU hx)
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hfin ((hμ _).trans (measure_mono hsub))) (by norm_num)
  have he : ⟪p, q⟫_ℝ = ∫ x in (U : Set V), q x := by
    have hrepr : (p : V → ℝ) =ᵐ[μ[Ω]] (U : Set V).indicator (fun _ => 1) :=
      indicatorConstLp_coeFn
    rw [L2.inner_eq_integral_mul]
    calc
      _ = ∫ x, (U : Set V).indicator (fun z => q z) x ∂μ[Ω] := by
        apply integral_congr_ae
        filter_upwards [hrepr] with x hx
        rw [hx]
        by_cases h : x ∈ (U : Set V) <;> simp [h]
      _ = _ := by
        rw [integral_indicator U.isOpen.measurableSet, Measure.restrict_restrict_of_subset hU]
  rw [← he, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm p q).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

variable {t : ℝ} (ht : t ∈ Slope)

local notation "Ω" => stokesStackedTrapezoidDomain t
local notation "M" => stokesStackedTrapezoidMesh ht
local notation "A" => stokesStackedTrapezoidPartition ht
local notation "D[" e "]" => StokesElementPartition.cell A e
local notation "P[" e "]" => stokesStackedTrapezoidColumnMesh ht e
local notation "X" => stokesQuadrilateralQ2VelocitySpace M

private theorem finiteVolume {s : ℝ} (hs : s ∈ Slope) :
    IsFiniteMeasure μ[stokesStackedTrapezoidDomain s] :=
  isFiniteMeasure_restrict.mpr (((stokesStackedTrapezoidMesh hs).partition.bounded).measure_lt_top
    (μ := volume)).ne

private theorem moment_sum_zero [IsFiniteMeasure μ[Ω]] (q : stokesMeanZeroPressure Ω) :
    (∑ e : Fin 2, ∫ x in (D[e] : Set V), (q : StokesPressure Ω) x) = 0 := by
  let m (e : Fin 2) := μ[D[e]]
  have hm : μ[Ω] = ∑ e, m e := by
    rw [← Measure.restrict_congr_set (A).cover]
    exact (Measure.restrict_iUnion (stokesStackedTrapezoid_disjoint_columns ht)
      (fun e => (D[e]).isOpen.measurableSet)).trans (Measure.sum_fintype _)
  have hi : Integrable (q : StokesPressure Ω) μ[Ω] :=
    (Lp.memLp _).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hs := integral_finsetSum_measure (μ := m) (s := Finset.univ)
    (fun e _ => hi.mono_measure (Measure.restrict_mono ((A).cell_le e) le_rfl))
  refine hs.symm.trans ?_
  rw [← hm]
  exact (mem_stokesMeanZeroPressure Ω _).mp q.property

private theorem moment_lift [IsFiniteMeasure μ[Ω]] {C : ℝ}
    (w : X) (hw : ‖w‖ ≤ C)
    (hflux : ∀ e : Fin 2, (∫ x in (D[e] : Set V), stokesDivergence Ω w x) =
      if e = 0 then (2 / 3 : ℝ) else -(2 / 3))
    (q : stokesMeanZeroPressure Ω) :
    ∃ u : stokesZeroBoundaryVelocity Ω,
      ‖u‖ ≤ ((3 / 2) * Real.sqrt ((volume (Metric.ball (0 : V) 3)).toReal) * C) * ‖q‖ ∧
      ∀ e, (∫ x in (D[e] : Set V), stokesDivergence Ω u x) =
        ∫ x in (D[e] : Set V), (q : StokesPressure Ω) x := by
  let g (e : Fin 2) := ∫ x in (D[e] : Set V), (q : StokesPressure Ω) x
  let c := (3 / 2 : ℝ) * g 0
  let z : stokesZeroBoundaryVelocity Ω := ⟨w, mappedQ2_le_zeroBoundary M w.property⟩
  refine ⟨c • z, ?_, fun e => ?_⟩
  · rw [norm_smul]
    change ‖(3 / 2 : ℝ) * g 0‖ * ‖w‖ ≤ _
    rw [norm_mul, show ‖(3 / 2 : ℝ)‖ = 3 / 2 by norm_num]
    have hg := integralPressure_norm_le ((A).cell_le 0)
      (stokesStackedTrapezoid_subset_ball ht) (q : StokesPressure Ω)
    change ‖g 0‖ ≤ Real.sqrt ((volume (Metric.ball (0 : V) 3)).toReal) * ‖q‖ at hg
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num))
      hw (norm_nonneg _) (mul_nonneg (by norm_num) (by positivity))).trans_eq (by ring)
  · have he (v : StokesVelocity Ω) :
        stokesIntegratedDivergenceL (D[e]) v = ∫ x in (D[e] : Set V), stokesDivergence Ω v x :=
      stokesIntegratedDivergenceL_apply ((A).cell_le e) v
    rw [← he]
    change stokesIntegratedDivergenceL (D[e]) (c • (w : StokesVelocity Ω)) = g e
    rw [map_smul, smul_eq_mul, he, hflux]
    have htot := moment_sum_zero ht q
    change (∑ a : Fin 2, g a) = 0 at htot
    rw [Fin.sum_univ_two] at htot
    fin_cases e
    · change (3 / 2 : ℝ) * g 0 * (2 / 3) = g 0
      ring
    · change (3 / 2 : ℝ) * g 0 * (-(2 / 3)) = g 1
      linarith

private theorem local_constant_mem (e : Fin 2) [IsFiniteMeasure μ[D[e]]] :
    stokesConstantPressure D[e] ∈ stokesQuadrilateralQ1PressureSpace P[e] := by
  rw [← stokesStackedColumn_pressureSpace_eq ht e]
  let B := stokesStackedColumnBasis ht e
  let _ : Fintype (P[e]).q1Assembly.nodes := Fintype.ofFinite _
  have h : (∑ j, (B.pressureBasis j : StokesPressure D[e])) = stokesConstantPressure D[e] := by
    simp only [B.pressureBasis_eq]
    rw [B.pressureNode.sum_comp, stokesQuadrilateralQ1NodalPressure_sum]
  rw [← h]
  exact Submodule.sum_mem _ fun i _ => (B.pressureBasis i).property

set_option maxHeartbeats 1600000 in
-- The ambient projection and the fitted local Sobolev subtypes share indexed measures.
private theorem fluctuation {γ : ℝ} [∀ e, IsFiniteMeasure μ[D[e]]]
    (htest : ∀ e : Fin 2,
      ∀ q : ↥(stokesQuadrilateralQ1PressureSpace P[e] ⊓ stokesMeanZeroPressure D[e]),
        ∃ v : stokesQuadrilateralQ2VelocitySpace P[e],
          stokesVelocityGradientNorm (v : StokesVelocity D[e]) ≤ ‖q‖ ∧
            γ * ‖q‖ ^ 2 ≤ stokesPressureForm D[e] (q : StokesPressure D[e]) v)
    (p : stokesQuadrilateralQ1PressureSpace M) :
    let S := stokesCellwisePZero A (fun _ => inferInstance)
    let _ : CompleteSpace S := stokesMacroelement_coarse_complete A
    ∃ v : X,
      let r := (p : StokesPressure Ω) - S.starProjection p
      stokesVelocityGradientNorm (v : StokesVelocity Ω) ≤ ‖r‖ ∧
        γ * ‖r‖ ^ 2 ≤ stokesPressureForm Ω (p : StokesPressure Ω) v := by
  let S := stokesCellwisePZero A (fun _ => inferInstance)
  let _ : CompleteSpace S := stokesMacroelement_coarse_complete A
  let r := (p : StokesPressure Ω) - S.starProjection p
  have hD := stokesStackedTrapezoid_disjoint_columns ht
  have hdata (e : Fin 2) := stokesMacroelement_projected_restriction A hD p e
  have hcoarse (e : Fin 2) : ∃ c : ℝ,
      stokesMacroelementRestrictPressure A e ((p : StokesPressure Ω) - r) =
        c • stokesConstantPressure D[e] := by
    rw [show (p : StokesPressure Ω) - r = S.starProjection p by dsimp [r]; abel]
    exact (hdata e).1
  obtain ⟨v, hv, hp, _⟩ := stokesMacroelement_assemble_fluctuation A hD X p r γ hcoarse
    (fun e => by
      let E := stokesStackedTrapezoidColumnEmbedding ht e
      have hp' : stokesMacroelementRestrictPressure A e p ∈
          stokesQuadrilateralQ1PressureSpace P[e] := E.restrict_pressure_mem p p.property
      obtain ⟨c, hc⟩ := (hdata e).1
      have hmem : stokesMacroelementRestrictPressure A e r ∈
          stokesQuadrilateralQ1PressureSpace P[e] := by
        change stokesMacroelementRestrictPressure A e ((p : StokesPressure Ω) -
          S.starProjection p) ∈ _
        rw [map_sub, hc]
        exact Submodule.sub_mem _ hp' (Submodule.smul_mem _ c (local_constant_mem ht e))
      let q : ↥(stokesQuadrilateralQ1PressureSpace P[e] ⊓ stokesMeanZeroPressure D[e]) :=
        ⟨_, hmem, (hdata e).2⟩
      obtain ⟨w, hw, hp⟩ := htest e q
      let w₀ : stokesZeroBoundaryVelocity D[e] :=
        ⟨w, mappedQ2_le_zeroBoundary P[e] w.property⟩
      exact ⟨w₀, E.stokesZeroExtension_mem w₀ w.property, hw, hp⟩)
  exact ⟨v, hv, hp⟩

local notation "Domain[" s "]" => stokesStackedTrapezoidDomain s
local notation "Mesh[" h "]" => stokesStackedTrapezoidMesh h

set_option maxHeartbeats 1800000 in
-- The uniform theorem instantiates the ambient algebra with the actual two-column partition.
/-- The closed stacked trapezoid family has one global physical enclosed
Taylor–Hood inf–sup constant for the full homogeneous mapped Q₂ velocity
and mean-zero mapped Q₁ pressure spaces. -/
theorem stokesStackedTrapezoid_uniform_TaylorHood_infSup :
    ∃ β > 0, ∀ (s : ℝ) (hs : s ∈ Slope),
      let _ : IsFiniteMeasure μ[Domain[s]] := finiteVolume hs
      ∀ p : ↥(stokesQuadrilateralQ1PressureSpace Mesh[hs] ⊓
          stokesMeanZeroPressure Domain[s]),
        β * ‖p‖ ≤ ‖(stokesPressureForm Domain[s] (p : StokesPressure Domain[s])).comp
          (stokesQuadrilateralQ2VelocitySpace Mesh[hs]).subtypeL‖ := by
  obtain ⟨γ, hγ, hlocal⟩ := stokesStackedColumn_uniform_localDivergenceTest
  obtain ⟨K, hK, htransfer⟩ := stokesStackedTrapezoid_uniform_conservativeTransfer
  obtain ⟨C, hC, hseam⟩ := stokesStackedTrapezoid_uniform_columnSeamLift
  let L := (3 / 2 : ℝ) * Real.sqrt ((volume (Metric.ball (0 : V) 3)).toReal) * C
  obtain ⟨β, hβ, hinf⟩ := stokesMacroelement_uniform_infSup_of_conservativeMoments
    (C := 7) (B := 2) (L := L) hγ (by norm_num) (by dsimp [L]; positivity) hK.le
  refine ⟨β, hβ, fun s hs => ?_⟩
  intro hfinite
  let _ : IsFiniteMeasure μ[Domain[s]] := hfinite
  let _ : ∀ e : Fin 2, IsFiniteMeasure
      μ[StokesElementPartition.cell (stokesStackedTrapezoidPartition hs) e] :=
    stokesStackedColumn_finiteMeasure hs
  let Tiling := stokesStackedTrapezoidPartition hs
  let Y := stokesQuadrilateralQ2VelocitySpace Mesh[hs]
  let Q := stokesQuadrilateralQ1PressureSpace Mesh[hs] ⊓ stokesMeanZeroPressure Domain[s]
  obtain ⟨T, hT, hpres⟩ := htransfer s hs
  obtain ⟨w, hw, hwm⟩ := hseam s hs
  refine hinf Domain[s] (pressureForm_norm_le_two _) Tiling Y Q inf_le_right
    (fun v => norm_le_seven_gradient (stokesStackedTrapezoid_subset_ball hs)
      ⟨v, mappedQ2_le_zeroBoundary Mesh[hs] v.property⟩) T hT hpres ?_ ?_
  · intro q hq
    exact moment_lift hs w hw hwm ⟨q, hq⟩
  · intro p
    exact fluctuation hs (fun e => hlocal e s hs) ⟨p, p.property.1⟩

end
end ElmanSilvesterWathen.Chapter03
