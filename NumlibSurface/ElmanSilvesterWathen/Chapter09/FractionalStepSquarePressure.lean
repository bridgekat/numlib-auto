/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Normed.Lp.SmoothApprox
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareGeometricApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedTaylorHoodUngauged
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareStreamlineLevels
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PoiseuilleReproduction
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FractionalStepPressureObstruction

/-! # Mass approximation and pressure correction on nested square meshes -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter02 Chapter03 Chapter04 Chapter07 Chapter10 Chapter11 EuclideanSpace Filter
  Matrix MeasureTheory Module Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal Topology

noncomputable section

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "P" => StokesPressure G
local notation "U" => StokesVelocity G
local notation "T" => rectangularCavity_traceFamily zero_lt_one zero_lt_one
local notation "B₀" => rectangularCavityBoundaryData (L := 1) (H := 1) zero_lt_one zero_lt_one
local notation "M[" m "," j "]" => poissonSquareLevelMesh m j
local notation "X[" m "," j "]" => Chapter03.stokesRectangleQ2VelocitySpace (M[m,j])
local notation "Y[" m "," j "]" => stokesRectangleQ1PressureSpace (M[m,j])
local notation "𝔟" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)
local notation "lower" => toLowerOrderL ℝ 𝔟 2 G volume (by decide : 1 ≤ 2)

set_option maxHeartbeats 1600000 in
-- Smooth compactly supported scalar data have zero trace before interpolation.
/-- The homogeneous physical bilinear spaces on the dyadic square hierarchy
approximate every scalar square-integrable function in mass. -/
theorem fractionalStepSquareQ1_eventually_massApprox (m : ℕ) (f : P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∃ v : poissonSquareLevelSpace m j,
      ‖f - poissonVolumeValue v.val‖ < δ := by
  have hd : Dense {g : P | ∃ r : V → ℝ,
      g =ᵐ[volume.restrict (G : Set V)] r ∧ HasCompactSupport r ∧
      ContDiff ℝ (⊤ : ℕ∞) r ∧ tsupport r ⊆ G} :=
    Lp.dense_contDiff_tsupport_subset (μ := volume) (p := 2) (rectangularCavity 1 1).isOpen
      ENNReal.ofNat_ne_top
  obtain ⟨g, hg, ⟨r, hgr, _, hr, hs⟩⟩ :=
    Metric.dense_iff.mp hd f (δ / 2) (half_pos hδ)
  have hb := (rectangularCavityBoundaryData (L := 1) (H := 1) zero_lt_one zero_lt_one).isBounded
  have hr₂ : ContDiff ℝ 2 r := hr.of_le
    (show (↑(2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) from WithTop.coe_le_coe.mpr le_top)
  obtain ⟨u, hu⟩ := ((hr₂.memSobolev_of_isBounded (μ := volume) hb 2).memSobolevMultiIndex
    (b := 𝔟)).exists_sobolevMultiIndex
  let u₁ := poissonH2InEnergy u
  have hU : fn u₁ =ᵐ[volume.restrict (G : Set V)] r := hu
  have hgU : (poissonVolumeValue u₁ : P) = g := Lp.ext (hU.trans hgr.symm)
  have hΓ : r =ᵐ[(rectangularCavityBoundaryData zero_lt_one zero_lt_one).σ] 0 := by
    filter_upwards [(rectangularCavityBoundaryData (L := 1) (H := 1)
      zero_lt_one zero_lt_one).ae_mem_frontier] with x hx
    exact image_eq_zero_of_notMem_tsupport fun hx' =>
      hx.2 (by simpa only [(rectangularCavity 1 1).isOpen.interior_eq] using hs hx')
  have ht : (T).traceL 2 ENNReal.ofNat_ne_top u₁ = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    exact ((T).traceL_ae_eq 2 ENNReal.ofNat_ne_top u₁ r hU hr.continuous.continuousOn).trans hΓ
  obtain ⟨_, D, _, _, happrox⟩ := poissonSquareLevel_h2Approximation
  have hw : Tendsto (fun j => D * poissonSquareLevelWidth m j 1 ^ 2 * ‖u‖) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul] using
      (((squareStreamlineLevelWidth_tendsto m).pow 2).const_mul D).mul_const ‖u‖
  filter_upwards [(tendsto_order.mp hw).2 (δ / 2) (half_pos hδ)] with j hj
  obtain ⟨v, _, hv⟩ := happrox m j u ht
  refine ⟨v, ?_⟩
  have h₁ : ‖f - g‖ < δ / 2 := by simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hg
  have h₂ : ‖g - poissonVolumeValue v.val‖ < δ / 2 := by
    rw [← hgU, ← map_sub]
    exact hv.trans_lt hj
  rw [show f - poissonVolumeValue v.val = (f - g) + (g - poissonVolumeValue v.val) by abel]
  exact (norm_add_le _ _).trans_lt (by linarith only [h₁, h₂])

set_option maxHeartbeats 2300000 in
-- Each scalar bilinear approximant is contained in the corresponding biquadratic carrier.
/-- The homogeneous velocity spaces of the actual square Taylor–Hood pair
approximate every square-integrable velocity in mass. -/
theorem fractionalStepSquareQ2_eventually_massApprox (m : ℕ) (g : VelocityL2 G)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∃ v : X[m,j], ‖g - velocityToL2 G v‖ < δ := by
  have h := (eventually_all.2 fun a : Fin 2 =>
    fractionalStepSquareQ1_eventually_massApprox m (g a) (half_pos hδ))
  filter_upwards [h] with j hj
  choose v hv using hj
  let w : U := WithLp.toLp 2 fun a => (v a).val
  have hw : w ∈ X[m,j] := fun a =>
    ⟨stokesRectangleQ1Space_le_q2TensorSpace (M[m,j])
        (poissonSquareLevelSpace_le_q1Space m j (v a).property),
      poissonSquareLevelSpace_le_zero m j (v a).property⟩
  refine ⟨⟨w, hw⟩, (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp ?_⟩
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  change ‖g 0 - poissonVolumeValue (v 0).val‖ ^ 2 +
    ‖g 1 - poissonVolumeValue (v 1).val‖ ^ 2 < δ ^ 2
  have h₀ := (sq_lt_sq₀ (norm_nonneg _) (half_pos hδ).le).mpr (hv 0)
  have h₁ := (sq_lt_sq₀ (norm_nonneg _) (half_pos hδ).le).mpr (hv 1)
  nlinarith only [h₀, h₁, sq_nonneg δ]

private theorem squareAffinePressure_mem_q1 (m j : ℕ) (p : P)
    (hp : (p : V → ℝ) =ᵐ[volume.restrict (G : Set V)] fun x => x 0 - 1) :
    p ∈ Y[m,j] := by
  let M := M[m,j]
  let f : V → ℝ := fun x => x 0 - 1
  refine ⟨M.q1Interp f, M.q1Interp_mem f, ?_⟩
  apply Lp.ext
  change fn (M.q1Interp f) =ᵐ[volume.restrict (G : Set V)] p
  refine (M.fn_q1Interp f).trans (Filter.EventuallyEq.trans ?_ hp.symm)
  filter_upwards [ae_restrict_mem (rectangularCavity 1 1).isOpen.measurableSet] with x hx
  obtain ⟨t, ht⟩ := mem_iUnion.mp (M.triangulation.subset_iUnion_closedK hx)
  rw [M.glued_on_cell f (M.owner t) (M.triangle_in_cell t ht)]
  have hf : f = (Chapter08.poiseuilleFlow (-1 / 2) (2 * (-1 / 2))).2 := by
    funext y
    dsimp [f, Chapter08.poiseuilleFlow]
    ring
  rw [hf, Chapter08.poiseuillePressure_q1]
  exact congrFun hf.symm x

set_option maxHeartbeats 4500000 in
-- Coercivity on the common no-slip space turns any stiffness bound into a Sobolev bound.
/-- The pressure (x_0-1) is represented exactly on every physical Taylor–Hood
square grid. The mass corrections for this pressure have unbounded stiffness
energy along every dyadic refinement hierarchy. -/
theorem fractionalStepSquare_affinePressure_no_uniformStiffness (m : ℕ) :
    ∃ q : SobolevEuclidean 2 2 2 G,
      fn q =ᵐ[volume.restrict (G : Set V)] (fun x => x 0 - 1) ∧
      ∃ hp : ∀ j, weakDeriv (lower q) 0 ∈ Y[m,j],
        let φ j := stokesFittedTaylorHoodVelocityBasis (M[m,j])
        let ψ j := stokesFittedTaylorHoodFullPressureBasis (M[m,j])
        let p j := (ψ j).equivFun ⟨weakDeriv (lower q) 0, hp j⟩
        let Q j := unsteadyVelocityMass G (φ j)
        let B j := (stokesMatrixForms G (φ j) (ψ j) 0).divergence
        let z j : U := (φ j).equivFun.symm ((Q j)⁻¹ *ᵥ ((B j)ᵀ *ᵥ p j))
        ¬∃ C : ℝ, ∀ j, stokesVelocityForm G (z j) (z j) ≤ C := by
  have hσ : (B₀).σ ≠ 0 := by
    have hpos : 0 < (B₀).σ (CavityWall.bottom.face 1 1) := by
      change 0 < rectangularCavityArclength 1 1 (CavityWall.bottom.face 1 1)
      rw [rectangularCavityArclength_face zero_lt_one zero_lt_one, CavityWall.length,
        ENNReal.ofReal_pos]
      norm_num
    intro hz
    simp [hz] at hpos
  obtain ⟨q, hq, ht⟩ := fractionalStepAffinePressure_gradient_trace_ne_zero T hσ 0 1
  have hl : fn (lower q) =ᵐ[volume.restrict (G : Set V)] fun x => x 0 - 1 := hq
  have hp (j : ℕ) : weakDeriv (lower q) 0 ∈ Y[m,j] :=
    squareAffinePressure_mem_q1 m j _ hl
  refine ⟨q, hq, hp, ?_⟩
  intro φ ψ p Q B z
  have hX (j : ℕ) (w : X[m,j]) : stokesBoundaryTrace G T univ w = 0 := by
    rw [stokesFullTrace_eq_zero_iff]
    exact fun a => (T).traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top (w.property a).2
  have hcoords (j : ℕ) :
      weakDeriv (lower q) 0 = ((ψ j).equivFun.symm (p j) : P) := by
    simp only [p, LinearEquiv.symm_apply_apply, Submodule.coe_mk]
  have hn := fractionalStepMassCorrection_no_uniformBound T (fun j => X[m,j]) (fun j => Y[m,j])
    φ ψ p q hcoords ht hX (fun δ hδ => fractionalStepSquareQ2_eventually_massApprox m
      (velocityToL2 G (fractionalStepPressureGradient G q)) hδ)
  intro hC
  obtain ⟨C, hC⟩ := hC
  apply hn
  obtain ⟨α, hα, hcoer⟩ := stokesVelocityForm_coercive_of_zeroTraceComponents (B₀).isBounded
    (stokesZeroBoundaryVelocity G) (fun v a => v.property a)
  refine ⟨Real.sqrt (max C 0 / α), fun j => ?_⟩
  have hmem : z j ∈ stokesZeroBoundaryVelocity G := fun a =>
    (((φ j).equivFun.symm ((Q j)⁻¹ *ᵥ ((B j)ᵀ *ᵥ p j))).property a).2
  have hj : α * ‖z j‖ ^ 2 ≤ C := (hcoer ⟨z j, hmem⟩).trans (hC j)
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (div_nonneg (le_max_right _ _) hα.le)]
  exact (le_div_iff₀ hα).mpr (by simpa only [mul_comm] using hj.trans (le_max_left C 0))

end

end ElmanSilvesterWathen.Chapter09
