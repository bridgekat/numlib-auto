/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodStability

/-!
# Uniform tetrahedral Taylor–Hood inf–sup on fitted shape-regular meshes

The continuous divergence lift and the homogeneous affine averaging map
combine with the weighted pressure gradient estimate from free midpoint edges.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Approximation.SimplexLagrange Chapter01 EuclideanSpace Filter MeasureTheory
  MvPolynomial Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
local notation "H" => SobolevEuclidean 3 1 2
variable {Ω : Opens V}
local notation "U₀" => stokesZeroBoundaryVelocity Ω

private theorem dirichlet_le_opNorm_mul (u : U₀) :
    stokesVelocityForm Ω u.val u.val ≤ ‖stokesVelocityForm Ω‖ * ‖u‖ ^ 2 := by
  calc
    _ ≤ ‖stokesVelocityForm Ω‖ * ‖u‖ * ‖u‖ :=
      (le_abs_self _).trans ((stokesVelocityForm Ω).le_opNorm₂ u.val u.val)
    _ = _ := by rw [mul_assoc, ← pow_two]

private theorem norm_le_sqrt_ratio_mul {α C D u j : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hu : 0 ≤ u) (hj : 0 ≤ j) (h : α * j ^ 2 ≤ C * (D * u ^ 2)) :
    j ≤ Real.sqrt (C * D / α) * u := by
  apply (sq_le_sq₀ hj (mul_nonneg (Real.sqrt_nonneg _) hu)).1
  rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hC hD) hα.le)]
  exact ((le_div_iff₀' hα).2 h).trans_eq (by ring)

private theorem pressure_bound_of_scaled_test {C J R L d u q : ℝ}
    (hC : C = 1 + (J + R) * L)
    (hJ : 0 ≤ J) (hR : 0 ≤ R) (hd : 0 ≤ d) (hq : 0 ≤ q) (hCpos : 0 < C)
    (hu : u ≤ L * q) (hp : q ^ 2 ≤ (J * d) * u + (R * d) * u) :
    C⁻¹ * q ≤ d := by
  have hle : q ^ 2 ≤ C * d * q := by
    refine hp.trans ?_
    calc
      _ = ((J + R) * d) * u := by ring
      _ ≤ ((J + R) * d) * (L * q) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ _ := by
        rw [hC]
        nlinarith only [mul_nonneg hd hq]
  by_cases hz : q = 0
  · rw [hz, mul_zero]
    exact hd
  have hpq : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
  have hh : q ≤ C * d := le_of_mul_le_mul_right (by simpa only [pow_two] using hle) hpq
  simpa only [div_eq_inv_mul] using (div_le_iff₀' hCpos).2 hh

private theorem scaled_residual_le {m w d u D a b : ℝ}
    (hw : 0 ≤ w) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (ha : a ≤ w * d) (hs : b ≤ Real.sqrt D * u) :
    (3 * Real.sqrt m) * a * b ≤ (3 * Real.sqrt m * w * Real.sqrt D) * d * u := by
  have hscale : 0 ≤ 3 * Real.sqrt m := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hright : 0 ≤ (3 * Real.sqrt m) * (w * d) := mul_nonneg hscale (mul_nonneg hw hd)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ha hscale) hs hb hright).trans_eq (by ring)

set_option maxHeartbeats 2000000 in
-- The assembled estimate combines the homogeneous averaging and pressure lift.
/-- On a fixed bounded connected Lipschitz domain, a uniform weighted
affine-pressure gradient estimate implies a uniform inf–sup constant.
The quantitative premise uses the exact physical quadratic velocity dual. -/
theorem stokesTetrahedronTaylorHood_uniformInfSup_of_weightedPressureGradient
    (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (hc : IsConnected (Ω : Set V))
    {σ : ℝ} (hσ : 0 < σ) {Cw : ℝ} (hCw : 0 ≤ Cw) :
    ∃ β > 0, ∀ {I' : Type*} [Fintype I'] (N : PoissonTetrahedralMesh Ω I'),
      (∀ i, stokesTetrahedronChartScale N i * ‖(N.linear i).symm.toContinuousLinearMap‖ ≤ σ) →
      (∀ (p : V → ℝ) (w : H Ω),
        fn w =ᵐ[volume.restrict (Ω : Set V)] N.p1Interpolate p →
        Real.sqrt (stokesTetrahedronWeightedPressureGradientSq N p) ≤
          Cw * ‖(stokesPressureForm Ω (weakDeriv w 0)).comp
            (stokesTetrahedronP2Velocity N).subtypeL‖) →
      ∀ q : StokesPressure Ω, IsTetrahedronTaylorHoodPressure N q →
        β * ‖q‖ ≤ ‖(stokesPressureForm Ω q).comp (stokesTetrahedronP2Velocity N).subtypeL‖ := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set V)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨L, hL, R, hR, hright⟩ :=
    exists_stokesDivergenceRightInverse_lipschitzDomain (d := 1) hΩ hb hc
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hco⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr.le hball
  obtain ⟨Cm, Cg, hCm, hCg, hloc⟩ := exists_stokesTetrahedronP1Averaging_local_bounds hσ
  let B : ℝ := 4 * (48 * (σ + 1)) ^ (3 : ℕ)
  let A := ‖stokesVelocityForm Ω‖
  let D := B * A
  let J₀ := Real.sqrt (Cg * D / α)
  let R₀ := 3 * Real.sqrt Cm * Cw * Real.sqrt D
  let C := 1 + (J₀ + R₀) * L
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 ≤ D := mul_nonneg hB.le (norm_nonneg _)
  have hJ₀ : 0 ≤ J₀ := Real.sqrt_nonneg _
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro I' _ N hshape hweight q hq
  obtain ⟨hq₀, p, hp⟩ := hq
  obtain ⟨w, hw⟩ := exists_stokesTetrahedronP1Pressure N p
  have hwq : weakDeriv w 0 = q := by
    apply Lp.ext
    rw [weakDeriv_zero]
    exact hw.trans hp.symm
  let q₀ : stokesMeanZeroPressure Ω := ⟨q, hq₀⟩
  let u := R q₀
  let j := stokesTetrahedronP1VelocityAveragingL N u
  let v : stokesTetrahedronP2Velocity N := ⟨j.val, stokesTetrahedronP1VelocityAveragingL_mem_P2 N u⟩
  let η (i : I') := stokesTetrahedronVertexPatchEnergy N u i
  let d := (stokesPressureForm Ω q).comp (stokesTetrahedronP2Velocity N).subtypeL
  have hη (i : I') : 0 ≤ η i := (sq_nonneg _).trans
    (stokesTetrahedron_cellComponent_energy_le_vertexPatch N u 0 i)
  have hu : ‖u‖ ≤ L * ‖q‖ :=
    (R.le_opNorm q₀).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg q₀))
  have hdiv : stokesDivergence Ω u.val = q := congrArg Subtype.val (hright q₀)
  have hbq : stokesPressureForm Ω q u.val = ‖q‖ ^ 2 := by
    change ⟪q, stokesDivergence Ω u.val⟫_ℝ = _
    rw [hdiv, real_inner_self_eq_norm_sq]
  have hsum : (∑ i, η i) ≤ D * ‖u‖ ^ 2 := by
    exact (stokesTetrahedronVertexPatchEnergy_sum_le_of_shape N u hσ hshape).trans
      ((mul_le_mul_of_nonneg_left (dirichlet_le_opNorm_mul u) hB.le).trans_eq
        (mul_assoc B A _).symm)
  have hnorm : ‖j‖ ≤ J₀ * ‖u‖ := by
    have hj : stokesVelocityForm Ω j.val j.val ≤ Cg * (D * ‖u‖ ^ 2) := by
      calc
        _ = ∑ i, stokesTetrahedronCellVelocityGradientSq N i j :=
          (stokesTetrahedronCellVelocityGradientSq_sum N j).symm
        _ ≤ ∑ i, Cg * η i := Finset.sum_le_sum fun i _ => (hloc N hΩ hshape u i).2.2
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hsum hCg.le
    exact norm_le_sqrt_ratio_mul hα hCg.le hD (norm_nonneg _) (norm_nonneg _)
      ((hco j.val j.property).trans hj)
  have hres : |stokesPressureForm Ω q (u - j).val| ≤ R₀ * ‖d‖ * ‖u‖ := by
    have ht := stokesTetrahedronP1PressureForm_weighted_le N p w hw (u - j) η hη hCm.le
      (fun i => (hloc N hΩ hshape u i).1)
    rw [hwq] at ht
    have hW := hweight p w hw
    rw [hwq] at hW
    have hs : Real.sqrt (∑ i, η i) ≤ Real.sqrt D * ‖u‖ :=
      (Real.sqrt_le_sqrt hsum).trans_eq (by
        rw [Real.sqrt_mul hD, Real.sqrt_sq (norm_nonneg _)])
    exact ht.trans (scaled_residual_le hCw (norm_nonneg d) (Real.sqrt_nonneg _) hW hs)
  have hjpair : stokesPressureForm Ω q j.val ≤ (J₀ * ‖d‖) * ‖u‖ := by
    change d v ≤ _
    have ht : ‖v‖ ≤ J₀ * ‖u‖ := hnorm
    exact ((le_abs_self _).trans (d.le_opNorm v)).trans
      ((mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_eq
        ((mul_assoc ‖d‖ J₀ ‖u‖).symm.trans (congrArg (· * ‖u‖) (mul_comm ‖d‖ J₀))))
  have hsplit : stokesPressureForm Ω q u.val =
      stokesPressureForm Ω q j.val + stokesPressureForm Ω q (u - j).val := by
    change _ = _ + stokesPressureForm Ω q (u.val - j.val)
    rw [(stokesPressureForm Ω q).map_sub u.val j.val, ← add_sub_assoc, add_sub_cancel_left]
  have hpair : ‖q‖ ^ 2 ≤ (J₀ * ‖d‖) * ‖u‖ + (R₀ * ‖d‖) * ‖u‖ :=
    (hbq.symm.trans hsplit).le.trans (add_le_add hjpair ((le_abs_self _).trans hres))
  exact pressure_bound_of_scaled_test rfl hJ₀ hR₀ (norm_nonneg _) (norm_nonneg _) hC hu hpair

/-- The physical tetrahedral Taylor–Hood pair has one positive inf–sup
constant on each fixed bounded connected Lipschitz domain for all finite
shape-regular fitted meshes with connected free edges in every cell. -/
theorem stokesTetrahedronTaylorHood_uniformInfSup
    (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (hc : IsConnected (Ω : Set V))
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ β > 0, ∀ {I' : Type*} [Fintype I'] (N : PoissonTetrahedralMesh Ω I'),
      (∀ i, stokesTetrahedronChartScale N i * ‖(N.linear i).symm.toContinuousLinearMap‖ ≤ σ) →
      StokesTetrahedronFreeEdgeConnected N →
      ∀ q : StokesPressure Ω, IsTetrahedronTaylorHoodPressure N q →
        β * ‖q‖ ≤ ‖(stokesPressureForm Ω q).comp (stokesTetrahedronP2Velocity N).subtypeL‖ := by
  obtain ⟨C, hC, hweight⟩ := exists_stokesTetrahedronTaylorHood_weightedPressureGradient_le hb hσ
  obtain ⟨β, hβ, hinf⟩ :=
    stokesTetrahedronTaylorHood_uniformInfSup_of_weightedPressureGradient hΩ hb hc hσ hC.le
  exact ⟨β, hβ, fun N hs ht => hinf N hs (hweight N hs ht)⟩

end
end ElmanSilvesterWathen.Chapter03
