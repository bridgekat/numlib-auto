/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityBoundaryLSCGMRES
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityExtrapolatedWind

/-! # The IFISS boundary weight under small-time perturbations -/

namespace ElmanSilvesterWathen.Chapter11

open Filter Matrix Polynomial Set
open scoped Matrix.Norms.L2Operator Polynomial Topology

noncomputable section

section MatrixPerturbation

variable {i : Type*} [Fintype i] [DecidableEq i]

private theorem continuousAt_nonsing_inverse_of_isUnit (P : Matrix i i ℝ)
    (hP : IsUnit P) : ContinuousAt Inv.inv P := by
  apply continuousAt_matrix_inv
  simpa only [Ring.inverse_eq_inv'] using
    continuousAt_inv₀ ((isUnit_iff_isUnit_det P).mp hP).ne_zero

/-- A weighted physical right-GMRES estimate that halves the residual in
groups of a common positive number of iterations. -/
def BoussinesqWeightedGMRESHalving (K P : Matrix i i ℝ) (W : Matrix i i ℝ) (s : ℕ) : Prop :=
  IsUnit W ∧ IsUnit P ∧
    ∀ (b z₀ z : EuclideanSpace ℝ i) (j m : ℕ), s * j ≤ m →
      Krylov.IsMinResidualIterate (toEuclideanLin (boussinesqScaledRightMatrix K P⁻¹ W))
        (W.toEuclideanLin b) z₀ m z →
      let r (x : EuclideanSpace ℝ i) :=
        b - K.toEuclideanLin ((P⁻¹).toEuclideanLin ((W⁻¹).toEuclideanLin x))
      ‖W.toEuclideanLin (r z)‖ ≤ (1 / 2 : ℝ) ^ j * ‖W.toEuclideanLin (r z₀)‖

end MatrixPerturbation

section IFISS

variable {v p t : Type*} [Fintype v] [Fintype p] [Fintype t]
  [DecidableEq v] [DecidableEq p] [DecidableEq t]

local notation "i" => (v ⊕ p) ⊕ t

set_option maxSynthPendingDepth 8 in
set_option maxRecDepth 1000 in
set_option maxHeartbeats 6200000 in
-- Fix the coordinates and one normalized residual polynomial at the reference system.
/-- A continuous perturbation of an IFISS-certified system keeps a uniform
weighted halving rate near the reference parameter. The perturbed matrix
may be nonsymmetric. -/
theorem BoussinesqIFISSLSCPolynomialBound.eventually_halving {K P : ℝ → Matrix i i ℝ}
    (hK : ContinuousAt K 0) (hP : ContinuousAt P 0)
    (h : BoussinesqIFISSLSCPolynomialBound (v := v) (p := p) (t := t) (K 0) (P 0)) :
    ∃ W : Matrix i i ℝ, ∃ s : ℕ, 0 < s ∧
      ∀ᶠ k in 𝓝 (0 : ℝ), BoussinesqWeightedGMRESHalving (K k) (P k) W s := by
  obtain ⟨W, hW, hP₀, hnorm⟩ := h
  let d := 1 - (1 / 10368 : ℝ)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by norm_num : 0 < (1 / 16 : ℝ))
    (show d < 1 by dsimp only [d]; norm_num)
  let q : ℝ[X] := (1 - C (1 / 432) * X) ^ j * (1 - X)
  have hq₀ : q.eval 0 = 1 := by simp [q]
  have hqdeg : q.natDegree ≤ j + 1 := by
    have hcx : (C (1 / 432 : ℝ) * X).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans_eq natDegree_X
    have h₁ : ((1 : ℝ[X]) - C (1 / 432) * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) hcx)
    have h₂ : ((1 : ℝ[X]) - X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    exact natDegree_mul_le.trans (add_le_add
      (by rw [natDegree_pow]; simpa only [mul_one] using Nat.mul_le_mul_left j h₁) h₂)
  let A (k : ℝ) := boussinesqScaledRightMatrix (K k) (P k)⁻¹ W
  have hqA (k : ℝ) : aeval (A k) q =
      (1 - (1 / 432 : ℝ) • A k) ^ j * (1 - A k) := by
    simp only [q, map_pow, map_sub, map_one, map_mul, aeval_C, aeval_X, Algebra.smul_def]
  have hstrict : ‖aeval (A 0) q‖ < (1 / 2 : ℝ) := by
    rw [hqA]
    exact (hnorm j).trans_lt (by dsimp only [d] at hj; linarith only [hj])
  have hpInv : ContinuousAt (fun k => (P k)⁻¹) 0 :=
    (continuousAt_nonsing_inverse_of_isUnit (P 0) hP₀).comp hP
  have hA : ContinuousAt A 0 := by
    dsimp only [A, boussinesqScaledRightMatrix]
    exact (continuousAt_const.mul (hK.mul hpInv)).mul continuousAt_const
  have hn : ContinuousAt (fun k => ‖aeval (A k) q‖) 0 := by
    simp_rw [hqA]
    fun_prop
  have hdet : (P 0).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hP₀).ne_zero
  have hdetcont : ContinuousAt (fun k => (P k).det) 0 :=
    (continuous_id.matrix_det.continuousAt).comp hP
  have hP' : ∀ᶠ k in 𝓝 (0 : ℝ), (P k).det ≠ 0 := hdetcont.eventually_ne hdet
  have hq' : ∀ᶠ k in 𝓝 (0 : ℝ), ‖aeval (A k) q‖ < (1 / 2 : ℝ) :=
    hn.eventually_lt continuousAt_const hstrict
  refine ⟨W, j + 1, Nat.succ_pos _, ?_⟩
  filter_upwards [hP', hq'] with k hPk hk
  refine ⟨hW, (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hPk),
    fun b z₀ z a m ham hz => ?_⟩
  intro r
  have hr (x : EuclideanSpace ℝ i) : W.toEuclideanLin (r x) =
      W.toEuclideanLin b - (A k).toEuclideanLin x := by
    simp only [r, A, map_sub, boussinesqScaledRightMatrix, toEuclideanLin_mul_apply]
  rw [hr, hr]
  exact boussinesqGMRES_of_polynomial_bound (A k) q hq₀ hk.le (W.toEuclideanLin b) z₀ z
    ((Nat.mul_le_mul_right a hqdeg).trans ham) hz

end IFISS

section PhysicalStrips

open Chapter01 Chapter03 Chapter04 Chapter08 Chapter09 Chapter10
open MeasureTheory Module SobolevMultiIndex

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
  PoissonRectangleQ1Mesh.tensorNodeFintype cavityQ2FreeNodeFintype cavityQ2FreeNodeDecidableEq

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "h" => (zero_lt_one : (0 : ℝ) < 1)
local notation "M[" n "]" => cavityStripMesh n
local notation "R[" n "]" => cavityStripRefinement n
local notation "a₀[" n "]" => cavityStripPressureAnchor n
local notation "υ[" n "]" => CavityQ2FreeNode (M[n]) × Fin 2
local notation "p[" n "]" => {i : PoissonRectangleQ1Mesh.Vertex (cavityStripMesh n) // i ≠ a₀[n]}
local notation "τ[" n "," b "]" => Fin (finrank ℝ (cavityFittedTemperatureSpace (M[n]) h h b))

local instance cavityIFISSWindVertexDecidableEq (n : ℕ) : DecidableEq (M[n]).Vertex :=
  Classical.decEq _

local instance cavityIFISSWindVolumeFinite :
    IsFiniteMeasure (volume.restrict (G : Set V)) :=
  isFiniteMeasure_restrict.mpr (rectangularCavityBoundaryData h h).isBounded.measure_lt_top.ne

set_option maxSynthPendingDepth 8 in
set_option maxRecDepth 1200 in
set_option maxHeartbeats 7800000 in
-- The only inverse in the pressure block is its nonsingular compressed middle matrix.
/-- On each fixed fitted unit-cavity strip mesh, the actual IFISS weight
$1/10$ gives a weighted GMRES rate for any frozen Sobolev wind at
sufficiently small timesteps. The step threshold may depend on the mesh
and on the frozen physical data. -/
theorem cavityStrip_ifiss_lsc_sobolevWind_smallStep (n : ℕ) (heating : CavityHeating)
    (D : BoussinesqStepData G) (hν : 0 ≤ D.viscosity) (hα : 0 ≤ D.diffusivity) :
    ∃ k₀ > 0, ∃ W : Matrix ((υ[n] ⊕ p[n]) ⊕ τ[n,heating]) ((υ[n] ⊕ p[n]) ⊕ τ[n,heating]) ℝ,
      ∃ s : ℕ, 0 < s ∧ ∀ k : ℝ, 0 ≤ k → k < k₀ →
        BoussinesqWeightedGMRESHalving
          (cavityQ2NodalBoussinesqMatrix h h (M[n]) (R[n]) heating (a₀[n]) {D with step := k})
          (cavityQ2BoundaryLSCPreconditioner h h (M[n]) (R[n]) heating (a₀[n])
            {D with step := k} (1 / 10)) W s := by
  let X := stokesRectangleQ2VelocitySpace (M[n])
  let Q := stokesRectangleQ1MeanZero (M[n])
  let S := cavityFittedTemperatureSpace (M[n]) h h heating
  let φ := cavityQ2NodalVelocityBasis h h (M[n]) (R[n])
  let ψ := stokesFittedTaylorHoodPressureBasis (M[n]) (a₀[n])
  let χ := cavityFittedTemperatureBasis (M[n]) h h heating
  let E := cavityL4Embedding h h
  let D₀ := {D with step := 0, wind := 0}
  let Dk (k : ℝ) := {D with step := k}
  let K (k : ℝ) := cavityQ2NodalBoussinesqMatrix h h (M[n]) (R[n]) heating (a₀[n]) (Dk k)
  let P (k : ℝ) := cavityQ2BoundaryLSCPreconditioner h h (M[n]) (R[n]) heating (a₀[n])
    (Dk k) (1 / 10)
  let T := cavityQ2NodalLSCWeight h h (M[n]) (R[n])
  let U := cavityQ2BoundaryLSCWeight h h (M[n]) (R[n]) (1 / 10)
  let B := mixedStokesDivergence G φ ψ
  let F (k : ℝ) := boussinesqVelocityMatrix E (Dk k) X φ
  let H (k : ℝ) := boussinesqTemperatureMatrix E (Dk k) S χ
  let C (k : ℝ) := B * T⁻¹ * F k * U * Bᵀ
  let L (k : ℝ) := (B * U * Bᵀ) * (C k)⁻¹ * pressureDivergenceLaplacian T B
  have hK : Continuous K :=
    boussinesqBlockMatrix_continuous_step_wind E φ ψ χ D (fun _ => D.wind) continuous_const
  have hF : Continuous F := by
    apply continuous_matrix
    intro i j
    exact hK.matrix_elem (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j))
  have hH : Continuous H := by
    apply continuous_matrix
    intro i j
    exact hK.matrix_elem (Sum.inr i) (Sum.inr j)
  have hF₀ : F 0 = boussinesqVelocityMatrix E D₀ X φ := by
    ext i j
    simp [F, Dk, D₀, boussinesqVelocityMatrix, BoussinesqStepData.velocityOperator]
  have hH₀ : H 0 = boussinesqTemperatureMatrix E D₀ S χ := by
    ext i j
    simp [H, Dk, D₀, boussinesqTemperatureMatrix, BoussinesqStepData.temperatureOperator]
  have hK₀ : K 0 = cavityQ2NodalBoussinesqMatrix h h (M[n]) (R[n]) heating (a₀[n]) D₀ := by
    change boussinesqBlockMatrix E (Dk 0) X Q S φ ψ χ = boussinesqBlockMatrix E D₀ X Q S φ ψ χ
    rw [boussinesqBlockMatrix_eq_systemMatrix, boussinesqBlockMatrix_eq_systemMatrix]
    change boussinesqSystemMatrix (F 0) B _ (H 0) = _
    simp only [hF₀, hH₀, Dk, D₀, B, zero_div, zero_smul]
  have hP₀ : P 0 = cavityQ2BoundaryLSCPreconditioner h h (M[n]) (R[n]) heating (a₀[n])
      D₀ (1 / 10) := by
    change boussinesqTriangularApproximation (F 0) B _ (H 0)
      (boundaryAdjustedLeastSquaresCommutator T (F 0) U B) =
        boussinesqTriangularApproximation (boussinesqVelocityMatrix E D₀ X φ) B _
          (boussinesqTemperatureMatrix E D₀ S χ)
          (boundaryAdjustedLeastSquaresCommutator T (boussinesqVelocityMatrix E D₀ X φ) U B)
    simp only [hF₀, hH₀, Dk, D₀, zero_div, zero_smul]
  obtain ⟨k₁, hk₁, hbase⟩ := cavityStrip_ifiss_lsc_zeroWind_smallStep n heating hν
  have hbase₀ : BoussinesqIFISSLSCPolynomialBound (v := υ[n]) (p := p[n])
      (t := τ[n,heating]) (K 0) (P 0) := by
    rw [hK₀, hP₀]
    exact hbase D₀ rfl le_rfl hk₁.le hν le_rfl hα
  have hPunit : IsUnit (P 0) := by
    obtain ⟨_, _, hunit, _⟩ := hbase₀
    exact hunit
  have hTop := (isUnit_fromBlocks_zero₂₁.mp (show IsUnit (P 0) from hPunit)).1
  have hMinusL : IsUnit (-(L 0)) := (isUnit_fromBlocks_zero₂₁.mp hTop).2
  have hLprod : IsUnit ((B * U * Bᵀ) * (C 0)⁻¹ * pressureDivergenceLaplacian T B) :=
    by simpa only [neg_neg, L] using hMinusL.neg
  have hC₀ : IsUnit (C 0) :=
    isUnit_nonsing_inv_iff.mp (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hLprod))
  have hC : Continuous C :=
    (((continuous_const.matrix_mul hF).matrix_mul continuous_const).matrix_mul continuous_const)
  have hCinv : ContinuousAt (fun k => (C k)⁻¹) 0 :=
    (continuousAt_nonsing_inverse_of_isUnit (C 0) hC₀).comp hC.continuousAt
  have hL : ContinuousAt L 0 := (continuousAt_const.mul hCinv).mul continuousAt_const
  have hP : ContinuousAt P 0 := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    rcases i with (i | i) | i <;> rcases j with (j | j) | j
    all_goals simp only [P, cavityQ2BoundaryLSCPreconditioner, boussinesqTriangularApproximation,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      fromRows_apply_inl, fromRows_apply_inr]
    · exact (hF.matrix_elem i j).continuousAt
    · exact continuousAt_const
    · change ContinuousAt (fun k : ℝ => -((k / 2) * equation_11_29 X S φ χ D i j)) 0
      exact ((continuousAt_id.div_const 2).mul continuousAt_const).neg
    · exact continuousAt_const
    · exact (continuous_apply_apply i j).continuousAt.comp hL.neg
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_const
    · exact (hH.matrix_elem i j).continuousAt
  obtain ⟨W, s, hs, hnear⟩ :=
    BoussinesqIFISSLSCPolynomialBound.eventually_halving hK.continuousAt hP hbase₀
  obtain ⟨k₀, hk₀, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨k₀, hk₀, W, s, hs, fun k hk hkk => hball ?_⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hk] using hkk

end PhysicalStrips

end

end ElmanSilvesterWathen.Chapter11
