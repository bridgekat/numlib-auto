/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterEnergyNorms
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterNumericalRange
import NumlibSurface.ElmanSilvesterWathen.Chapter09.TriangularEnclosedPCDAnnulus

/-!
# Weighted outer GMRES for enclosed triangular Taylor–Hood PCD

Viscous stiffness and consistent quotient mass fix the residual coordinates.
The momentum and pressure corrections use the same compatible wind. An
additional fixed pressure residual weight certifies a half-plane for the
full complex numerical range.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 Matrix MeasureTheory Module Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)

local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))
local macro "enorm" ppSpace A:term:max ppSpace x:term:max : term =>
  `(√(energy $A $x))

variable {D : Opens V} (T : Triangulation D)

local notation "p[" M "]" => Fin (finrank ℝ (triangularPCDVolumeGauge M))
local notation "n[" h "]" => Fin (finrank ℝ (stokesTriangleP2Velocity T h))
local notation "Q[" M "]" => triangularPCDQuotientMatrix M (triangularPCDMass M)
local notation "Ap" => triangularPCDQuotientMatrix T (triangularPCDLaplacian T)

section Pressure

variable [IsFiniteMeasure μ[D]]
  [Nonempty (TriangleGlobalNode T (conformingTriangleP1 T).node)]
variable {B : BoundaryData D} (W : EnclosedPCDWind B) {ν : ℝ}

local notation "Fp" => triangularPCDQuotientMatrix T (triangularPCDOseen T ν W)

/-- The correction of the assembled quotient transport about $νI$
acts in the original physical mass norm. -/
theorem triangularPCDQuotientTransport_sub_viscosity_massBound
    (hc : IsPreconnected (D : Set V)) (tr : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 D) {C : ℝ} (hν : 0 < ν) (hC : 0 ≤ C)
    (hP : ∀ u : H[D], poissonVolumeValue u ∈ stokesMeanZeroPressure D →
      ‖poissonVolumeValue u‖ ≤ C * gradNorm u) (x : p[T] → ℝ) :
    enorm Q[T] ((Ap⁻¹ * Fp - ν • 1) *ᵥ x) ≤ C * ‖W.toLp‖ * enorm Q[T] x := by
  let coords := triangularPCDGaugeCoordinates T
  have hz : coords ((Ap⁻¹ * Fp - ν • 1) *ᵥ x) =
      triangularPCDTransportEquiv T hc tr hd W hν (coords x) - ν • coords x := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, map_sub, map_smul]
    exact congrArg (· - ν • coords x) (triangularPCDQuotientTransport_apply T hc tr hd W hν x)
  simp only [triangularPCDQuotientMatrix_pairing]
  change enorm (triangularPCDMass T) (coords ((Ap⁻¹ * Fp - ν • 1) *ᵥ x)).val ≤
    C * ‖W.toLp‖ * enorm (triangularPCDMass T) (coords x).val
  rw [hz]
  exact triangularPCDTransport_sub_viscosity_massBound T hc tr hd W hν hC hP (coords x)

set_option maxHeartbeats 2500000 in
-- The same consistent mass enters the quotient solve and the residual scale.
/-- In the fixed viscous pressure weights, the actual inverse PCD factor
differs from the identity by at most the relative pressure wind size. -/
theorem triangularPCDQuotientPreconditioner_normalized_inv_sub_one_norm_le
    (hc : IsPreconnected (D : Set V)) (tr : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 D) {C : ℝ} (hν : 0 < ν) (hC : 0 ≤ C)
    (hP : ∀ u : H[D], poissonVolumeValue u ∈ stokesMeanZeroPressure D →
      ‖poissonVolumeValue u‖ ≤ C * gradNorm u) :
    let P₀ := ν⁻¹ • Q[T]
    let P := triangularPCDQuotientPreconditioner T ν W
    ‖CFC.sqrt P₀ * P⁻¹ * CFC.sqrt P₀ - 1‖ ≤ C * ‖W.toLp‖ / ν := by
  intro P₀ P
  let R := CFC.sqrt P₀
  let N := Ap⁻¹ * Fp - ν • 1
  have hQ := triangularPCDQuotientMass_posDef T
  have hP₀ := hQ.smul (inv_pos.mpr hν)
  obtain ⟨hA, hF⟩ := triangularPCDQuotientFactors_isUnit T hc tr hd W hν
  have hR : IsUnit R := (pcdOuterSqrt_spec hP₀).1
  have hRd := (isUnit_iff_isUnit_det _).mp hR
  have hscalar : Q[T] = ν • P₀ := by
    change Q[T] = ν • (ν⁻¹ • Q[T])
    rw [smul_smul, mul_inv_cancel₀ hν.ne', one_smul]
  have hi : (ν • P₀)⁻¹ = ν⁻¹ • P₀⁻¹ :=
    Matrix.inv_smul' P₀ (Units.mk0 ν hν.ne') ((isUnit_iff_isUnit_det _).mp hP₀.isUnit)
  have hR₂ : R⁻¹ * R⁻¹ = P₀⁻¹ := (pcdOuterInverseSqrt_spec hP₀).2.2.2
  have hQR : (Q[T])⁻¹ * R = ν⁻¹ • R⁻¹ := by
    rw [hscalar, hi, Matrix.smul_mul, ← hR₂, Matrix.mul_assoc,
      nonsing_inv_mul R hRd, Matrix.mul_one]
  have hp : P⁻¹ = Ap⁻¹ * Fp * (Q[T])⁻¹ :=
    pressureConvectionDiffusionPreconditioner_inv Q[T] Fp Ap hQ.isUnit hF hA
  have hsplit : Ap⁻¹ * Fp = ν • 1 + N := by
    dsimp only [N]
    abel
  have ht : R * ((Ap⁻¹ * Fp) * R⁻¹) = ν • 1 + R * N * R⁻¹ := by
    rw [← Matrix.mul_assoc, hsplit, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_nonsing_inv R hRd]
  have hcor : R * P⁻¹ * R - 1 = ν⁻¹ • (R * N * R⁻¹) := by
    rw [hp, Matrix.mul_assoc, Matrix.mul_assoc (Ap⁻¹ * Fp), hQR, Matrix.mul_smul,
      Matrix.mul_smul, ht, smul_add, smul_smul,
      inv_mul_cancel₀ hν.ne', one_smul, add_sub_cancel_left]
  have hs : ‖R * N * R⁻¹‖ ≤ C * ‖W.toLp‖ := by
    apply pcdOuterNormalizedTransport_norm_le hP₀ N (by positivity)
    intro x
    rw [pcdOuterEnergyNorm_smul Q[T] _ (inv_nonneg.mpr hν.le),
      pcdOuterEnergyNorm_smul Q[T] x (inv_nonneg.mpr hν.le), mul_left_comm (C * ‖W.toLp‖)]
    exact mul_le_mul_of_nonneg_left
      (triangularPCDQuotientTransport_sub_viscosity_massBound T W hc tr hd hν hC hP x)
      (Real.sqrt_nonneg _)
  change ‖R * P⁻¹ * R - 1‖ ≤ _
  rw [hcor, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hν.le), div_eq_mul_inv, mul_comm _ ν⁻¹]
  exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hν.le)

end Pressure

set_option maxHeartbeats 2500000 in
-- Evaluate the physical momentum continuity estimate at zero diffusion.
/-- The actual momentum correction in viscous stiffness coordinates has
operator norm at most the velocity Poincaré number times the relative wind size. -/
theorem triangularPCDVelocity_normalized_sub_one_norm_le
    (hfront : T.FrontierSubsetEdges) {r : ℝ} (hr : 0 ≤ r)
    (hball : (D : Set V) ⊆ Metric.ball 0 r)
    (hA : (stokesTriangleTaylorHoodFullMatrices T hfront).velocity.PosDef)
    {B : BoundaryData D} (W : EnclosedPCDWind B) {ν : ℝ} (hν : 0 < ν) :
    let A := (stokesTriangleTaylorHoodFullMatrices T hfront).velocity
    let F₀ := ν • A
    let U := (CFC.sqrt F₀)⁻¹
    ‖U * triangularPCDVelocityOseen T hfront ν W * U - 1‖ ≤ (2 * r) * ‖W.toLp‖ / ν := by
  intro A F₀ U
  let c := (2 * r) * ‖W.toLp‖
  let N := triangularPCDVelocityConvection T hfront W.toLp
  have hF₀ : F₀.PosDef := hA.smul hν
  have hU : U * F₀ * U = 1 := (pcdOuterInverseSqrt_spec hF₀).2.2.1
  change ‖U * (F₀ + N) * U - 1‖ ≤ c / ν
  rw [Matrix.mul_add, Matrix.add_mul, hU, add_sub_cancel_left]
  apply pcdOuterNormalizedForm_norm_le hF₀ N (by positivity : 0 ≤ c / ν)
  intro x y
  have hn (z : n[hfront] → ℝ) : 0 ≤ energy A z := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg z
  have hv := triangularPCDVelocityOseen_continuity T hfront hr hball hA W
    (ν := 0) le_rfl x y
  simp only [triangularPCDVelocityOseen, zero_smul, zero_add] at hv
  have hb : |y ⬝ᵥ (N *ᵥ x)| ≤ c * enorm A x * enorm A y := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (hn x), Real.sq_sqrt (hn y)]
    exact hv
  have hs (s t : ℝ) : c / ν * (√ν * s) * (√ν * t) = c * s * t := by
    calc
      _ = (c / ν) * (√ν * √ν) * s * t := by ring
      _ = _ := by rw [Real.mul_self_sqrt hν.le, div_mul_cancel₀ _ hν.ne']
  calc
    _ ≤ c * enorm A x * enorm A y := hb
    _ = c / ν * enorm F₀ x * enorm F₀ y := by
      rw [pcdOuterEnergyNorm_smul A x hν.le, pcdOuterEnergyNorm_smul A y hν.le]
      exact (hs _ _).symm

set_option maxHeartbeats 5400000 in
-- Use the original triangular stiffness and the pressure congruence in one system.
/-- Fixed enclosed geometry and the fitted angle and overlap hypotheses
supply the actual small-wind inputs in the triangular velocity and pressure
coordinates. -/
theorem triangularPCD_smallWind_outerInputs
    [IsFiniteMeasure μ[D]]
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ Cᵥ > 0, ∃ Cₚ > 0,
      0 < (1 - √(1 - a / 2)) / (8 * (Cᵥ + Cₚ)) ∧
      ∀ (T : Triangulation D) (hfront : T.FrontierSubsetEdges),
        (stokesTriangleDualGraph T).Connected → 3 ≤ Fintype.card T.elems →
        (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) →
        ∀ (W : EnclosedPCDWind (hD.boundaryData hb)) {ν : ℝ}, 0 < ν →
          let δ := (Cᵥ + Cₚ) * ‖W.toLp‖ / ν
          δ ≤ (1 - √(1 - a / 2)) / 8 →
          let F₀ := ν • (stokesTriangleTaylorHoodFullMatrices T hfront).velocity
          let F := triangularPCDVelocityOseen T hfront ν W
          let B := triangularPCDQuotientDivergence T hfront
          let P₀ := ν⁻¹ • Q[T]
          let P := triangularPCDQuotientPreconditioner T ν W
          PCDOseenOuterInputs F₀ F B P₀ P a δ := by
  obtain ⟨β, hβ, hStokes⟩ := triangularPCDVolumeGauge_stokesSchur_uniform hD hb hc hθ hθ'
  obtain ⟨Cₚ, hCₚ, hP⟩ := enclosedPCD_volumeMean_poincare_lipschitz D hD hb hc
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  let a := min 1 (β ^ 2)
  have ha : 0 < a := lt_min zero_lt_one (sq_pos_of_pos hβ)
  have ha₁ : a ≤ 1 := min_le_left _ _
  have hroot : √(1 - a / 2) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  refine ⟨a, ⟨ha, ha₁⟩, 2 * r, by positivity, Cₚ, hCₚ,
    div_pos (sub_pos.mpr hroot) (by positivity), ?_⟩
  intro T hfront hconn hcard hangle W ν hν δ hδ F₀ F B P₀ P
  let := triangularPCD_nodes_nonempty T hc.nonempty
  let tr := hD.traceFamily hb
  have hd : SobolevEuclidean.HasSmoothDensity 2 2 D := hD.hasSmoothDensity hb ENNReal.ofNat_ne_top
  obtain ⟨hA, hSlo, hShi⟩ := hStokes T hfront hconn hcard hangle
  let A := (stokesTriangleTaylorHoodFullMatrices T hfront).velocity
  have hQ := triangularPCDQuotientMass_posDef T
  have hB (x : p[T] → ℝ) : a * energy Q[T] x ≤ energy (Chapter03.stokesPressureSchur A B) x ∧
      energy (Chapter03.stokesPressureSchur A B) x ≤ 2 * energy Q[T] x := by
    let q := triangularPCDGaugeCoordinates T x
    have hlo := hSlo q.val q.property
    have hhi := hShi q.val
    have hn : 0 ≤ energy Q[T] x := by
      simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg x
    have hs : β ^ 2 * energy Q[T] x ≤ energy (Chapter03.stokesPressureSchur A B) x ∧
        energy (Chapter03.stokesPressureSchur A B) x ≤ energy Q[T] x := by
      simp only [B, triangularPCDQuotientSchur_eq, triangularPCDQuotientMatrix_pairing]
      simpa only [Chapter04.stokesPressureSchur, Chapter03.stokesPressureSchur, add_zero] using
        And.intro hlo hhi
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hn).trans hs.1,
      hs.2.trans (by linarith)⟩
  obtain ⟨hAp, hFp⟩ := triangularPCDQuotientFactors_isUnit T hc.isPreconnected tr hd W hν
  have hPc : IsUnit P :=
    (hQ.isUnit.mul (isUnit_nonsing_inv_iff.mpr hFp)).mul hAp
  have hE := triangularPCDVelocity_normalized_sub_one_norm_le T hfront hr.le hball hA W hν
  have hR := triangularPCDQuotientPreconditioner_normalized_inv_sub_one_norm_le
    T W hc.isPreconnected tr hd hν hCₚ.le hP
  have hCvδ : (2 * r) * ‖W.toLp‖ / ν ≤ δ := by
    apply div_le_div_of_nonneg_right _ hν.le
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCₚ.le) (norm_nonneg _)
  have hCpδ : Cₚ * ‖W.toLp‖ / ν ≤ δ := by
    apply div_le_div_of_nonneg_right _ hν.le
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)
  exact ⟨hA.smul hν, hQ.smul (inv_pos.mpr hν), hPc, ha, ha₁, hδ,
    pcdOuter_viscousRayleighBounds hA B hν hB, hE.trans hCvδ, hR.trans hCpδ⟩

/-- The actual right triangular saddle and pressure Schur solves have
mesh-uniform weighted outer GMRES for sufficiently small relative wind.
The rate uses the full saddle residual in viscous stiffness and physical
pressure-mass coordinates. Multiplying the pressure residual weight by
$a/16$ also yields a positive real-part bound for the full complex
numerical range. -/
theorem triangularPCD_smallWind_outerGMRES
    [IsFiniteMeasure μ[D]]
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ Cᵥ > 0, ∃ Cₚ > 0,
      0 < (1 - √(1 - a / 2)) / (8 * (Cᵥ + Cₚ)) ∧
      ∀ (T : Triangulation D) (hfront : T.FrontierSubsetEdges),
        (stokesTriangleDualGraph T).Connected → 3 ≤ Fintype.card T.elems →
        (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) →
        ∀ (W : EnclosedPCDWind (hD.boundaryData hb)) {ν : ℝ}, 0 < ν →
          let δ := (Cᵥ + Cₚ) * ‖W.toLp‖ / ν
          δ ≤ (1 - √(1 - a / 2)) / 8 →
          let F₀ := ν • (stokesTriangleTaylorHoodFullMatrices T hfront).velocity
          let F := triangularPCDVelocityOseen T hfront ν W
          let B := triangularPCDQuotientDivergence T hfront
          let P₀ := ν⁻¹ • Q[T]
          let P := triangularPCDQuotientPreconditioner T ν W
          PCDOseenOuterWeightedBounds F₀ F B P₀ P a δ := by
  obtain ⟨a, ha, Cv, hCv, Cp, hCp, htol, hmesh⟩ :=
    triangularPCD_smallWind_outerInputs hD hb hc hθ hθ'
  refine ⟨a, ha, Cv, hCv, Cp, hCp, htol, ?_⟩
  intro T hfront hconn hcard hangle W ν hν δ hw F₀ F B P₀ P
  exact (hmesh T hfront hconn hcard hangle W hν hw).weightedBounds

set_option maxHeartbeats 2000000 in
-- Unfold the original right-preconditioned saddle matrix in its own coordinates.
/-- The triangular weighted certificate bounds the numerical range of
the original Chapter 9 triangular PCD right-preconditioned matrix. -/
theorem triangularPCDOuterWeightedBounds_numericalRange
    (hfront : T.FrontierSubsetEdges) {B : BoundaryData D} {ν a δ : ℝ}
    (W : EnclosedPCDWind B)
    (h : PCDOseenOuterWeightedBounds
      (ν • (stokesTriangleTaylorHoodFullMatrices T hfront).velocity)
      (triangularPCDVelocityOseen T hfront ν W) (triangularPCDQuotientDivergence T hfront)
      (ν⁻¹ • Q[T]) (triangularPCDQuotientPreconditioner T ν W) a δ) :
    let weight := pcdOuterNumericalRangeScaling
      (ν • (stokesTriangleTaylorHoodFullMatrices T hfront).velocity) (ν⁻¹ • Q[T]) a
    ∀ ζ ∈ (complexify (weight * triangularPCDRightPreconditioned T hfront ν W *
      weight⁻¹)).toEuclideanLin.numericalRange, a / 4 ≤ ζ.re := by
  unfold triangularPCDRightPreconditioned
  exact h.2.2

end
end ElmanSilvesterWathen.Chapter09
