/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.BoundedWindPCDAnnulus
import NumlibSurface.ElmanSilvesterWathen.Chapter09.TriangularEnclosedPCDQuotientMatrices
import NumlibSurface.ElmanSilvesterWathen.Chapter09.TriangularEnclosedPCDVelocity

/-!
# A uniform spectral annulus for enclosed triangular Taylor–Hood PCD

The operator acts on the full no-slip velocity space and the physical
pressure quotient. The momentum and pressure operators use the same
conservative tangential wind. The inner radius is positive for every finite
wind norm cap and positive viscosity.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 Matrix MeasureTheory Module Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal Matrix

noncomputable section

local notation "V" => FlowSpace 2

local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))
local macro "enorm" ppSpace A:term:max ppSpace x:term:max : term =>
  `(√(energy $A $x))

variable {D : Opens V}

local notation "p[" T "]" => Fin (finrank ℝ (triangularPCDVolumeGauge T))
local notation "n[" T "," h "]" => Fin (finrank ℝ (stokesTriangleP2Velocity T h))

/-- The right-preconditioned physical Oseen system for enclosed triangular
Taylor–Hood, with the full velocity basis and the pressure quotient by constants. -/
def triangularPCDRightPreconditioned (T : Triangulation D) (hfront : T.FrontierSubsetEdges)
    {B : BoundaryData D} (ν : ℝ) (W : EnclosedPCDWind B) :
    Matrix (n[T,hfront] ⊕ p[T]) (n[T,hfront] ⊕ p[T]) ℝ :=
  let F := triangularPCDVelocityOseen T hfront ν W
  let Bq := triangularPCDQuotientDivergence T hfront
  let P := triangularPCDQuotientPreconditioner T ν W
  navierStokesSystemMatrix F Bq 0 * (navierStokesBlockTriangular F Bq P)⁻¹

/-- The left-preconditioned pressure Schur matrix of the same physical
triangular Taylor–Hood system. -/
def triangularPCDPreconditionedSchur (T : Triangulation D) (hfront : T.FrontierSubsetEdges)
    {B : BoundaryData D} (ν : ℝ) (W : EnclosedPCDWind B) : Matrix p[T] p[T] ℝ :=
  (triangularPCDQuotientPreconditioner T ν W)⁻¹ *
    Chapter03.stokesPressureSchur (triangularPCDVelocityOseen T hfront ν W)
      (triangularPCDQuotientDivergence T hfront)

set_option maxHeartbeats 5000000 in
-- The full physical velocity basis and pressure quotient carry different finite index types.
open scoped Classical in
/-- **Theorem 9.9** of [elman2014finite] for physical enclosed triangular
Taylor–Hood. On a bounded connected Lipschitz enclosure, fixed lower angle
and connected three-cell cover give a common positive annulus for the
complex spectrum of the actual right-preconditioned Oseen system.
The pressure spectrum has the same bounds before including the velocity
eigenvalue at one. The wind norm cap can be any nonnegative real number. -/
theorem triangularPCD_boundedWind_spectrum_annulus
    [IsFiniteMeasure (volume.restrict (D : Set V))]
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ β > 0, ∃ Cₚ > 0, ∃ Cᵥ > 0,
      ∀ (ω : ℝ) (_hω : 0 ≤ ω) {ν : ℝ} (_hν : 0 < ν)
        (T : Triangulation D) (hfront : T.FrontierSubsetEdges),
        (stokesTriangleDualGraph T).Connected → 3 ≤ Fintype.card T.elems →
        (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) →
        ∀ (W : EnclosedPCDWind (hD.boundaryData hb)) (_hW : ‖W.toLp‖ ≤ ω),
          let L := ν + Cᵥ * ω
          let lower := (ν / (1 + Cₚ * ω / ν)) * (ν * β ^ 2 / L ^ 2)
          let upper := (ν + Cₚ * ω) * (1 / ν)
          0 < lower ∧
            (∀ μ ∈ spectrum ℂ (complexify (triangularPCDRightPreconditioned T hfront ν W)),
              min 1 lower ≤ ‖μ‖ ∧ ‖μ‖ ≤ max 1 upper) ∧
            (∀ μ ∈ spectrum ℂ (complexify (triangularPCDPreconditionedSchur T hfront ν W)),
              lower ≤ ‖μ‖ ∧ ‖μ‖ ≤ upper) := by
  obtain ⟨β, hβ, hStokes⟩ := triangularPCDVolumeGauge_stokesSchur_uniform hD hb hc hθ hθ'
  obtain ⟨Cₚ, hCₚ, hTransport⟩ := triangularPCDTransport_uniform_massBounds hD hb hc
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  refine ⟨β, hβ, Cₚ, hCₚ, 2 * r, by positivity, ?_⟩
  intro ω hω ν hν T hfront hconn hcard hangle W hW L lower upper
  let := triangularPCD_nodes_nonempty T hc.nonempty
  let tr := hD.traceFamily hb
  have hd : SobolevEuclidean.HasSmoothDensity 2 2 D := hD.hasSmoothDensity hb ENNReal.ofNat_ne_top
  let K := stokesTriangleTaylorHoodFullMatrices T hfront
  let F := triangularPCDVelocityOseen T hfront ν W
  let Bq := triangularPCDQuotientDivergence T hfront
  let Q := triangularPCDQuotientMatrix T (triangularPCDMass T)
  let Ap := triangularPCDQuotientMatrix T (triangularPCDLaplacian T)
  let Fp := triangularPCDQuotientMatrix T (triangularPCDOseen T ν W)
  let a := ν / (1 + Cₚ * ω / ν)
  let b := ν + Cₚ * ω
  have hL : 0 < L := by dsimp only [L]; positivity
  have ha : 0 < a := by dsimp only [a]; positivity
  have hbd : 0 ≤ b := by dsimp only [b]; positivity
  obtain ⟨hA, hSlo, hShi⟩ := hStokes T hfront hconn hcard hangle
  have hS (x : p[T] → ℝ) :
      β ^ 2 * energy Q x ≤ energy (Chapter03.stokesPressureSchur K.velocity Bq) x ∧
        energy (Chapter03.stokesPressureSchur K.velocity Bq) x ≤ (1 : ℝ) ^ 2 * energy Q x := by
    let q := triangularPCDGaugeCoordinates T x
    change β ^ 2 * energy Q x ≤
      energy (Chapter03.stokesPressureSchur K.velocity
        (triangularPCDQuotientDivergence T hfront)) x ∧ _
    simp only [Bq, triangularPCDQuotientSchur_eq, Q, triangularPCDQuotientMatrix_pairing, one_pow,
      one_mul]
    simpa only [Chapter04.stokesPressureSchur, Chapter03.stokesPressureSchur, add_zero] using
      And.intro (hSlo q.val q.property) (hShi q.val)
  have hcoer (v : n[T,hfront] → ℝ) : ν * energy K.velocity v ≤ energy F v :=
    (triangularPCDVelocityOseen_energy T hfront tr hd ν W v).ge
  have hcont (u v : n[T,hfront] → ℝ) :
      (v ⬝ᵥ (F *ᵥ u)) ^ 2 ≤ L ^ 2 * energy K.velocity u * energy K.velocity v := by
    refine (triangularPCDVelocityOseen_continuity T hfront hr.le hball hA W hν.le u v).trans ?_
    have hn (x : n[T,hfront] → ℝ) : 0 ≤ energy K.velocity x := by
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg x
    have hL' : ν + (2 * r) * ‖W.toLp‖ ≤ L :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hW (by positivity))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hL' 2) (hn u)) (hn v)
  have hdenom : 1 + Cₚ * ‖W.toLp‖ / ν ≤ 1 + Cₚ * ω / ν := by
    gcongr
  have ha' : a ≤ ν / (1 + Cₚ * ‖W.toLp‖ / ν) :=
    div_le_div_of_nonneg_left hν.le (by positivity) hdenom
  have hb' : ν + Cₚ * ‖W.toLp‖ ≤ b :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hW hCₚ.le)
  have hT (x : p[T] → ℝ) :
      a * enorm Q x ≤ enorm Q ((Ap⁻¹ * Fp) *ᵥ x) ∧
        enorm Q ((Ap⁻¹ * Fp) *ᵥ x) ≤ b * enorm Q x := by
    let q := triangularPCDGaugeCoordinates T x
    have hx := hTransport T tr hd W hν q
    simp only [Q, triangularPCDQuotientMatrix_pairing, Ap, Fp,
      triangularPCDQuotientTransport_apply T hc.isPreconnected tr hd W hν]
    exact ⟨(mul_le_mul_of_nonneg_right ha' (Real.sqrt_nonneg _)).trans hx.1,
      hx.2.trans (mul_le_mul_of_nonneg_right hb' (Real.sqrt_nonneg _))⟩
  have hQ : Q.PosDef := triangularPCDQuotientMass_posDef T
  obtain ⟨hAp, hFp⟩ := triangularPCDQuotientFactors_isUnit T hc.isPreconnected tr hd W hν
  refine ⟨by positivity, ?_, ?_⟩
  · intro μ hμ
    have h := pcd_triangular_spectrum_annulus hA hQ Bq hν hL (Γ := 1) zero_le_one hcoer hcont
      hS Ap Fp hAp hFp ha hbd hβ hT hμ
    simpa only [one_pow] using h.2
  · intro μ hμ
    have hInv : (triangularPCDQuotientPreconditioner T ν W)⁻¹ = Ap⁻¹ * Fp * Q⁻¹ :=
      pressureConvectionDiffusionPreconditioner_inv Q Fp Ap hQ.isUnit hFp hAp
    rw [triangularPCDPreconditionedSchur, hInv, Matrix.mul_assoc] at hμ
    have h := pcd_pressure_spectrum_annulus hA hQ Bq hν hL (Γ := 1) zero_le_one hcoer hcont
      hS (Ap⁻¹ * Fp) ha.le hbd hT hμ
    simpa only [one_pow] using h

end
end ElmanSilvesterWathen.Chapter09
