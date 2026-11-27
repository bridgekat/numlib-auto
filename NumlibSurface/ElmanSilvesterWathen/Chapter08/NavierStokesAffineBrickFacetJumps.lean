/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.TraceComparison
import Numlib.MeasureTheory.Integral.Bochner.Involution
import NumlibSurface.ElmanSilvesterWathen.Chapter03.AffineBrickFacetIncidence
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesObliqueBrickResidual

/-! # Physical traction jumps in the affine brick Navier–Stokes residual -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 Filter MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonBrickMesh Ω I)

local notation "E" => StokesAffineBrickFacetIncidence I
local notation "F" => StokesAffineBrickFacetIncidence.partner M
local notation "H[" k "," D "]" => SobolevEuclidean 3 k 2 D
local notation "K[" i "]" => M.partition.cell i
local notation "B[" i "]" => navierStokesAffineBrickBoundaryData M i
local notation "T[" i "]" => navierStokesAffineBrickTraceFamily M i
local notation "a[" e "]" => StokesAffineBrickFacetIncidence.areaMeasure M e
local notation "P" => navierStokesBrickPartition M
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

omit [Fintype I] in
private theorem incidenceMeasure_le (e : E) : a[e] ≤ B[e.1].σ := by
  have hσ : B[e.1].σ = ∑ s : Fin 3 × Bool, a[(e.1, s)] := rfl
  rw [hσ, ← Measure.sum_fintype]
  exact Measure.le_sum (fun s : Fin 3 × Bool => a[(e.1, s)]) e.2

private abbrev incidenceTrace (e : E) (v : H[1,Ω]) : Lp ℝ 2 B[e.1].σ :=
  T[e.1].traceL 2 p₂ (navierStokesPartitionCellTest P e.1 v)

private abbrev incidenceTraction (ν : ℝ) (w : ∀ i, Fin 3 → H[2,K[i]]) (p : ∀ i, H[1,K[i]])
    (k : Fin 3) (e : E) : Lp ℝ 2 B[e.1].σ :=
  navierStokesOutwardTraction T[e.1] ν (w e.1) (p e.1) k

set_option maxHeartbeats 1500000 in
-- Both restrictions of the ambient test use the same physical facet measure.
/-- On a common affine brick facet the two Sobolev test traces agree almost
everywhere for the physical area measure. -/
theorem navierStokesAffineBrickFacetTrace_partner
    (hd : SobolevEuclidean.HasSmoothDensity 3 2 Ω) (e : E) (v : H[1,Ω]) :
    (incidenceTrace M (F e) v : V → ℝ) =ᵐ[a[e]] incidenceTrace M e v :=
  BoundaryData.TraceFamily.traces_match_of_smoothDensity hd
    (M.cell_le (F e).1) (M.cell_le e.1) T[(F e).1] T[e.1]
    (StokesAffineBrickFacetIncidence.areaMeasure_partner M e ▸
      incidenceMeasure_le M (F e))
    (incidenceMeasure_le M e) v

/-- Each interior incidence contributes half the sum of the two outward
tractions. Each exterior incidence contributes its full outward traction. -/
def navierStokesAffineBrickFacetHalfJump (ν : ℝ)
    (w : ∀ i, Fin 3 → H[2,K[i]]) (p : ∀ i, H[1,K[i]]) (k : Fin 3) (e : E) (x : V) : ℝ :=
  (incidenceTraction M ν w p k e x + incidenceTraction M ν w p k (F e) x) / 2

set_option maxHeartbeats 1600000 in
-- Reindex the paired integral by the physical incidence involution.
/-- The physical facet half-jump assembly equals the sum of the unpaired
outward traction integrals. -/
theorem navierStokesAffineBrickFacetPairing_eq
    (hd : SobolevEuclidean.HasSmoothDensity 3 2 Ω) (ν : ℝ)
    (w : ∀ i, Fin 3 → H[2,K[i]]) (p : ∀ i, H[1,K[i]]) (k : Fin 3) (v : H[1,Ω]) :
    (∑ e : E, ∫ x, navierStokesAffineBrickFacetHalfJump M ν w p k e x *
      incidenceTrace M e v x ∂a[e]) =
    ∑ i, ∑ r : Fin 3 × Bool, ∫ x, incidenceTraction M ν w p k (i, r) x *
      incidenceTrace M (i, r) v x ∂a[(i,r)] := by
  let f : E ≃ E := ⟨F, F, StokesAffineBrickFacetIncidence.partner_involutive M,
    StokesAffineBrickFacetIncidence.partner_involutive M⟩
  let t (e : E) := (incidenceTraction M ν w p k e : V → ℝ)
  let s (e : E) := (incidenceTrace M e v : V → ℝ)
  have he := sum_integral_average_mul_eq f (fun e : E => a[e]) t s
    (StokesAffineBrickFacetIncidence.areaMeasure_partner M)
    (fun e => navierStokesAffineBrickFacetTrace_partner M hd e v)
    (fun e => (Lp.memLp (incidenceTraction M ν w p k e)).mono_measure
      (incidenceMeasure_le M e))
    (fun e => (Lp.memLp (incidenceTrace M e v)).mono_measure
      (incidenceMeasure_le M e))
  exact he.trans (Fintype.sum_prod_type (fun e : E => ∫ x, t e x * s e x ∂a[e]))

/-- The affine brick Navier–Stokes residual assembled with the two cell
volume terms and the physical traction half-jumps. -/
def navierStokesAffineBrickJumpResidual (ν : ℝ) (f : Fin 3 → StokesPressure Ω)
    (w : ∀ i, Fin 3 → H[2,K[i]]) (p : ∀ i, H[1,K[i]])
    (v : StokesVelocity Ω) (q : StokesPressure Ω) : ℝ :=
  (∑ i, (
    let R := navierStokesCellResiduals (navierStokesBrickCellEmbedding M i) ν
      (fun k => navierStokesPartitionCellL2 P i (f k)) (w i) (p i)
    (∑ k, Elliptic.load K[i] (R.1 k) (navierStokesPartitionCellTest P i (v k))) +
      ⟪R.2, navierStokesPartitionCellL2 P i q⟫_ℝ)) -
    ∑ k : Fin 3, ∑ e : E, ∫ x, navierStokesAffineBrickFacetHalfJump M ν w p k e x *
      incidenceTrace M e (v k) x ∂a[e]

set_option maxHeartbeats 2200000 in
-- Sum the same volume terms, and swap the cell and component sums for the flux.
/-- The jump formulation and the single-incidence facet formulation are
identical on every conforming velocity and pressure test. -/
theorem navierStokesAffineBrickJumpResidual_eq
    (hd : SobolevEuclidean.HasSmoothDensity 3 2 Ω) (ν : ℝ) (f : Fin 3 → StokesPressure Ω)
    (w : ∀ i, Fin 3 → H[2,K[i]]) (p : ∀ i, H[1,K[i]])
    (v : StokesVelocity Ω) (q : StokesPressure Ω) :
    navierStokesAffineBrickJumpResidual M ν f w p v q =
      navierStokesAffineBrickFacetResidual M ν f w p v q := by
  unfold navierStokesAffineBrickJumpResidual navierStokesAffineBrickFacetResidual
  simp_rw [navierStokesAffineBrickFacetPairing_eq M hd]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

set_option maxHeartbeats 2600000 in
-- The ambient extension property supplies both the convection embedding and trace density.
/-- **Equations (8.62)–(8.63)** of [elman2014finite] on physical fitted
affine bricks with triquadratic velocity and discontinuous affine pressure. -/
theorem equation_8_63_affine_brick_jumps
    (hΩ : IsSobolevExtensionDomain 3 2 Ω) {ν : ℝ} (f : Fin 3 → StokesPressure Ω)
    {σ : Measure V} (D : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ)
    {gD : StokesBoundaryValues σ} (ℓN : StokesVelocity Ω →L[ℝ] ℝ)
    {u : StokesVelocity Ω} {p : StokesPressure Ω}
    (hu : IsWeakNavierStokesForLoad Ω (NavierStokesL4Embedding.ofExtensionThree hΩ) D gD ν
      (navierStokesLoad Ω f + ℓN) u p)
    (uh : StokesVelocity Ω) (ph : StokesPressure Ω)
    (hw : ∀ k, uh k ∈ LinearMap.range
      ((M.nodalAssembly poissonQ2BrickFamily).sobolevInterpolate (by decide) 2))
    (hp : ph ∈ stokesBrickPMinusOne M) :
    ∃ (w : ∀ i, Fin 3 → H[2,K[i]]) (r : ∀ i, H[1,K[i]]),
      (∀ i k, stokesVelocityOfH2 K[i] (w i) k = navierStokesPartitionCellTest P i (uh k)) ∧
      (∀ i, weakDeriv (r i) 0 = navierStokesPartitionCellL2 P i ph) ∧
      ∀ (v : StokesVelocity Ω) (q : StokesPressure Ω), D v = 0 →
        navierStokesStokesForm Ω ν (u - uh) (p - ph) v q +
          convectionDifference Ω (NavierStokesL4Embedding.ofExtensionThree hΩ) uh (u - uh) v =
          navierStokesAffineBrickJumpResidual M ν f w r v q + ℓN v := by
  obtain ⟨w, r, hwt, hpt, h⟩ := equation_8_63_affine_brick_facets M
    (NavierStokesL4Embedding.ofExtensionThree hΩ) f D ℓN hu uh ph hw hp
  refine ⟨w, r, hwt, hpt, fun v q hv => ?_⟩
  rw [h v q hv, navierStokesAffineBrickJumpResidual_eq M (hΩ.hasSmoothDensity p₂)]

end

end ElmanSilvesterWathen.Chapter08
