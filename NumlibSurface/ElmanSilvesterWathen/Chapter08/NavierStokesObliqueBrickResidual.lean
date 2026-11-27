/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.AffineBrickTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesBrickResidual

/-! # Physical outward facet tractions in the affine brick residual -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 MeasureTheory TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} (M : PoissonBrickMesh Ω I)
local notation "K[" i "]" => M.partition.cell i
local notation "H[" k "," D "]" => SobolevEuclidean 3 k 2 D
local notation "P" => navierStokesBrickPartition M
local notation "Side" => Fin 3 × Bool

/-- Each affine cell carries the physical six-facet boundary measure and
the signed normalized affine-covector normal. -/
def navierStokesAffineBrickBoundaryData (i : I) : BoundaryData K[i] :=
  StokesAffineBrick.boundaryData (M.linear i) (M.origin i)

/-- The Sobolev trace family on the actual affine brick cell. -/
def navierStokesAffineBrickTraceFamily (i : I) :
    (navierStokesAffineBrickBoundaryData M i).TraceFamily :=
  StokesAffineBrick.traceFamily (M.linear i) (M.origin i)

local notation "T[" i "]" => navierStokesAffineBrickTraceFamily M i
local notation "B[" i "]" => navierStokesAffineBrickBoundaryData M i
local notation "a[" i "," r "]" => StokesAffineBrick.faceMeasure (M.linear i) (M.origin i) r
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

private theorem boundaryPairing_eq_sum_facets (i : I) (t v : Lp ℝ 2 B[i].σ) :
    ⟪t, v⟫_ℝ = ∑ r : Side, ∫ x, t x * v x ∂a[i,r] := by
  have hσ : B[i].σ = ∑ r : Side, a[i,r] := rfl
  rw [L2.inner_eq_integral_mul]
  refine (congrArg (fun m : Measure V => ∫ x, t x * v x ∂m) hσ).trans ?_
  have hle (r : Side) : a[i,r] ≤ B[i].σ := by
    rw [hσ, ← Measure.sum_fintype]
    exact Measure.le_sum _ r
  exact integral_finsetSum_measure fun r _ =>
    ((Lp.memLp t).mono_measure (hle r)).integrable_mul
      ((Lp.memLp v).mono_measure (hle r))

variable [Fintype I]

/-- The two volume residuals and the outward traction on each physical
facet of the affine brick mesh. -/
def navierStokesAffineBrickFacetResidual (ν : ℝ) (f : Fin 3 → StokesPressure Ω)
    (w : ∀ i, Fin 3 → H[2,K[i]]) (p : ∀ i, H[1,K[i]])
    (v : StokesVelocity Ω) (q : StokesPressure Ω) : ℝ :=
  ∑ i, (
    let R := navierStokesCellResiduals (navierStokesBrickCellEmbedding M i) ν
      (fun k => navierStokesPartitionCellL2 P i (f k)) (w i) (p i)
    (∑ k, (
      let s := navierStokesPartitionCellTest P i (v k)
      let t := navierStokesOutwardTraction T[i] ν (w i) (p i) k
      Elliptic.load K[i] (R.1 k) s -
        ∑ r : Side, ∫ x, t x * (T[i].traceL 2 p₂ s) x ∂a[i,r])) +
      ⟪R.2, navierStokesPartitionCellL2 P i q⟫_ℝ)

set_option maxHeartbeats 1600000 in
-- The same cell test occurs in the boundary pairing and all six facet pairings.
/-- The affine brick facet assembly equals the finite partition residual. -/
theorem navierStokesAffineBrickFacetResidual_eq (ν : ℝ) (f : Fin 3 → StokesPressure Ω)
    (w : ∀ i, Fin 3 → H[2,K[i]]) (p : ∀ i, H[1,K[i]])
    (v : StokesVelocity Ω) (q : StokesPressure Ω) :
    navierStokesAffineBrickFacetResidual M ν f w p v q =
      navierStokesPartitionResidual P (navierStokesBrickCellEmbedding M)
        (navierStokesAffineBrickTraceFamily M) ν f w p v q := by
  unfold navierStokesAffineBrickFacetResidual navierStokesPartitionResidual
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  refine congrArg (fun z : ℝ => z + _) (Finset.sum_congr rfl fun k _ => ?_)
  let s := navierStokesPartitionCellTest P i (v k)
  let t := navierStokesOutwardTraction T[i] ν (w i) (p i) k
  change _ - (∑ r : Side, ∫ x, t x * (T[i].traceL 2 p₂ s) x ∂a[i,r]) =
    _ - ⟪t, T[i].traceL 2 p₂ s⟫_ℝ
  rw [boundaryPairing_eq_sum_facets M i]
  rfl


set_option maxHeartbeats 2600000 in
-- Specialize the established broken trial representatives to the actual affine cell traces.
/-- **Equation (8.63)** of [elman2014finite] on fitted affine bricks,
including cells with oblique faces. The Q₂–P₋₁ residual uses the actual
Gram-scaled facet areas, outward normals, and weak Sobolev traces. -/
theorem equation_8_63_affine_brick_facets
    (A : NavierStokesL4Embedding Ω) {ν : ℝ} (f : Fin 3 → StokesPressure Ω)
    {σ : Measure V} (D : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ)
    {gD : StokesBoundaryValues σ} (ℓN : StokesVelocity Ω →L[ℝ] ℝ)
    {u : StokesVelocity Ω} {p : StokesPressure Ω}
    (hu : IsWeakNavierStokesForLoad Ω A D gD ν (navierStokesLoad Ω f + ℓN) u p)
    (uh : StokesVelocity Ω) (ph : StokesPressure Ω)
    (hw : ∀ k, uh k ∈ LinearMap.range
      ((M.nodalAssembly poissonQ2BrickFamily).sobolevInterpolate (by decide) 2))
    (hp : ph ∈ stokesBrickPMinusOne M) :
    ∃ (w : ∀ i, Fin 3 → H[2,K[i]]) (r : ∀ i, H[1,K[i]]),
      (∀ i k, stokesVelocityOfH2 K[i] (w i) k = navierStokesPartitionCellTest P i (uh k)) ∧
      (∀ i, SobolevMultiIndex.weakDeriv (r i) 0 = navierStokesPartitionCellL2 P i ph) ∧
      ∀ (v : StokesVelocity Ω) (q : StokesPressure Ω), D v = 0 →
        navierStokesStokesForm Ω ν (u - uh) (p - ph) v q +
          convectionDifference Ω A uh (u - uh) v =
          navierStokesAffineBrickFacetResidual M ν f w r v q + ℓN v := by
  obtain ⟨w, r, hwt, hpt, h⟩ := equation_8_63_affine_bricks M A f D ℓN hu
    (navierStokesAffineBrickTraceFamily M) uh ph hw hp
  refine ⟨w, r, hwt, hpt, fun v q hv => ?_⟩
  rw [h v q hv, navierStokesAffineBrickFacetResidual_eq M]

end

end ElmanSilvesterWathen.Chapter08
