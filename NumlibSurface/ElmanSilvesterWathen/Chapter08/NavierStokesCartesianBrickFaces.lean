/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.TraceComparison
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickPhysicalTraceFamily
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesBrickResidual

/-! # Oriented three-dimensional Navier–Stokes face traction pairings -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 Filter MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
local notation "H[" k "," G "]" => SobolevEuclidean 3 k 2 G
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {Ω : Opens (FlowSpace 3)} {I : Type*} {M : PoissonBrickMesh Ω I}
variable (C : ∀ i : I, StokesBrickCartesianCell M i)

local notation "K[" i "]" => M.partition.cell i
local notation "B[" i "]" => StokesBrickCartesianCell.boundaryData (C i)
local notation "t[" i "]" => StokesBrickCartesianCell.traceFamily (C i)
local notation "E" => I × (Fin 3 × Bool)
local notation "λ[" e "]" =>
  StokesBrickCartesianCell.faceMeasure (C (Prod.fst e)) (Prod.snd e)

/-- A conforming pairing identifies two incidences of the same open face.
A face with a single incidence can be a fixed point. -/
structure NavierStokesCartesianBrickFacePairing where
  partner : Equiv.Perm E
  involutive : Function.Involutive partner
  measure_eq (e : E) : λ[e] = λ[partner e]

variable (F : NavierStokesCartesianBrickFacePairing C)

private abbrev cellTrace (e : E) (v : H[1,Ω]) : Lp ℝ 2 B[e.1].σ :=
  t[e.1].traceL 2 p₂
    (restrictL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis 1 2 volume (M.cell_le e.1) v)

/-- Both incidence traces of an ambient physical test agree on the paired face. -/
theorem navierStokesCartesianBrick_faceTrace_partner
    (hd : SobolevEuclidean.HasSmoothDensity 3 2 Ω) (e : E) (v : H[1,Ω]) :
    (cellTrace C (F.partner e) v : V → ℝ) =ᵐ[λ[e]] cellTrace C e v := by
  exact BoundaryData.TraceFamily.traces_match_of_smoothDensity hd
    (M.cell_le (F.partner e).1) (M.cell_le e.1) t[(F.partner e).1] t[e.1]
    (by rw [F.measure_eq e]; exact
      (C (F.partner e).1).faceMeasure_le_surfaceMeasure (F.partner e).2)
    ((C e.1).faceMeasure_le_surfaceMeasure e.2) v

private abbrev traction (ν : ℝ) (w : ∀ i : I, Fin 3 → H[2,K[i]])
    (p : ∀ i : I, H[1,K[i]]) (k : Fin 3) (e : E) : Lp ℝ 2 B[e.1].σ :=
  navierStokesOutwardTraction t[e.1] ν (w e.1) (p e.1) k

/-- The two outward physical tractions give a half-jump on either interior
incidence. A fixed incidence retains its full outward traction. -/
def navierStokesCartesianBrickFaceHalfJump (ν : ℝ)
    (w : ∀ i, Fin 3 → H[2,K[i]]) (p : ∀ i, H[1,K[i]]) (k : Fin 3) (e : E) (x : V) : ℝ :=
  (traction C ν w p k e x + traction C ν w p k (F.partner e) x) / 2

private theorem brickInner_eq_sum_faces (i : I) (r v : Lp ℝ 2 B[i].σ) :
    ⟪r, v⟫_ℝ = ∑ a : Fin 3 × Bool, ∫ x, r x * v x ∂(C i).faceMeasure a := by
  have hσ := (C i).boundaryData_measure
  rw [L2.inner_eq_integral_mul]
  refine (congrArg (fun m => ∫ x, r x * v x ∂m) hσ).trans ?_
  exact integral_finsetSum_measure fun a _ =>
    ((Lp.memLp r).mono_measure ((C i).faceMeasure_le_surfaceMeasure a)).integrable_mul
      ((Lp.memLp v).mono_measure ((C i).faceMeasure_le_surfaceMeasure a))

variable [Fintype I]

set_option maxHeartbeats 3800000 in
-- Use the same area measure for both incidence traces before summing the pairings.
/-- Summing the physical face half-jumps weighted by the test trace gives
the cell outward traction pairing on the entire Cartesian brick mesh. -/
theorem navierStokesCartesianBrick_facePairing_eq
    (hd : SobolevEuclidean.HasSmoothDensity 3 2 Ω) (ν : ℝ)
    (w : ∀ i, Fin 3 → H[2,K[i]]) (p : ∀ i, H[1,K[i]]) (k : Fin 3) (v : H[1,Ω]) :
    (∑ e : E, ∫ x, navierStokesCartesianBrickFaceHalfJump C F ν w p k e x *
      cellTrace C e v x ∂λ[e]) =
      ∑ i, ⟪navierStokesOutwardTraction t[i] ν (w i) (p i) k,
        t[i].traceL 2 p₂ (navierStokesPartitionCellTest (navierStokesBrickPartition M) i v)⟫_ℝ := by
  let τ (e : E) : V → ℝ := traction C ν w p k e
  let s (e : E) : V → ℝ := cellTrace C e v
  let a (e : E) := ∫ x, τ e x * s e x ∂λ[e]
  have hτ (e : E) : MemLp (τ e) 2 λ[e] :=
    (Lp.memLp (traction C ν w p k e)).mono_measure ((C e.1).faceMeasure_le_surfaceMeasure e.2)
  have hs (e : E) : MemLp (s e) 2 λ[e] :=
    (Lp.memLp (cellTrace C e v)).mono_measure ((C e.1).faceMeasure_le_surfaceMeasure e.2)
  calc
    _ = ∑ e : E, (a e + a (F.partner e)) / 2 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      have h := navierStokesCartesianBrick_faceTrace_partner C F hd e v
      have hm : MemLp (τ (F.partner e)) 2 λ[e] := (F.measure_eq e).symm ▸ hτ (F.partner e)
      have hc : (∫ x, τ (F.partner e) x * s e x ∂λ[e]) = a (F.partner e) := by
        unfold a
        rw [← F.measure_eq e]
        exact integral_congr_ae (EventuallyEq.rfl.mul h.symm)
      change (∫ x, ((τ e x + τ (F.partner e) x) / 2) * s e x ∂λ[e]) = _
      simp_rw [div_mul_eq_mul_div, add_mul]
      rw [integral_div]
      congr 1
      calc
        _ = a e + ∫ x, τ (F.partner e) x * s e x ∂λ[e] :=
          integral_add ((hτ e).integrable_mul (hs e)) (hm.integrable_mul (hs e))
        _ = _ := by rw [hc]
    _ = ∑ e : E, a e := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp F.partner a]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type a]
      exact Finset.sum_congr rfl fun i _ =>
        (brickInner_eq_sum_faces C i (traction C ν w p k (i, 0, false))
          (cellTrace C (i, 0, false) v)).symm

local notation "P" => navierStokesBrickPartition M
local notation "Acell" => navierStokesBrickCellEmbedding M

/-- On each brick the momentum and divergence residuals are paired with
the cell restrictions. Every face incidence contributes its oriented
half-jump, with a full traction at a fixed incidence. -/
def navierStokesCartesianBrickFaceResidual (ν : ℝ) (f : Fin 3 → StokesPressure Ω)
    (w : ∀ i, Fin 3 → H[2,K[i]]) (p : ∀ i, H[1,K[i]])
    (v : StokesVelocity Ω) (q : StokesPressure Ω) : ℝ :=
  (∑ i, (
    let r := navierStokesCellResiduals (Acell i) ν
      (fun k => navierStokesPartitionCellL2 P i (f k)) (w i) (p i)
    (∑ k, Elliptic.load K[i] (r.1 k) (navierStokesPartitionCellTest P i (v k))) +
      ⟪r.2, navierStokesPartitionCellL2 P i q⟫_ℝ)) -
    ∑ k : Fin 3, ∑ e : E, ∫ x, navierStokesCartesianBrickFaceHalfJump C F ν w p k e x *
      cellTrace C e (v k) x ∂λ[e]

set_option maxHeartbeats 3500000 in
-- Expand the same finite volume rows in both expressions and identify the traction sums.
/-- The physical face form and the cell Green form agree on every conforming test. -/
theorem navierStokesCartesianBrickFaceResidual_eq
    (hd : SobolevEuclidean.HasSmoothDensity 3 2 Ω)
    (ν : ℝ) (f : Fin 3 → StokesPressure Ω)
    (w : ∀ i, Fin 3 → H[2,K[i]]) (p : ∀ i, H[1,K[i]])
    (v : StokesVelocity Ω) (q : StokesPressure Ω) :
    navierStokesCartesianBrickFaceResidual C F ν f w p v q =
      navierStokesPartitionResidual P Acell (fun i => t[i]) ν f w p v q := by
  unfold navierStokesCartesianBrickFaceResidual
  simp_rw [navierStokesCartesianBrick_facePairing_eq C F hd]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
  let residual (i : I) := navierStokesCellResiduals (Acell i) ν
    (fun k => navierStokesPartitionCellL2 P i (f k)) (w i) (p i)
  let load (i : I) (k : Fin 3) :=
    Elliptic.load K[i] ((residual i).1 k) (navierStokesPartitionCellTest P i (v k))
  let div (i : I) := ⟪(residual i).2, navierStokesPartitionCellL2 P i q⟫_ℝ
  let flux (i : I) (k : Fin 3) := ⟪navierStokesOutwardTraction t[i] ν (w i) (p i) k,
    t[i].traceL 2 p₂ (navierStokesPartitionCellTest P i (v k))⟫_ℝ
  change (∑ i, ((∑ k, load i k) + div i)) - (∑ i, ∑ k, flux i k) =
    ∑ i, ((∑ k, (load i k - flux i k)) + div i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

set_option maxHeartbeats 4500000 in
-- Match the trial representatives to the finite partition and the actual physical face data.
/-- **Equation (8.63)** of [elman2014finite] for the conforming Cartesian
brick Q₂–P₋₁ velocity and pressure spaces. It uses the physical cell
trace family, area measure, and oriented face traction incidences. -/
theorem equation_8_63_cartesian_brick_faces
    (hd : SobolevEuclidean.HasSmoothDensity 3 2 Ω)
    (A : NavierStokesL4Embedding Ω) {ν : ℝ} (f : Fin 3 → StokesPressure Ω)
    {σ : Measure V} (D : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ)
    {gD : StokesBoundaryValues σ} (ℓN : StokesVelocity Ω →L[ℝ] ℝ)
    {u : StokesVelocity Ω} {p : StokesPressure Ω}
    (hu : IsWeakNavierStokesForLoad Ω A D gD ν (navierStokesLoad Ω f + ℓN) u p)
    (uh : StokesVelocity Ω) (ph : StokesPressure Ω)
    (hw : ∀ k, uh k ∈ LinearMap.range
      ((M.nodalAssembly poissonQ2BrickFamily).sobolevInterpolate (by decide) 2))
    (hp : ph ∈ stokesBrickPMinusOne M) :
    ∃ (wT : ∀ i, Fin 3 → H[2,K[i]]) (pT : ∀ i, H[1,K[i]]),
      (∀ i k, stokesVelocityOfH2 K[i] (wT i) k = navierStokesPartitionCellTest P i (uh k)) ∧
      (∀ i, weakDeriv (pT i) 0 = navierStokesPartitionCellL2 P i ph) ∧
      ∀ (v : StokesVelocity Ω) (q : StokesPressure Ω), D v = 0 →
        navierStokesStokesForm Ω ν (u - uh) (p - ph) v q +
          convectionDifference Ω A uh (u - uh) v =
          navierStokesCartesianBrickFaceResidual C F ν f wT pT v q + ℓN v := by
  obtain ⟨wT, pT, hwt, hpt, h⟩ :=
    equation_8_63_affine_bricks M A f D ℓN hu (fun i => t[i]) uh ph hw hp
  refine ⟨wT, pT, hwt, hpt, fun v q hv => ?_⟩
  rw [h v q hv, navierStokesCartesianBrickFaceResidual_eq C F hd]


end

end ElmanSilvesterWathen.Chapter08
