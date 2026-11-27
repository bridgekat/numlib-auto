/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickKnotExteriorArea
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesKnotBrickResidual

/-! # Physical essential and natural boundary loads on Cartesian brick grids -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {nx ny nz : ℕ} (knot : Fin 3 → ℕ → ℝ)
local notation "E" => StokesBrickExteriorIncidence nx ny nz
local notation "Ω" => StokesBrickKnotGeometry.domain knot nx ny nz
variable (h : ∀ k, StrictMonoOn (knot k) (Iic (stokesBrickFineTensorCount nx ny nz k)))
variable (hn : ∀ k, 0 < stokesBrickFineTensorCount nx ny nz k)

local notation "M" => stokesBrickMeshOfKnots knot h hn
local notation "G" => stokesBrickTensorGridOfKnots knot h hn
local notation "C" => navierStokesKnotBrickCell knot h hn
local notation "B" => StokesBrickTaylorHoodTensorGrid.boxBoundaryData G hn
local notation "T" => StokesBrickTaylorHoodTensorGrid.boxTraceFamily G hn
local notation "P" => navierStokesBrickPartition M
local notation "H[" k "," D "]" => SobolevEuclidean 3 k 2 D
local notation "K[" i "]" => AffineCellPartition.cell (PoissonBrickMesh.partition M) i
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)
local notation "σ" => BoundaryData.σ B

private abbrev exteriorMeasure (e : E) : Measure V := (G).incidenceFaceMeasure e.val
/-- The scalar test trace taken from the incident cell on an exterior face. -/
abbrev navierStokesKnotBrickExteriorCellTrace (e : E) (v : H[1,Ω]) : V → ℝ :=
  ((C e.val.1).traceFamily.traceL 2 p₂ (navierStokesPartitionCellTest P e.val.1 v) : V → ℝ)

private theorem exteriorMeasure_le (e : E) : exteriorMeasure knot h hn e ≤ σ := by
  rw [(G).boxBoundaryMeasure_eq_sum_exterior hn, ← Measure.sum_fintype]
  exact Measure.le_sum _ e

set_option maxHeartbeats 1600000 in
-- Compare both Sobolev restrictions on their common physical facet area measure.
private theorem exteriorCellTrace_eq_global (e : E) (v : H[1,Ω]) :
    navierStokesKnotBrickExteriorCellTrace knot h hn e v =ᵐ[exteriorMeasure knot h hn e]
      (T).traceL 2 p₂ v := by
  have hf := BoundaryData.TraceFamily.traces_match_of_smoothDensity
    (navierStokesKnotBrick_hasSmoothDensity knot h hn)
    ((M).cell_le e.val.1) (le_refl Ω) (C e.val.1).traceFamily T
    ((C e.val.1).faceMeasure_le_surfaceMeasure e.val.2) (exteriorMeasure_le knot h hn e) v
  dsimp only at hf
  have hid : restrictL ℝ (basisFun (Fin 3) ℝ).toBasis 1 2 volume (le_refl Ω) v = v :=
    ext_of_fn_ae_eq (fn_restrictL (le_refl Ω) v)
  rwa [hid] at hf

/-- The natural traction paired with the incident physical test trace on
each exterior face. Restriction of the face measure permits a boundary
portion to meet only part of a face. -/
def navierStokesKnotBrickNaturalFaceLoad (Γ : Set V)
    (n : StokesBoundaryValues ((σ).restrict Γ)) (v : StokesVelocity Ω) : ℝ :=
  ∑ k : Fin 3, ∑ e : E, ∫ x,
    n k x * navierStokesKnotBrickExteriorCellTrace knot h hn e (v k) x
      ∂(exteriorMeasure knot h hn e).restrict Γ

set_option maxHeartbeats 3500000 in
-- Restrict the global surface measure and then decompose the actual traction inner product.
/-- The physical box natural boundary load equals the sum of the actual
exterior face loads on the chosen boundary portion. -/
theorem navierStokesKnotBrickNaturalFaceLoad_eq
    (Γ : Set V) (hΓ : MeasurableSet Γ)
    (n : StokesBoundaryValues ((σ).restrict Γ)) (v : StokesVelocity Ω) :
    navierStokesKnotBrickNaturalFaceLoad knot h hn Γ n v =
      stokesWeakLoad Ω (stokesBoundaryTrace Ω T Γ) n v := by
  let r := stokesBoundaryTrace Ω T Γ v
  let μ := (σ).restrict Γ
  let μe (e : E) := (exteriorMeasure knot h hn e).restrict Γ
  have hμ : μ = ∑ e : E, μe e := by
    dsimp only [μ, μe]
    rw [(G).boxBoundaryMeasure_eq_sum_exterior hn, ← Measure.sum_fintype,
      Measure.restrict_sum _ hΓ, Measure.sum_fintype]
  have hle (e : E) : μe e ≤ μ :=
    Measure.restrict_mono le_rfl (exteriorMeasure_le knot h hn e)
  change (∑ k : Fin 3, ∑ e : E, ∫ x,
    n k x * navierStokesKnotBrickExteriorCellTrace knot h hn e (v k) x ∂μe e) = ⟪n, r⟫_ℝ
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [L2.inner_eq_integral_mul]
  have hi (e : E) : Integrable (fun x => n k x * r k x) (μe e) :=
    ((Lp.memLp (n k)).mono_measure (hle e)).integrable_mul
      ((Lp.memLp (r k)).mono_measure (hle e))
  have hsum : (∫ x, n k x * r k x ∂μ) =
      ∑ e : E, ∫ x, n k x * r k x ∂μe e :=
    (congrArg (fun m : Measure V => ∫ x, n k x * r k x ∂m) hμ).trans
      (integral_finsetSum_measure fun e _ => hi e)
  rw [hsum]
  refine Finset.sum_congr rfl fun e _ => integral_congr_ae (EventuallyEq.rfl.mul ?_)
  have ht := (exteriorCellTrace_eq_global knot h hn e (v k)).filter_mono
    (ae_mono (Measure.restrict_le_self (s := Γ)))
  have hr : (r k : V → ℝ) =ᵐ[μ] (T).traceL 2 p₂ (v k) :=
    Chapter01.poissonBoundaryTrace_ae_eq T Γ (v k)
  exact ht.trans (hr.filter_mono (ae_mono (hle e))).symm

/-- The incident test trace vanishes on any exterior face carried by the
essential boundary when the imposed test trace is zero there. -/
theorem navierStokesKnotBrickExteriorTrace_zero_of_essential (ΓD : Set V) (e : E)
    (he : ∀ᵐ x ∂exteriorMeasure knot h hn e, x ∈ ΓD)
    (v : StokesVelocity Ω) (hv : stokesBoundaryTrace Ω T ΓD v = 0) (k : Fin 3) :
    navierStokesKnotBrickExteriorCellTrace knot h hn e (v k) =ᵐ[exteriorMeasure knot h hn e] 0 := by
  have hμ : exteriorMeasure knot h hn e ≤ (σ).restrict ΓD := by
    calc
      exteriorMeasure knot h hn e = (exteriorMeasure knot h hn e).restrict ΓD :=
        (Measure.restrict_eq_self_of_ae_mem he).symm
      _ ≤ _ := Measure.restrict_mono le_rfl (exteriorMeasure_le knot h hn e)
  have hvk : poissonBoundaryTrace T ΓD (v k) = 0 :=
    congrArg (fun z : StokesBoundaryValues ((σ).restrict ΓD) => z k) hv
  have hzero : ((T).traceL 2 p₂ (v k) : V → ℝ) =ᵐ[(σ).restrict ΓD] 0 :=
    (poissonBoundaryTrace_ae_eq T ΓD (v k)).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hvk)
  exact (exteriorCellTrace_eq_global knot h hn e (v k)).trans
    (hzero.filter_mono (ae_mono hμ))

set_option maxHeartbeats 5200000 in
-- Apply the exact knot-grid identity using the physical box trace and the actual face load.
/-- **Equation (8.63)** of [elman2014finite] for the physical Cartesian
knot grid with mixed boundary data. The convection difference is retained
exactly. Both the oriented cell tractions and the imposed natural traction
are paired with physical facet tests. -/
theorem equation_8_63_cartesian_knots_mixed_boundary
    {ν : ℝ} (f : Fin 3 → StokesPressure Ω)
    (ΓD : Set V) (hD : MeasurableSet ΓD)
    (n : StokesBoundaryValues ((σ).restrict (frontier (Ω : Set V) \ ΓD)))
    {gD : StokesBoundaryValues ((σ).restrict ΓD)}
    {u : StokesVelocity Ω} {p : StokesPressure Ω}
    (hu : IsWeakNavierStokesForLoad Ω (navierStokesKnotBrickEmbedding knot h hn)
      (stokesBoundaryTrace Ω T ΓD) gD ν
      (navierStokesLoad Ω f + stokesWeakLoad Ω
        (stokesBoundaryTrace Ω T (frontier (Ω : Set V) \ ΓD)) n) u p)
    (uh : StokesVelocity Ω) (ph : StokesPressure Ω)
    (hw : ∀ k, uh k ∈ LinearMap.range
      (((M).nodalAssembly poissonQ2BrickFamily).sobolevInterpolate (by decide) 2))
    (hp : ph ∈ stokesBrickPMinusOne M) :
    ∃ (w : ∀ i, Fin 3 → H[2,K[i]]) (r : ∀ i, H[1,K[i]]),
      (∀ i k, stokesVelocityOfH2 K[i] (w i) k = navierStokesPartitionCellTest P i (uh k)) ∧
      (∀ i, weakDeriv (r i) 0 = navierStokesPartitionCellL2 P i ph) ∧
      ∀ (v : StokesVelocity Ω) (q : StokesPressure Ω), stokesBoundaryTrace Ω T ΓD v = 0 →
        navierStokesStokesForm Ω ν (u - uh) (p - ph) v q +
          convectionDifference Ω (navierStokesKnotBrickEmbedding knot h hn) uh (u - uh) v =
          navierStokesCartesianBrickFaceResidual C (navierStokesKnotBrickFacePairing knot h hn)
            ν f w r v q + navierStokesKnotBrickNaturalFaceLoad knot h hn
              (frontier (Ω : Set V) \ ΓD) n v := by
  obtain ⟨w, r, hw₁, hr₁, heq⟩ := equation_8_63_cartesian_knots knot h hn f
    (stokesBoundaryTrace Ω T ΓD)
    (stokesWeakLoad Ω (stokesBoundaryTrace Ω T (frontier (Ω : Set V) \ ΓD)) n)
    hu uh ph hw hp
  refine ⟨w, r, hw₁, hr₁, fun v q hv => ?_⟩
  rw [heq v q hv, navierStokesKnotBrickNaturalFaceLoad_eq knot h hn _
    (isClosed_frontier.measurableSet.diff hD)]

end

end ElmanSilvesterWathen.Chapter08
