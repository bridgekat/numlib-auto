/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzExtension
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralMeshTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesTetrahedralFacetJumps

/-! # Physical essential and natural boundary loads on tetrahedral meshes -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} [Finite I]
variable (M : PoissonTetrahedralMesh Ω I) (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V))

local notation "E" => StokesTetrahedronExteriorIncidence M
local notation "B" => stokesTetrahedronMeshBoundaryData_of_isLipschitzDomain M hΩ
local notation "T" => stokesTetrahedronMeshTraceFamily M hΩ
local notation "P" => navierStokesTetrahedronPartition M
local notation "K[" i "]" => M.partition.cell i
local notation "H[" k "," D "]" => SobolevEuclidean 3 k 2 D
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)
local notation "σ" => BoundaryData.σ B
local notation "trace[" i "]" => stokesTetrahedronCellTraceFamily M i

private abbrev exteriorMeasure (e : E) : Measure V :=
  stokesTetrahedronFaceMeasure M e.val.1 e.val.2

/-- The scalar test trace taken from the incident tetrahedron on an exterior facet. -/
abbrev navierStokesTetrahedronExteriorCellTrace (e : E) (v : H[1,Ω]) : V → ℝ :=
  (trace[e.val.1].traceL 2 p₂ (navierStokesPartitionCellTest P e.val.1 v) : V → ℝ)

private theorem exteriorMeasure_le (e : E) : exteriorMeasure M e ≤ σ := by
  rw [show σ = ∑ e : E, exteriorMeasure M e from rfl, ← Measure.sum_fintype]
  exact Measure.le_sum _ e

set_option maxHeartbeats 1600000 in
-- Compare both Sobolev restrictions on their common physical facet area measure.
private theorem exteriorCellTrace_eq_global (e : E) (v : H[1,Ω]) :
    navierStokesTetrahedronExteriorCellTrace M e v =ᵐ[exteriorMeasure M e]
      (T).traceL 2 p₂ v := by
  have hf := BoundaryData.TraceFamily.traces_match_of_smoothDensity
    (hΩ.hasSmoothDensity M.bounded p₂)
    (M.cell_le e.val.1) (le_refl Ω) trace[e.val.1] T
    (stokesTetrahedronFaceMeasure_le_cellBoundary M e.val.1 e.val.2) (exteriorMeasure_le M hΩ e) v
  dsimp only at hf
  have hid : restrictL ℝ (basisFun (Fin 3) ℝ).toBasis 1 2 volume (le_refl Ω) v = v :=
    ext_of_fn_ae_eq (fn_restrictL (le_refl Ω) v)
  rwa [hid] at hf

/-- The natural traction paired with the incident physical test trace on
each exterior face. Restriction of the face measure permits a boundary
portion to meet only part of a face. -/
def navierStokesTetrahedronNaturalFaceLoad (Γ : Set V)
    (n : StokesBoundaryValues ((σ).restrict Γ)) (v : StokesVelocity Ω) : ℝ :=
  ∑ k : Fin 3, ∑ e : E, ∫ x,
    n k x * navierStokesTetrahedronExteriorCellTrace M e (v k) x
      ∂(exteriorMeasure M e).restrict Γ

set_option maxHeartbeats 3500000 in
-- Restrict the global surface measure and then decompose the actual traction inner product.
/-- The physical tetrahedral natural boundary load equals the sum of the actual
exterior face loads on the chosen boundary portion. -/
theorem navierStokesTetrahedronNaturalFaceLoad_eq
    (Γ : Set V) (hΓ : MeasurableSet Γ)
    (n : StokesBoundaryValues ((σ).restrict Γ)) (v : StokesVelocity Ω) :
    navierStokesTetrahedronNaturalFaceLoad M hΩ Γ n v =
      stokesWeakLoad Ω (stokesBoundaryTrace Ω T Γ) n v := by
  let r := stokesBoundaryTrace Ω T Γ v
  let μ := (σ).restrict Γ
  let μe (e : E) := (exteriorMeasure M e).restrict Γ
  have hμ : μ = ∑ e : E, μe e := by
    dsimp only [μ, μe]
    rw [show σ = ∑ e : E, exteriorMeasure M e from rfl, ← Measure.sum_fintype,
      Measure.restrict_sum _ hΓ, Measure.sum_fintype]
  have hle (e : E) : μe e ≤ μ :=
    Measure.restrict_mono le_rfl (exteriorMeasure_le M hΩ e)
  change (∑ k : Fin 3, ∑ e : E, ∫ x,
    n k x * navierStokesTetrahedronExteriorCellTrace M e (v k) x ∂μe e) = ⟪n, r⟫_ℝ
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
  have ht := (exteriorCellTrace_eq_global M hΩ e (v k)).filter_mono
    (ae_mono (Measure.restrict_le_self (s := Γ)))
  have hr : (r k : V → ℝ) =ᵐ[μ] (T).traceL 2 p₂ (v k) :=
    Chapter01.poissonBoundaryTrace_ae_eq T Γ (v k)
  exact ht.trans (hr.filter_mono (ae_mono (hle e))).symm

/-- The incident test trace vanishes on any exterior face carried by the
essential boundary when the imposed test trace is zero there. -/
theorem navierStokesTetrahedronExteriorTrace_zero_of_essential (ΓD : Set V) (e : E)
    (he : ∀ᵐ x ∂exteriorMeasure M e, x ∈ ΓD)
    (v : StokesVelocity Ω) (hv : stokesBoundaryTrace Ω T ΓD v = 0) (k : Fin 3) :
    navierStokesTetrahedronExteriorCellTrace M e (v k) =ᵐ[exteriorMeasure M e] 0 := by
  have hμ : exteriorMeasure M e ≤ (σ).restrict ΓD := by
    calc
      exteriorMeasure M e = (exteriorMeasure M e).restrict ΓD :=
        (Measure.restrict_eq_self_of_ae_mem he).symm
      _ ≤ _ := Measure.restrict_mono le_rfl (exteriorMeasure_le M hΩ e)
  have hvk : poissonBoundaryTrace T ΓD (v k) = 0 :=
    congrArg (fun z : StokesBoundaryValues ((σ).restrict ΓD) => z k) hv
  have hzero : ((T).traceL 2 p₂ (v k) : V → ℝ) =ᵐ[(σ).restrict ΓD] 0 :=
    (poissonBoundaryTrace_ae_eq T ΓD (v k)).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hvk)
  exact (exteriorCellTrace_eq_global M hΩ e (v k)).trans
    (hzero.filter_mono (ae_mono hμ))

variable [Fintype I]

local notation "A" => NavierStokesL4Embedding.ofExtensionThree
  (IsLipschitzDomain.isSobolevExtensionDomain_two (d := 2) hΩ M.bounded)

set_option maxHeartbeats 5200000 in
-- Use the actual mesh trace for the test space and decompose the natural traction on its facets.
/-- **Equation (8.63)** of [elman2014finite] on physical fitted tetrahedra
with mixed boundary data. The imposed natural traction and the numerical
half-jumps are both paired on their physical facets. -/
theorem equation_8_63_tetrahedral_mixed_boundary
    {ν : ℝ} (f : Fin 3 → StokesPressure Ω)
    (ΓD : Set V) (hD : MeasurableSet ΓD)
    (n : StokesBoundaryValues ((σ).restrict (frontier (Ω : Set V) \ ΓD)))
    {gD : StokesBoundaryValues ((σ).restrict ΓD)}
    {u : StokesVelocity Ω} {p : StokesPressure Ω}
    (hu : IsWeakNavierStokesForLoad Ω A (stokesBoundaryTrace Ω T ΓD) gD ν
      (navierStokesLoad Ω f + stokesWeakLoad Ω
        (stokesBoundaryTrace Ω T (frontier (Ω : Set V) \ ΓD)) n) u p)
    (uh : StokesVelocity Ω) (ph : StokesPressure Ω)
    (hw : ∀ k, ∃ g : V → ℝ, fn (uh k) =ᵐ[volume.restrict (Ω : Set V)] M.p2Interpolate g)
    (hp : ∃ g : V → ℝ, (ph : V → ℝ) =ᵐ[volume.restrict (Ω : Set V)] M.p1Interpolate g) :
    ∃ (w : ∀ i, Fin 3 → H[2,K[i]]) (r : ∀ i, H[1,K[i]]),
      (∀ i k, stokesVelocityOfH2 K[i] (w i) k = navierStokesPartitionCellTest P i (uh k)) ∧
      (∀ i, weakDeriv (r i) 0 = navierStokesPartitionCellL2 P i ph) ∧
      ∀ (v : StokesVelocity Ω) (q : StokesPressure Ω), stokesBoundaryTrace Ω T ΓD v = 0 →
        navierStokesStokesForm Ω ν (u - uh) (p - ph) v q +
          convectionDifference Ω A uh (u - uh) v =
          navierStokesTetrahedronJumpResidual M ν f w r v q +
            navierStokesTetrahedronNaturalFaceLoad M hΩ (frontier (Ω : Set V) \ ΓD) n v := by
  obtain ⟨w, r, hw₁, hr₁, heq⟩ := equation_8_63_tetrahedral_jumps M
    (IsLipschitzDomain.isSobolevExtensionDomain_two (d := 2) hΩ M.bounded)
    f (stokesBoundaryTrace Ω T ΓD)
    (stokesWeakLoad Ω (stokesBoundaryTrace Ω T (frontier (Ω : Set V) \ ΓD)) n)
    hu uh ph hw hp
  refine ⟨w, r, hw₁, hr₁, fun v q hv => ?_⟩
  rw [heq v q hv, navierStokesTetrahedronNaturalFaceLoad_eq M hΩ _
    (isClosed_frontier.measurableSet.diff hD)]

end

end ElmanSilvesterWathen.Chapter08
