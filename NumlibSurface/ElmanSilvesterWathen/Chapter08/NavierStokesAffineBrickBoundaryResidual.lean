/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzExtension
import NumlibSurface.ElmanSilvesterWathen.Chapter03.AffineBrickMeshTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesAffineBrickFacetJumps

/-! # Physical essential and natural boundary loads on fitted affine brick meshes -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex
  StokesAffineBrickFacetIncidence TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} [Finite I]
variable (M : PoissonBrickMesh Ω I) (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V))

local notation "E" => StokesAffineBrickMesh.ExteriorIncidence M
local notation "B" => StokesAffineBrickMesh.boundaryData_of_isLipschitzDomain M hΩ
local notation "T" => StokesAffineBrickMesh.traceFamily M hΩ
local notation "P" => navierStokesBrickPartition M
local notation "K[" i "]" => M.partition.cell i
local notation "H[" k "," D "]" => SobolevEuclidean 3 k 2 D
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)
local notation "σ" => BoundaryData.σ B
local notation "trace[" i "]" => navierStokesAffineBrickTraceFamily M i

local notation "Slot" => StokesAffineBrickFacetIncidence I

private abbrev exteriorMeasure (e : E) : Measure V :=
  areaMeasure M e.val

private abbrev incidenceTrace (a : Slot) (v : H[1,Ω]) :
    Lp ℝ 2 (navierStokesAffineBrickBoundaryData M a.1).σ :=
  trace[a.1].traceL 2 p₂ (navierStokesPartitionCellTest P a.1 v)

/-- The scalar test trace from the incident affine brick on an exterior facet. -/
abbrev navierStokesAffineBrickExteriorCellTrace (e : E) (v : H[1,Ω]) : V → ℝ :=
  incidenceTrace M e.val v

private theorem exteriorMeasure_le (e : E) : exteriorMeasure M e ≤ σ :=
  StokesAffineBrickMesh.areaMeasure_le_exteriorMeasure M e

private theorem exteriorCellTrace_eq_global (e : E) (v : H[1,Ω]) :
    navierStokesAffineBrickExteriorCellTrace M e v =ᵐ[exteriorMeasure M e]
      (T).traceL 2 p₂ v :=
  StokesAffineBrickMesh.traceL_ae_eq_cell M hΩ e v

/-- The natural traction paired with the incident physical test trace on
each exterior face. Restriction of the face measure permits a boundary
portion to meet only part of a face. -/
def navierStokesAffineBrickNaturalFaceLoad (Γ : Set V)
    (n : StokesBoundaryValues ((σ).restrict Γ)) (v : StokesVelocity Ω) : ℝ :=
  ∑ k : Fin 3, ∑ e : E, ∫ x,
    n k x * navierStokesAffineBrickExteriorCellTrace M e (v k) x
      ∂(exteriorMeasure M e).restrict Γ

set_option maxHeartbeats 3500000 in
-- Restrict the global surface measure and then decompose the actual traction inner product.
/-- The physical affine brick natural boundary load equals the sum of the actual
exterior face loads on the chosen boundary portion. -/
theorem navierStokesAffineBrickNaturalFaceLoad_eq
    (Γ : Set V) (hΓ : MeasurableSet Γ)
    (n : StokesBoundaryValues ((σ).restrict Γ)) (v : StokesVelocity Ω) :
    navierStokesAffineBrickNaturalFaceLoad M hΩ Γ n v =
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
    n k x * navierStokesAffineBrickExteriorCellTrace M e (v k) x ∂μe e) = ⟪n, r⟫_ℝ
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

/-- The incident test trace vanishes on the essential portion of each exterior facet. -/
theorem navierStokesAffineBrickExteriorTrace_zero_on_essential (ΓD : Set V) (e : E)
    (v : StokesVelocity Ω) (hv : stokesBoundaryTrace Ω T ΓD v = 0) (k : Fin 3) :
    navierStokesAffineBrickExteriorCellTrace M e (v k)
      =ᵐ[(exteriorMeasure M e).restrict ΓD] 0 := by
  have hμ : (exteriorMeasure M e).restrict ΓD ≤ (σ).restrict ΓD :=
    Measure.restrict_mono le_rfl (exteriorMeasure_le M hΩ e)
  have hvk : poissonBoundaryTrace T ΓD (v k) = 0 :=
    congrArg (fun z : StokesBoundaryValues ((σ).restrict ΓD) => z k) hv
  have hzero : ((T).traceL 2 p₂ (v k) : V → ℝ) =ᵐ[(σ).restrict ΓD] 0 :=
    (poissonBoundaryTrace_ae_eq T ΓD (v k)).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hvk)
  refine ((exteriorCellTrace_eq_global M hΩ e (v k)).filter_mono
    (ae_mono Measure.restrict_le_self)).trans (hzero.filter_mono (ae_mono hμ))

local notation "ΓN[" ΓD "]" => frontier (Ω : Set V) \ ΓD

omit [Finite I] in
private theorem exteriorMeasure_restrict_add (ΓD : Set V) (hD : MeasurableSet ΓD) (e : E) :
    (exteriorMeasure M e).restrict ΓD + (exteriorMeasure M e).restrict ΓN[ΓD] =
      exteriorMeasure M e := by
  let μ := exteriorMeasure M e
  have hfront : μ.restrict (frontier (Ω : Set V)) = μ := by
    dsimp only [μ, exteriorMeasure]
    rw [StokesAffineBrickMesh.areaMeasure_eq_restrict,
      Measure.restrict_restrict isClosed_frontier.measurableSet,
      inter_eq_right.mpr ((not_isInterior_iff_subset_frontier M e.val).1 e.property)]
  calc
    μ.restrict ΓD + μ.restrict ΓN[ΓD] =
        μ.restrict (frontier (Ω : Set V) ∩ ΓD) + μ.restrict ΓN[ΓD] := by
      rw [inter_comm, ← Measure.restrict_restrict hD, hfront]
    _ = μ.restrict (frontier (Ω : Set V)) := Measure.restrict_inter_add_sdiff _ hD
    _ = μ := hfront

private abbrev outwardTraction (ν : ℝ) (w : ∀ i, Fin 3 → H[2,K[i]])
    (r : ∀ i, H[1,K[i]]) (k : Fin 3) (a : Slot) :
    Lp ℝ 2 (navierStokesAffineBrickBoundaryData M a.1).σ :=
  navierStokesOutwardTraction trace[a.1] ν (w a.1) (r a.1) k

private theorem exteriorOutwardPairing_integrable
    (ν : ℝ) (w : ∀ i, Fin 3 → H[2,K[i]]) (r : ∀ i, H[1,K[i]])
    (e : E) (v : H[1,Ω]) (k : Fin 3) :
    Integrable (fun x => outwardTraction M ν w r k e.val x *
      navierStokesAffineBrickExteriorCellTrace M e v x) (exteriorMeasure M e) := by
  have he := StokesAffineBrickMesh.areaMeasure_le_cellBoundary M e.val
  exact ((Lp.memLp (outwardTraction M ν w r k e.val)).mono_measure he).integrable_mul
    ((Lp.memLp (incidenceTrace M e.val v)).mono_measure he)

private theorem exteriorOutwardPairing_eq_naturalPortion (ΓD : Set V) (hD : MeasurableSet ΓD)
    (ν : ℝ) (w : ∀ i, Fin 3 → H[2,K[i]]) (r : ∀ i, H[1,K[i]])
    (e : E) (v : StokesVelocity Ω) (hv : stokesBoundaryTrace Ω T ΓD v = 0) (k : Fin 3) :
    (∫ x, outwardTraction M ν w r k e.val x *
      navierStokesAffineBrickExteriorCellTrace M e (v k) x ∂exteriorMeasure M e) =
      ∫ x, outwardTraction M ν w r k e.val x *
        navierStokesAffineBrickExteriorCellTrace M e (v k) x
        ∂(exteriorMeasure M e).restrict ΓN[ΓD] := by
  let t (x : V) := outwardTraction M ν w r k e.val x
  let z (x : V) := navierStokesAffineBrickExteriorCellTrace M e (v k) x
  have hint := exteriorOutwardPairing_integrable M ν w r e (v k) k
  have hz : (∫ x, t x * z x ∂(exteriorMeasure M e).restrict ΓD) = 0 := by
    have h := navierStokesAffineBrickExteriorTrace_zero_on_essential M hΩ ΓD e v hv k
    calc
      _ = ∫ _ : V, (0 : ℝ) ∂(exteriorMeasure M e).restrict ΓD := by
        apply integral_congr_ae
        exact h.mono fun x hx => by
          change z x = 0 at hx
          change t x * z x = 0
          rw [hx, mul_zero]
      _ = 0 := integral_zero _ _
  change (∫ x, t x * z x ∂exteriorMeasure M e) =
    ∫ x, t x * z x ∂(exteriorMeasure M e).restrict ΓN[ΓD]
  calc
    _ = ∫ x, t x * z x ∂((exteriorMeasure M e).restrict ΓD +
        (exteriorMeasure M e).restrict ΓN[ΓD]) :=
      congrArg (fun μ : Measure V => ∫ x, t x * z x ∂μ)
        (exteriorMeasure_restrict_add M ΓD hD e).symm
    _ = _ := by
      rw [integral_add_measure hint.restrict hint.restrict, hz, zero_add]

variable [Fintype I]

private abbrev InteriorIncidence := {a : Slot // IsInterior M a}
local notation "J" => InteriorIncidence M

local instance : Fintype J := Fintype.ofFinite _

private theorem sum_incidence (F : Slot → ℝ) :
    (∑ a : Slot, F a) = (∑ a : J, F a.val) + ∑ e : E, F e.val := by
  classical
  let e : J ⊕ E ≃ Slot := Equiv.sumCompl (IsInterior M)
  calc
    _ = ∑ a : J ⊕ E, F (e a) := (Equiv.sum_comp e F).symm
    _ = _ := Fintype.sum_sum_type (fun a => F (e a))

private theorem exteriorHalfJump_eq_outwardTraction
    (ν : ℝ) (w : ∀ i, Fin 3 → H[2,K[i]]) (r : ∀ i, H[1,K[i]])
    (e : E) (k : Fin 3) (x : V) :
    navierStokesAffineBrickFacetHalfJump M ν w r k e.val x =
      outwardTraction M ν w r k e.val x := by
  rw [navierStokesAffineBrickFacetHalfJump, partner_of_not_isInterior M e.property]
  change (outwardTraction M ν w r k e.val x + outwardTraction M ν w r k e.val x) / 2 = _
  ring

/-- The physical mixed residual has cell momentum and divergence terms,
interior traction half-jumps, and outward numerical traction minus prescribed
traction on the natural portion of each exterior facet. -/
def navierStokesAffineBrickMixedResidual (ν : ℝ) (f : Fin 3 → StokesPressure Ω)
    (ΓD : Set V) (n : StokesBoundaryValues ((σ).restrict ΓN[ΓD]))
    (w : ∀ i, Fin 3 → H[2,K[i]]) (r : ∀ i, H[1,K[i]])
    (v : StokesVelocity Ω) (q : StokesPressure Ω) : ℝ :=
  (∑ i, (
    let R := navierStokesCellResiduals (navierStokesBrickCellEmbedding M i) ν
      (fun k => navierStokesPartitionCellL2 P i (f k)) (w i) (r i)
    (∑ k, Elliptic.load K[i] (R.1 k) (navierStokesPartitionCellTest P i (v k))) +
      ⟪R.2, navierStokesPartitionCellL2 P i q⟫_ℝ)) -
    (∑ k : Fin 3, ∑ a : J, ∫ x, navierStokesAffineBrickFacetHalfJump M ν w r k a.val x *
      incidenceTrace M a.val (v k) x ∂areaMeasure M a.val) -
    ∑ k : Fin 3, ∑ e : E, ∫ x, (outwardTraction M ν w r k e.val x - n k x) *
      navierStokesAffineBrickExteriorCellTrace M e (v k) x
      ∂(exteriorMeasure M e).restrict ΓN[ΓD]

set_option maxHeartbeats 4000000 in
-- The exterior numerical pairing and given load use the same restricted physical facet measure.
/-- On homogeneous essential tests the mixed residual is the physical
jump residual with the prescribed natural load added. -/
theorem navierStokesAffineBrickMixedResidual_eq (ν : ℝ) (f : Fin 3 → StokesPressure Ω)
    (ΓD : Set V) (hD : MeasurableSet ΓD) (n : StokesBoundaryValues ((σ).restrict ΓN[ΓD]))
    (w : ∀ i, Fin 3 → H[2,K[i]]) (r : ∀ i, H[1,K[i]])
    (v : StokesVelocity Ω) (q : StokesPressure Ω)
    (hv : stokesBoundaryTrace Ω T ΓD v = 0) :
    navierStokesAffineBrickMixedResidual M hΩ ν f ΓD n w r v q =
      navierStokesAffineBrickJumpResidual M ν f w r v q +
        navierStokesAffineBrickNaturalFaceLoad M hΩ ΓN[ΓD] n v := by
  let F (k : Fin 3) (a : Slot) : ℝ :=
    ∫ x, navierStokesAffineBrickFacetHalfJump M ν w r k a x *
      incidenceTrace M a (v k) x ∂areaMeasure M a
  let μ (e : E) := (exteriorMeasure M e).restrict ΓN[ΓD]
  have hE (k : Fin 3) (e : E) : F k e.val = ∫ x, outwardTraction M ν w r k e.val x *
      navierStokesAffineBrickExteriorCellTrace M e (v k) x ∂μ e := by
    dsimp only [F, μ]
    simp_rw [exteriorHalfJump_eq_outwardTraction M ν w r e k]
    exact exteriorOutwardPairing_eq_naturalPortion M hΩ ΓD hD ν w r e v hv k
  have hsub (k : Fin 3) (e : E) :
      (∫ x, (outwardTraction M ν w r k e.val x - n k x) *
        navierStokesAffineBrickExteriorCellTrace M e (v k) x ∂μ e) =
        F k e.val - ∫ x, n k x * navierStokesAffineBrickExteriorCellTrace M e (v k) x ∂μ e := by
    have ht := (exteriorOutwardPairing_integrable M ν w r e (v k) k).restrict (s := ΓN[ΓD])
    have hn : Integrable (fun x => n k x * navierStokesAffineBrickExteriorCellTrace M e (v k) x)
        (μ e) :=
      ((Lp.memLp (n k)).mono_measure
        (Measure.restrict_mono le_rfl (exteriorMeasure_le M hΩ e))).integrable_mul
        ((Lp.memLp (incidenceTrace M e.val (v k))).mono_measure
          (Measure.restrict_le_self.trans (StokesAffineBrickMesh.areaMeasure_le_cellBoundary
            M e.val)))
    simp_rw [sub_mul]
    rw [integral_sub ht hn, hE k e]
  let U : ℝ := ∑ i, (
    let R := navierStokesCellResiduals (navierStokesBrickCellEmbedding M i) ν
      (fun k => navierStokesPartitionCellL2 P i (f k)) (w i) (r i)
    (∑ k, Elliptic.load K[i] (R.1 k) (navierStokesPartitionCellTest P i (v k))) +
      ⟪R.2, navierStokesPartitionCellL2 P i q⟫_ℝ)
  change U - (∑ k : Fin 3, ∑ a : J, F k a.val) -
      (∑ k : Fin 3, ∑ e : E, ∫ x, (outwardTraction M ν w r k e.val x - n k x) *
        navierStokesAffineBrickExteriorCellTrace M e (v k) x ∂μ e) =
    U - (∑ k : Fin 3, ∑ a : Slot, F k a) +
      ∑ k : Fin 3, ∑ e : E, ∫ x, n k x *
        navierStokesAffineBrickExteriorCellTrace M e (v k) x ∂μ e
  simp_rw [hsub, sum_incidence M, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

local notation "Ext" => IsLipschitzDomain.isSobolevExtensionDomain_two (d := 2) hΩ M.bounded
local notation "Embedding" => NavierStokesL4Embedding.ofExtensionThree Ext

set_option maxHeartbeats 4500000 in
-- Use the fitted trace in the weak problem and the physical incidence assembly on the right.
/-- **Equation (8.63)** of [elman2014finite] on fitted Lipschitz affine brick
meshes with mixed data and the physical Q₂–P₋₁ pair. The natural traction
and the numerical traction use the same restricted exterior facet areas. -/
theorem equation_8_63_affine_brick_mixed_boundary
    {ν : ℝ} (f : Fin 3 → StokesPressure Ω)
    (ΓD : Set V) (hD : MeasurableSet ΓD) (n : StokesBoundaryValues ((σ).restrict ΓN[ΓD]))
    {gD : StokesBoundaryValues ((σ).restrict ΓD)}
    {u : StokesVelocity Ω} {p : StokesPressure Ω}
    (hu : IsWeakNavierStokesForLoad Ω Embedding (stokesBoundaryTrace Ω T ΓD) gD ν
      (navierStokesLoad Ω f + stokesWeakLoad Ω (stokesBoundaryTrace Ω T ΓN[ΓD]) n) u p)
    (uh : StokesVelocity Ω) (ph : StokesPressure Ω)
    (hw : ∀ k, uh k ∈ LinearMap.range
      ((M.nodalAssembly poissonQ2BrickFamily).sobolevInterpolate (by decide) 2))
    (hp : ph ∈ stokesBrickPMinusOne M) :
    ∃ (w : ∀ i, Fin 3 → H[2,K[i]]) (r : ∀ i, H[1,K[i]]),
      (∀ i k, stokesVelocityOfH2 K[i] (w i) k = navierStokesPartitionCellTest P i (uh k)) ∧
      (∀ i, weakDeriv (r i) 0 = navierStokesPartitionCellL2 P i ph) ∧
      ∀ (v : StokesVelocity Ω) (q : StokesPressure Ω), stokesBoundaryTrace Ω T ΓD v = 0 →
        navierStokesStokesForm Ω ν (u - uh) (p - ph) v q +
          convectionDifference Ω Embedding uh (u - uh) v =
          navierStokesAffineBrickMixedResidual M hΩ ν f ΓD n w r v q := by
  obtain ⟨w, r, hw₁, hr₁, heq⟩ := equation_8_63_affine_brick_jumps M Ext f
    (stokesBoundaryTrace Ω T ΓD)
    (stokesWeakLoad Ω (stokesBoundaryTrace Ω T ΓN[ΓD]) n)
    hu uh ph hw hp
  refine ⟨w, r, hw₁, hr₁, fun v q hv => ?_⟩
  rw [heq v q hv, navierStokesAffineBrickMixedResidual_eq M hΩ ν f ΓD hD n w r v q hv,
    navierStokesAffineBrickNaturalFaceLoad_eq M hΩ _ (isClosed_frontier.measurableSet.diff hD)]


end

end ElmanSilvesterWathen.Chapter08
