/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzExtension
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BilinearQuadrilateralMeshTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesBilinearQuadrilateralResidual

/-! # Mesh assembly of physical bilinear quadrilateral tractions -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 BilinearQuadrilateralMesh EuclideanSpace Filter MeasureTheory Set
  SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "Basis2" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

section Cell

variable {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v)
local notation "K" => quadrilateralOpenCell v
local notation "B" => BilinearQuadrilateral.boundaryData hv
local notation "T" => BilinearQuadrilateral.traceFamily hv

private theorem sideTraction_ae_eq (a : Fin 4) (ν : ℝ)
    (w : Fin 2 → H[2,K]) (p : H[1,K]) (k : Fin 2) :
    (navierStokesBilinearSideTraction hv a ν w p k : V → ℝ)
      =ᵐ[BilinearQuadrilateral.sideMeasure v a] fun x =>
        ν * BilinearQuadrilateral.sideNormalTrace hv a (w k) x -
          BilinearQuadrilateral.sideNormal v a k * BilinearQuadrilateral.sideTraceL hv a p x := by
  let F (j : Fin 2) := (BilinearQuadrilateral.sideNormal v a j) •
    BilinearQuadrilateral.sideTraceL hv a (partialDeriv ℝ Basis2 2 K volume j (w k))
  let G := (BilinearQuadrilateral.sideNormal v a k) • BilinearQuadrilateral.sideTraceL hv a p
  have hF (j : Fin 2) := Lp.coeFn_smul (BilinearQuadrilateral.sideNormal v a j)
    (BilinearQuadrilateral.sideTraceL hv a (partialDeriv ℝ Basis2 2 K volume j (w k)))
  filter_upwards [Lp.coeFn_sub (ν • ∑ j, F j) G, Lp.coeFn_smul ν (∑ j, F j),
    Lp.coeFn_finsetSum Finset.univ F, ae_all_iff.2 hF,
    Lp.coeFn_smul (BilinearQuadrilateral.sideNormal v a k)
      (BilinearQuadrilateral.sideTraceL hv a p)] with x hsub hs hsum hf hg
  change (ν • (∑ j, F j) - G) x = _
  simp only [Pi.sub_apply] at hsub
  simp only [Pi.smul_apply, smul_eq_mul] at hs hg
  rw [hsub, hs, hsum, Finset.sum_apply, show G x = _ from hg,
    BilinearQuadrilateral.sideNormalTrace]
  congr 2
  exact Finset.sum_congr rfl fun j _ => hf j

/-- The actual cell traction pairs with the test as the sum of the four
physical side traction integrals. -/
theorem navierStokesBilinearCellTractionPairing_eq_sides
    (ν : ℝ) (w : Fin 2 → H[2,K]) (p z : H[1,K]) (k : Fin 2) :
    ⟪navierStokesOutwardTraction T ν w p k, (T).traceL 2 p₂ z⟫_ℝ =
      ∑ a : Fin 4, ∫ x, navierStokesBilinearSideTraction hv a ν w p k x *
        BilinearQuadrilateral.sideTraceL hv a z x ∂BilinearQuadrilateral.sideMeasure v a := by
  rw [L2.inner_eq_integral_mul]
  have hi : Integrable (fun x => navierStokesOutwardTraction T ν w p k x *
      (T).traceL 2 p₂ z x) (B).σ :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  rw [BilinearQuadrilateral.integral_boundary_eq_sum_sides hv _ hi]
  refine Finset.sum_congr rfl fun a _ => integral_congr_ae ?_
  have ht := (navierStokesOutwardTraction_ae_eq T ν w p k).filter_mono
    (ae_mono (BilinearQuadrilateral.sideMeasure_le_boundaryData hv a))
  filter_upwards [ht, sideTraction_ae_eq hv a ν w p k,
    BilinearQuadrilateral.normalTrace_ae_eq_sideNormalTrace hv a (w k),
    BilinearQuadrilateral.boundaryData_normal_ae_eq hv a,
    BilinearQuadrilateral.traceL_ae_eq_sideTraceL hv a p,
    BilinearQuadrilateral.traceL_ae_eq_sideTraceL hv a z] with x ht hs hu hn hp hz
  rw [ht, hs, hu, hn, hp, hz]
  ring

end Cell

variable {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonConvexQuadrilateralMesh Ω I)

local notation "K[" i "]" => quadrilateralOpenCell (M.vertex i)
local notation "P" => stokesQuadrilateralPartition M
local notation "Slot" => Incidence I
local notation "E" => ExteriorIncidence M
local notation "Trace[" i "]" => BilinearQuadrilateral.traceFamily (M.strictConvex i)

private abbrev incidenceTrace (a : Slot) (z : H[1,Ω]) : Lp ℝ 2 (sideMeasure M a) :=
  BilinearQuadrilateral.sideTraceL (M.strictConvex a.1) a.2 (navierStokesPartitionCellTest P a.1 z)

private abbrev outwardTraction (ν : ℝ) (w : ∀ i, Fin 2 → H[2,K[i]]) (r : ∀ i, H[1,K[i]])
    (k : Fin 2) (a : Slot) : Lp ℝ 2 (sideMeasure M a) :=
  navierStokesBilinearSideTraction (M.strictConvex a.1) a.2 ν (w a.1) (r a.1) k

/-- The incidence half-jump is the mean of its two outward tractions.
At a fixed exterior incidence it equals the full outward traction. -/
def navierStokesBilinearSideHalfJump (ν : ℝ) (w : ∀ i, Fin 2 → H[2,K[i]])
    (r : ∀ i, H[1,K[i]]) (k : Fin 2) (a : Slot) (x : V) : ℝ :=
  (outwardTraction M ν w r k a x + outwardTraction M ν w r k (partner M a) x) / 2

private theorem incidenceTrace_partner (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    (a : Slot) (z : H[1,Ω]) :
    (incidenceTrace M (partner M a) z : V → ℝ) =ᵐ[sideMeasure M a] incidenceTrace M a z := by
  by_cases ha : IsInterior M a
  · exact (BilinearQuadrilateral.sideTraceL_ae_eq_of_shared M hd (partner_matches M ha) z).symm
  · rw [partner_of_not_isInterior M ha]

section JumpAssembly

variable [Fintype I]

/-- The half-jump pairings over all incidences equal the sum of the
outward traction pairings over the actual cell sides. -/
theorem navierStokesBilinearSidePairing_eq
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω) (ν : ℝ)
    (w : ∀ i, Fin 2 → H[2,K[i]]) (r : ∀ i, H[1,K[i]]) (k : Fin 2) (z : H[1,Ω]) :
    (∑ a : Slot, ∫ x, navierStokesBilinearSideHalfJump M ν w r k a x *
      incidenceTrace M a z x ∂sideMeasure M a) =
    ∑ i : I, ∑ a : Fin 4, ∫ x, outwardTraction M ν w r k (i, a) x *
      incidenceTrace M (i, a) z x ∂sideMeasure M (i, a) := by
  let e : Equiv.Perm Slot := (partner_involutive M).toPerm _
  let t (a : Slot) := (outwardTraction M ν w r k a : V → ℝ)
  let s (a : Slot) := (incidenceTrace M a z : V → ℝ)
  exact (sum_integral_average_mul_eq e (sideMeasure M) t s (sideMeasure_partner M)
    (fun a => incidenceTrace_partner M hd a z)
    (fun a => Lp.memLp (outwardTraction M ν w r k a))
    (fun a => Lp.memLp (incidenceTrace M a z))).trans
    (Fintype.sum_prod_type (fun a : Slot => ∫ x, t a x * s a x ∂sideMeasure M a))

/-- The physical cell volume residuals and the arclength half-jumps. -/
def navierStokesBilinearMeshJumpResidual (ν : ℝ) (f : Fin 2 → StokesPressure Ω)
    (w : ∀ i, Fin 2 → H[2,K[i]]) (r : ∀ i, H[1,K[i]])
    (z : StokesVelocity Ω) (q : StokesPressure Ω) : ℝ :=
  (∑ i, (
    let R := navierStokesCellResiduals (navierStokesBilinearCellEmbedding M i) ν
      (fun k => navierStokesPartitionCellL2 P i (f k)) (w i) (r i)
    (∑ k, Elliptic.load K[i] (R.1 k) (navierStokesPartitionCellTest P i (z k))) +
      ⟪R.2, navierStokesPartitionCellL2 P i q⟫_ℝ)) -
    ∑ k : Fin 2, ∑ a : Slot, ∫ x, navierStokesBilinearSideHalfJump M ν w r k a x *
      incidenceTrace M a (z k) x ∂sideMeasure M a

set_option maxHeartbeats 3000000 in
-- The physical Green trace pairing on every cell is its four-side integral.
/-- The whole incidence assembly agrees with the weak cell residual on
the actual bilinear cell trace families. -/
theorem navierStokesBilinearMeshJumpResidual_eq
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω) (ν : ℝ) (f : Fin 2 → StokesPressure Ω)
    (w : ∀ i, Fin 2 → H[2,K[i]]) (r : ∀ i, H[1,K[i]])
    (z : StokesVelocity Ω) (q : StokesPressure Ω) :
    navierStokesBilinearMeshJumpResidual M ν f w r z q =
      navierStokesPartitionResidual P (navierStokesBilinearCellEmbedding M)
        (fun i : I => Trace[i]) ν f w r z q := by
  let R (i : I) := navierStokesCellResiduals (navierStokesBilinearCellEmbedding M i) ν
      (fun k => navierStokesPartitionCellL2 P i (f k)) (w i) (r i)
  let L (i : I) (k : Fin 2) :=
    Elliptic.load K[i] ((R i).1 k) (navierStokesPartitionCellTest P i (z k))
  let C (i : I) := ⟪(R i).2, navierStokesPartitionCellL2 P i q⟫_ℝ
  change (∑ i, ((∑ k, L i k) + C i)) -
    (∑ k : Fin 2, ∑ a : Slot, ∫ x, navierStokesBilinearSideHalfJump M ν w r k a x *
      incidenceTrace M a (z k) x ∂sideMeasure M a) =
    ∑ i : I, ((∑ k, (L i k - ⟪navierStokesOutwardTraction (Trace[i]) ν (w i) (r i) k,
      Trace[i].traceL 2 p₂ (navierStokesPartitionCellTest P i (z k))⟫_ℝ)) + C i)
  have hside (i : I) (k : Fin 2) :=
    navierStokesBilinearCellTractionPairing_eq_sides (M.strictConvex i)
      ν (w i) (r i) (navierStokesPartitionCellTest P i (z k)) k
  simp_rw [navierStokesBilinearSidePairing_eq M hd, hside]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel


end JumpAssembly

variable (hΩ : IsLipschitzDomain (d := 1) (Ω : Set V))

local notation "B" => BilinearQuadrilateralMesh.boundaryData_of_isLipschitzDomain M hΩ
local notation "T" => BilinearQuadrilateralMesh.traceFamily M hΩ
local notation "σ" => BoundaryData.σ B

private abbrev exteriorSideMeasure (e : E) : Measure V := sideMeasure M e.val

/-- The scalar test trace from the incident bilinear quadrilateral on an exterior side. -/
abbrev navierStokesBilinearExteriorCellTrace (e : E) (v : H[1,Ω]) : V → ℝ :=
  incidenceTrace M e.val v

private theorem exteriorSideMeasure_le (e : E) : exteriorSideMeasure M e ≤ σ :=
  sideMeasure_le_exteriorMeasure M e

private theorem exteriorCellTrace_eq_global (e : E) (v : H[1,Ω]) :
    navierStokesBilinearExteriorCellTrace M e v =ᵐ[exteriorSideMeasure M e]
      (T).traceL 2 p₂ v :=
  (traceL_ae_eq_exteriorSide M hΩ e v).symm

/-- The natural traction paired with the incident physical test trace on
each exterior side. Restriction of the side measure permits a boundary
portion to meet only part of a side. -/
def navierStokesBilinearNaturalSideLoad (Γ : Set V)
    (n : StokesBoundaryValues ((σ).restrict Γ)) (v : StokesVelocity Ω) : ℝ :=
  ∑ k : Fin 2, ∑ e : E, ∫ x,
    n k x * navierStokesBilinearExteriorCellTrace M e (v k) x
      ∂(exteriorSideMeasure M e).restrict Γ

set_option maxHeartbeats 3500000 in
-- Restrict the global surface measure and then decompose the actual traction inner product.
/-- The physical bilinear quadrilateral natural boundary load equals the sum of the actual
exterior side loads on the chosen boundary portion. -/
theorem navierStokesBilinearNaturalSideLoad_eq
    (Γ : Set V) (hΓ : MeasurableSet Γ)
    (n : StokesBoundaryValues ((σ).restrict Γ)) (v : StokesVelocity Ω) :
    navierStokesBilinearNaturalSideLoad M hΩ Γ n v =
      stokesWeakLoad Ω (stokesBoundaryTrace Ω T Γ) n v := by
  let r := stokesBoundaryTrace Ω T Γ v
  let μ := (σ).restrict Γ
  let μe (e : E) := (exteriorSideMeasure M e).restrict Γ
  have hμ : μ = ∑ e : E, μe e := by
    dsimp only [μ, μe]
    rw [show σ = ∑ e : E, exteriorSideMeasure M e from rfl, ← Measure.sum_fintype,
      Measure.restrict_sum _ hΓ, Measure.sum_fintype]
  have hle (e : E) : μe e ≤ μ :=
    Measure.restrict_mono le_rfl (exteriorSideMeasure_le M hΩ e)
  change (∑ k : Fin 2, ∑ e : E, ∫ x,
    n k x * navierStokesBilinearExteriorCellTrace M e (v k) x ∂μe e) = ⟪n, r⟫_ℝ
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

/-- The incident test trace vanishes on the essential portion of each exterior side. -/
theorem navierStokesBilinearExteriorTrace_zero_on_essential (ΓD : Set V) (e : E)
    (v : StokesVelocity Ω) (hv : stokesBoundaryTrace Ω T ΓD v = 0) (k : Fin 2) :
    navierStokesBilinearExteriorCellTrace M e (v k)
      =ᵐ[(exteriorSideMeasure M e).restrict ΓD] 0 := by
  have hμ : (exteriorSideMeasure M e).restrict ΓD ≤ (σ).restrict ΓD :=
    Measure.restrict_mono le_rfl (exteriorSideMeasure_le M hΩ e)
  have hvk : poissonBoundaryTrace T ΓD (v k) = 0 :=
    congrArg (fun z : StokesBoundaryValues ((σ).restrict ΓD) => z k) hv
  have hzero : ((T).traceL 2 p₂ (v k) : V → ℝ) =ᵐ[(σ).restrict ΓD] 0 :=
    (poissonBoundaryTrace_ae_eq T ΓD (v k)).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hvk)
  refine ((exteriorCellTrace_eq_global M hΩ e (v k)).filter_mono
    (ae_mono Measure.restrict_le_self)).trans (hzero.filter_mono (ae_mono hμ))

local notation "ΓN[" ΓD "]" => frontier (Ω : Set V) \ ΓD

private theorem exteriorSideMeasure_restrict_add
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (ΓD : Set V) (hD : MeasurableSet ΓD) (e : E) :
    (exteriorSideMeasure M e).restrict ΓD + (exteriorSideMeasure M e).restrict ΓN[ΓD] =
      exteriorSideMeasure M e := by
  let μ := exteriorSideMeasure M e
  have hfront : μ.restrict (frontier (Ω : Set V)) = μ := by
    dsimp only [μ, exteriorSideMeasure]
    rw [sideMeasure_eq_hausdorff, Measure.restrict_restrict isClosed_frontier.measurableSet,
      inter_eq_right.mpr ((openSide_subset_closedSide M e.val).trans
        ((not_isInterior_iff_closedSide_subset_frontier M hreg e.val).1 e.property))]
  calc
    μ.restrict ΓD + μ.restrict ΓN[ΓD] =
        μ.restrict (frontier (Ω : Set V) ∩ ΓD) + μ.restrict ΓN[ΓD] := by
      rw [inter_comm, ← Measure.restrict_restrict hD, hfront]
    _ = μ.restrict (frontier (Ω : Set V)) := Measure.restrict_inter_add_sdiff _ hD
    _ = μ := hfront

private theorem exteriorOutwardPairing_integrable
    (ν : ℝ) (w : ∀ i, Fin 2 → H[2,K[i]]) (r : ∀ i, H[1,K[i]])
    (e : E) (v : H[1,Ω]) (k : Fin 2) :
    Integrable (fun x => outwardTraction M ν w r k e.val x *
      navierStokesBilinearExteriorCellTrace M e v x) (exteriorSideMeasure M e) := by
  exact (Lp.memLp (outwardTraction M ν w r k e.val)).integrable_mul
    (Lp.memLp (incidenceTrace M e.val v))

private theorem exteriorOutwardPairing_eq_naturalPortion (ΓD : Set V) (hD : MeasurableSet ΓD)
    (ν : ℝ) (w : ∀ i, Fin 2 → H[2,K[i]]) (r : ∀ i, H[1,K[i]])
    (e : E) (v : StokesVelocity Ω) (hv : stokesBoundaryTrace Ω T ΓD v = 0) (k : Fin 2) :
    (∫ x, outwardTraction M ν w r k e.val x *
      navierStokesBilinearExteriorCellTrace M e (v k) x ∂exteriorSideMeasure M e) =
      ∫ x, outwardTraction M ν w r k e.val x *
        navierStokesBilinearExteriorCellTrace M e (v k) x
        ∂(exteriorSideMeasure M e).restrict ΓN[ΓD] := by
  let t (x : V) := outwardTraction M ν w r k e.val x
  let z (x : V) := navierStokesBilinearExteriorCellTrace M e (v k) x
  have hint := exteriorOutwardPairing_integrable M ν w r e (v k) k
  have hz : (∫ x, t x * z x ∂(exteriorSideMeasure M e).restrict ΓD) = 0 := by
    have h := navierStokesBilinearExteriorTrace_zero_on_essential M hΩ ΓD e v hv k
    calc
      _ = ∫ _ : V, (0 : ℝ) ∂(exteriorSideMeasure M e).restrict ΓD := by
        apply integral_congr_ae
        exact h.mono fun x hx => by
          change z x = 0 at hx
          change t x * z x = 0
          rw [hx, mul_zero]
      _ = 0 := integral_zero _ _
  change (∫ x, t x * z x ∂exteriorSideMeasure M e) =
    ∫ x, t x * z x ∂(exteriorSideMeasure M e).restrict ΓN[ΓD]
  calc
    _ = ∫ x, t x * z x ∂((exteriorSideMeasure M e).restrict ΓD +
        (exteriorSideMeasure M e).restrict ΓN[ΓD]) :=
      congrArg (fun μ : Measure V => ∫ x, t x * z x ∂μ)
        (exteriorSideMeasure_restrict_add M hΩ.interior_closure_eq ΓD hD e).symm
    _ = _ := by
      rw [integral_add_measure hint.restrict hint.restrict, hz, zero_add]

variable [Fintype I]

private abbrev InteriorIncidence := {a : Slot // IsInterior M a}
local notation "J" => InteriorIncidence M

local instance bilinearQuadrilateralInteriorIncidenceFintype : Fintype J := Fintype.ofFinite _

private theorem sum_incidence (F : Slot → ℝ) :
    (∑ a : Slot, F a) = (∑ a : J, F a.val) + ∑ e : E, F e.val := by
  classical
  let e : J ⊕ E ≃ Slot := Equiv.sumCompl (IsInterior M)
  calc
    _ = ∑ a : J ⊕ E, F (e a) := (Equiv.sum_comp e F).symm
    _ = _ := Fintype.sum_sum_type (fun a => F (e a))

omit [Finite I] [Fintype I] in
private theorem exteriorHalfJump_eq_outwardTraction
    (ν : ℝ) (w : ∀ i, Fin 2 → H[2,K[i]]) (r : ∀ i, H[1,K[i]])
    (e : E) (k : Fin 2) (x : V) :
    navierStokesBilinearSideHalfJump M ν w r k e.val x =
      outwardTraction M ν w r k e.val x := by
  rw [navierStokesBilinearSideHalfJump, partner_of_not_isInterior M e.property]
  change (outwardTraction M ν w r k e.val x + outwardTraction M ν w r k e.val x) / 2 = _
  ring

/-- The physical mixed residual has cell momentum and divergence terms,
interior traction half-jumps, and outward numerical traction minus prescribed
traction on the natural portion of each exterior side. -/
def navierStokesBilinearMeshMixedResidual (ν : ℝ) (f : Fin 2 → StokesPressure Ω)
    (ΓD : Set V) (n : StokesBoundaryValues ((σ).restrict ΓN[ΓD]))
    (w : ∀ i, Fin 2 → H[2,K[i]]) (r : ∀ i, H[1,K[i]])
    (v : StokesVelocity Ω) (q : StokesPressure Ω) : ℝ :=
  (∑ i, (
    let R := navierStokesCellResiduals (navierStokesBilinearCellEmbedding M i) ν
      (fun k => navierStokesPartitionCellL2 P i (f k)) (w i) (r i)
    (∑ k, Elliptic.load K[i] (R.1 k) (navierStokesPartitionCellTest P i (v k))) +
      ⟪R.2, navierStokesPartitionCellL2 P i q⟫_ℝ)) -
    (∑ k : Fin 2, ∑ a : J, ∫ x, navierStokesBilinearSideHalfJump M ν w r k a.val x *
      incidenceTrace M a.val (v k) x ∂sideMeasure M a.val) -
    ∑ k : Fin 2, ∑ e : E, ∫ x, (outwardTraction M ν w r k e.val x - n k x) *
      navierStokesBilinearExteriorCellTrace M e (v k) x
      ∂(exteriorSideMeasure M e).restrict ΓN[ΓD]

set_option maxHeartbeats 4000000 in
-- Both exterior terms use the same restricted side measure.
/-- On homogeneous essential tests the mixed residual is the physical
jump residual with the prescribed natural load added. -/
theorem navierStokesBilinearMeshMixedResidual_eq (ν : ℝ) (f : Fin 2 → StokesPressure Ω)
    (ΓD : Set V) (hD : MeasurableSet ΓD) (n : StokesBoundaryValues ((σ).restrict ΓN[ΓD]))
    (w : ∀ i, Fin 2 → H[2,K[i]]) (r : ∀ i, H[1,K[i]])
    (v : StokesVelocity Ω) (q : StokesPressure Ω)
    (hv : stokesBoundaryTrace Ω T ΓD v = 0) :
    navierStokesBilinearMeshMixedResidual M hΩ ν f ΓD n w r v q =
      navierStokesBilinearMeshJumpResidual M ν f w r v q +
        navierStokesBilinearNaturalSideLoad M hΩ ΓN[ΓD] n v := by
  let F (k : Fin 2) (a : Slot) : ℝ :=
    ∫ x, navierStokesBilinearSideHalfJump M ν w r k a x *
      incidenceTrace M a (v k) x ∂sideMeasure M a
  let μ (e : E) := (exteriorSideMeasure M e).restrict ΓN[ΓD]
  have hE (k : Fin 2) (e : E) : F k e.val = ∫ x, outwardTraction M ν w r k e.val x *
      navierStokesBilinearExteriorCellTrace M e (v k) x ∂μ e := by
    dsimp only [F, μ]
    simp_rw [exteriorHalfJump_eq_outwardTraction M ν w r e k]
    exact exteriorOutwardPairing_eq_naturalPortion M hΩ ΓD hD ν w r e v hv k
  have hsub (k : Fin 2) (e : E) :
      (∫ x, (outwardTraction M ν w r k e.val x - n k x) *
        navierStokesBilinearExteriorCellTrace M e (v k) x ∂μ e) =
        F k e.val - ∫ x, n k x * navierStokesBilinearExteriorCellTrace M e (v k) x ∂μ e := by
    have ht := (exteriorOutwardPairing_integrable M ν w r e (v k) k).restrict (s := ΓN[ΓD])
    have hn : Integrable (fun x => n k x * navierStokesBilinearExteriorCellTrace M e (v k) x)
        (μ e) :=
      ((Lp.memLp (n k)).mono_measure
        (Measure.restrict_mono le_rfl (exteriorSideMeasure_le M hΩ e))).integrable_mul
        ((Lp.memLp (incidenceTrace M e.val (v k))).mono_measure
          Measure.restrict_le_self)
    simp_rw [sub_mul]
    rw [integral_sub ht hn, hE k e]
  let U : ℝ := ∑ i, (
    let R := navierStokesCellResiduals (navierStokesBilinearCellEmbedding M i) ν
      (fun k => navierStokesPartitionCellL2 P i (f k)) (w i) (r i)
    (∑ k, Elliptic.load K[i] (R.1 k) (navierStokesPartitionCellTest P i (v k))) +
      ⟪R.2, navierStokesPartitionCellL2 P i q⟫_ℝ)
  change U - (∑ k : Fin 2, ∑ a : J, F k a.val) -
      (∑ k : Fin 2, ∑ e : E, ∫ x, (outwardTraction M ν w r k e.val x - n k x) *
        navierStokesBilinearExteriorCellTrace M e (v k) x ∂μ e) =
    U - (∑ k : Fin 2, ∑ a : Slot, F k a) +
      ∑ k : Fin 2, ∑ e : E, ∫ x, n k x *
        navierStokesBilinearExteriorCellTrace M e (v k) x ∂μ e
  simp_rw [hsub, sum_incidence M, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel


local notation "Ext" =>
  IsLipschitzDomain.isSobolevExtensionDomain_two (d := 1) hΩ M.partition.bounded
local notation "Embedding" => NavierStokesL4Embedding.ofExtensionTwo Ext
local notation "Q₁pressure" =>
  LinearMap.range (LinearMap.comp (ContinuousLinearMap.toLinearMap (fnL ℝ Basis2 1 2 Ω volume))
    (M.q1Assembly.sobolevInterpolate (by decide) 2))

set_option maxHeartbeats 4500000 in
-- Use the physical cell traces in Green's formula and the exterior trace in the weak problem.
/-- **Equation (8.63)** of [elman2014finite] on a fitted Lipschitz mesh of
strictly convex bilinear quadrilaterals with the physical Q₂–Q₁ pair.
Numerical and prescribed traction use the same restricted exterior arclength. -/
theorem equation_8_63_bilinear_quadrilateral_mixed_boundary
    {ν : ℝ} (f : Fin 2 → StokesPressure Ω)
    (ΓD : Set V) (hD : MeasurableSet ΓD) (n : StokesBoundaryValues ((σ).restrict ΓN[ΓD]))
    {gD : StokesBoundaryValues ((σ).restrict ΓD)}
    {u : StokesVelocity Ω} {p : StokesPressure Ω}
    (hu : IsWeakNavierStokesForLoad Ω Embedding (stokesBoundaryTrace Ω T ΓD) gD ν
      (navierStokesLoad Ω f + stokesWeakLoad Ω (stokesBoundaryTrace Ω T ΓN[ΓD]) n) u p)
    (uh : StokesVelocity Ω) (ph : StokesPressure Ω)
    (hw : ∀ k, uh k ∈ LinearMap.range (M.q2Assembly.sobolevInterpolate (by decide) 2))
    (hp : ph ∈ Q₁pressure) :
    ∃ (w : ∀ i, Fin 2 → H[2,K[i]]) (r : ∀ i, H[1,K[i]]),
      (∀ i k, stokesVelocityOfH2 K[i] (w i) k = navierStokesPartitionCellTest P i (uh k)) ∧
      (∀ i, weakDeriv (r i) 0 = navierStokesPartitionCellL2 P i ph) ∧
      ∀ (v : StokesVelocity Ω) (q : StokesPressure Ω), stokesBoundaryTrace Ω T ΓD v = 0 →
        navierStokesStokesForm Ω ν (u - uh) (p - ph) v q +
          convectionDifference Ω Embedding uh (u - uh) v =
          navierStokesBilinearMeshMixedResidual M hΩ ν f ΓD n w r v q := by
  obtain ⟨w, r, hw₁, hr₁, heq⟩ := equation_8_63_bilinear_quadrilateral_cells M Embedding f
    (stokesBoundaryTrace Ω T ΓD)
    (stokesWeakLoad Ω (stokesBoundaryTrace Ω T ΓN[ΓD]) n)
    hu (fun i : I => Trace[i]) uh ph hw hp
  refine ⟨w, r, hw₁, hr₁, fun v q hv => ?_⟩
  rw [heq v q hv,
    ← navierStokesBilinearMeshJumpResidual_eq M (hΩ.hasSmoothDensity M.partition.bounded p₂),
    navierStokesBilinearMeshMixedResidual_eq M hΩ ν f ΓD hD n w r v q hv,
    navierStokesBilinearNaturalSideLoad_eq M hΩ _ (isClosed_frontier.measurableSet.diff hD)]

end

end ElmanSilvesterWathen.Chapter08
