/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleClementDual
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLocalizedResidual
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesZeroBoundaryVelocity
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedQ1Velocity

/-! # Physical weak momentum residual on fitted rectangles -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T
local notation "μ[" T "]" => volume.restrict (T : Set V)

variable {Ω : Opens V} {I : Type*} {M : PoissonRectangleQ1Mesh Ω I}
  (R : PoissonRectangleSideRefinement M)
  (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
  (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell])

local notation "λ[" e "]" => poissonRectangleSideMeasure M e

variable (hσs : ∀ e : I × Fin 4,
  (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)

/-- The signed edge stress as an L² class for physical arclength. All exterior
sides have prescribed velocity in this enclosed formulation. -/
def stokesRectanglePhysicalStress [Fintype I] (e : I × Fin 4) (k : Fin 2) :
    Lp ℝ 2 λ[e] :=
  let J := stokesRectangleSubtractedStressResidual R B tr wT pT
    (poissonRectangleDirichletSides M R) 0 e k
  let h : MemLp J 2 λ[e] := by
    rw [← hσs e]
    exact stokesRectangleSubtractedStressResidual_memLp R B tr wT pT
      (poissonRectangleDirichletSides M R) 0 hσs (fun _ _ => MemLp.zero) e k
  h.toLp J

/-- The arclength class agrees almost everywhere with the signed stress. -/
theorem stokesRectanglePhysicalStress_ae [Fintype I] (e : I × Fin 4) (k : Fin 2) :
    (stokesRectanglePhysicalStress R B tr wT pT hσs e k : V → ℝ) =ᵐ[λ[e]]
      stokesRectangleSubtractedStressResidual R B tr wT pT
        (poissonRectangleDirichletSides M R) 0 e k := by
  unfold stokesRectanglePhysicalStress
  exact MemLp.coeFn_toLp _

include hσs in
/-- A globally smooth test has the same trace in the cell trace family
and in the global physical incidence trace. -/
theorem stokesRectangle_cellTrace_ae_of_smooth (v : StokesVelocity Ω) (f : Fin 2 → V → ℝ)
    (hf : ∀ k, ContDiff ℝ 1 (f k)) (hrep : ∀ k, fn (v k) =ᵐ[μ[Ω]] f k)
    (e : I × Fin 4) (k : Fin 2) :
    (tr e.1).traceL 2 ENNReal.ofNat_ne_top (stokesRectangleRestrictVelocity M e.1 v k)
      =ᵐ[λ[e]] f k := by
  have hrestr : fn (stokesRectangleRestrictVelocity M e.1 v k)
      =ᵐ[μ[(M.cells e.1).cell]] f k := by
    exact (fn_restrictL (M.cell_le e.1) (v k)).trans
      (ae_restrict_of_ae_restrict_of_subset (M.cell_le e.1) (hrep k))
  have hm : λ[e] ≤ (B e.1).σ := hσs e ▸ Measure.restrict_le_self
  exact ((tr e.1).traceL_ae_eq 2 ENNReal.ofNat_ne_top _ (f k)
    hrestr (hf k).continuous.continuousOn).filter_mono (ae_mono hm)

private theorem partner_measure (e : I × Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide M R e) :
    λ[poissonRectanglePartner M R e he] = λ[e] := by
  let f := poissonRectanglePartner M R e he
  have hh := (poissonRectanglePartner_endpoints M R e he).1
  change poissonRectangleSideEndpoints M f = poissonRectangleSideEndpoints M e at hh
  change edgeMeasure (poissonRectangleSideEndpoints M f).1 (poissonRectangleSideEndpoints M f).2 =
    edgeMeasure (poissonRectangleSideEndpoints M e).1 (poissonRectangleSideEndpoints M e).2
  rw [hh]

variable [Fintype I]

local notation "D" => poissonRectangleDirichletSides M R
local notation "X" => stokesZeroBoundaryVelocity Ω
local notation "vR" => stokesRectangleRestrictVelocity M
local notation "r[" i "," k "]" => Prod.fst (stokesAposterioriResiduals (wT i) (pT i)) k

set_option maxHeartbeats 3500000 in
-- The arclength and volume loads use different restricted measures on each cell.
/-- On enclosed velocity tests, the weak momentum error is the assembled
volume and physical arclength dual load. Smooth compactly supported
velocities identify the traces, and density gives the Sobolev identity. -/
theorem stokesRectangleMomentumError_eq_dual
    (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
    (hw : ∀ i, vR i w = stokesVelocityOfH2 (M.cells i).cell (wT i))
    (hp : ∀ i, stokesRectangleRestrictPressure M i ph = weakDeriv (pT i) 0)
    (hσ : ∀ i, (B i).σ = ∑ a : Fin 4, poissonRectangleSideMeasure M (i, a))
    (hMom : ∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0)
    (v : X) :
    stokesVelocityForm Ω (u - w) v - stokesPressureForm Ω (p - ph) v =
      ∑ k : Fin 2, poissonRectangleVolumeSideDual M R (fun i => r[i,k])
        (fun e => stokesRectanglePhysicalStress R B tr wT pT hσs e k)
        ((v : StokesVelocity Ω) k) := by
  classical
  let F : X →L[ℝ] ℝ :=
    (stokesVelocityForm Ω (u - w) - stokesPressureForm Ω (p - ph)).comp
      (stokesZeroBoundaryVelocity Ω).subtypeL
  let G : X →L[ℝ] ℝ := ∑ k : Fin 2,
    (poissonRectangleVolumeSideDual M R (fun i => r[i,k])
      (fun e => stokesRectanglePhysicalStress R B tr wT pT hσs e k)).comp
      ((PiLp.proj 2 (fun _ : Fin 2 => H[Ω]) k).comp (stokesZeroBoundaryVelocity Ω).subtypeL)
  have hclosed : IsClosed {x : X | F x = G x} := isClosed_eq F.continuous G.continuous
  have hD : stokesSmoothZeroBoundaryVelocities Ω ⊆ {x : X | F x = G x} := by
    intro z hz
    obtain ⟨f, hf, hrep, hfront⟩ := stokesSmoothZeroBoundaryVelocities_hasRepresentative Ω z hz
    have hT (e : I × Fin 4) (k : Fin 2) :
        (tr e.1).traceL 2 ENNReal.ofNat_ne_top (vR e.1 z k) =ᵐ[λ[e]] f k :=
      stokesRectangle_cellTrace_ae_of_smooth B tr hσs z f hf hrep e k
    have hmatch (e : I × Fin 4) (he : ¬ poissonRectangleIsBoundarySide M R e) (k : Fin 2) :
        (tr e.1).traceL 2 ENNReal.ofNat_ne_top (vR e.1 z k) =ᵐ[λ[e]]
        (tr (poissonRectanglePartner M R e he).1).traceL 2 ENNReal.ofNat_ne_top
          (vR (poissonRectanglePartner M R e he).1 z k) :=
      (hT e k).trans ((partner_measure R e he ▸ hT (poissonRectanglePartner M R e he) k).symm)
    have hDb : PoissonRectangleEssentialBoundary M R D :=
      fun e he => (Finset.mem_filter.mp he).2
    have hzero (e : I × Fin 4) (he : e ∈ D) (k : Fin 2) :
        (tr e.1).traceL 2 ENNReal.ofNat_ne_top (vR e.1 z k)
          =ᵐ[λ[e]] fun _ => 0 := by
      refine (hT e k).trans ((ae_mem_segment _ _).mono fun x hx => ?_)
      exact hfront k (poissonRectangleEssentialSides_subset_frontier M R D hDb
        (mem_iUnion₂.mpr ⟨e, he, hx⟩))
    have hload : stokesVelocityForm Ω u z - stokesPressureForm Ω p z =
        ∑ k : Fin 2, ∑ e, stokesRectangleNaturalTractionMoment R B tr D 0
          (fun i => vR i z k) k e := by
      rw [hMom]
      simp [stokesRectangleNaturalTractionMoment]
    have h := (stokesLocalizedResidualIdentity R B tr u w p ph wT pT hw hp D 0 z 0
      hσ (fun _ _ => MemLp.zero) hmatch hzero hload (by simp only [map_zero, zero_apply])).1
    have hedge (e : I × Fin 4) (k : Fin 2) :
        (∫ x, stokesRectangleSubtractedStressResidual R B tr wT pT D 0 e k x *
          (tr e.1).traceL 2 ENNReal.ofNat_ne_top (vR e.1 z k) x ∂λ[e]) =
          ⟪stokesRectanglePhysicalStress R B tr wT pT hσs e k,
            poissonRectangleSideTraceL M R e ((z : StokesVelocity Ω) k)⟫_ℝ := by
      rw [L2.inner_eq_integral_mul]
      have hR := (poissonRectangleSideTraceL_ae_eq M R e ((z : StokesVelocity Ω) k)).trans
        (poissonRectangleSideTrace_of_representative M R e ((z : StokesVelocity Ω) k)
          (hf k).continuous.continuousOn (hrep k))
      exact integral_congr_ae ((stokesRectanglePhysicalStress_ae R B tr wT pT hσs e k).symm.mul
        ((hT e k).trans hR.symm))
    change F z = G z
    change stokesVelocityForm Ω (u - w) z - stokesPressureForm Ω (p - ph) z = G z
    rw [h]
    simp only [G, sum_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      PiLp.proj_apply, poissonRectangleVolumeSideDual_apply, Elliptic.load_apply_inner, hedge,
      Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_comm
    · exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  have hv := hclosed.closure_subset
    (closure_mono hD (dense_stokesSmoothZeroBoundaryVelocities Ω v))
  change F v = G v at hv
  simpa only [F, G, sum_apply, ContinuousLinearMap.comp_apply, sub_apply,
    Submodule.subtypeL_apply, PiLp.proj_apply] using hv

end

end ElmanSilvesterWathen.Chapter03
