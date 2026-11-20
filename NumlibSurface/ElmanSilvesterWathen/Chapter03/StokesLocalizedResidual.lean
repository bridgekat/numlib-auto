/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesResidualAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesResidualVolumes

/-! # The localized weak Stokes residual -/

open MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T

variable {Ω : Opens V} {I : Type*} [Fintype I] {M : PoissonRectangleQ1Mesh Ω I}
  (R : PoissonRectangleSideRefinement M)
  (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)

local notation "λ[" e "]" => poissonRectangleSideMeasure M e

set_option maxHeartbeats 4500000 in
-- The volume partition and the boundary traces live in different restricted spaces.
/-- The two localized rows in (3.143) of [elman2014finite] on a fitted
rectangular mesh. The pressure and velocity may have different cell
regularity. The subtracted edge residual includes computed minus
prescribed traction on natural sides, consistently with (3.141). -/
theorem stokesLocalizedResidualIdentity
    (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
    (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell])
    (pT : ∀ i, SobolevEuclidean 2 1 2 (M.cells i).cell)
    (hw : ∀ i, stokesRectangleRestrictVelocity M i w =
      stokesVelocityOfH2 (M.cells i).cell (wT i))
    (hp : ∀ i, stokesRectangleRestrictPressure M i ph = weakDeriv (pT i) 0)
    (D : Finset (I × Fin 4)) (s : (I × Fin 4) → Fin 2 → V → ℝ)
    (v : StokesVelocity Ω) (q : StokesPressure Ω)
    (hσ : ∀ i, (B i).σ = ∑ a : Fin 4, λ[(i, a)])
    (hs : ∀ e k, MemLp (s e k) 2 λ[e])
    (hmatch : ∀ e (he : ¬ poissonRectangleIsBoundarySide M R e) (k : Fin 2),
      (tr e.1).traceL 2 ENNReal.ofNat_ne_top (stokesRectangleRestrictVelocity M e.1 v k)
        =ᵐ[λ[e]]
        (tr (poissonRectanglePartner M R e he).1).traceL 2 ENNReal.ofNat_ne_top
          (stokesRectangleRestrictVelocity M (poissonRectanglePartner M R e he).1 v k))
    (hzero : ∀ e, e ∈ D → ∀ k : Fin 2,
      (tr e.1).traceL 2 ENNReal.ofNat_ne_top (stokesRectangleRestrictVelocity M e.1 v k)
        =ᵐ[λ[e]] (fun _ => 0))
    (hMom : stokesVelocityForm Ω u v - stokesPressureForm Ω p v =
      ∑ k : Fin 2, ∑ e, stokesRectangleNaturalTractionMoment R B tr D s
        (fun i => stokesRectangleRestrictVelocity M i v k) k e)
    (hDiv : stokesPressureForm Ω q u = 0) :
    (stokesVelocityForm Ω (u - w) v - stokesPressureForm Ω (p - ph) v =
      (∑ i, ∑ k : Fin 2, Elliptic.load (M.cells i).cell
        ((stokesAposterioriResiduals (wT i) (pT i)).1 k)
        (stokesRectangleRestrictVelocity M i v k)) -
      ∑ k : Fin 2, ∑ e : I × Fin 4, ∫ x,
        stokesRectangleSubtractedStressResidual R B tr wT pT D s e k x *
          (tr e.1).traceL 2 ENNReal.ofNat_ne_top
            (stokesRectangleRestrictVelocity M e.1 v k) x ∂λ[e]) ∧
    -stokesPressureForm Ω q (u - w) =
      ∑ i, ⟪stokesRectangleRestrictPressure M i q,
        (stokesAposterioriResiduals (wT i) (pT i)).2⟫_ℝ := by
  let vT (i : I) := stokesRectangleRestrictVelocity M i v
  let J (i : I) (k : Fin 2) := ⟪stokesOutwardTraction (tr i) 1 (wT i) (pT i) k,
    (tr i).traceL 2 ENNReal.ofNat_ne_top (vT i k)⟫_ℝ
  let P (i : I) (k : Fin 2) := Elliptic.load (M.cells i).cell
    ((stokesAposterioriResiduals (wT i) (pT i)).1 k) (vT i k)
  have hcell (i : I) :
      -stokesVelocityForm (M.cells i).cell (stokesRectangleRestrictVelocity M i w) (vT i) +
        stokesPressureForm (M.cells i).cell (stokesRectangleRestrictPressure M i ph) (vT i) =
      (∑ k, P i k) - ∑ k, J i k := by
    rw [hw i, hp i, stokesVelocityForm_apply]
    have hb : stokesPressureForm (M.cells i).cell (weakDeriv (pT i) 0) (vT i) =
        ∑ k : Fin 2, ⟪weakDeriv (pT i) 0, weakDeriv (vT i k) (MultiIndexLE.single k)⟫_ℝ := by
      change ⟪weakDeriv (pT i) 0, stokesDivergence (M.cells i).cell (vT i)⟫_ℝ = _
      rw [stokesDivergence_apply, inner_sum]
    rw [hb, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => stokesCell_residual_green (tr i) (wT i) (pT i) (vT i k) k
  have hvolume : -stokesVelocityForm Ω w v + stokesPressureForm Ω ph v =
        (∑ i, ∑ k, P i k) - ∑ i, ∑ k, J i k := by
    calc
      _ = ∑ i, (-stokesVelocityForm (M.cells i).cell
          (stokesRectangleRestrictVelocity M i w) (vT i) +
          stokesPressureForm (M.cells i).cell (stokesRectangleRestrictPressure M i ph) (vT i)) := by
        rw [stokesVelocityForm_eq_sum_rectangles M, stokesPressureForm_eq_sum_rectangles M,
          ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      _ = ∑ i, ((∑ k, P i k) - ∑ k, J i k) := Finset.sum_congr rfl fun i _ => hcell i
      _ = _ := Finset.sum_sub_distrib _ _
  have hedge :
      (∑ k : Fin 2, ∑ e : I × Fin 4, ∫ x,
        stokesRectangleSubtractedStressResidual R B tr wT pT D s e k x *
          (tr e.1).traceL 2 ENNReal.ofNat_ne_top (vT e.1 k) x ∂λ[e]) =
      (∑ i, ∑ k, J i k) -
        ∑ k : Fin 2, ∑ e, stokesRectangleNaturalTractionMoment R B tr D s (fun i => vT i k) k e := by
    have hpair (k : Fin 2) := stokesRectangleStressPairing_eq R B tr wT pT D s
      (fun i => vT i k) k hσ (fun e => hs e k)
      (fun e he => hmatch e he k) (fun e he => hzero e he k)
    simp_rw [hpair, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  constructor
  · rw [map_sub, sub_apply, map_sub, sub_apply]
    change _ = (∑ i, ∑ k, P i k) - _
    rw [hedge]
    linarith only [hMom, hvolume]
  · rw [map_sub, hDiv, zero_sub, neg_neg, stokesPressureForm_eq_sum_rectangles M]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw i]
    rfl

end
end ElmanSilvesterWathen.Chapter03
