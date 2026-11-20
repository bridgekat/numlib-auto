/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedStokesEstimator

/-! # The fitted Stokes boundary residual pairing -/

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H₁[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T

variable {Ω : Opens V} {I : Type*} [Fintype I] {M : PoissonRectangleQ1Mesh Ω I}
  (R : PoissonRectangleSideRefinement M)
  (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)

local notation "λ[" e "]" => poissonRectangleSideMeasure M e

private def localSidePartner : Equiv.Perm (I × Fin 4) := by
  classical
  let f (e : I × Fin 4) := if he : poissonRectangleIsBoundarySide M R e then e
    else poissonRectanglePartner M R e he
  refine (show Function.Involutive f from fun e => ?_).toPerm f
  by_cases he : poissonRectangleIsBoundarySide M R e
  · simp [f, he]
  · have hn := poissonRectanglePartner_not_boundary M R e he
    simpa only [f, dite_eq_right he, dite_eq_right hn] using poissonRectanglePartner_partner M R e he

/-- The natural boundary load on one side and in one velocity component. -/
def stokesRectangleNaturalTractionMoment (D : Finset (I × Fin 4))
    (s : (I × Fin 4) → Fin 2 → V → ℝ) (v : ∀ i, H₁[(M.cells i).cell])
    (k : Fin 2) (e : I × Fin 4) : ℝ := by
  classical
  exact if poissonRectangleIsBoundarySide M R e ∧ e ∉ D then
    ∫ x, s e k x * (tr e.1).traceL 2 ENNReal.ofNat_ne_top (v e.1) x ∂λ[e]
  else 0

set_option maxHeartbeats 6500000 in
-- The cell traces are L² classes for different boundary measures.
/-- Summing the signed fitted stress residual pairs the two outward
stresses on each interior side. The exterior term subtracts prescribed
traction on natural sides, and the test trace vanishes on essential sides. -/
theorem stokesRectangleStressPairing_eq
    (w : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (p : ∀ i, H₁[(M.cells i).cell])
    (D : Finset (I × Fin 4)) (s : (I × Fin 4) → Fin 2 → V → ℝ)
    (v : ∀ i, H₁[(M.cells i).cell]) (k : Fin 2)
    (hσ : ∀ i, (B i).σ = ∑ a : Fin 4, λ[(i, a)])
    (hs : ∀ e, MemLp (s e k) 2 λ[e])
    (hmatch : ∀ e (he : ¬ poissonRectangleIsBoundarySide M R e),
      (tr e.1).traceL 2 ENNReal.ofNat_ne_top (v e.1) =ᵐ[λ[e]]
        (tr (poissonRectanglePartner M R e he).1).traceL 2 ENNReal.ofNat_ne_top
          (v (poissonRectanglePartner M R e he).1))
    (hzero : ∀ e, e ∈ D → (tr e.1).traceL 2 ENNReal.ofNat_ne_top (v e.1) =ᵐ[λ[e]]
      (fun _ => 0)) :
    (∑ e : I × Fin 4, ∫ x, stokesRectangleSubtractedStressResidual R B tr w p D s e k x *
      (tr e.1).traceL 2 ENNReal.ofNat_ne_top (v e.1) x ∂λ[e]) =
      (∑ i, ⟪stokesOutwardTraction (tr i) 1 (w i) (p i) k,
        (tr i).traceL 2 ENNReal.ofNat_ne_top (v i)⟫_ℝ) -
      ∑ e, stokesRectangleNaturalTractionMoment R B tr D s v k e := by
  classical
  let t (i : I) := stokesOutwardTraction (tr i) 1 (w i) (p i) k
  let τ (i : I) := (tr i).traceL 2 ENNReal.ofNat_ne_top (v i)
  let J (e : I × Fin 4) := ∫ x, t e.1 x * τ e.1 x ∂λ[e]
  let S := stokesRectangleNaturalTractionMoment R B tr D s v k
  let K := localSidePartner R
  have hdom (e : I × Fin 4) : λ[e] ≤ (B e.1).σ := by
    rw [hσ]
    exact Finset.single_le_sum (f := fun a => λ[(e.1, a)]) (fun _ _ => bot_le)
      (Finset.mem_univ e.2)
  have ht (e : I × Fin 4) := (Lp.memLp (t e.1)).mono_measure (hdom e)
  have hτ (e : I × Fin 4) := (Lp.memLp (τ e.1)).mono_measure (hdom e)
  have hJ (e : I × Fin 4) : Integrable (fun x => t e.1 x * τ e.1 x) λ[e] :=
    (ht e).integrable_mul (hτ e)
  have hsplit : (∑ i, ⟪t i, τ i⟫_ℝ) = ∑ e, J e := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [L2.inner_eq_integral_mul]
    have hmeas := congrArg (fun μ => ∫ x, t i x * τ i x ∂μ) (hσ i)
    exact hmeas.trans (integral_finsetSum_measure (fun a _ => hJ (i, a)))
  change (∑ e : I × Fin 4, ∫ x, stokesRectangleSubtractedStressResidual R B tr w p D s e k x *
      τ e.1 x ∂λ[e]) = (∑ i, ⟪t i, τ i⟫_ℝ) - ∑ e, S e
  rw [hsplit]
  have hside (e : I × Fin 4) :
      (∫ x, stokesRectangleSubtractedStressResidual R B tr w p D s e k x * τ e.1 x ∂λ[e]) =
        (J e + J (K e)) / 2 - S e := by
    by_cases he : poissonRectangleIsBoundarySide M R e
    · have hKe : K e = e := by simp [K, localSidePartner, he]
      rw [hKe]
      by_cases hd : e ∈ D
      · have hJe : J e = 0 := by
          have hzeroProduct : (fun x => t e.1 x * τ e.1 x) =ᵐ[λ[e]] (fun _ => 0) := by
            filter_upwards [hzero e hd] with x hx
            change τ e.1 x = 0 at hx
            rw [hx, mul_zero]
          exact (integral_congr_ae hzeroProduct).trans (by simp)
        simp [stokesRectangleSubtractedStressResidual, stokesRectangleStressResidual,
          he, hd, S, stokesRectangleNaturalTractionMoment, hJe]
      · simp only [stokesRectangleSubtractedStressResidual, ite_eq_left he,
          neg_stokesRectangleStressResidual_natural R B tr w p D s e he hd, Pi.sub_apply]
        change (∫ x, (t e.1 x - s e k x) * τ e.1 x ∂λ[e]) = _
        simp only [sub_mul, S, stokesRectangleNaturalTractionMoment, he, hd, not_false_eq_true, and_self, ite_true]
        have hsub : (∫ x, t e.1 x * τ e.1 x - s e k x * τ e.1 x ∂λ[e]) =
            J e - ∫ x, s e k x * τ e.1 x ∂λ[e] :=
          integral_sub (hJ e) ((hs e).integrable_mul (hτ e))
        rw [hsub]
        ring
    · let f := poissonRectanglePartner M R e he
      have hKe : K e = f := by simp [K, localSidePartner, he, f]
      have hmeasure : λ[f] = λ[e] := by
        have hEnds := (poissonRectanglePartner_endpoints M R e he).1
        change poissonRectangleSideEndpoints M f = poissonRectangleSideEndpoints M e at hEnds
        change EuclideanSpace.edgeMeasure (poissonRectangleSideEndpoints M f).1
            (poissonRectangleSideEndpoints M f).2 =
          EuclideanSpace.edgeMeasure (poissonRectangleSideEndpoints M e).1
            (poissonRectangleSideEndpoints M e).2
        rw [hEnds]
      have hpair : (∫ x, t f.1 x * τ e.1 x ∂λ[e]) = J f := by
        change _ = ∫ x, t f.1 x * τ f.1 x ∂λ[f]
        rw [hmeasure]
        exact integral_congr_ae (Filter.EventuallyEq.rfl.mul (hmatch e he))
      have htf : MemLp (t f.1 : V → ℝ) 2 λ[e] := by
        rw [← hmeasure]
        exact ht f
      rw [hKe]
      simp only [stokesRectangleSubtractedStressResidual, ite_eq_right he,
        stokesRectangleStressResidual, S, stokesRectangleNaturalTractionMoment, he, false_and, ite_false, sub_zero]
      change (∫ x, (t e.1 x + t f.1 x) / 2 * τ e.1 x ∂λ[e]) = _
      have heq : (∫ x, (t e.1 x + t f.1 x) / 2 * τ e.1 x ∂λ[e]) =
          ∫ x, (t e.1 x * τ e.1 x + t f.1 x * τ e.1 x) * (2 : ℝ)⁻¹ ∂λ[e] := by
        exact integral_congr_ae (.of_forall fun x => by ring)
      rw [heq, integral_mul_const]
      have hadd : (∫ x, t e.1 x * τ e.1 x + t f.1 x * τ e.1 x ∂λ[e]) =
          J e + ∫ x, t f.1 x * τ e.1 x ∂λ[e] :=
        integral_add (hJ e) (htf.integrable_mul (hτ e))
      rw [hadd, hpair, div_eq_mul_inv]
  simp_rw [hside, div_eq_mul_inv, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]
  rw [Equiv.sum_comp K J]
  ring

end
end ElmanSilvesterWathen.Chapter03
