/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Numlib.Analysis.Variational.Inequality.Complementarity.MinSelection

/-!
# Local smoothness and perturbation bounds for the minimum residual
-/

open Filter Set Topology

namespace Complementarity

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

/-- The difference of two Euclidean minimum residuals is bounded by
a multiple of the largest field difference. -/
theorem exists_norm_minResidual_sub_le :
    ∃ C > (0 : ℝ), ∀ u v u' v' : V,
      ‖minResidual Prod.fst Prod.snd (u, v) -
        minResidual Prod.fst Prod.snd (u', v')‖ ≤ C * max ‖u - u'‖ ‖v - v'‖ := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap
  refine ⟨‖L‖ + 1, by positivity, fun u v u' v' => ?_⟩
  let z (i : ι) := min (u i) (v i) - min (u' i) (v' i)
  have hnonneg : 0 ≤ max ‖u - u'‖ ‖v - v'‖ :=
    (norm_nonneg _).trans (le_max_left _ _)
  have hz : ‖z‖ ≤ max ‖u - u'‖ ‖v - v'‖ := by
    refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun i => ?_
    have h := lipschitzWith_min.dist_le_mul (u i, v i) (u' i, v' i)
    rw [Prod.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, dist_eq_norm] at h
    exact h.trans (max_le_max (PiLp.norm_apply_le (u - u') i) (PiLp.norm_apply_le (v - v') i))
  change ‖L z‖ ≤ _
  exact (L.le_opNorm z).trans
    ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hnonneg))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : E → EuclideanSpace ℝ ι} {a : E} {DF DG : E →L[ℝ] EuclideanSpace ℝ ι}

/-- A strict row selection remains the minimum on a neighborhood.
The masked derivative is therefore a strict derivative of the equation. -/
theorem hasStrictFDerivAt_minResidual_of_strict (b : ι → Bool)
    (hF : HasStrictFDerivAt F DF a) (hG : HasStrictFDerivAt G DG a)
    (hb : ∀ i, if b i then F a i < G a i else G a i < F a i) :
    HasStrictFDerivAt (minResidual F G) ((coordinateSelection b).comp (DF.prod DG)) a := by
  have he : minPiece F G b =ᶠ[𝓝 a] minResidual F G := by
    have hnear (i : ι) : ∀ᶠ x in 𝓝 a, if b i then F x i < G x i else G x i < F x i := by
      have hFc := (EuclideanSpace.proj i).continuous.continuousAt.comp hF.continuousAt
      have hGc := (EuclideanSpace.proj i).continuous.continuousAt.comp hG.continuousAt
      by_cases hi : b i
      · have ht : F a i < G a i := by simpa only [hi, ite_true] using hb i
        simpa only [hi, ite_true, Function.comp_apply, EuclideanSpace.coe_proj] using
          hFc.eventually_lt hGc ht
      · have ht : G a i < F a i := by simpa only [hi, Bool.false_eq_true, ite_false] using hb i
        simpa only [hi, Bool.false_eq_true, ite_false, Function.comp_apply, EuclideanSpace.coe_proj]
          using hGc.eventually_lt hFc ht
    filter_upwards [Filter.eventually_all.mpr hnear] with x hx
    symm
    apply activePieces_minResidual_iff.mpr
    intro i
    by_cases hi : b i
    · simp only [hi, ite_true]
      exact (by simpa only [hi, ite_true] using hx i : F x i < G x i).le
    · simp only [hi, Bool.false_eq_true, ite_false]
      exact (by simpa only [hi, Bool.false_eq_true, ite_false] using hx i : G x i < F x i).le
  have hd := (coordinateSelection b).hasStrictFDerivAt.comp a (hF.prodMk hG)
  exact hd.congr_of_eventuallyEq he

end Complementarity
