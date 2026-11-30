/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Inequality.SeminormCompare
import Numlib.Analysis.PDE.Elliptic.Regularity

/-!
# The scalar and gradient Sobolev seminorms
-/

open MeasureTheory Set TopologicalSpace SobolevMultiIndex EuclideanSpace
open scoped ENNReal

namespace SobolevEuclidean

noncomputable section

/-- The first-order tensor Sobolev seminorm equals the norm of the weak gradient. -/
theorem sobolevSeminorm_fn_one_toReal_eq_gradNorm {d : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevEuclidean d 1 2 D) :
    (sobolevSeminorm (fn u) 1 2 D volume).toReal = gradNorm u := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := volume.restrict (D : Set E)
  let L := continuousMultilinearCurryFin1 ℝ E ℝ
  let w := weakIteratedFDeriv 1 (fn u) D volume
  have hw := ((memSobolev_fn u).memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
  have hL := L.continuous.comp_aestronglyMeasurable hw
  have hcoord (i : Fin d) :
      (fun x => L (w x) (EuclideanSpace.single i 1)) =ᵐ[μ]
        weakDeriv u (MultiIndexLE.single i) := by
    let a : Fin 1 → Fin d := fun _ => i
    have hi : (⟨multiIndexCount a, (sum_multiIndexCount a).le⟩ : MultiIndexLE (Fin d) 1) =
        MultiIndexLE.single i := by
      apply Subtype.ext
      funext j
      by_cases h : i = j
      · subst j
        simp [a, multiIndexCount]
      · simp [a, multiIndexCount, h]
    have heq := weakDeriv_multiIndexCount_ae_eq u (by decide : 1 ≤ 1) a
    rw [hi] at heq
    filter_upwards [heq] with x hx
    change continuousMultilinearCurryFin1 ℝ E ℝ (w x) (EuclideanSpace.single i 1) = _
    rw [continuousMultilinearCurryFin1_apply]
    refine (congrArg (w x) ?_).trans hx.symm
    funext j
    fin_cases j
    simp [a, basisFun_toBasis_apply]
  have he := SobolevEuclidean.eLpNorm_eq_gradNorm_of_forall_ae_eq u hL hcoord
  have hnorm : eLpNorm (fun x => L (w x)) 2 μ = eLpNorm w 2 μ :=
    eLpNorm_congr_norm_ae hL hw (.of_forall fun x => L.norm_map (w x))
  rw [hnorm] at he
  rw [sobolevSeminorm, he, ENNReal.toReal_ofReal (gradNorm_nonneg _)]

/-- The zero-order tensor Sobolev seminorm equals the scalar $L^2$ norm. -/
theorem sobolevSeminorm_fn_zero_toReal_eq_norm {d : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin d))} (u : SobolevEuclidean d 1 2 D) :
    (sobolevSeminorm (fn u) 0 2 D volume).toReal =
      ‖fnL ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis 1 2 D volume u‖ := by
  let μ := volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))
  have hU := (memSobolev_fn u).mono_order (by decide : (0 : ℕ∞) ≤ 1)
  have hw := (hasWeakIteratedFDerivOn_zero
    (hU.memLp.locallyIntegrableOn (by norm_num))).weakIteratedFDeriv_ae_eq
  have he : eLpNorm (weakIteratedFDeriv 0 (fn u) D volume) 2 μ = eLpNorm (fn u) 2 μ := by
    refine eLpNorm_congr_norm_ae
      (hU.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable hU.memLp.aestronglyMeasurable ?_
    filter_upwards [(ae_restrict_iff' D.isOpen.measurableSet).2 hw] with x hx
    rw [hx, LinearIsometryEquiv.norm_map]
  rw [sobolevSeminorm, he, Lp.norm_def]
  rfl

end
end SobolevEuclidean
