/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section01.Projection

/-!
# Transfer of projection Jacobians to the local polyhedral model
-/

open ConvexAnalysis Filter Set Topology

namespace FacchineiPang.Chapter04

/-- A locally translated model inherits every limiting Jacobian, by shifting
the tail of a sequence of differentiability points. -/
theorem limitingJacobian_model_subset_of_eventually_eq_translate
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f D : E → F} {x : E} {c : F}
    (he : f =ᶠ[𝓝 x] fun y => c + D (y - x)) :
    limitingJacobianWithin f univ x ⊆ limitingJacobianWithin D univ 0 := by
  intro A hA
  obtain ⟨u, hu, hux, huA⟩ := hA
  obtain ⟨U, hUeq, hU, hxU⟩ := mem_nhds_iff.mp he
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hux.eventually (hU.mem_nhds hxU))
  let v (k : ℕ) := u (k + N) - x
  have hder (k : ℕ) : HasFDerivAt D (fderiv ℝ f (u (k + N))) (v k) := by
    let p := u (k + N)
    have hpU : p ∈ U := hN _ (by omega)
    let shift (w : E) := w + x
    have hshift : HasFDerivAt shift (ContinuousLinearMap.id ℝ E) (v k) :=
      (hasFDerivAt_id (v k)).add_const x
    have hp : shift (v k) = p := by simp only [shift, v, p, sub_add_cancel]
    have hF : HasFDerivAt (fun y => f (shift y) - c) (fderiv ℝ f p) (v k) := by
      have hd : HasFDerivAt f (fderiv ℝ f p) (shift (v k)) :=
        hp.symm ▸ (hu (k + N)).2.hasFDerivAt
      simpa only [ContinuousLinearMap.comp_id, Function.comp_apply] using
        (hd.comp (v k) hshift).sub_const c
    have heq : (fun y => f (shift y) - c) =ᶠ[𝓝 (v k)] D := by
      have hcont : ContinuousAt shift (v k) := continuous_id.continuousAt.add_const x
      have hvU : U ∈ 𝓝 (shift (v k)) := hp.symm ▸ hU.mem_nhds hpU
      filter_upwards [hcont.tendsto hvU] with y hy
      have ht : f (shift y) = c + D (shift y - x) := hUeq hy
      rw [ht, add_sub_cancel_left, show shift y - x = y by simp [shift]]
    exact hF.congr_of_eventuallyEq heq.symm
  refine ⟨v, fun k => ⟨mem_univ _, (hder k).differentiableAt⟩, ?_, ?_⟩
  · simpa only [v, Function.comp_apply, sub_self] using
      (hux.comp (tendsto_add_atTop_nat N)).sub_const x
  · exact (huA.comp (tendsto_add_atTop_nat N)).congr' (Eventually.of_forall fun k =>
      (hder k).fderiv.symm)

/-- The limiting Jacobian inclusion in **Lemma 4.6.6** of [facchinei2003finite]
holds for a nonempty polyhedral feasible set. -/
theorem lemma_4_6_6_polyhedral {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Polyhedral K) (hne : K.Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    limitingJacobianWithin (bestApprox K) univ x ⊆
      limitingJacobianWithin (bouligandDerivative (bestApprox K) x) univ 0 := by
  obtain ⟨hmodel, hstrong⟩ := theorem_4_1_1 hK hne x
  rw [hstrong.1.bouligandDerivative_eq]
  exact limitingJacobian_model_subset_of_eventually_eq_translate hmodel

end FacchineiPang.Chapter04
