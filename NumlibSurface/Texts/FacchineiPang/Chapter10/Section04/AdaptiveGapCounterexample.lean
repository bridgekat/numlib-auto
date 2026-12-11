/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.AdaptiveLineSearch
import Numlib.Analysis.Variational.Inequality.Regularization.Monotone
import Numlib.Nonlinear.Order
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section04.GapLineSearchCounterexample

/-!
# Counterexample to the printed adaptive D-gap local rate
-/

open Constrained Filter Set Topology

namespace FacchineiPang.Chapter10

local notation "I" => ContinuousLinearMap.id ℝ ℝ

private theorem adaptiveUpdateTest_id_false (K : Set ℝ) (t : ℝ) :
    ¬ DGap.adaptiveUpdateTest K (id : ℝ → ℝ) 2 1 2 1 t := by
  have he :
      ((fun v : ℝ => inner ℝ ((I + I) v) v) '' Metric.sphere 0 1) = ({2} : Set ℝ) := by
    ext r
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right, Real.norm_eq_abs] at hv
      have hs : v ^ 2 = 1 := by simpa only [hv, one_pow] using (sq_abs v).symm
      simp only [mem_singleton_iff, add_apply,
        ContinuousLinearMap.id_apply, Real.inner_apply]
      nlinarith only [hs]
    · rintro (rfl : r = 2)
      refine ⟨1, ?_, ?_⟩
      · simp
      · norm_num [Real.inner_apply]
  intro hu
  have hs := hu.2.1
  change 2 * 1 < sInf ((fun v : ℝ =>
    inner ℝ ((fderiv ℝ id t + (fderiv ℝ id t).adjoint) v) v) '' Metric.sphere 0 1) at hs
  rw [(hasFDerivAt_id t).fderiv, ContinuousLinearMap.adjoint_id, he, csInf_singleton, mul_one] at hs
  exact (lt_irrefl (2 : ℝ)) hs

/-- The local quadratic rate printed in **Theorem 10.4.12(b)** and **Corollary 10.4.13**
of [facchinei2003finite] fails with the allowed Armijo parameter 3/4. The identity field is
strongly monotone, its Jacobian is constant, and the constraints are empty. With threshold 1
and tolerance 2 the strict spectral test never passes, and every iterate is halved. -/
theorem theorem_10_4_12_b_rate_counterexample :
    ∃ (g : Fin 0 → ℝ → ℝ) (hg : ∀ j, ContDiff ℝ 2 (g j))
      (hcv : ∀ j, ConvexOn ℝ univ (g j)) (x d : ℕ → ℝ) (i : ℕ → ℕ),
      IsStronglyMonotoneOn (id : ℝ → ℝ) univ ∧ ContDiff ℝ 1 (id : ℝ → ℝ) ∧
      (∀ v : ℝ, v ≠ 0 → 0 < inner ℝ (fderiv ℝ (id : ℝ → ℝ) 0 v) v) ∧
      LipschitzWith 0 (fderiv ℝ (id : ℝ → ℝ)) ∧ IsInequalityCRCQPoint g 0 ∧
      IsVariationalInequalitySolution (id : ℝ → ℝ) 0 0 (inequalityFeasible g) 0 ∧
      DGap.AdaptiveNewtonLineSearchRun hg hcv id 2 (1 / 4) 3 (3 / 4)
        (fun _ => 1) (fun _ => 2) (fun _ => 1) x d i (fun _ => false) ∧
      Tendsto x atTop (𝓝 0) ∧ (∀ k, x (k + 1) = x k / 2) ∧
      ¬ ∃ C > (0 : ℝ), ∀ᶠ k in atTop, ‖x (k + 1)‖ ≤ C * ‖x k‖ ^ 2 := by
  obtain ⟨g, hg, hcv, x, d, i, hK, _, hsol, hrun, hlim, hnext, hnquad⟩ :=
    corollary_10_4_10_counterexample
  refine ⟨g, hg, hcv, x, d, i, isStronglyMonotoneOn_id _, contDiff_id, ?_, ?_, ?_,
    (hsol 0).mpr rfl, ?_, hlim, hnext, hnquad⟩
  · intro v hv
    rw [(hasFDerivAt_id (0 : ℝ)).fderiv, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  · have he : fderiv ℝ (id : ℝ → ℝ) = fun _ => I :=
      funext fun t => (hasFDerivAt_id t).fderiv
    rw [he]
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simp
  · refine ⟨by rw [hK]; trivial, Eventually.of_forall fun q J _ => ?_⟩
    have hJ (t : ℝ) : (range fun j : J => gradient (g j) t) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨j, hj⟩
      exact j.1.elim0
    rw [hJ, hJ]
  · refine ⟨?_, fun _ => rfl, hrun.nonstationary, hrun.direction, hrun.leastIndex, hrun.next⟩
    intro k
    simp only [Bool.false_eq_true, false_iff]
    exact adaptiveUpdateTest_id_false (inequalityFeasible g) (x k)

/-- The same strongly monotone instance disproves even the Q-superlinear
claim in the printed Corollary 10.4.13. -/
theorem counterexample_10_4_13_superlinear :
    ∃ (g : Fin 0 → ℝ → ℝ) (hg : ∀ j, ContDiff ℝ 2 (g j))
      (hcv : ∀ j, ConvexOn ℝ univ (g j)) (x d : ℕ → ℝ) (i : ℕ → ℕ),
      IsStronglyMonotoneOn (id : ℝ → ℝ) univ ∧ ContDiff ℝ 1 (id : ℝ → ℝ) ∧
      LipschitzWith 0 (fderiv ℝ (id : ℝ → ℝ)) ∧ IsInequalityCRCQPoint g 0 ∧
      IsVariationalInequalitySolution (id : ℝ → ℝ) 0 0 (inequalityFeasible g) 0 ∧
      DGap.AdaptiveNewtonLineSearchRun hg hcv id 2 (1 / 4) 3 (3 / 4)
        (fun _ => 1) (fun _ => 2) (fun _ => 1) x d i (fun _ => false) ∧
      Tendsto x atTop (𝓝 0) ∧ ¬ ConvergesSuperlinearly x 0 := by
  obtain ⟨g, hg, hcv, x, d, i, hm, hF, _, hJ, hCQ, hsol, hrun, hlim, hstep, hnquad⟩ :=
    theorem_10_4_12_b_rate_counterexample
  refine ⟨g, hg, hcv, x, d, i, hm, hF, hJ, hCQ, hsol, hrun, hlim, ?_⟩
  have hne (k : ℕ) : x k ≠ 0 := by
    intro hk
    apply hnquad
    have hz (j : ℕ) : x (k + j) = 0 := by
      induction j with
      | zero => exact hk
      | succ j hj => simp only [Nat.add_succ, hstep (k + j), hj, zero_div]
    refine ⟨1, one_pos, eventually_atTop.mpr ⟨k, fun l hl ↦ ?_⟩⟩
    have he := hz (l - k)
    rw [Nat.add_sub_cancel' hl] at he
    simp only [hstep l, he, zero_div, norm_zero, zero_pow two_ne_zero, mul_zero, le_refl]
  rintro ⟨c, hc, hle⟩
  obtain ⟨k, hk⟩ := (hc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have h := hle k
  rw [sub_zero, sub_zero, hstep, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Real.norm_eq_abs] at h
  exact (not_lt_of_ge h) (by
    have hh := mul_lt_mul_of_pos_right hk (norm_pos_iff.mpr (hne k))
    linarith only [hh])

end FacchineiPang.Chapter10
