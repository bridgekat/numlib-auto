/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.SplitRate
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.VariableSteps

/-!
# Section 12.6.2. Linear rates for forward–backward splitting
-/

open ConvexAnalysis Metric Set
open scoped NNReal

namespace FacchineiPang.Chapter12

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Set E} {F G H : E → E} {c σ : ℝ} {L : ℝ≥0} {u : ℕ → E}

/-- **Proposition 12.6.5** of [facchinei2003finite]. The scaled natural residual
bounds the split forward–backward residual above and below. -/
theorem proposition_12_6_5 (hcl : IsClosed K) (hK : Convex ℝ K)
    (hG : IsMonotoneOperatorOn G K) (hlip : LipschitzOnWith L G K)
    (hc : 0 < c) {x w : E} (hx : x ∈ K)
    (hw : (x - c • H x, w) ∈ resolventRel (normalFieldRel K G) c) :
    let r := ‖variationalInequalityNaturalMap K (fun z ↦ c • (G z + H z)) x‖
    (1 - c * (L : ℝ)) * r ≤ dist x w ∧ dist x w ≤ (1 + c * (L : ℝ)) * r := by
  let _ := FiniteDimensional.completeSpace ℝ E
  exact splitStep_residual_bounds hcl hK hG hlip hc hx hw

/-- **Theorem 12.6.6(a)** of [facchinei2003finite]. With a local error bound and
a cocoercivity modulus above one half, unit-step projection converges R-linearly. -/
theorem theorem_12_6_6_a (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : IsCocoerciveOnWith F K σ) (hσ : 1 / 2 < σ)
    (hne : {a | IsVariationalInequalitySolution F 0 0 K a}.Nonempty)
    (herror : HasFeasibleNaturalResidualErrorBound K F)
    (hiter : IsProjectionIteration K F (fun _ ↦ 1) u) :
    ∃ a, IsVariationalInequalitySolution F 0 0 K a ∧ IsRLinearConvergence u a := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hG : IsMonotoneOperatorOn (fun _ : E ↦ (0 : E)) K :=
    isMonotoneOperatorOn_iff.mpr (by simp)
  have hL : LipschitzOnWith 0 (fun _ : E ↦ (0 : E)) K :=
    LipschitzOnWith.of_dist_le_mul (by simp)
  have hneK : K.Nonempty := ⟨u 0, hiter.1⟩
  have hrun (k : ℕ) : (u k - (1 : ℝ) • F (u k), u (k + 1)) ∈
      resolventRel (normalFieldRel K (fun _ ↦ 0)) 1 := by
    rw [(hiter.2 k).2]
    apply (mem_resolventRel_normalFieldRel_iff one_pos).mpr
    apply isVariationalInequalitySolution_zero_zero_iff.mpr
    have hp := (bestApprox_eq_iff hneK hcl hK).mp
      (show bestApprox K (u k - (1 : ℝ) • F (u k)) = _ from rfl)
    refine ⟨hp.1, fun z hz ↦ ?_⟩
    rw [smul_zero, add_zero, ← neg_sub, inner_neg_left, neg_nonneg]
    exact hp.2 z hz
  simpa only [zero_add] using exists_rLinear_solution_splitStep hcl hK hG hL hF
    one_pos (by linarith only [hσ]) (by norm_num) (by simpa only [zero_add] using hne)
    hiter.1 hrun (by simpa only [zero_add] using herror)

/-- **Theorem 12.6.6(b)** of [facchinei2003finite]. A local error bound implies
R-linear convergence of the proximal VI iteration at the stated step sizes. -/
theorem theorem_12_6_6_b (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : IsMonotoneOperatorOn F K) (hlip : LipschitzOnWith L F K)
    (hc : 0 < c) (hcL : c * (L : ℝ) < 1)
    (hne : {a | IsVariationalInequalitySolution F 0 0 K a}.Nonempty)
    (herror : HasFeasibleNaturalResidualErrorBound K F) (hu : u 0 ∈ K)
    (hiter : ∀ k, IsVariationalInequalitySolution (fun z ↦ z - u k + c • F z) 0 0 K (u (k + 1))) :
    ∃ a, IsVariationalInequalitySolution F 0 0 K a ∧ IsRLinearConvergence u a := by
  have hH : IsCocoerciveOnWith (fun _ : E ↦ (0 : E)) K c := by
    intro x hx y hy
    simp
  have hrun (k : ℕ) : (u k - c • (0 : E), u (k + 1)) ∈
      resolventRel (normalFieldRel K F) c := by
    rw [smul_zero, sub_zero]
    exact (mem_resolventRel_normalFieldRel_iff hc).mpr (hiter k)
  simpa only [add_zero] using exists_rLinear_solution_splitStep hcl hK hF hlip hH
    hc (by linarith only [hc]) hcL (by simpa only [add_zero] using hne)
    hu hrun (by simpa only [add_zero] using herror)

end FacchineiPang.Chapter12
