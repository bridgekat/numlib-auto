/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.Proximal
import Numlib.Analysis.Variational.Inequality.MonotoneNormalRelation

/-!
# The proximal point method for monotone variational inequalities

A bounded relaxed trajectory forces its exact resolvent points to remain
in a bounded set. Truncating the feasible set beyond this bound preserves
the trajectory and supplies a solution. Localization transfers the limit
back to the original variational inequality.
-/

open Bornology Filter Metric Set
open scoped Topology

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Set E} {F : E → E} {x y w : ℕ → E} {c ρ ε : ℕ → ℝ}

/-- An inexact proximal trajectory of a continuous monotone VI with summable
errors converges whenever the VI has a solution. -/
theorem IsInexactProximalIteration.tendsto_solution
    (h : IsInexactProximalIteration (normalFieldRel K F) c ρ ε x y w)
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hm : IsMonotoneOperatorOn F K) {cm rm rM : ℝ}
    (hcm : 0 < cm) (hrm : 0 < rm) (hrM : rM < 2)
    (hc : ∀ k, cm ≤ c k) (hρ : ∀ k, ρ k ∈ Icc rm rM)
    (hε : Summable ε) (hεν : ∀ k, 0 ≤ ε k)
    (hne : {a | IsVariationalInequalitySolution F 0 0 K a}.Nonempty) :
    ∃ a, IsVariationalInequalitySolution F 0 0 K a ∧ Tendsto x atTop (𝓝 a) := by
  obtain ⟨a, ha⟩ := hne
  have hneK : K.Nonempty := ⟨a, (isVariationalInequalitySolution_zero_zero_iff.mp ha).1⟩
  obtain ⟨z, hz, hlim⟩ := h.tendsto_mem_zero
    (isMaximalMonotoneRel_normalFieldRel hneK hcl hK hF hm) hcm hrm hrM hc hρ hε hεν
    ⟨a, zero_mem_normalFieldRel_iff.mpr ha⟩
  exact ⟨z, zero_mem_normalFieldRel_iff.mp hz, hlim⟩

/-- A bounded inexact proximal trajectory of a continuous monotone VI with
summable errors implies solvability. -/
theorem IsInexactProximalIteration.exists_solution_of_isBounded_range
    (h : IsInexactProximalIteration (normalFieldRel K F) c ρ ε x y w)
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hm : IsMonotoneOperatorOn F K) {cm rm rM : ℝ}
    (hcm : 0 < cm) (hrm : 0 < rm) (hrM : rM < 2)
    (hc : ∀ k, cm ≤ c k) (hρ : ∀ k, ρ k ∈ Icc rm rM)
    (hε : Summable ε) (hεν : ∀ k, 0 ≤ ε k) (hbd : IsBounded (range x)) :
    ∃ a, IsVariationalInequalitySolution F 0 0 K a := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbd
  have hxR (k : ℕ) : ‖x k‖ ≤ R := hR _ (mem_range_self k)
  have hRn : 0 ≤ R := (norm_nonneg (x 0)).trans (hxR 0)
  let B := R + rm⁻¹ * (2 * R) + ∑' j, ε j + 1
  let K' := K ∩ closedBall (0 : E) B
  have hεB (k : ℕ) : ε k ≤ ∑' j, ε j := by
    simpa using hε.sum_le_tsum ({k} : Finset ℕ) (fun j _ ↦ hεν j)
  have hB : R < B := by
    have h₁ : 0 ≤ rm⁻¹ * (2 * R) := by positivity
    have h₂ : 0 ≤ ∑' j, ε j := (hεν 0).trans (hεB 0)
    exact lt_of_lt_of_le (lt_add_one R) (by dsimp [B]; linarith only [h₁, h₂])
  have hwB (k : ℕ) : ‖w k‖ ≤ R + rm⁻¹ * (2 * R) := by
    have hpos := hrm.trans_le (hρ k).1
    have he : x (k + 1) - x k = ρ k • (w k - x k) := by
      rw [(h k).2.2]
      simp only [sub_smul, one_smul, smul_sub]
      abel
    have hwe : w k = x k + (ρ k)⁻¹ • (x (k + 1) - x k) := by
      rw [he, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      abel
    conv_lhs => rw [hwe]
    refine (norm_add_le _ _).trans (add_le_add (hxR k) ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    have hb : ‖x (k + 1) - x k‖ ≤ 2 * R := by
      linarith only [norm_sub_le (x (k + 1)) (x k), hxR (k + 1), hxR k]
    exact mul_le_mul (inv_anti₀ hrm (hρ k).1) hb (norm_nonneg _) (inv_nonneg.mpr hrm.le)
  have hyB (k : ℕ) : y k ∈ closedBall (0 : E) B := by
    rw [mem_closedBall, dist_zero_right]
    have hxy : ‖y k‖ ≤ ‖w k‖ + ‖w k - y k‖ := by
      have hh := norm_sub_le (w k) (w k - y k)
      rwa [sub_sub_cancel] at hh
    dsimp [B]
    linarith only [hxy, hwB k, (h k).2.1, hεB k]
  have hyVI (k : ℕ) : IsVariationalInequalitySolution
      (fun z ↦ z - x k + c k • F z) 0 0 K (y k) :=
    (mem_resolventRel_normalFieldRel_iff (hcm.trans_le (hc k))).mp (h k).1
  have hy' (k : ℕ) : IsVariationalInequalitySolution
      (fun z ↦ z - x k + c k • F z) 0 0 K' (y k) := by
    obtain ⟨hy, hVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp (hyVI k)
    exact isVariationalInequalitySolution_zero_zero_iff.mpr
      ⟨⟨hy, hyB k⟩, fun z hz ↦ hVI z hz.1⟩
  have hne' : K'.Nonempty := ⟨y 0, (isVariationalInequalitySolution_zero_zero_iff.mp (hy' 0)).1⟩
  have hcl' : IsClosed K' := hcl.inter isClosed_closedBall
  have hK' : Convex ℝ K' := hK.inter (convex_closedBall (0 : E) B)
  have hF' : ContinuousOn F K' := hF.mono inter_subset_left
  have hmono' : IsMonotoneOperatorOn F K' :=
    isMonotoneOperatorOn_iff.mpr fun _ hx _ hz ↦ isMonotoneOperatorOn_iff.mp hm hx.1 hz.1
  have h' : IsInexactProximalIteration (normalFieldRel K' F) c ρ ε x y w := fun k ↦
    ⟨(mem_resolventRel_normalFieldRel_iff (hcm.trans_le (hc k))).mpr (hy' k), (h k).2⟩
  obtain ⟨a, ha, hlim⟩ := h'.tendsto_solution hcl' hK' hF' hmono'
    hcm hrm hrM hc hρ hε hεν
    (compact_nonempty_setOf_isVariationalInequalitySolution hne'
      ((isCompact_closedBall _ _).of_isClosed_subset hcl' inter_subset_right) hK' hF').1
  have haR : a ∈ closedBall (0 : E) R :=
    isClosed_closedBall.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ by
      simpa only [mem_closedBall, dist_zero_right] using hxR k)
  have haB : a ∈ interior (closedBall (0 : E) B) :=
    ball_subset_interior_closedBall (mem_ball.mpr ((mem_closedBall.mp haR).trans_lt hB))
  exact ⟨a, ha.of_inter_of_mem_interior hK haB⟩

end ConvexAnalysis
