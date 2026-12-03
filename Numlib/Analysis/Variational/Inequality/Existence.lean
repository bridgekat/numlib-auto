/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.SchauderFixedPoint
import Numlib.Analysis.Variational.Inequality.Projection

/-!
# Existence and localization of variational inequalities

On a nonempty compact convex subset of a real Hilbert space, the standard variational
inequality for a continuous mapping has a nonempty compact solution set. A solution on the
intersection of a convex feasible set with any neighborhood of the solution also solves
the original problem.

## Main results

* `compact_nonempty_setOf_isVariationalInequalitySolution` gives compact existence.
* `IsVariationalInequalitySolution.of_inter_of_mem_interior` extends a solution of a restricted
  problem to the original problem by taking small convex steps.
* `exists_isVariationalInequalitySolution_iff_exists_inter` characterizes existence by existence
  of an interior solution on a restriction.
-/

open Set

section Compact

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Let $K$ be a nonempty compact convex subset of a real Hilbert space and let $F$ be
continuous on $K$. The solution set of the standard variational inequality on $K$ for $F$
is nonempty and compact. The projected step $x\mapsto P_K(x-F(x))$ is a continuous self-map
of $K$, so the compact fixed-point theorem gives a solution. -/
theorem compact_nonempty_setOf_isVariationalInequalitySolution
    {K : Set V} {F : V → V} (hne : K.Nonempty) (hc : IsCompact K) (hK : Convex ℝ K)
    (hF : ContinuousOn F K) :
    {x | IsVariationalInequalitySolution F 0 0 K x}.Nonempty ∧
      IsCompact {x | IsVariationalInequalitySolution F 0 0 K x} := by
  let P : V → V := fun y => bestApprox K (y - F y)
  have hPK : MapsTo P K K := fun y _ => bestApprox_mem hne hc.isClosed hK (y - F y)
  have hP : ContinuousOn P K :=
    (lipschitzWith_bestApprox hne hc.isClosed hK).continuous.comp_continuousOn
      (continuousOn_id.sub hF)
  have hcomp : IsCompact (closure (P '' K)) :=
    hc.of_isClosed_subset isClosed_closure (closure_minimal hPK.image_subset hc.isClosed)
  obtain ⟨x, -, hx⟩ :=
    exists_fixedPoint_of_isCompact_closure_image hK hc.isClosed hne hP hPK hcomp
  refine ⟨⟨x, (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hc.isClosed hK).mpr
    (sub_eq_zero.mpr hx.symm)⟩, ?_⟩
  have hclosed := isClosed_setOf_isVariationalInequalitySolution_zero_zero hc.isClosed hF
  exact hc.of_isClosed_subset hclosed
    (fun _ hy => (isVariationalInequalitySolution_zero_zero_iff.mp hy).1)

end Compact

section Localization

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Let $K$ be convex and let $E$ be any set in a real inner product space. If $x$ lies in
the interior of $E$ and solves the standard variational inequality for $F$ on $K\cap E$,
then $x$ solves it on $K$. Each $y\in K$ can be tested by taking a sufficiently short step
from $x$ toward $y$ which remains in $K\cap E$. -/
theorem IsVariationalInequalitySolution.of_inter_of_mem_interior
    {K E : Set V} {F : V → V} {x : V} (h : IsVariationalInequalitySolution F 0 0 (K ∩ E) x)
    (hK : Convex ℝ K) (hx : x ∈ interior E) :
    IsVariationalInequalitySolution F 0 0 K x := by
  rw [isVariationalInequalitySolution_zero_zero_iff] at h ⊢
  refine ⟨h.1.1, fun y hy => ?_⟩
  let g : ℝ → V := fun t => x + t • (y - x)
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have hzero : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have hmem : (0 : ℝ) ∈ g ⁻¹' interior E := by
    simpa only [mem_preimage, g, zero_smul, add_zero] using hx
  obtain ⟨t, htE, ht⟩ := mem_closure_iff.mp hzero _ (isOpen_interior.preimage hg) hmem
  have htest := h.2 (g t)
    ⟨hK.add_smul_sub_mem h.1.1 hy ⟨ht.1.le, ht.2.le⟩, interior_subset htE⟩
  rw [show g t - x = t • (y - x) by exact add_sub_cancel_left x _, real_inner_smul_right] at htest
  exact (mul_nonneg_iff_of_pos_left ht.1).mp htest

/-- Let $K$ be convex in a real inner product space and let $F$ be any field. The standard
variational inequality has a solution over $K$ if and only if for some closed set $E$ with
nonempty interior, the variational inequality on $K\cap E$ has a solution in the interior
of $E$. -/
theorem exists_isVariationalInequalitySolution_iff_exists_inter
    {K : Set V} {F : V → V} (hK : Convex ℝ K) :
    (∃ x, IsVariationalInequalitySolution F 0 0 K x) ↔
      ∃ E : Set V, IsClosed E ∧ (interior E).Nonempty ∧
        ∃ x ∈ interior E, IsVariationalInequalitySolution F 0 0 (K ∩ E) x := by
  constructor
  · rintro ⟨x, hx⟩
    have hB : x ∈ interior (Metric.closedBall x 1) :=
      Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)
    refine ⟨Metric.closedBall x 1, Metric.isClosed_closedBall, ⟨x, hB⟩, x, hB, ?_⟩
    rw [isVariationalInequalitySolution_zero_zero_iff] at hx ⊢
    exact ⟨⟨hx.1, interior_subset hB⟩, fun y hy => hx.2 y hy.1⟩
  · rintro ⟨E, -, -, x, hx, h⟩
    exact ⟨x, h.of_inter_of_mem_interior hK hx⟩

end Localization
