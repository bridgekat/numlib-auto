/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.NormalCone

/-!
# Standard variational inequalities

The standard variational inequality for a map $F$ on a feasible set $K$ asks for $x \in K$ such
that $\langle F(x), y - x\rangle \ge 0$ for all $y \in K$. It is the elliptic variational
inequality with both the load and the functional term zero.

The inequality is equivalent to a normal-cone inclusion and to minimization of the linear
functional with coefficient $F(x)$. Its solution set is closed if $K$ is closed and $F$ is
continuous on $K$. When $K$ is the whole space its solutions are exactly the zeros of $F$.
-/

open Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {K : Set V} {F : V → V} {x : V}

/-- The standard variational inequality is the elliptic inequality with zero load and zero
functional term. -/
theorem isVariationalInequalitySolution_zero_zero_iff :
    IsVariationalInequalitySolution F 0 0 K x ↔
      x ∈ K ∧ ∀ y ∈ K, 0 ≤ inner ℝ (F x) (y - x) := by
  simp only [IsVariationalInequalitySolution, inner_zero_left, Pi.zero_apply, add_zero, sub_zero]

/-- The standard variational inequality is equivalent to feasibility and membership of
$-F(x)$ in the normal cone to $K$ at $x$. -/
theorem isVariationalInequalitySolution_zero_zero_iff_neg_mem_normalCone :
    IsVariationalInequalitySolution F 0 0 K x ↔
      x ∈ K ∧ -F x ∈ ConvexAnalysis.normalCone (innerₗ V) K x := by
  simpa only [zero_sub] using
    (isVariationalInequalitySolution_zero_iff_sub_mem_normalCone
      (A := F) (f := 0) (K := K) (u := x))

/-- The standard variational inequality has a closed solution set when the feasible set is
closed and the map is continuous on it. -/
theorem isClosed_setOf_isVariationalInequalitySolution_zero_zero
    (hK : IsClosed K) (hF : ContinuousOn F K) :
    IsClosed {x | IsVariationalInequalitySolution F 0 0 K x} := by
  let S : Set V := {x | IsVariationalInequalitySolution F 0 0 K x}
  have hSK : S ⊆ K := fun _ hz => (isVariationalInequalitySolution_zero_zero_iff.mp hz).1
  apply isClosed_of_closure_subset
  intro x hx
  change x ∈ closure S at hx
  rw [Set.mem_ofPred_eq, isVariationalInequalitySolution_zero_zero_iff]
  refine ⟨closure_minimal hSK hK hx, fun y hy => ?_⟩
  have hc : ContinuousOn (fun z => inner ℝ (F z) (y - z)) K :=
    hF.inner (continuousOn_const.sub continuousOn_id)
  have hclosed := hc.preimage_isClosed_of_isClosed hK (isClosed_Ici (a := (0 : ℝ)))
  have hsub : S ⊆ K ∩ (fun z => inner ℝ (F z) (y - z)) ⁻¹' Ici (0 : ℝ) :=
    fun z hz => ⟨hSK hz, (isVariationalInequalitySolution_zero_zero_iff.mp hz).2 y hy⟩
  exact (closure_minimal hsub hclosed hx).2

/-- On the whole space, the standard variational inequality holds exactly at the zeros of $F$. -/
@[simp] theorem isVariationalInequalitySolution_zero_zero_univ_iff :
    IsVariationalInequalitySolution F 0 0 Set.univ x ↔ F x = 0 := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  constructor
  · rintro ⟨_, h⟩
    have htest := h (x - F x) (Set.mem_univ _)
    rw [show x - F x - x = -F x by abel, inner_neg_right, neg_nonneg] at htest
    exact inner_self_eq_zero.mp (le_antisymm htest real_inner_self_nonneg)
  · intro h
    exact ⟨Set.mem_univ _, fun y _ => by simp [h]⟩

/-- A feasible point solves the standard variational inequality exactly when it minimizes the
linear functional with coefficient $F(x)$ over the feasible set. -/
theorem isVariationalInequalitySolution_zero_zero_iff_isMinOn :
    IsVariationalInequalitySolution F 0 0 K x ↔
      x ∈ K ∧ IsMinOn (fun y => inner ℝ (F x) y) K x := by
  rw [isVariationalInequalitySolution_zero_zero_iff, isMinOn_iff]
  simp only [inner_sub_right, sub_nonneg]
