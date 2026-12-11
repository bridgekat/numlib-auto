/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.Calculus
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Standard

/-!
# Counterexamples to global uniqueness criteria

The hypothesis about the range in Theorem 4.3.2(d) of [facchinei2003finite]
holds when every shift has a solution. The interval with slope $-1$ has that
property and has a shift with multiple solutions.
-/

open Set ConvexAnalysis

namespace FacchineiPang.Chapter04

/-- Every shift has a solution, so the sequential range condition in
Theorem 4.3.2(d) of [facchinei2003finite] holds, and uniqueness fails for one shift. -/
theorem counterexample_4_3_2_range_neighborhood :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 1))) (M : Matrix (Fin 1) (Fin 1) ℝ),
      K.Nonempty ∧ Polyhedral K ∧
      (∀ q, ∃ x, IsVariationalInequalitySolution (fun y => q + M.toEuclideanLin y) 0 0 K x) ∧
      ¬ (∀ q, ∃! x, IsVariationalInequalitySolution (fun y => q + M.toEuclideanLin y) 0 0 K x) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let c : E →ₗ[ℝ] ℝ := (EuclideanSpace.proj 0).toLinearMap
  let K : Set E := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  let M : Matrix (Fin 1) (Fin 1) ℝ := -1
  let e : E := WithLp.toLp 2 (fun _ => 1)
  have h0 : (0 : E) ∈ K := by simp [K]
  have h1 : e ∈ K := by simp [K, e]
  have hM (y : E) : M.toEuclideanLin y = -y := by simp [M]
  have he (q x : E) : IsVariationalInequalitySolution (fun y => q + M.toEuclideanLin y) 0 0 K x ↔
      x ∈ K ∧ ∀ y ∈ K, 0 ≤ (q 0 - x 0) * (y 0 - x 0) := by
    rw [isVariationalInequalitySolution_zero_zero_iff]
    simp only [hM, ← sub_eq_add_neg, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
      conj_trivial, PiLp.sub_apply]
    refine and_congr_right fun _ => forall_congr' fun y => forall_congr' fun _ => ?_
    change 0 ≤ (y 0 - x 0) * (q 0 - x 0) ↔ _
    rw [mul_comm]
  refine ⟨K, M, ⟨0, h0⟩, ?_, ?_, ?_⟩
  · have hK : K = {x : E | (-c) x ≤ 0} ∩ {x : E | c x ≤ 1} := by
      ext x
      change (0 ≤ x 0 ∧ x 0 ≤ 1) ↔ (-x 0 ≤ 0 ∧ x 0 ≤ 1)
      rw [neg_nonpos]
    rw [hK]
    exact (polyhedral_halfSpace (-c) 0).inter (polyhedral_halfSpace c 1)
  · intro q
    by_cases hq : 0 ≤ q 0
    · refine ⟨0, (he q 0).mpr ⟨h0, fun y hy => ?_⟩⟩
      simpa using mul_nonneg hq hy.1
    · refine ⟨e, (he q e).mpr ⟨h1, fun y hy => ?_⟩⟩
      have hq' : q 0 - 1 ≤ 0 := by linarith [lt_of_not_ge hq]
      change 0 ≤ (q 0 - 1) * (y 0 - 1)
      exact
        mul_nonneg_of_nonpos_of_nonpos hq' (sub_nonpos.mpr hy.2)
  · intro h
    let q : E := (1 / 2 : ℝ) • e
    have hq0 : q 0 = 1 / 2 := by
      change (1 / 2 : ℝ) * 1 = 1 / 2
      rw [mul_one]
    have hsol₀ : IsVariationalInequalitySolution (fun y => q + M.toEuclideanLin y) 0 0 K 0 := by
      refine (he q 0).mpr ⟨h0, fun y hy => ?_⟩
      simpa [hq0] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hy.1
    have hsol₁ : IsVariationalInequalitySolution (fun y => q + M.toEuclideanLin y) 0 0 K e := by
      refine (he q e).mpr ⟨h1, fun y hy => ?_⟩
      change 0 ≤ (q 0 - 1) * (y 0 - 1)
      rw [hq0]
      exact
        mul_nonneg_of_nonpos_of_nonpos (by norm_num : (1 / 2 : ℝ) - 1 ≤ 0) (sub_nonpos.mpr hy.2)
    have hz := congrArg (fun z : E => z 0) ((h q).unique hsol₀ hsol₁)
    norm_num [e] at hz

end FacchineiPang.Chapter04
