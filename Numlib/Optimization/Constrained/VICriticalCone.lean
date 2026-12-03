/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.CriticalCone
import Numlib.Analysis.Variational.Inequality.Polyhedral
import Numlib.Optimization.Constrained.SecondOrder
import Numlib.Optimization.Constrained.VariationalInequality

/-!
# Critical directions at a variational inequality KKT point

Under Abadie's constraint qualification, the critical cone can be described by
homogeneous linearized constraints. An inequality with a positive multiplier
becomes an equality. An active inequality with a zero multiplier stays an
inequality. This description also gives the dual cone.
-/

open InnerProductSpace Set

namespace Constrained

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Fintype κ] [CompleteSpace E]
  {h : ι → E → ℝ} {g : κ → E → ℝ} {F : E → E} {x : E} {μ : ι → ℝ} {l : κ → ℝ}

/-- The geometric VI critical cone agrees with the multiplier-dependent critical cone
at a KKT point satisfying Abadie's constraint qualification. -/
theorem criticalConeAt_eq_criticalCone_of_isVIKKTPoint
    (hA : IsAbadiePoint h (fun i => fderiv ℝ (h i)) g (fun j => fderiv ℝ (g j)) x)
    (hK : IsVIKKTPoint F h g x μ l) :
    ConvexAnalysis.criticalConeAt (feasible h g) x (-F x) =
      criticalCone (fun i => fderiv ℝ (h i)) g (fun j => fderiv ℝ (g j)) x l := by
  ext d
  rw [ConvexAnalysis.mem_criticalConeAt, hA.2, mem_linearizationCone_iff, mem_criticalCone,
    inner_neg_right, neg_eq_zero]
  have hstat := congrArg (fun T : E →L[ℝ] ℝ => T d) hK.stationary
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, toDual_apply_apply,
    zero_apply] at hstat
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨heq, hineq⟩, ho⟩
    rw [real_inner_comm d (F x), ho] at hstat
    simp only [heq, mul_zero, Finset.sum_const_zero, zero_add] at hstat
    have hnonpos (j : κ) : l j * fderiv ℝ (g j) x d ≤ 0 := by
      by_cases hj : j ∈ activeSet g x
      · exact mul_nonpos_of_nonneg_of_nonpos (hK.nonneg j) (hineq j hj)
      · rw [hK.eq_zero_of_notMem_activeSet hj, zero_mul]
    have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hnonpos j)).mp hstat
    exact ⟨heq, fun j _ hj => (mul_eq_zero.mp (hz j (Finset.mem_univ _))).resolve_left hj.ne',
      fun j hj _ => hineq j hj⟩
  · rintro ⟨heq, hpos, hzero⟩
    have hclass (j : κ) := (hK.nonneg j).eq_or_lt
    have hineq (j : κ) (hj : j ∈ activeSet g x) : fderiv ℝ (g j) x d ≤ 0 := by
      rcases hclass j with hz | hp
      · exact hzero j hj hz.symm
      · exact (hpos j hj hp).le
    have hterm (j : κ) : l j * fderiv ℝ (g j) x d = 0 := by
      by_cases hj : j ∈ activeSet g x
      · rcases hclass j with hz | hp
        · rw [← hz, zero_mul]
        · rw [hpos j hj hp, mul_zero]
      · rw [hK.eq_zero_of_notMem_activeSet hj, zero_mul]
    simp only [heq, mul_zero, hterm, Finset.sum_const_zero, add_zero] at hstat
    exact ⟨⟨heq, hineq⟩, (real_inner_comm (F x) d).trans hstat⟩

variable [FiniteDimensional ℝ E]

open Classical in
/-- The dual of the multiplier-dependent critical cone consists of negatives of linear
combinations of equality and strongly active gradients and nonnegative combinations of
the remaining active gradients. -/
theorem mem_innerDual_criticalCone_iff (u : E) :
    u ∈ PointedCone.dual (innerₗ E)
      (criticalCone (fun i => fderiv ℝ (h i)) g (fun j => fderiv ℝ (g j)) x l) ↔
      ∃ (ν : ι → ℝ) (a : {j : κ // j ∈ activeSet g x ∧ 0 < l j} → ℝ)
        (b : {j : κ // j ∈ activeSet g x ∧ l j = 0} → ℝ),
        (∀ j, 0 ≤ b j) ∧
          0 = u + (∑ i, ν i • gradient (h i) x) +
            (∑ j, a j • gradient (g j) x) + ∑ j, b j • gradient (g j) x := by
  classical
  let α := {j : κ // j ∈ activeSet g x ∧ 0 < l j}
  let β := {j : κ // j ∈ activeSet g x ∧ l j = 0}
  let a (j : β) := gradient (g j) x
  let c : ι ⊕ α → E := Sum.elim (fun i => gradient (h i) x) (fun j => gradient (g j) x)
  let C := {d : E | (∀ j, inner ℝ d (a j) ≤ 0) ∧ (∀ i, inner ℝ d (c i) = 0)}
  have heq : criticalCone (fun i => fderiv ℝ (h i)) g (fun j => fderiv ℝ (g j)) x l = C := by
    ext d
    simp only [mem_criticalCone, C, a, c, mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      α, β, Subtype.forall, and_imp, ← toDual_gradient, toDual_apply_apply]
    constructor
    · rintro ⟨he, hp, hz⟩
      refine ⟨?_, ?_, ?_⟩
      · intro j hj hz'
        rw [real_inner_comm]
        exact hz j hj hz'
      · intro i
        rw [real_inner_comm]
        exact he i
      · intro j hj hp'
        rw [real_inner_comm]
        exact hp j hj hp'
    · rintro ⟨hz, he, hp⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [real_inner_comm]
        exact he i
      · intro j hj hp'
        rw [real_inner_comm]
        exact hp j hj hp'
      · intro j hj hz'
        rw [real_inner_comm]
        exact hz j hj hz'
  rw [heq]
  have hv : u ∈ PointedCone.dual (innerₗ E) C ↔
      IsVariationalInequalitySolution (fun _ => u) 0 0 C 0 := by
    have h0 : 0 ∈ C := by simp [C]
    rw [PointedCone.mem_dual, isVariationalInequalitySolution_zero_zero_iff]
    simp only [h0, true_and, sub_zero, innerₗ_apply_apply]
    exact ⟨fun h y hy => by rw [real_inner_comm]; exact h hy, fun h y hy => by
      rw [real_inner_comm]; exact h y hy⟩
  rw [hv, isVariationalInequalitySolution_zero_zero_iff_exists_polyhedral_multipliers
    a (fun _ => 0) c (fun _ => 0)]
  simp only [inner_zero_left, le_refl, sub_self, mul_zero, forall_true_iff, true_and, and_true]
  change (∃ (b : β → ℝ) (m : ι ⊕ α → ℝ), (∀ j, 0 ≤ b j) ∧
      0 = u + (∑ i, m i • c i) + ∑ j, b j • a j) ↔
    ∃ (ν : ι → ℝ) (a' : α → ℝ) (b : β → ℝ), (∀ j, 0 ≤ b j) ∧
      0 = u + (∑ i, ν i • gradient (h i) x) + (∑ j, a' j • gradient (g j) x) +
        ∑ j, b j • a j
  simp only [Fintype.sum_sum_type, c, Sum.elim_inl, Sum.elim_inr, ← add_assoc]
  exact ⟨fun ⟨b, m, hb, hsum⟩ => ⟨m ∘ Sum.inl, m ∘ Sum.inr, b, hb, hsum⟩,
    fun ⟨ν, a', b, hb, hsum⟩ => ⟨b, Sum.elim ν a', hb, hsum⟩⟩

end Constrained
