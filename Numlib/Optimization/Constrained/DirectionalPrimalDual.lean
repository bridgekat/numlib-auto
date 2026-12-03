/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.ParametricAVI
import Numlib.Optimization.Constrained.DirectionalCriticalSet

/-!
# Complementarity of the primal and dual directional optimal faces
-/

open Set
open scoped RealInnerProductSpace

namespace Constrained

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "E" => EuclideanSpace ℝ κ
local notation "M" => EuclideanSpace ℝ ι

private theorem sum_restrict {I : Set ι} [DecidablePred (· ∈ I)] {V : Type*} [AddCommMonoid V]
    (F : ι → V) (hF : ∀ i ∉ I, F i = 0) :
    ∑ i : I, F i = ∑ i, F i := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ I) F]
  simp [fun i : (Iᶜ : Set ι) => hF i i.2]

/-- A positive directional multiplier coordinate forces its constraint
to be tight at every optimal primal direction. -/
theorem directional_primal_complementary_of_dual_optimal
    {I : Set ι} {a : ι → E} {b : ι → ℝ} {f : E} {ell : M}
    (hell : ell ∈ directionalCriticalMultipliers I a b f)
    {w : E} (hw : w ∈ directionalCriticalPrimalSet I a b f) {i : ι}
    (hi : 0 < ell i) : ⟪a i, w⟫ + b i = 0 := by
  classical
  let ellI : EuclideanSpace ℝ I := WithLp.toLp 2 (fun i : I => ell i)
  let B : EuclideanSpace ℝ I := WithLp.toLp 2 (fun i : I => b i)
  have hstationary : ∑ i : I, ellI i • a i = -f := by
    change ∑ i : I, ell i • a i = -f
    rw [sum_restrict (I := I) (fun i => ell i • a i) (fun i hi => by simp [hell.1.2.1 i hi])]
    exact eq_neg_of_add_eq_zero_right hell.1.2.2
  have hopt : IsMaxOn (fun l : EuclideanSpace ℝ I => ⟪B, l⟫)
      {l | (∀ i, 0 ≤ l i) ∧ ∑ i, l i • a i = -f} ellI := by
    apply isMaxOn_iff.mpr
    intro l hl
    let l' : M := WithLp.toLp 2 (fun i => if hi : i ∈ I then l ⟨i, hi⟩ else 0)
    have hl0 (i : ι) (hi : i ∉ I) : l' i = 0 := by simp [l', hi]
    have hl' : l' ∈ inequalityMultiplierSet I a f := by
      refine ⟨fun i => ?_, hl0, ?_⟩
      · by_cases hi : i ∈ I
        · simpa [l', hi] using hl.1 ⟨i, hi⟩
        · simp [l', hi]
      · rw [← sum_restrict (I := I) (fun i => l' i • a i) (fun i hi => by simp [hl0 i hi])]
        have heq : ∑ i : I, l' i • a i = ∑ i : I, l i • a i := by
          apply Finset.sum_congr rfl
          intro i _
          simp [l', i.property]
        rw [heq, hl.2, add_neg_cancel]
    have h := isMaxOn_iff.mp hell.2 l' hl'
    rw [← sum_restrict (I := I) (fun i => l' i * b i) (fun i hi => by simp [hl0 i hi]),
      ← sum_restrict (I := I) (fun i => ell i * b i) (fun i hi => by simp [hell.1.2.1 i hi])] at h
    simpa [PiLp.inner_apply, Real.inner_apply, ellI, B, l'] using h
  obtain ⟨v, hv, hve⟩ := (nonempty_directionalCriticalSet_iff_isMaxOn (fun i : I => a i)
    B f ellI ⟨fun i => hell.1.1 i, hstationary⟩).mpr hopt
  have hvFeas : v ∈ directionalLinearizedFeasible I a b := fun i hi => by
    simpa only [real_inner_comm] using hv ⟨i, hi⟩
  have hc (z : E) : ⟪f, z⟫ + ∑ i, ell i * ⟪a i, z⟫ = 0 := by
    have h := congrArg (fun y : E => ⟪y, z⟫) hell.1.2.2
    simpa only [inner_add_left, sum_inner, real_inner_smul_left, inner_zero_left] using h
  have hvEq : ∑ i, ell i * (⟪a i, v⟫ + b i) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ I
    · rcases (hell.1.1 j).eq_or_lt with he | he
      · rw [← he, zero_mul]
      · have h := hve ⟨j, hj⟩ he
        change ⟪v, a j⟫ + b j = 0 at h
        rw [real_inner_comm, h, mul_zero]
    · rw [hell.1.2.1 j hj, zero_mul]
  have hw₁ (j : ι) : ell j * (⟪a j, w⟫ + b j) ≤ 0 := by
    by_cases hj : j ∈ I
    · exact mul_nonpos_of_nonneg_of_nonpos (hell.1.1 j) (hw.1 j hj)
    · rw [hell.1.2.1 j hj, zero_mul]
  have hwle := isMinOn_iff.mp hw.2 v hvFeas
  have hsum : ∑ j, ell j * (⟪a j, w⟫ + b j) = 0 := by
    apply le_antisymm (Finset.sum_nonpos fun j _ => hw₁ j)
    simp only [mul_add, Finset.sum_add_distrib] at hvEq ⊢
    linarith [hc w, hc v]
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos
    (fun j _ => hw₁ j)).mp hsum i (Finset.mem_univ _))).resolve_left hi.ne'

end Constrained
