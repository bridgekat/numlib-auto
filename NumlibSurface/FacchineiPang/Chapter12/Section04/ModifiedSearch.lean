/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.ForwardBackwardDescent
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.ForwardBackwardSearch
import Numlib.Analysis.Variational.Inequality.MonotoneNormalRelation

/-!
# Section 12.4.2. Modified forward–backward backtracking
-/

open ConvexAnalysis Filter LineSearch Set
open scoped InnerProductSpace

namespace FacchineiPang.Chapter12

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SetRel E E} {B : E → E} {D X : Set E} {x a : E} {c γ : ℝ}

/-- **Algorithm 12.4.10** of [facchinei2003finite]. The half-step comes from
the first acceptable dyadic trial, and the next point is the projected
forward correction. A terminal iterate is continued constantly. -/
def algorithm_12_4_10 (hA : IsMaximalMonotoneRel (innerₗ E) A) (B : E → E) (γ : ℝ)
    (X : ℕ → Set E) (x p : ℕ → E) (i : ℕ → ℕ) : Prop :=
  x 0 ∈ X 0 ∧ ∀ k,
    ((x k, 0) ∈ addOperatorRel A B → p k = x k ∧ x (k + 1) = x k) ∧
    ((x k, 0) ∉ addOperatorRel A B →
      IsLeast {j | modifiedForwardBackwardAccepts hA B γ (x k) j} (i k) ∧
      p k = modifiedForwardBackwardTrial hA B (x k) (i k) ∧
      x (k + 1) = bestApprox (X k) (p k - dyadicStep (i k) • (B (p k) - B (x k))))

/-- **Theorem 12.4.13(a)** of [facchinei2003finite]. The halving search
terminates at a nonsolution in the backward domain, as used in the source proof. -/
theorem theorem_12_4_13_a
    (hA : IsMaximalMonotoneRel (innerₗ E) A) (hγ : 0 < γ)
    (hx : x ∈ Prod.fst '' (A : Set (E × E)))
    (hB : ContinuousOn B (Prod.fst '' (A : Set (E × E))))
    (hzero : (x, 0) ∉ addOperatorRel A B) :
    ∃! i, IsLeast {j | modifiedForwardBackwardAccepts hA B γ x j} i :=
  existsUnique_modifiedForwardBackwardIndex hA hγ hx hB hzero

/-- **Theorem 12.4.13(b)** of [facchinei2003finite]. An accepted step
gives the stated squared-distance decrease for a solution in the projection set. -/
theorem theorem_12_4_13_b
    (hA : IsMaximalMonotoneRel (innerₗ E) A)
    (hB : IsMonotoneOperatorOn B D) (hAD : Prod.fst '' (A : Set (E × E)) ⊆ D)
    (hcl : IsClosed X) (hX : Convex ℝ X) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (haX : a ∈ X) (ha : (a, 0) ∈ addOperatorRel A B)
    {i : ℕ} (haccept : modifiedForwardBackwardAccepts hA B γ x i) :
    let p := modifiedForwardBackwardTrial hA B x i
    let z := bestApprox X (p - dyadicStep i • (B p - B x))
    ∃ η ≥ (0 : ℝ),
      ‖z - a‖ ^ 2 ≤ ‖x - a‖ ^ 2 - (1 - γ ^ 2) * ‖p - x‖ ^ 2 - 2 * dyadicStep i * η ∧
      (∀ μ > 0, IsStronglyMonotoneRelWith (addOperatorRel A B) μ → μ * ‖p - a‖ ^ 2 ≤ η) :=
  modifiedForwardBackward_decrease_of_accepts hA hB hAD hcl hX (dyadicStep_pos i)
    hγ.1.le haX ha haccept

/-- **Theorem 12.4.13(d)** of [facchinei2003finite], with the decrease
coefficient divided by two to account for the predictor displacement. -/
theorem theorem_12_4_13_d_corrected
    (hA : IsMaximalMonotoneRel (innerₗ E) A)
    (hB : IsMonotoneOperatorOn B D) (hAD : Prod.fst '' (A : Set (E × E)) ⊆ D)
    (hcl : IsClosed X) (hX : Convex ℝ X) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (haX : a ∈ X) (ha : (a, 0) ∈ addOperatorRel A B)
    {i : ℕ} (haccept : modifiedForwardBackwardAccepts hA B γ x i)
    {μ : ℝ} (hμ : 0 < μ) (hstrong : IsStronglyMonotoneRelWith (addOperatorRel A B) μ) :
    let p := modifiedForwardBackwardTrial hA B x i
    let z := bestApprox X (p - dyadicStep i • (B p - B x))
    ‖z - a‖ ^ 2 ≤ (1 - min (1 - γ ^ 2) (2 * dyadicStep i * μ) / 2) * ‖x - a‖ ^ 2 :=
  modifiedForwardBackward_contraction_of_accepts hA hB hAD hcl hX (dyadicStep_pos i)
    ⟨hγ.1.le, hγ.2⟩ haX ha haccept hμ hstrong

/-- The contraction in the printed Theorem 12.4.13(d) fails for the
proximal step of the scalar operator with slope one quarter. -/
theorem counterexample_12_4_13_d :
    let A := normalFieldRel (univ : Set ℝ) (fun x ↦ x / 4)
    let B := fun _ : ℝ ↦ (0 : ℝ)
    ∃ hA : IsMaximalMonotoneRel (innerₗ ℝ) A,
      IsStronglyMonotoneRelWith (addOperatorRel A B) (1 / 4) ∧
      (0, 0) ∈ addOperatorRel A B ∧ modifiedForwardBackwardAccepts hA B (1 / 2) 1 0 ∧
      let p := modifiedForwardBackwardTrial hA B 1 0
      let z := bestApprox (univ : Set ℝ) (p - dyadicStep 0 • (B p - B 1))
      ‖z‖ ^ 2 > 1 - min (1 - (1 / 2 : ℝ) ^ 2) (2 * dyadicStep 0 * (1 / 4)) := by
  let A := normalFieldRel (univ : Set ℝ) (fun x ↦ x / 4)
  let B := fun _ : ℝ ↦ (0 : ℝ)
  have hA : IsMaximalMonotoneRel (innerₗ ℝ) A := by
    apply isMaximalMonotoneRel_normalFieldRel univ_nonempty isClosed_univ convex_univ
      (continuous_id.div_const 4).continuousOn
    apply isMonotoneOperatorOn_iff.mpr
    intro x _ y _
    simp only [Real.inner_apply, id_eq]
    nlinarith only [sq_nonneg (x - y)]
  have hmem (x w : ℝ) : (x, w) ∈ A ↔ w = x / 4 := by
    change (x ∈ univ ∧ w - x / 4 ∈ normalCone (innerₗ ℝ) univ x) ↔ _
    constructor
    · rintro ⟨-, hw⟩
      by_contra hn
      have h := (mem_normalCone.mp hw) (x + (w - x / 4)) (mem_univ _)
      change inner ℝ (x + (w - x / 4) - x) (w - x / 4) ≤ 0 at h
      rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h
      exact (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))).not_ge h
    · rintro rfl
      exact ⟨mem_univ _, by rw [sub_self]; exact mem_normalCone.mpr (by simp)⟩
  refine ⟨hA, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, v⟩ hx ⟨y, w⟩ hy
    change (x, v - 0) ∈ A at hx
    change (y, w - 0) ∈ A at hy
    rw [sub_zero, hmem] at hx hy
    change (1 / 4 : ℝ) * ‖x - y‖ ^ 2 ≤ inner ℝ (x - y) (v - w)
    rw [hx, hy, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    ring_nf
    exact le_rfl
  · change ((0 : ℝ), 0 - 0) ∈ A
    simp [hmem]
  · change dyadicStep 0 * ‖(0 : ℝ) - 0‖ ≤ 1 / 2 * ‖modifiedForwardBackwardTrial hA B 1 0 - 1‖
    simpa only [sub_self, norm_zero, mul_zero] using
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (norm_nonneg (modifiedForwardBackwardTrial hA B 1 0 - 1)))
  · have hp : hA.resolvent (one_pos : (0 : ℝ) < 1) 1 = 4 / 5 := by
      apply (hA.mem_resolventRel_iff one_pos _ _).mp
      refine ⟨1 / 5, (hmem _ _).mpr (by norm_num), ?_⟩
      norm_num
    have he : modifiedForwardBackwardTrial hA B 1 0 = 4 / 5 := by
      simpa only [modifiedForwardBackwardTrial, dyadicStep, pow_zero, B, smul_zero, sub_zero]
        using hp
    dsimp only
    rw [he]
    simp only [sub_self, smul_zero, sub_zero,
      bestApprox_eq_self_of_mem convex_univ (mem_univ _)]
    norm_num [dyadicStep, Real.norm_eq_abs, min_def]

end FacchineiPang.Chapter12
