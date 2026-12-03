/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Differential

/-!
# Pointwise regularity of Fischer–Burmeister merit functions
-/

open Numlib.Optimization Set

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-- The FB regularity test uses vectors supported on the residual indices.
Positive coordinates correspond to a negative scalar residual. -/
def IsFischerBurmeisterRegular (F : E → E) (x : E) : Prop :=
  let R := fischerBurmeisterResidual F x
  ∀ z : E, z ≠ 0 →
    (∀ i, R i = 0 → z i = 0) →
    (∀ i, R i < 0 → 0 < z i) →
    (∀ i, 0 < R i → z i < 0) →
    ∃ y : E, y ≠ 0 ∧
      (∀ i, R i = 0 → y i = 0) ∧
      (∀ i, R i < 0 → 0 ≤ y i) ∧
      (∀ i, 0 < R i → y i ≤ 0) ∧
      0 ≤ ∑ i, z i * fderiv ℝ F x y i

/-- The signed residual principal block of the derivative is an S₀ matrix.
The nonnegative witness in signed coordinates is expressed directly in
the ambient coordinates, with zero entries off the residual block. -/
def IsFischerBurmeisterSignedSZero (F : E → E) (x : E) : Prop :=
  let R := fischerBurmeisterResidual F x
  ∃ y : E, y ≠ 0 ∧
    (∀ i, R i = 0 → y i = 0) ∧
    (∀ i, R i < 0 → 0 ≤ y i ∧ 0 ≤ fderiv ℝ F x y i) ∧
    (∀ i, 0 < R i → y i ≤ 0 ∧ fderiv ℝ F x y i ≤ 0)

/-- The FB residual vanishes exactly at solutions of the NCP. -/
theorem isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero (F : E → E) (x : E) :
    IsNonlinearSolution F x ↔ fischerBurmeisterResidual F x = 0 := by
  rw [isNonlinearSolution_iff]
  constructor
  · intro h
    ext i
    exact fischerBurmeister_eq_zero_iff.mpr (h i)
  · intro h i
    apply fischerBurmeister_eq_zero_iff.mp
    exact congrArg (fun z : E ↦ z i) h

/-- A signed S₀ derivative gives the FB regularity witness. -/
theorem IsFischerBurmeisterSignedSZero.isFischerBurmeisterRegular {F : E → E} {x : E}
    (h : IsFischerBurmeisterSignedSZero F x) : IsFischerBurmeisterRegular F x := by
  obtain ⟨y, hy, hC, hP, hN⟩ := h
  intro z _ hzC hzP hzN
  refine ⟨y, hy, hC, fun i hi ↦ (hP i hi).1, fun i hi ↦ (hN i hi).1,
    Finset.sum_nonneg fun i _ ↦ ?_⟩
  rcases lt_trichotomy (fischerBurmeisterResidual F x i) 0 with hi | hi | hi
  · exact mul_nonneg (hzP i hi).le (hP i hi).2
  · rw [hzC i hi, zero_mul]
  · exact mul_nonneg_of_nonpos_of_nonpos (hzN i hi).le (hN i hi).2

/-- FB regularity at a nonsolution gives a signed direction of strict merit increase. -/
theorem exists_pos_fischerBurmeisterMerit_fderiv_of_regular {F : E → E} {x : E}
    (hF : DifferentiableAt ℝ F x) (h : IsFischerBurmeisterRegular F x)
    (hR : fischerBurmeisterResidual F x ≠ 0) :
    ∃ y : E, (∀ i, fischerBurmeisterResidual F x i = 0 → y i = 0) ∧
      (∀ i, 0 < fischerBurmeisterResidual F x i → y i ≤ 0) ∧
      0 < fderiv ℝ (fischerBurmeisterMerit F) x y := by
  let R := fischerBurmeisterResidual F x
  let c (i : ι) := fischerBurmeisterWeights (x i, F x i)
  have hc (i : ι) : IsFischerBurmeisterWeights (x i, F x i) (c i) :=
    isFischerBurmeisterWeights_weights _
  let v (i : ι) := (c i).1 * R i
  let z : E := WithLp.toLp 2 (fun i ↦ (c i).2 * R i)
  have hz (i : ι) :
      (0 < z i ↔ R i < 0) ∧ (z i = 0 ↔ R i = 0) ∧ (z i < 0 ↔ 0 < R i) :=
    (hc i).weighted_sign (Or.inr rfl)
  have hv (i : ι) :
      (0 < v i ↔ R i < 0) ∧ (v i = 0 ↔ R i = 0) ∧ (v i < 0 ↔ 0 < R i) :=
    (hc i).weighted_sign (Or.inl rfl)
  have hz₀ : z ≠ 0 := fun he ↦ hR (by
    ext i
    exact (hz i).2.1.mp (congrArg (fun w : E ↦ w i) he))
  obtain ⟨y, hy, hyC, hyP, hyN, hJac⟩ := h z hz₀
    (fun i ↦ (hz i).2.1.mpr) (fun i ↦ (hz i).1.mpr) (fun i ↦ (hz i).2.2.mpr)
  have hy' : ∃ i, y i ≠ 0 := by
    by_contra! hzero
    exact hy (by ext i; exact hzero i)
  obtain ⟨j, hj⟩ := hy'
  have hnonneg (i : ι) : 0 ≤ v i * y i := by
    rcases lt_trichotomy (R i) 0 with hi | hi | hi
    · exact mul_nonneg ((hv i).1.mpr hi).le (hyP i hi)
    · rw [(hv i).2.1.mpr hi, zero_mul]
    · exact mul_nonneg_of_nonpos_of_nonpos ((hv i).2.2.mpr hi).le (hyN i hi)
  have hp : 0 < v j * y j := by
    rcases lt_trichotomy (R j) 0 with hi | hi | hi
    · exact mul_pos ((hv j).1.mpr hi) (lt_of_le_of_ne (hyP j hi) hj.symm)
    · exact (hj (hyC j hi)).elim
    · exact mul_pos_of_neg_of_neg ((hv j).2.2.mpr hi) (lt_of_le_of_ne (hyN j hi) hj)
  have hsum : 0 < ∑ i, v i * y i := hp.trans_le
    (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ j))
  have hs := fischerBurmeisterMerit_fderiv_apply hF hc y
  have hrewrite : (∑ i, fischerBurmeister (x i) (F x i) *
      ((c i).1 * y i + (c i).2 * fderiv ℝ F x y i)) =
      (∑ i, v i * y i) + ∑ i, z i * fderiv ℝ F x y i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change fischerBurmeister (x i) (F x i) *
      ((c i).1 * y i + (c i).2 * fderiv ℝ F x y i) =
      (c i).1 * fischerBurmeister (x i) (F x i) * y i +
        (c i).2 * fischerBurmeister (x i) (F x i) * fderiv ℝ F x y i
    ring
  rw [hrewrite] at hs
  exact ⟨y, hyC, hyN, by linarith only [hs, hsum, hJac]⟩

/-- At a stationary point, FB regularity is equivalent to being an NCP
solution. The argument uses differentiability of the field at the point. -/
theorem isNonlinearSolution_iff_isFischerBurmeisterRegular_of_stationary {F : E → E} {x : E}
    (hF : DifferentiableAt ℝ F x) (hS : fderiv ℝ (fischerBurmeisterMerit F) x = 0) :
    IsNonlinearSolution F x ↔ IsFischerBurmeisterRegular F x := by
  rw [isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero]
  constructor
  · intro h z hz hzC _ _
    exact (hz (by ext i; exact hzC i (congrArg (fun r : E ↦ r i) h))).elim
  · intro h
    by_contra hR
    obtain ⟨y, _, _, hy⟩ := exists_pos_fischerBurmeisterMerit_fderiv_of_regular hF h hR
    simp [hS] at hy

end Complementarity
