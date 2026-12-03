/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Polyhedral

/-!
# Directional critical sets and multiplier optimization
-/

open Set
open scoped RealInnerProductSpace

namespace Constrained

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "E" => EuclideanSpace ℝ κ
local notation "M" => EuclideanSpace ℝ ι

/-- The active linearized inequalities, with equalities at the positive multipliers.
Only active constraints are indexed. -/
def directionalCriticalSet (a : ι → E) (b ell : M) : Set E :=
  {v | (∀ i, ⟪v, a i⟫ + b i ≤ 0) ∧ (∀ i, 0 < ell i → ⟪v, a i⟫ + b i = 0)}

/-- A stationary nonnegative multiplier maximizes the directional linear objective
exactly when its directional critical set is nonempty. -/
theorem nonempty_directionalCriticalSet_iff_isMaxOn
    (a : ι → E) (b : M) (f : E) (ell : M)
    (hEll : (∀ i, 0 ≤ ell i) ∧ ∑ i, ell i • a i = -f) :
    (directionalCriticalSet a b ell).Nonempty ↔
      IsMaxOn (fun l : M => ⟪b, l⟫) {l | (∀ i, 0 ≤ l i) ∧ ∑ i, l i • a i = -f} ell := by
  classical
  let c (j : κ) : M := WithLp.toLp 2 (fun i => a i j)
  let d (i : ι) : M := -EuclideanSpace.single i 1
  have hd (l : M) (i : ι) : ⟪l, d i⟫ = -l i := by
    simp [d, EuclideanSpace.inner_single_right]
  have hc (l : M) (j : κ) : ⟪l, c j⟫ = (∑ i, l i • a i) j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [c, dotProduct, mul_comm]
  have hset : {l : M | (∀ i, 0 ≤ l i) ∧ ∑ i, l i • a i = -f} =
      {l | (∀ i, ⟪l, d i⟫ ≤ 0) ∧ ∀ j, ⟪l, c j⟫ = -f j} := by
    ext l
    simp only [Set.mem_ofPred_eq, hd, hc, neg_nonpos]
    exact ⟨fun ⟨h, he⟩ => ⟨h, fun j => congrArg (fun x : E => x j) he⟩,
      fun ⟨h, he⟩ => ⟨h, PiLp.ext he⟩⟩
  have hVI : IsMaxOn (fun l : M => ⟪b, l⟫)
      {l | (∀ i, 0 ≤ l i) ∧ ∑ i, l i • a i = -f} ell ↔
    IsVariationalInequalitySolution (fun _ : M => -b) 0 0
      {l | (∀ i, 0 ≤ l i) ∧ ∑ i, l i • a i = -f} ell := by
    rw [isVariationalInequalitySolution_zero_zero_iff, Set.mem_ofPred_eq, and_iff_right hEll]
    constructor
    · intro h l hl
      have hh := h hl
      change ⟪b, l⟫ ≤ ⟪b, ell⟫ at hh
      simp only [inner_sub_right, inner_neg_left]
      linarith
    · intro h l hl
      have hh := h l hl
      change ⟪b, l⟫ ≤ ⟪b, ell⟫
      simp only [inner_sub_right, inner_neg_left] at hh
      linarith
  rw [hVI, hset, isVariationalInequalitySolution_zero_zero_iff_exists_polyhedral_multipliers
    d (fun _ => 0) c (fun j => -f j)]
  have hfeas : (∀ i, ⟪ell, d i⟫ ≤ 0) ∧ ∀ j, ⟪ell, c j⟫ = -f j := by
    change ell ∈ {l | (∀ i, ⟪l, d i⟫ ≤ 0) ∧ ∀ j, ⟪l, c j⟫ = -f j}
    rw [← hset]
    exact hEll
  rw [← and_assoc, and_iff_right hfeas]
  have hs (s : ι → ℝ) (i : ι) : (∑ j, s j • d j) i = -s i := by
    simp [d, Pi.single_apply, mul_ite]
  have ht (t : κ → ℝ) (i : ι) : (∑ j, t j • c j) i =
      ⟪WithLp.toLp 2 t, a i⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [c, dotProduct, mul_comm]
  constructor
  · rintro ⟨v, hv, hve⟩
    let s (i : ι) := -(⟪v, a i⟫ + b i)
    refine ⟨s, fun j => -v j, fun i => neg_nonneg.mpr (hv i), ?_, ?_⟩
    · apply PiLp.ext
      intro i
      have hv' : (WithLp.toLp 2 (fun j => -v j) : E) = -v := rfl
      simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.neg_apply, hs, ht, hv', inner_neg_left]
      dsimp [s]
      ring
    · intro i
      simp only [hd, sub_neg_eq_add, zero_add]
      rcases (hEll.1 i).eq_or_lt with hi | hi
      · rw [← hi, mul_zero]
      · rw [show s i = 0 by exact neg_eq_zero.mpr (hve i hi), zero_mul]
  · rintro ⟨s, t, hs0, hsum, hcp⟩
    let v : E := -(WithLp.toLp 2 t)
    have he (i : ι) : ⟪v, a i⟫ + b i = -s i := by
      have h := congrArg (fun m : M => m i) hsum
      simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.neg_apply, hs, ht] at h
      simp only [v, inner_neg_left]
      linarith
    refine ⟨v, fun i => (he i).trans_le (neg_nonpos.mpr (hs0 i)), fun i hi => ?_⟩
    have h := hcp i
    simp only [hd, sub_neg_eq_add, zero_add] at h
    rw [he, (mul_eq_zero.mp h).resolve_right hi.ne', neg_zero]

end Constrained
