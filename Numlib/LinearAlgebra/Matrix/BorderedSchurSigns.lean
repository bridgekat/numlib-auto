/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.NonsingularInverse
import Numlib.LinearAlgebra.Matrix.SaddlePoint

/-!
# Coordinate signs in a bordered system

The free block is multiplied by the negative of the inverse applied to the
remaining load. The sign of the resulting coordinate products follows
from this minus sign.
-/

open scoped Matrix

namespace Matrix

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]

/-- The Schur complement has the strict coordinate sign property exactly
when a solution of the homogeneous bordered system with all indicated
coordinate products nonnegative is zero. -/
theorem isUnit_and_schur_sign_iff (B : Matrix κ κ ℝ) (D : Matrix ι κ ℝ) (E : Matrix κ ι ℝ) :
    (IsUnit B ∧ ∀ y : ι → ℝ, y ≠ 0 → ∃ i, 0 < y i * ((D * B⁻¹ * E) *ᵥ y) i) ↔
      ∀ (x : κ → ℝ) (y : ι → ℝ), B *ᵥ x + E *ᵥ y = 0 →
        (∀ i, 0 ≤ y i * (D *ᵥ x) i) → x = 0 ∧ y = 0 := by
  have hD (y : ι → ℝ) : D *ᵥ (-(B⁻¹ *ᵥ (E *ᵥ y))) = -((D * B⁻¹ * E) *ᵥ y) := by
    simp [mulVec_neg, mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · rintro ⟨hB, hC⟩ x y he hs
    have hx : x = -(B⁻¹ *ᵥ (E *ᵥ y)) := by
      have hx := nonsing_inv_mulVec_eq hB (eq_neg_of_add_eq_zero_left he)
      simpa only [mulVec_neg] using hx.symm
    have hy : y = 0 := by
      by_contra hy
      obtain ⟨i, hi⟩ := hC y hy
      have hh := hs i
      rw [hx, hD, Pi.neg_apply, mul_neg, neg_nonneg] at hh
      exact hi.not_ge hh
    exact ⟨by simp [hx, hy], hy⟩
  · intro h
    have hB : IsUnit B := by
      rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro he
      obtain ⟨x, hx, hxB⟩ := (exists_mulVec_eq_zero_iff (M := B)).mpr he
      exact hx (h x 0 (by simpa using hxB) (by simp)).1
    refine ⟨hB, fun y hy => ?_⟩
    by_contra! hn
    let x := -(B⁻¹ *ᵥ (E *ᵥ y))
    have hBxy : B *ᵥ x + E *ᵥ y = 0 := by
      rw [show x = -(B⁻¹ *ᵥ (E *ᵥ y)) from rfl, mulVec_neg, mulVec_nonsing_inv_mulVec hB,
        neg_add_cancel]
    have hxy (i : ι) : 0 ≤ y i * (D *ᵥ x) i := by
      rw [show x = -(B⁻¹ *ᵥ (E *ᵥ y)) from rfl, hD, Pi.neg_apply, mul_neg, neg_nonneg]
      exact hn i
    exact hy (h x y hBxy hxy).2

omit [DecidableEq κ] in
/-- Positive definiteness on the mandatory nullspace and independence of
all active rows force a trivial bordered sign system. -/
theorem bordered_sign_condition_of_nullspace_positive {ν : Type*} [Fintype ν]
    {Q : Matrix κ κ ℝ} {T : Matrix ι κ ℝ} {U : Matrix ν κ ℝ}
    (hInd : Function.Injective (fun p : (ι → ℝ) × (ν → ℝ) => Tᵀ *ᵥ p.1 + Uᵀ *ᵥ p.2))
    (hQ : ∀ v, T *ᵥ v = 0 → v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v))
    {v : κ → ℝ} {μ : ι → ℝ} {ell : ν → ℝ}
    (hstat : Q *ᵥ v + Tᵀ *ᵥ μ + Uᵀ *ᵥ ell = 0) (hv : T *ᵥ v = 0)
    (hsgn : ∀ i, 0 ≤ ell i * (U *ᵥ v) i) : v = 0 ∧ μ = 0 ∧ ell = 0 := by
  have he := congrArg (fun x => v ⬝ᵥ x) hstat
  rw [dotProduct_add, dotProduct_add, dotProduct_transpose_mulVec, hv, dotProduct_zero,
    add_zero, dotProduct_transpose_mulVec, dotProduct_zero] at he
  have hnon : 0 ≤ ell ⬝ᵥ (U *ᵥ v) := Finset.sum_nonneg fun i _ => hsgn i
  have hv0 : v = 0 := by
    by_contra hn
    linarith only [he, hnon, hQ v hv hn]
  have hstat' : Tᵀ *ᵥ μ + Uᵀ *ᵥ ell = 0 := by simpa [hv0] using hstat
  have hp : (μ, ell) = (0, 0) := hInd (by simpa using hstat')
  exact ⟨hv0, congrArg Prod.fst hp, congrArg Prod.snd hp⟩

omit [DecidableEq κ] in
/-- The corrected bordered sign condition implies independence of all
active rows by setting the primal direction to zero. -/
theorem active_rows_independent_of_bordered_sign_condition {ν : Type*} [Fintype ν]
    (Q : Matrix κ κ ℝ) (T : Matrix ι κ ℝ) (U : Matrix ν κ ℝ)
    (h : ∀ (v : κ → ℝ) (μ : ι → ℝ) (ell : ν → ℝ),
      Q *ᵥ v + Tᵀ *ᵥ μ + Uᵀ *ᵥ ell = 0 → T *ᵥ v = 0 →
      (∀ i, 0 ≤ ell i * (U *ᵥ v) i) → v = 0 ∧ μ = 0 ∧ ell = 0) :
    Function.Injective (fun p : (ι → ℝ) × (ν → ℝ) => Tᵀ *ᵥ p.1 + Uᵀ *ᵥ p.2) := by
  intro p q hpq
  change Tᵀ *ᵥ p.1 + Uᵀ *ᵥ p.2 = Tᵀ *ᵥ q.1 + Uᵀ *ᵥ q.2 at hpq
  have he : Tᵀ *ᵥ (p.1 - q.1) + Uᵀ *ᵥ (p.2 - q.2) = 0 := by
    rw [mulVec_sub, mulVec_sub, sub_add_sub_comm, hpq, sub_self]
  obtain ⟨_, hμ, hell⟩ := h 0 (p.1 - q.1) (p.2 - q.2) (by simpa using he) (by simp) (by simp)
  exact Prod.ext (sub_eq_zero.mp hμ) (sub_eq_zero.mp hell)

end Matrix
