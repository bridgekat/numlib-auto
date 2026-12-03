/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.PFunctions

/-!
# Semicopositivity on products

Semicopositivity requires a nonnegative pairing in a nonzero block at each
nonzero feasible point. A positive identity shift makes it strict.
-/

namespace ProductVI

variable {ι : Type*} {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

local notation "V" => PiLp 2 E

/-- Semicopositivity requires a nonnegative pairing in at least one nonzero block. -/
def IsSemicopositiveOn (A : V →ₗ[ℝ] V) (D : Set V) : Prop :=
  ∀ ⦃x⦄, x ∈ D → x ≠ 0 → ∃ i, x i ≠ 0 ∧ 0 ≤ inner ℝ (A x i) (x i)

/-- Strict semicopositivity requires a positive pairing in some block of every
nonzero point of the set. -/
def IsStrictlySemicopositiveOn (A : V →ₗ[ℝ] V) (D : Set V) : Prop :=
  ∀ ⦃x⦄, x ∈ D → x ≠ 0 → ∃ i, 0 < inner ℝ (A x i) (x i)

/-- Strict semicopositivity implies semicopositivity. -/
theorem IsStrictlySemicopositiveOn.isSemicopositiveOn {A : V →ₗ[ℝ] V} {D : Set V}
    (h : IsStrictlySemicopositiveOn A D) : IsSemicopositiveOn A D := by
  intro x hx hx0
  obtain ⟨i, hi⟩ := h hx hx0
  exact ⟨i, fun he => by simp [he] at hi, hi.le⟩

/-- A positive identity shift of a semicopositive linear map is strictly semicopositive. -/
theorem IsSemicopositiveOn.isStrictlySemicopositiveOn_add_id {A : V →ₗ[ℝ] V} {D : Set V} {ε : ℝ}
    (h : IsSemicopositiveOn A D) (hε : 0 < ε) :
    IsStrictlySemicopositiveOn (A + ε • LinearMap.id) D := by
  intro x hx hx0
  obtain ⟨i, hi, hpos⟩ := h hx hx0
  refine ⟨i, ?_⟩
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, PiLp.add_apply,
    PiLp.smul_apply, inner_add_left, real_inner_smul_left]
  exact add_pos_of_nonneg_of_pos hpos (mul_pos hε (real_inner_self_pos.mpr hi))

/-- A linear P₀ map on a set containing zero is semicopositive on the set. -/
theorem IsPZeroOn.isSemicopositiveOn_of_linear {A : V →ₗ[ℝ] V} {D : Set V}
    (h : IsPZeroOn A D) (h0 : 0 ∈ D) : IsSemicopositiveOn A D := by
  intro x hx hx0
  simpa only [blockPairing, map_zero, PiLp.zero_apply, sub_zero] using h hx h0 hx0

/-- A linear P map on a set containing zero is strictly semicopositive on the set. -/
theorem IsPOn.isStrictlySemicopositiveOn_of_linear {A : V →ₗ[ℝ] V} {D : Set V}
    (h : IsPOn A D) (h0 : 0 ∈ D) : IsStrictlySemicopositiveOn A D := by
  intro x hx hx0
  simpa only [blockPairing, map_zero, PiLp.zero_apply, sub_zero] using h hx h0 hx0

end ProductVI
