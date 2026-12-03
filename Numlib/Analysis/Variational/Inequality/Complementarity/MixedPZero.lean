/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The mixed P₀ condition for a block linear system

The mixed P₀ condition is a sign condition on the kernel of three
blocks. It is equivalent to injectivity after adjoining each
coordinate equation with two strictly positive coefficients.
-/

namespace Complementarity

variable {ι V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {A B : (ι → ℝ) →ₗ[ℝ] V} {C : W →ₗ[ℝ] V}

/-- In the mixed P₀ condition the last block is injective and every kernel
pair with a nonzero entry has a nonnegative coordinate product on its support. -/
def IsMixedPZero (A B : (ι → ℝ) →ₗ[ℝ] V) (C : W →ₗ[ℝ] V) : Prop :=
  Function.Injective C ∧
    ∀ u v w, A u + B v + C w = 0 → (u, v) ≠ (0, 0) →
      ∃ i, (u i ≠ 0 ∨ v i ≠ 0) ∧ 0 ≤ u i * v i

/-- A P₀ pair is the mixed kernel sign condition without the third block. -/
def IsPZeroPair (A B : (ι → ℝ) →ₗ[ℝ] V) : Prop :=
  ∀ u v, A u + B v = 0 → (u, v) ≠ (0, 0) →
    ∃ i, (u i ≠ 0 ∨ v i ≠ 0) ∧ 0 ≤ u i * v i

/-- A column-monotone pair has a nonnegative inner product for each kernel pair. -/
def IsColumnMonotonePair [Fintype ι] (A B : (ι → ℝ) →ₗ[ℝ] V) : Prop :=
  ∀ u v, A u + B v = 0 → 0 ≤ ∑ i, u i * v i

/-- The mixed P₀ condition is equivalent to having a trivial kernel after
adding positively weighted coordinate equations. -/
theorem isMixedPZero_iff_positive_augmentation :
    IsMixedPZero A B C ↔ ∀ r s : ι → ℝ, (∀ i, 0 < r i) → (∀ i, 0 < s i) →
      ∀ u v w, (∀ i, r i * u i + s i * v i = 0) →
        A u + B v + C w = 0 → u = 0 ∧ v = 0 ∧ w = 0 := by
  constructor
  · rintro ⟨hC, h⟩ r s hr hs u v w hrows hsum
    have huv : (u, v) = (0, 0) := by
      by_contra hne
      obtain ⟨i, hi, hp⟩ := h u v w hsum hne
      have he := congrArg (fun t : ℝ ↦ u i * t) (hrows i)
      have hmul : 0 ≤ s i * (u i * v i) := mul_nonneg (hs i).le hp
      have hu : u i = 0 := by
        by_contra hu
        have hpos := mul_pos (hr i) (sq_pos_of_ne_zero hu)
        linarith only [he, hmul, hpos]
      have hv : v i = 0 := by
        have heq := hrows i
        rw [hu, mul_zero, zero_add] at heq
        exact (mul_eq_zero.mp heq).resolve_left (hs i).ne'
      exact hi.elim (fun h ↦ h hu) (fun h ↦ h hv)
    have hu : u = 0 := congrArg Prod.fst huv
    have hv : v = 0 := congrArg Prod.snd huv
    refine ⟨hu, hv, hC ?_⟩
    simpa only [hu, hv, map_zero, zero_add] using hsum
  · intro h
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      exact (h 1 1 (fun _ ↦ one_pos) (fun _ ↦ one_pos) 0 0 w
        (fun _ ↦ by simp) (by simpa using hw)).2.2
    · intro u v w hsum huv
      classical
      by_contra! hbad
      let s (i : ι) := if u i ≠ 0 ∨ v i ≠ 0 then -u i / v i else 1
      have hv (i : ι) (hi : u i ≠ 0 ∨ v i ≠ 0) : v i ≠ 0 := by
        intro he
        have hn := hbad i hi
        simp [he] at hn
      have hs (i : ι) : 0 < s i := by
        by_cases hi : u i ≠ 0 ∨ v i ≠ 0
        · rw [show s i = -u i / v i by simp [s, hi],
            show -u i / v i = (-(u i * v i)) / (v i) ^ 2 by
              field_simp [hv i hi]]
          exact div_pos (neg_pos.mpr (hbad i hi)) (sq_pos_of_ne_zero (hv i hi))
        · simp [s, hi]
      have hrow (i : ι) : (1 : ℝ) * u i + s i * v i = 0 := by
        by_cases hi : u i ≠ 0 ∨ v i ≠ 0
        · rw [show s i = -u i / v i by simp [s, hi], one_mul, div_mul_cancel₀ _ (hv i hi),
            add_neg_cancel]
        · push Not at hi
          simp [hi.1, hi.2]
      obtain ⟨hu, hv, -⟩ := h (fun _ ↦ 1) s (fun _ ↦ one_pos) hs u v w hrow hsum
      exact huv (Prod.ext hu hv)

/-- For a P₀ pair, adding any two positive coordinate weights gives a
trivial kernel, and this condition characterizes P₀ pairs. -/
theorem isPZeroPair_iff_positive_augmentation :
    IsPZeroPair A B ↔ ∀ r s : ι → ℝ, (∀ i, 0 < r i) → (∀ i, 0 < s i) →
      ∀ u v, (∀ i, r i * u i + s i * v i = 0) →
        A u + B v = 0 → u = 0 ∧ v = 0 := by
  let C₀ : (Fin 0 → ℝ) →ₗ[ℝ] V := 0
  have he : IsPZeroPair A B ↔ IsMixedPZero A B C₀ := by
    constructor
    · intro h
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun u v w hsum ↦ h u v (by simpa [C₀] using hsum)⟩
    · intro h u v he
      exact h.2 u v 0 (by simpa [C₀] using he)
  rw [he, isMixedPZero_iff_positive_augmentation]
  constructor
  · intro h r s hr hs u v hrow hsum
    obtain ⟨hu, hv, -⟩ := h r s hr hs u v 0 hrow (by simpa [C₀] using hsum)
    exact ⟨hu, hv⟩
  · intro h r s hr hs u v w hrow hsum
    obtain ⟨hu, hv⟩ := h r s hr hs u v hrow (by simpa [C₀] using hsum)
    exact ⟨hu, hv, Subsingleton.elim _ _⟩

/-- The positive augmentation of the three-block system, written as one linear map. -/
def mixedAugmentation (A B : (ι → ℝ) →ₗ[ℝ] V) (C : W →ₗ[ℝ] V) (r s : ι → ℝ) :
    ((ι → ℝ) × (ι → ℝ) × W) →ₗ[ℝ] ((ι → ℝ) × V) where
  toFun q := (fun j ↦ r j * q.1 j + s j * q.2.1 j, A q.1 + B q.2.1 + C q.2.2)
  map_add' q t := by
    apply Prod.ext
    · funext j
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel
  map_smul' k q := by
    apply Prod.ext
    · funext j
      change r j * (k * q.1 j) + s j * (k * q.2.1 j) =
        k * (r j * q.1 j + s j * q.2.1 j)
      ring
    · change A (k • q.1) + B (k • q.2.1) + C (k • q.2.2) =
        k • (A q.1 + B q.2.1 + C q.2.2)
      simp only [map_smul, smul_add]

/-- The mixed P₀ condition characterizes injectivity of every positive augmentation. -/
theorem isMixedPZero_iff_injective_mixedAugmentation :
    IsMixedPZero A B C ↔ ∀ r s : ι → ℝ, (∀ j, 0 < r j) → (∀ j, 0 < s j) →
      Function.Injective (mixedAugmentation A B C r s) := by
  rw [isMixedPZero_iff_positive_augmentation]
  constructor
  · intro h r s hr hs
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, v, w⟩ hz
    have hrows (j : ι) : r j * u j + s j * v j = 0 :=
      congrFun (congrArg Prod.fst hz) j
    have hsum : A u + B v + C w = 0 := congrArg Prod.snd hz
    obtain ⟨hu, hv, hw⟩ := h r s hr hs u v w hrows hsum
    exact Prod.ext hu (Prod.ext hv hw)
  · intro h r s hr hs u v w hrows hsum
    have hz : mixedAugmentation A B C r s (u, v, w) = 0 :=
      Prod.ext (funext hrows) hsum
    have he := (h r s hr hs) (hz.trans (map_zero (mixedAugmentation A B C r s)).symm)
    exact ⟨congrArg Prod.fst he, congrArg (fun q ↦ q.2.1) he, congrArg (fun q ↦ q.2.2) he⟩

end Complementarity
