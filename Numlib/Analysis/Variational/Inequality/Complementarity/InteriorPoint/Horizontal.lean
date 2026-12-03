/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Affine

/-!
# Bounded solution sets of affine horizontal complementarity systems
-/

open Set Bornology

namespace Complementarity.InteriorPoint

variable {ι Z W : Type*} [Fintype ι] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × Z

/-- The affine horizontal complementarity solution set, including the free block. -/
def horizontalSolutions (q : W) (A B : (ι → ℝ) →ₗ[ℝ] W) (C : Z →ₗ[ℝ] W) : Set E :=
  {p | IsImplicitSolution (nonnegOrthant ι) (affineField q A B C) p.1 p.2.1 p.2.2}

/-- A point is a horizontal complementarity solution exactly when it lies
in the nonnegative domain, has zero complementary products, and solves
the affine field equation. -/
theorem mem_horizontalSolutions_iff
    {q : W} {A B : (ι → ℝ) →ₗ[ℝ] W} {C : Z →ₗ[ℝ] W} {p : E} :
    p ∈ horizontalSolutions q A B C ↔
      p ∈ domain ι Z ∧ (∀ i, p.1 i * p.2.1 i = 0) ∧ affineField q A B C p = 0 := by
  change (affineField q A B C p = 0 ∧ IsNonlinearSolution (fun _ => p.2.1) p.1) ↔ _
  rw [isNonlinearSolution_iff]
  constructor
  · rintro ⟨hF, h⟩
    exact ⟨⟨fun i => (h i).1, fun i => (h i).2.1, mem_univ _⟩, fun i => (h i).2.2, hF⟩
  · rintro ⟨hp, hm, hF⟩
    exact ⟨hF, fun i => ⟨hp.1 i, hp.2.1 i, hm i⟩⟩

omit [Fintype ι] in
/-- Every representative-column kernel condition forces the free block
to be injective. -/
theorem injective_freeBlock_of_representativeKernel
    {A B : (ι → ℝ) →ₗ[ℝ] W} {C : Z →ₗ[ℝ] W}
    (hR : ∀ (α : Finset ι) (u : ι → ℝ) (z : Z), (∀ i, 0 ≤ u i) →
      affineColumnRepresentative A B α u + C z = 0 → u = 0 ∧ z = 0) :
    Function.Injective C := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  exact (hR ∅ 0 z (fun _ => le_rfl) (by simpa only [map_zero, zero_add] using hz)).2

/-- Representative-column triviality is equivalent to boundedness of every
affine horizontal solution set. The zero shift alone suffices for the
converse. -/
theorem representativeKernel_iff_bounded_horizontalSolutions [FiniteDimensional ℝ Z]
    (A B : (ι → ℝ) →ₗ[ℝ] W) (C : Z →ₗ[ℝ] W) :
    (∀ (α : Finset ι) (u : ι → ℝ) (z : Z), (∀ i, 0 ≤ u i) →
      affineColumnRepresentative A B α u + C z = 0 → u = 0 ∧ z = 0) ↔
      ∀ q, IsBounded (horizontalSolutions q A B C) := by
  constructor
  · intro h q
    refine (isComplementarilyCoercive_affine q h 0).subset fun p hp => ?_
    obtain ⟨hpD, hprod, hF⟩ := mem_horizontalSolutions_iff.mp hp
    have hm : coordMin p.1 p.2.1 = 0 := by
      ext i
      change min (p.1 i) (p.2.1 i) = 0
      rcases mul_eq_zero.mp (hprod i) with h | h
      · rw [h, min_eq_left (hpD.2.1 i)]
      · rw [h, min_eq_right (hpD.1 i)]
    exact ⟨hpD, by rw [hm, norm_zero], by rw [hF, norm_zero]⟩
  · intro h α u z hu he
    classical
    let x : V := WithLp.toLp 2 (fun i => if i ∈ α then 0 else u i)
    let y : V := WithLp.toLp 2 (fun i => if i ∈ α then u i else 0)
    let p : E := (x, y, z)
    have hray (t : ℝ) (ht : 0 ≤ t) : t • p ∈ horizontalSolutions 0 A B C := by
      apply mem_horizontalSolutions_iff.mpr
      refine ⟨⟨fun i => ?_, fun i => ?_, mem_univ _⟩, fun i => ?_, ?_⟩
      · change 0 ≤ t * (if i ∈ α then 0 else u i)
        split <;> exact mul_nonneg ht (by first | exact (hu i) | exact le_rfl)
      · change 0 ≤ t * (if i ∈ α then u i else 0)
        split <;> exact mul_nonneg ht (by first | exact (hu i) | exact le_rfl)
      · change (t * (if i ∈ α then 0 else u i)) * (t * (if i ∈ α then u i else 0)) = 0
        by_cases hi : i ∈ α <;> simp [hi]
      · change 0 + affineLinearPart A B C (t • p) = 0
        rw [zero_add, map_smul]
        have hp : affineLinearPart A B C p = 0 := by
          rw [affineColumnRepresentative_apply] at he
          rw [affineLinearPart_apply]
          exact he
        rw [hp, smul_zero]
    have hp : p = 0 := by
      by_contra hne
      obtain ⟨R, hR⟩ := (h 0).exists_norm_le
      let t := (|R| + 1) / ‖p‖
      have hnorm := norm_pos_iff.mpr hne
      have ht : 0 ≤ t := div_nonneg (by positivity) hnorm.le
      have hh := hR _ (hray t ht)
      rw [norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hnorm.ne'] at hh
      linarith only [hh, le_abs_self R]
    have hx : x = 0 := congrArg Prod.fst hp
    have hy : y = 0 := congrArg (fun q : E => q.2.1) hp
    refine ⟨funext fun i => ?_, congrArg (fun q : E => q.2.2) hp⟩
    by_cases hi : i ∈ α
    · have e := congrArg (fun v : V => v i) hy
      simpa [y, hi] using e
    · have e := congrArg (fun v : V => v i) hx
      simpa [x, hi] using e

end Complementarity.InteriorPoint
