/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.NonnegativePenalty
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Coercivity

/-!
# Bounded sublevels of the constrained orthant merit
-/

open Set

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

private theorem mul_le_mul_add_of_mul_posPart_sq_le {a b c η : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hη : 0 ≤ η) (hcap : a * max 0 b ^ 2 ≤ η) :
    a * b ≤ c * a + η / c := by
  by_cases hb : b ≤ c
  · exact (mul_le_mul_of_nonneg_left hb ha).trans
      (by rw [mul_comm a c]; exact le_add_of_nonneg_right (div_nonneg hη hc.le))
  · have hb' : c < b := lt_of_not_ge hb
    have hb₀ : 0 < b := hc.trans hb'
    rw [max_eq_right hb₀.le] at hcap
    have hbnd : a * b ≤ η / c := by
      apply (le_div_iff₀ hc).mpr
      calc
        _ ≤ (a * b) * b := mul_le_mul_of_nonneg_left hb'.le (mul_nonneg ha hb₀.le)
        _ = a * b ^ 2 := by ring
        _ ≤ η := hcap
    exact hbnd.trans (le_add_of_nonneg_left (mul_nonneg hc.le ha))

/-- A monotone field with a nonnegative point of strictly positive field
has bounded constrained merit sublevels. -/
theorem isBounded_sublevel_orthantMerit_of_monotone {F : E → E}
    (hmono : IsMonotoneOperatorOn F univ) {u : E}
    (hu : ∀ i, 0 ≤ u i) (hFu : ∀ i, 0 < F u i) (η : ℝ) :
    Bornology.IsBounded {x ∈ nonnegOrthant ι | orthantMerit F x ≤ η} := by
  let S := {x ∈ nonnegOrthant ι | orthantMerit F x ≤ η}
  change Bornology.IsBounded S
  by_cases hη : 0 ≤ η
  · let c (i : ι) := F u i / 2
    have hc (i : ι) : 0 < c i := half_pos (hFu i)
    let C (i : ι) := η / c i + u i * √η + u i * F u i
    have hsum {x : E} (hx : x ∈ S) : (∑ i, c i * x i) ≤ ∑ i, C i := by
      have hM := isMonotoneOperatorOn_iff.mp hmono (mem_univ x) (mem_univ u)
      rw [PiLp.inner_apply] at hM
      calc
        _ ≤ (∑ i, c i * x i) + ∑ i, inner ℝ ((F x - F u) i) ((x - u) i) :=
          le_add_of_nonneg_right hM
        _ ≤ _ := ?_
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have hx₀ (j : ι) : 0 ≤ x j := hx.1 j
      have hi : x i * max 0 (F x i) ^ 2 + max 0 (-(F x i)) ^ 2 ≤ η :=
        (Finset.single_le_sum
          (f := fun j ↦ x j * max 0 (F x j) ^ 2 + max 0 (-(F x j)) ^ 2)
          (fun j _ ↦ add_nonneg (mul_nonneg (hx₀ j) (sq_nonneg _)) (sq_nonneg _))
          (Finset.mem_univ i)).trans hx.2
      have h₁ := (le_add_of_nonneg_right (sq_nonneg (max 0 (-(F x i))))).trans hi
      have h₂ := (le_add_of_nonneg_left (mul_nonneg (hx₀ i) (sq_nonneg _))).trans hi
      have hpair := mul_le_mul_add_of_mul_posPart_sq_le (hx₀ i) (hc i) hη h₁
      have hneg : -(F x i) ≤ √η :=
        (le_max_right _ _).trans (Real.le_sqrt_of_sq_le h₂)
      have huF := mul_le_mul_of_nonneg_left hneg (hu i)
      simp only [PiLp.sub_apply, Real.inner_apply]
      rw [mul_comm (F x i - F u i)]
      dsimp [C, c] at hpair ⊢
      linarith only [hpair, huF, mul_neg (u i) (F x i),
        mul_sub (x i - u i) (F x i) (F u i),
        sub_mul (x i) (u i) (F x i), sub_mul (x i) (u i) (F u i)]
    have hcoord (i : ι) : BddAbove (range fun x : S ↦ |(x : E) i|) := by
      refine ⟨(∑ j, C j) / c i, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hx : x.val ∈ S := x.property
      change |(x : E) i| ≤ _
      rw [abs_of_nonneg (hx.1 i)]
      apply (le_div_iff₀ (hc i)).mpr
      rw [mul_comm]
      exact (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hc j).le (hx.1 j))
        (Finset.mem_univ i)).trans (hsum hx)
    obtain ⟨R, hR⟩ := (bddAbove_norm_euclidean_iff (fun x : S ↦ (x : E))).mpr hcoord
    exact isBounded_iff_forall_norm_le.mpr ⟨R, fun x hx ↦ hR (mem_range_self (⟨x, hx⟩ : S))⟩
  · have hS : S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun x hx ↦ hη ((orthantMerit_nonneg hx.1).trans hx.2)
    rw [hS]
    exact Bornology.isBounded_empty

end Complementarity
