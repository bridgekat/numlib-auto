/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Variational.LaxMilgram

/-! # H² regularity under coercive volume perturbations -/

namespace ElmanSilvesterWathen.Chapter07

noncomputable section

variable {X Y F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A lower-order volume term with zero diagonal on the energy space
preserves regularity at arbitrary size. A weak solution supplies the
corrected volume load for the original regular inverse. -/
theorem exists_weakRegularity_of_diagonalZeroVolumePerturbation
    (J : X →L[ℝ] Y) (K : Submodule ℝ Y) [CompleteSpace K]
    (a b : SesqForm ℝ Y) (ℓ : F →L[ℝ] Y →L[ℝ] ℝ) (R : Y →L[ℝ] F)
    {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hcoer : ∀ u ∈ K, α * ‖u‖ ^ 2 ≤ a u u)
    (hdiag : ∀ u ∈ K, b u u = 0)
    (hR : ∀ u ∈ K, ∀ v ∈ K, b u v = ℓ (R u) v)
    (hsol : ∀ f : F, ∃ u : X, J u ∈ K ∧ (∀ v ∈ K, a (J u) v = ℓ f v) ∧ ‖u‖ ≤ C * ‖f‖) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ f : F, ∃ u : X, J u ∈ K ∧
      (∀ v ∈ K, (a + b) (J u) v = ℓ f v) ∧ ‖u‖ ≤ C' * ‖f‖ := by
  let A : SesqForm ℝ K := (a + b).restrict K
  have hA : A.IsCoerciveWith α := by
    apply (A.isCoerciveWith_real_iff α).2
    intro u
    change α * ‖(u : Y)‖ ^ 2 ≤ a u u + b u u
    rw [hdiag _ u.property, add_zero]
    exact hcoer _ u.property
  let L := ‖ℓ‖ / α
  refine ⟨C * (1 + ‖R‖ * L), by positivity, fun f => ?_⟩
  obtain ⟨u, hu, _⟩ := A.laxMilgram ((ℓ f).comp K.subtypeL) hα hA
  have hweak (v : Y) (hv : v ∈ K) : a u v + b u v = ℓ f v := hu ⟨v, hv⟩
  have hnorm : ‖(u : Y)‖ ≤ L * ‖f‖ := by
    by_cases hz : ‖(u : Y)‖ = 0
    · rw [hz]
      positivity
    · have hp : 0 < ‖(u : Y)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      have hn : α * ‖(u : Y)‖ ^ 2 ≤ (‖ℓ‖ * ‖f‖) * ‖(u : Y)‖ := calc
        _ ≤ A u u := (A.isCoerciveWith_real_iff α).1 hA u
        _ = ℓ f u := hu u
        _ ≤ ‖ℓ‖ * ‖f‖ * ‖(u : Y)‖ :=
          (le_abs_self _).trans (ℓ.le_opNorm₂ f u)
      change ‖(u : Y)‖ ≤ (‖ℓ‖ / α) * ‖f‖
      rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_comm ‖(u : Y)‖]
      apply le_of_mul_le_mul_right _ hp
      simpa only [pow_two, mul_assoc] using hn
  obtain ⟨w, hw, ha, hb⟩ := hsol (f - R u)
  have hwEq (v : Y) (hv : v ∈ K) : a (J w) v = a u v := by
    rw [ha _ hv, map_sub, sub_apply, ← hR _ u.property _ hv, ← hweak _ hv, add_sub_cancel_right]
  have he : J w = (u : Y) := by
    have hk := K.sub_mem hw u.property
    have hg := hcoer _ hk
    have hz : a (J w - (u : Y)) (J w - (u : Y)) = 0 := by
      rw [show a (J w - (u : Y)) = a (J w) - a u from map_sub a _ _, sub_apply,
        hwEq _ hk, sub_self]
    rw [hz] at hg
    have hzero : ‖J w - (u : Y)‖ = 0 := by
      by_contra hn
      exact (not_le_of_gt (mul_pos hα (sq_pos_of_ne_zero hn))) hg
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  refine ⟨w, hw, ?_, ?_⟩
  · intro v hv
    rw [he]
    exact hweak v hv
  · calc
      ‖w‖ ≤ C * ‖f - R u‖ := hb
      _ ≤ C * (‖f‖ + ‖R‖ * (L * ‖f‖)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact (norm_sub_le _ _).trans (add_le_add le_rfl
          ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))))
      _ = _ := by ring

end

end ElmanSilvesterWathen.Chapter07
