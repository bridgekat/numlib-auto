/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.FixedPoint.Schauder
import Numlib.Analysis.Variational.Forms.LaxMilgram

/-!
# Solvability for coercive equations with compact nonlinear terms
-/

section CompactEquation

open Bornology Metric Set

namespace SesqForm

/-- A coercive Hilbert-space equation with a compact nonlinear part that
vanishes on the energy diagonal has a solution for every load. The estimate
follows from testing with the solution. -/
theorem exists_solution_of_compact_energy_cancellation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (a : SesqForm ℝ V) {α : ℝ} (hα : 0 < α) (ha : a.IsCoerciveWith α)
    (N : V → V →L[ℝ] ℝ) (hN : Continuous N) (hcompact : IsCompactMap N univ)
    (hcancel : ∀ v, N v v = 0) (ℓ : V →L[ℝ] ℝ) :
    ∃ u : V, (∀ v, a u v + N u v = ℓ v) ∧ ‖u‖ ≤ ‖ℓ‖ / α := by
  obtain ⟨S, hS, _⟩ := a.exists_solutionEquiv hα ha
  let R := ‖ℓ‖ / α + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let K := closedBall (0 : V) R
  let sol (n : V →L[ℝ] ℝ) := S (ℓ - n)
  let P (v : V) := (R / max R ‖v‖) • v
  let F (v : V) := P (sol (N v))
  have hsol : Continuous sol := S.continuous.comp (continuous_const.sub continuous_id)
  have hden (v : V) : 0 < max R ‖v‖ := hR.trans_le (le_max_left _ _)
  have hP : Continuous P :=
    (continuous_const.div (continuous_const.max continuous_norm) fun v => (hden v).ne').smul
      continuous_id
  have hPmem (v : V) : P v ∈ K := by
    rw [mem_closedBall, dist_zero_right]
    change ‖(R / max R ‖v‖) • v‖ ≤ R
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le (hden v).le)]
    calc
      _ ≤ (R / max R ‖v‖) * max R ‖v‖ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hR.le (hden v).le)
      _ = R := div_mul_cancel₀ _ (hden v).ne'
  have hNc := hcompact K (subset_univ _) isBounded_closedBall
  have hcomp : IsCompact (closure (F '' K)) := by
    apply (hNc.image (hP.comp hsol)).closure_of_subset
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨N v, subset_closure (mem_image_of_mem N hv), rfl⟩
  have hF : Continuous F := hP.comp (hsol.comp hN)
  obtain ⟨u, _, hu⟩ := exists_fixedPoint_of_isCompact_closure_image
    (convex_closedBall _ _) isClosed_closedBall ⟨0, mem_closedBall_self hR.le⟩
    hF.continuousOn (fun v _ => hPmem (sol (N v))) hcomp
  let w := sol (N u)
  let ρ := R / max R ‖w‖
  have hρ : 0 ≤ ρ := div_nonneg hR.le (hden w).le
  have hρ₁ : ρ ≤ 1 := (div_le_one (hden w)).mpr (le_max_left _ _)
  have hfix : ρ • w = u := hu
  have hval : a w u = ℓ u := by
    change a (S (ℓ - N u)) u = _
    rw [hS, sub_apply, hcancel, sub_zero]
  have hdiag : a u u = ρ * ℓ u := calc
    _ = a (ρ • w) u := congrArg (fun y => a y u) hfix.symm
    _ = _ := by simp only [map_smul, smul_apply, smul_eq_mul, hval]
  have hquadratic : α * ‖u‖ ^ 2 ≤ ‖ℓ‖ * ‖u‖ := calc
    _ ≤ a u u := ha u
    _ = ρ * ℓ u := hdiag
    _ ≤ ρ * (‖ℓ‖ * ‖u‖) := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (ℓ.le_opNorm u)) hρ
    _ ≤ 1 * (‖ℓ‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_right hρ₁ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := one_mul _
  have hub : ‖u‖ ≤ ‖ℓ‖ / α := by
    by_cases hz : u = 0
    · simp [hz, div_nonneg (norm_nonneg _) hα.le]
    · apply (le_div_iff₀ hα).2
      apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
      convert hquadratic using 1
      ring
  have hwb : ‖w‖ ≤ R := by
    by_contra! hw
    have huR : ‖u‖ = R := by
      rw [← hfix, norm_smul, Real.norm_of_nonneg hρ]
      change R / max R ‖w‖ * ‖w‖ = R
      rw [max_eq_right hw.le, div_mul_cancel₀ _ (hR.trans hw).ne']
    dsimp [R] at huR
    linarith
  have hwu : w = u := by
    have h := hfix
    change (R / max R ‖w‖) • w = u at h
    rwa [max_eq_left hwb, div_self hR.ne', one_smul] at h
  refine ⟨u, fun v => ?_, hub⟩
  have hv := hS (ℓ - N u) v
  change a w v = (ℓ - N u) v at hv
  rw [hwu, sub_apply] at hv
  exact (eq_sub_iff_add_eq.mp hv)

end SesqForm


end CompactEquation
