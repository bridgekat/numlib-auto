/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Mul
import Numlib.Analysis.InnerProductSpace.Projection.NewtonApproximation

/-!
# The model-existence issue with the printed CRCQ definition
-/

open Constrained Filter Set Topology

namespace FacchineiPang.Chapter10

private def squareConstraint : Fin 1 → ℝ → ℝ := fun _ t => t ^ 2

private theorem squareConstraint_smooth (j : Fin 1) : ContDiff ℝ 2 (squareConstraint j) :=
  contDiff_id.pow 2

private theorem squareConstraint_convex (j : Fin 1) : ConvexOn ℝ univ (squareConstraint j) :=
  Even.convexOn_pow (by decide : Even (2 : ℕ))

private theorem squareConstraint_feasible : inequalityFeasible squareConstraint = {0} := by
  ext t
  constructor
  · intro ht
    have h : t ^ 2 ≤ 0 := ht 0
    exact mem_singleton_iff.mpr ((sq_eq_zero_iff).mp (le_antisymm h (sq_nonneg _)))
  · rintro (rfl : t = 0)
    intro j
    simp [squareConstraint]

private theorem squareConstraint_projection (x : ℝ) :
    bestApprox (inequalityFeasible squareConstraint) x = 0 := by
  rw [squareConstraint_feasible]
  exact (bestApprox_eq_iff (singleton_nonempty 0) isClosed_singleton
    (convex_singleton 0)).mpr ⟨mem_singleton 0, by
      intro y hy
      rw [mem_singleton_iff.mp hy, sub_self, inner_zero_right]⟩

private theorem squareConstraint_gradient (j : Fin 1) (x : ℝ) :
    gradient (squareConstraint j) x = 2 * x := by
  rw [gradient_eq_deriv']
  change deriv (fun t : ℝ => t ^ 2) x = _
  rw [(hasDerivAt_pow 2 x).deriv]
  norm_num

private theorem squareConstraint_lipschitzWith_hessian (j : Fin 1) :
    LipschitzWith 0 (Optimization.hessianOperator (squareConstraint j)) := by
  have h (x : ℝ) :
      Optimization.hessianOperator (squareConstraint j) x =
        ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ) := by
    rw [Optimization.hessianOperator, funext (squareConstraint_gradient j)]
    have hh : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul 2
    exact hh.hasFDerivAt.fderiv
  rw [show Optimization.hessianOperator (squareConstraint j) =
    fun _ => ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ) from funext h]
  exact LipschitzWith.const (α := ℝ) _

private theorem squareConstraint_crcq (x : ℝ) :
    IsInequalityCRCQPoint squareConstraint
      (bestApprox (inequalityFeasible squareConstraint) x) := by
  rw [squareConstraint_projection]
  refine ⟨by rw [squareConstraint_feasible]; exact mem_singleton 0, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin (s := inequalityFeasible squareConstraint) (a := 0)]
    with q hq
  rw [squareConstraint_feasible, mem_singleton_iff] at hq
  subst q
  exact fun _ _ => rfl

private theorem squareConstraint_models_empty {x : ℝ} (hx : x ≠ 0) :
    projectionNewtonOperators squareConstraint_smooth squareConstraint_convex x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro A hA
  obtain ⟨J, l, _, hl, _⟩ := hA
  have h := hl.2.2
  rw [squareConstraint_projection, supportedGradientMap_apply, sub_zero] at h
  exact hx (by simpa [squareConstraint_gradient] using h.symm)

/-- For the feasible-neighborhood CRCQ definition in [facchinei2003finite],
the constraint $t^2 \leq 0$ satisfies CRCQ at the projection of every input.
The projector's Newton-model family in Proposition 10.4.2 is empty at every
nonzero input, since the sole constraint gradient is zero. -/
theorem projectionNewtonOperators_empty_under_source_crcq :
    ∃ (g : Fin 1 → ℝ → ℝ) (hg : ∀ j, ContDiff ℝ 2 (g j))
      (hcv : ∀ j, ConvexOn ℝ univ (g j)), ∀ x ≠ 0,
      IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x) ∧
        projectionNewtonOperators hg hcv x = ∅ :=
  ⟨squareConstraint, squareConstraint_smooth, squareConstraint_convex,
    fun x hx => ⟨squareConstraint_crcq x, squareConstraint_models_empty hx⟩⟩

/-- **Proposition 10.4.2** of [facchinei2003finite] can fail even at a base
input admitting a projection model and for a constraint with constant Hessian. -/
theorem projectionNewtonScheme_fails_under_source_crcq_with_constant_hessian :
    ∃ (g : Fin 1 → ℝ → ℝ) (hg : ∀ j, ContDiff ℝ 2 (g j))
      (hcv : ∀ j, ConvexOn ℝ univ (g j)),
      IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) 0) ∧
      (∀ j, LipschitzWith 0 (Optimization.hessianOperator (g j))) ∧
      (projectionNewtonOperators hg hcv 0).Nonempty ∧
      ¬ Newton.ApproximationAt (bestApprox (inequalityFeasible g))
        (fun y => (fun A : ℝ →L[ℝ] ℝ => (A : ℝ → ℝ)) '' projectionNewtonOperators hg hcv y) 0 := by
  have hM : HasProjectionMultiplier squareConstraint 0 := by
    refine ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, ?_⟩
    simp [squareConstraint_projection]
  refine ⟨squareConstraint, squareConstraint_smooth, squareConstraint_convex,
    squareConstraint_crcq 0, squareConstraint_lipschitzWith_hessian,
    projectionNewtonOperators_nonempty_of_hasProjectionMultiplier _ _ hM, ?_⟩
  rintro ⟨Δ, _, _, _, hh⟩
  have hn : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hd := (((hh.mono fun _ hy => hy.1).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)))
  obtain ⟨y, hy, hypos⟩ := hd.exists
  obtain ⟨_, A, hA, _⟩ := hy
  rw [squareConstraint_models_empty (ne_of_gt hypos)] at hA
  exact hA

end FacchineiPang.Chapter10
