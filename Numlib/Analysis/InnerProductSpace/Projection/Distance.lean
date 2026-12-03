/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Extremum.MoreauGradient
import Numlib.Analysis.Convex.Extremum.Projection
import Numlib.Analysis.InnerProductSpace.Projection.Convex

/-!
# Differentiability of squared distance to a convex set

Half the squared distance to a nonempty closed convex set is the Moreau envelope of its
indicator. It is continuously differentiable, with gradient $x-P_K(x)$.
-/

open ConvexAnalysis
open InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V} (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K)
include hne hcl hK

/-- Half the squared distance to a nonempty closed convex set has gradient equal to the
displacement from the metric projection. -/
theorem hasGradientAt_half_sq_norm_sub_bestApprox (x : V) :
    HasGradientAt (fun y => ‖y - bestApprox K y‖ ^ 2 / 2) (x - bestApprox K x) x := by
  have hfun : (fun y => (infConv (indicatorFn K) (quadFn (innerₗ V)) y).toReal) =
      fun y => ‖y - bestApprox K y‖ ^ 2 / 2 := by
    funext y
    have hp := (isBestApprox_iff_prox_eq hK hcl hne).1
      (isBestApprox_bestApprox_of_isClosed hne hcl hK y)
    rw [infConv_quadFn_eq_moreauObj_prox (closedProperConvexFn_indicatorFn hK hcl hne), hp,
      indicatorFn_of_mem (bestApprox_mem hne hcl hK y), zero_add, quadFn_innerL, EReal.toReal_coe]
  have hp := (isBestApprox_iff_prox_eq hK hcl hne).1
    (isBestApprox_bestApprox_of_isClosed hne hcl hK x)
  rw [← hfun, hasGradientAt_iff_hasFDerivAt,
    ← hp, ← prox_convexConj_eq (closedProperConvexFn_indicatorFn hK hcl hne)]
  exact (hasGradientAtFn_infConv_quadFn
    (closedProperConvexFn_indicatorFn hK hcl hne) x).hasFDerivAt_toReal

/-- Half the squared distance to a nonempty closed convex set is continuously differentiable. -/
theorem contDiff_one_half_sq_norm_sub_bestApprox :
    ContDiff ℝ 1 (fun y => ‖y - bestApprox K y‖ ^ 2 / 2) := by
  let D (x : V) := toDual ℝ V (x - bestApprox K x)
  have hd x : HasFDerivAt (fun y => ‖y - bestApprox K y‖ ^ 2 / 2) (D x) x :=
    (hasGradientAt_half_sq_norm_sub_bestApprox hne hcl hK x).hasFDerivAt
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (hd x).differentiableAt, ?_⟩
  have hD : fderiv ℝ (fun y => ‖y - bestApprox K y‖ ^ 2 / 2) = D :=
    funext fun x => (hd x).fderiv
  rw [hD]
  exact (toDual ℝ V).continuous.comp
    (continuous_id.sub (lipschitzWith_bestApprox hne hcl hK).continuous)
