/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Connectedness
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.ImplicitLagrangianScalar
import Numlib.Analysis.Variational.Inequality.Gap.DGapResidual

/-!
# The implicit Lagrangian merit function of an NCP
-/

open Set

namespace Complementarity.ImplicitLagrangian

variable {ι : Type*} [Fintype ι]
  {a b c : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}

local notation "E" => EuclideanSpace ℝ ι

private theorem nonempty_orthant : (nonnegOrthant ι).Nonempty :=
  ⟨0, (nonnegOrthantCone ι).zero_mem⟩

private theorem closed_orthant : IsClosed (nonnegOrthant ι) := by
  have he : nonnegOrthant ι = ⋂ i : ι, {y : E | 0 ≤ y i} := by
    ext y
    simp [mem_nonnegOrthant_iff]
  rw [he]
  exact isClosed_iInter fun i => isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

private theorem convex_orthant : Convex ℝ (nonnegOrthant ι) :=
  (nonnegOrthantCone ι : ConvexCone ℝ E).convex

/-- The vector of primal partial derivatives of the scalar implicit Lagrangian. -/
noncomputable def primalGradient (a b : ℝ) (F : E → E) (x : E) : E :=
  WithLp.toLp 2 (fun i => partialPrimal a b (x i) (F x i))

/-- The vector of dual partial derivatives of the scalar implicit Lagrangian. -/
noncomputable def dualGradient (a b : ℝ) (F : E → E) (x : E) : E :=
  WithLp.toLp 2 (fun i => partialDual a b (x i) (F x i))

omit [Fintype ι] in
/-- Each coordinate of the primal derivative vector is a scalar primal partial. -/
@[simp] theorem primalGradient_apply (a b : ℝ) (F : E → E) (x : E) (i : ι) :
    primalGradient a b F x i = partialPrimal a b (x i) (F x i) := rfl

omit [Fintype ι] in
/-- Each coordinate of the dual derivative vector is a scalar dual partial. -/
@[simp] theorem dualGradient_apply (a b : ℝ) (F : E → E) (x : E) (i : ι) :
    dualGradient a b F x i = partialDual a b (x i) (F x i) := rfl

/-- The NCP merit function is the usual-metric D-gap on the nonnegative orthant. -/
noncomputable def merit (a b : ℝ) (F : E → E) (x : E) : ℝ :=
  DGap.value (nonnegOrthant ι) LinearMap.id F a b x

private theorem sub_point_apply (hc : 0 < c) (i : ι) :
    (x - DGap.point nonempty_orthant closed_orthant convex_orthant
      DGap.isSymmetricCoercive_id.isCoercive hc F x) i = scaledResidual c (x i) (F x i) := by
  rw [DGap.point_eq_bestApprox nonempty_orthant closed_orthant convex_orthant hc,
    bestApprox_nonnegOrthant]
  change x i - max 0 (x i - c⁻¹ * F x i) = scaledResidual c (x i) (F x i)
  rw [scaledResidual, div_eq_inv_mul]
  rcases le_total (x i) (c⁻¹ * F x i) with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), sub_zero, min_eq_left h]
  · rw [max_eq_right (sub_nonneg.mpr h), min_eq_right h, sub_sub_cancel]

private theorem regularizedValue_eq_sum (hc : 0 < c) (F : E → E) (x : E) :
    RegularizedGap.value (nonnegOrthant ι) (c • LinearMap.id) F x =
      ∑ i, regularizedScalar c (x i) (F x i) := by
  let y := DGap.point nonempty_orthant closed_orthant convex_orthant
    DGap.isSymmetricCoercive_id.isCoercive hc F x
  rw [RegularizedGap.value_eq_objective_maximizer nonempty_orthant closed_orthant convex_orthant
    (RegularizedGap.isCoercive_smul DGap.isSymmetricCoercive_id.isCoercive hc)
    (RegularizedGap.isSymmetric_smul DGap.isSymmetricCoercive_id.isSymmetric c)]
  change RegularizedGap.objective (c • LinearMap.id) F x y = _
  unfold RegularizedGap.objective
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [LinearMap.smul_apply, LinearMap.id_apply, PiLp.smul_apply, smul_eq_mul,
    Real.inner_apply]
  change (F x i) * (x - y) i - (1 / 2 : ℝ) * (c * (x - y) i * (x - y) i) =
    regularizedScalar c (x i) (F x i)
  rw [show (x - y) i = scaledResidual c (x i) (F x i) from sub_point_apply hc i,
    regularizedScalar_eq_residual hc]
  ring

/-- The NCP merit is the sum of the scalar implicit Lagrangian values. -/
theorem merit_eq_sum_scalar (ha : 0 < a) (hab : a < b) (F : E → E) (x : E) :
    merit a b F x = ∑ i, scalar a b (x i, F x i) := by
  rw [merit, DGap.value, regularizedValue_eq_sum ha F x,
    regularizedValue_eq_sum (ha.trans hab) F x, ← Finset.sum_sub_distrib]
  rfl

/-- The zeros of the orthant D-gap are exactly the NCP solutions. -/
theorem merit_eq_zero_iff_isSolution (ha : 0 < a) (hab : a < b) :
    merit a b F x = 0 ↔ IsNonlinearSolution F x := by
  rw [merit, DGap.value_eq_zero_iff nonempty_orthant closed_orthant convex_orthant
      DGap.isSymmetricCoercive_id.isCoercive DGap.isSymmetricCoercive_id.isSymmetric ha hab,
    isVariationalInequalitySolution_iff_isNonlinearSolution]

/-- The usual D-gap gradient on the orthant can be computed from the two scalar partials. -/
theorem hasGradientAt_merit (ha : 0 < a) (hab : a < b) {D : E →L[ℝ] E}
    (hF : HasFDerivAt F D x) :
    HasGradientAt (merit a b F) (primalGradient a b F x + D.adjoint (dualGradient a b F x)) x := by
  have hb := ha.trans hab
  let yₐ := DGap.point nonempty_orthant closed_orthant convex_orthant
    DGap.isSymmetricCoercive_id.isCoercive ha F x
  let yᵦ := DGap.point nonempty_orthant closed_orthant convex_orthant
    DGap.isSymmetricCoercive_id.isCoercive hb F x
  have h := DGap.hasGradientAt_value nonempty_orthant closed_orthant convex_orthant
    DGap.isSymmetricCoercive_id.isCoercive DGap.isSymmetricCoercive_id.isSymmetric ha hb hF
  have hₐ (i : ι) : x i - yₐ i = scaledResidual a (x i) (F x i) := sub_point_apply ha i
  have hᵦ (i : ι) : x i - yᵦ i = scaledResidual b (x i) (F x i) := sub_point_apply hb i
  have hDual : dualGradient a b F x = yᵦ - yₐ := by
    ext i
    change scaledResidual a (x i) (F x i) - scaledResidual b (x i) (F x i) = yᵦ i - yₐ i
    rw [← hₐ i, ← hᵦ i]
    ring
  have hPrimal : primalGradient a b F x = a • (yₐ - x) - b • (yᵦ - x) := by
    ext i
    change b * scaledResidual b (x i) (F x i) - a * scaledResidual a (x i) (F x i) =
      a * (yₐ i - x i) - b * (yᵦ i - x i)
    rw [← hₐ i, ← hᵦ i]
    ring
  rw [hDual, hPrimal]
  change HasGradientAt (merit a b F)
    (a • (yₐ - x) - b • (yᵦ - x) + D.adjoint (yᵦ - yₐ)) x
  rw [add_comm, ← add_sub_assoc]
  exact h

/-- At a stationary point, the primal and dual first-order pairings sum to zero. -/
theorem stationarity_pairing_eq_zero (ha : 0 < a) (hab : a < b)
    (hF : DifferentiableAt ℝ F x) (hx : gradient (merit a b F) x = 0) (y : E) :
    inner ℝ (primalGradient a b F x) y +
      inner ℝ (dualGradient a b F x) (fderiv ℝ F x y) = 0 := by
  have hg := (hasGradientAt_merit ha hab hF.hasFDerivAt).gradient
  rw [hx] at hg
  have h := congrArg (fun z : E => inner ℝ z y) hg.symm
  rwa [inner_add_left, ContinuousLinearMap.adjoint_inner_left, inner_zero_left] at h

/-- The NCP solution condition at a stationary point is equivalent to vanishing
of all the dual partial derivatives. -/
theorem isSolution_iff_dualGradient_eq_zero (ha : 0 < a) (hab : a < b)
    (hF : DifferentiableAt ℝ F x) (hx : gradient (merit a b F) x = 0) :
    IsNonlinearSolution F x ↔ dualGradient a b F x = 0 := by
  rw [isNonlinearSolution_iff]
  constructor
  · intro h
    ext i
    have hz := (isComplementarityFunction_scalar ha hab _ _).mpr (h i)
    exact (scalar_eq_zero_iff_partials_eq_zero ha hab |>.mp hz).2
  · intro h i
    have hg := (hasGradientAt_merit ha hab hF.hasFDerivAt).gradient
    rw [hx, h, map_zero, add_zero] at hg
    have hPrimal := congrArg (fun y : E => y i) hg.symm
    have hDual := congrArg (fun y : E => y i) h
    exact (isComplementarityFunction_scalar ha hab _ _).mp
      ((scalar_eq_zero_iff_partials_eq_zero ha hab).mpr ⟨hPrimal, hDual⟩)

end Complementarity.ImplicitLagrangian
