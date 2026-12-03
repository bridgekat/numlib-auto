/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.Weighted
import Numlib.Analysis.Variational.Inequality.Merit

/-!
# Quadratic-regularized VI gap

The symmetric coercive operator includes the scalar regularization factor.
The loaded coercive projector supplies the unique maximizing point.
-/

open Set

namespace RegularizedGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K U : Set E} {A : E →ₗ[ℝ] E} {F : E → E}

/-- The quadratic-regularized maximand at a test point and a feasible point. -/
noncomputable def objective (A : E →ₗ[ℝ] E) (F : E → E) (x y : E) : ℝ :=
  inner ℝ (F x) (x - y) - (1 / 2 : ℝ) * inner ℝ (A (x - y)) (x - y)

/-- The regularized gap is the supremum of its objective over the feasible set. -/
noncomputable def value (K : Set E) (A : E →ₗ[ℝ] E) (F : E → E) (x : E) : ℝ :=
  sSup (objective A F x '' K)

/-- Positive multiples of coercive operators are coercive. -/
theorem isCoercive_smul (hA : A.IsCoercive) {c : ℝ} (hc : 0 < c) :
    (c • A : E →ₗ[ℝ] E).IsCoercive := by
  obtain ⟨a, ha, hbound⟩ := hA
  refine ⟨c * a, mul_pos hc ha, fun x => ?_⟩
  change c * a * ‖x‖ ^ 2 ≤ inner ℝ (c • A x) x
  rw [real_inner_smul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound x) hc.le

/-- Real scalar multiplication preserves symmetry. -/
theorem isSymmetric_smul (hA : A.IsSymmetric) (c : ℝ) :
    (c • A : E →ₗ[ℝ] E).IsSymmetric := by
  intro x y
  change inner ℝ (c • A x) y = inner ℝ x (c • A y)
  rw [real_inner_smul_left, real_inner_smul_right, hA]

variable [FiniteDimensional ℝ E]

/-- A coercive endomorphism in finite dimensions has a linear inverse. -/
noncomputable def linearEquivOfCoercive (A : E →ₗ[ℝ] E) (hA : A.IsCoercive) : E ≃ₗ[ℝ] E :=
  LinearEquiv.ofBijective A ⟨hA.injective, LinearMap.injective_iff_surjective.mp hA.injective⟩

/-- The weighted projection uses a linear load equal to the field at the input. -/
noncomputable def weightedProjection (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hA : A.IsCoercive) (z : E) : E :=
  AffineVI.coerciveProjection hne hcl hcv hA (A z)

/-- The maximizing point of the gap is a loaded coercive projection. -/
noncomputable def maximizer (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hA : A.IsCoercive) (F : E → E) (x : E) : E :=
  weightedProjectionStep hne hcl hcv hA F x

/-- The gap maximizer satisfies the variational inequality in the maximizing variable. -/
theorem maximizer_spec (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hA : A.IsCoercive) (F : E → E) (x : E) :
    let y := maximizer hne hcl hcv hA F x
    y ∈ K ∧ ∀ z ∈ K, 0 ≤ inner ℝ (F x + A (y - x)) (z - y) := by
  let y := maximizer hne hcl hcv hA F x
  have h := AffineVI.coerciveProjection_spec hne hcl hcv hA (A x - F x)
  refine ⟨h.1, fun z hz => ?_⟩
  have hle := h.2 z hz
  change inner ℝ (A x - F x) (z - y) ≤ inner ℝ (A y) (z - y) + 0 - 0 at hle
  rw [inner_sub_left, add_zero, sub_zero] at hle
  rw [map_sub, inner_add_left, inner_sub_left]
  linarith only [hle]

omit [FiniteDimensional ℝ E] in
/-- Separates the base point and the loaded quadratic terms of the maximand. -/
theorem objective_decomp (hS : A.IsSymmetric) (F : E → E) (x y : E) :
    objective A F x y =
      (inner ℝ (F x) x - (1 / 2 : ℝ) * inner ℝ (A x) x) +
        (inner ℝ (A x - F x) y - (1 / 2 : ℝ) * inner ℝ (A y) y) := by
  have h := (hS y x).trans (real_inner_comm (A x) y)
  simp only [objective, map_sub, inner_sub_left, inner_sub_right]
  linarith only [h]

/-- On the feasible set the loaded projection is the unique maximizer of the objective. -/
theorem eq_maximizer_iff_isMaxOn (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hA : A.IsCoercive) (hS : A.IsSymmetric) (F : E → E) (x : E) {y : E} (hy : y ∈ K) :
    maximizer hne hcl hcv hA F x = y ↔ IsMaxOn (objective A F x) K y := by
  rw [maximizer, weightedProjectionStep,
    AffineVI.coerciveProjection_eq_iff_isMinOn hne hcl hcv hA hS _ hy,
    isMinOn_iff, isMaxOn_iff]
  constructor <;> intro h z hz <;> have hh := h z hz <;>
    simp only [objective_decomp hS] at * <;> linarith only [hh]

/-- The gap value is attained at its selected maximizing point. -/
theorem value_eq_objective_maximizer (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (hA : A.IsCoercive) (hS : A.IsSymmetric) (F : E → E) (x : E) :
    value K A F x = objective A F x (maximizer hne hcl hcv hA F x) := by
  let y := maximizer hne hcl hcv hA F x
  have hy : y ∈ K := (maximizer_spec hne hcl hcv hA F x).1
  have hm := (eq_maximizer_iff_isMaxOn hne hcl hcv hA hS F x hy).mp rfl
  have hg : IsGreatest (objective A F x '' K) (objective A F x y) := by
    refine ⟨mem_image_of_mem _ hy, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (isMaxOn_iff.mp hm) z hz
  exact hg.csSup_eq

/-- A feasible objective value is bounded by the gap value. -/
theorem objective_le_value (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hA : A.IsCoercive) (hS : A.IsSymmetric) (F : E → E) (x : E) {y : E} (hy : y ∈ K) :
    objective A F x y ≤ value K A F x := by
  rw [value_eq_objective_maximizer hne hcl hcv hA hS]
  have hm := (eq_maximizer_iff_isMaxOn hne hcl hcv hA hS F x
    (maximizer_spec hne hcl hcv hA F x).1).mp rfl
  exact (isMaxOn_iff.mp hm) y hy

/-- The maximizer for the operator $cA$ is the weighted projection in the $A$ metric
of the scaled inverse-metric step. -/
theorem maximizer_eq_weightedProjection_smul (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (hA : A.IsCoercive) {c : ℝ} (hc : 0 < c) (F : E → E) (x : E) :
    maximizer hne hcl hcv (isCoercive_smul hA hc) F x =
      weightedProjection hne hcl hcv hA (x - c⁻¹ • (linearEquivOfCoercive A hA).symm (F x)) := by
  let e := linearEquivOfCoercive A hA
  let z := x - c⁻¹ • e.symm (F x)
  let y := maximizer hne hcl hcv (isCoercive_smul hA hc) F x
  have he : A (e.symm (F x)) = F x := e.apply_symm_apply _
  have hz : A z = A x - c⁻¹ • F x := by dsimp only [z]; rw [map_sub, map_smul, he]
  have hy := maximizer_spec hne hcl hcv (isCoercive_smul hA hc) F x
  have hv : IsVariationalInequalitySolution A 0 (A z) K y := by
    refine ⟨hy.1, fun w hw => ?_⟩
    have hh := hy.2 w hw
    change 0 ≤ inner ℝ (F x + c • A (y - x)) (w - y) at hh
    rw [inner_add_left, map_sub, real_inner_smul_left, inner_sub_left] at hh
    change inner ℝ (A z) (w - y) ≤ inner ℝ (A y) (w - y) + 0 - 0
    rw [hz, inner_sub_left, real_inner_smul_left, add_zero, sub_zero]
    have hb := mul_nonneg (inv_nonneg.mpr hc.le) hh
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hb
    linarith only [hb]
  obtain ⟨m, hm, h⟩ := hA
  exact IsVariationalInequalitySolution.unique hm h.isStronglyMonotoneWith hv
    (AffineVI.coerciveProjection_spec hne hcl hcv ⟨m, hm, h⟩ (A z))

/-- Continuity of the field on a domain gives continuity of the maximizing point there. -/
theorem continuousOn_maximizer (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hA : A.IsCoercive) (hF : ContinuousOn F U) :
    ContinuousOn (maximizer hne hcl hcv hA F) U := by
  obtain ⟨_, hL⟩ := AffineVI.exists_lipschitzWith_coerciveProjection hne hcl hcv hA
  exact hL.continuous.comp_continuousOn (A.continuous_of_finiteDimensional.continuousOn.sub hF)

/-- Continuity of the field on a domain gives continuity of the gap there. -/
theorem continuousOn_value (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hA : A.IsCoercive) (hS : A.IsSymmetric) (hF : ContinuousOn F U) :
    ContinuousOn (value K A F) U := by
  let y := maximizer hne hcl hcv hA F
  have hsub : ContinuousOn (fun x => x - y x) U :=
    continuousOn_id.sub (continuousOn_maximizer hne hcl hcv hA hF)
  have hquad : ContinuousOn (fun x => inner ℝ (A (x - y x)) (x - y x)) U :=
    (A.continuous_of_finiteDimensional.comp_continuousOn hsub).inner hsub
  have hc : ContinuousOn (fun x => objective A F x (y x)) U :=
    (hF.inner hsub).sub (continuousOn_const.mul hquad)
  exact hc.congr (fun x _ => value_eq_objective_maximizer hne hcl hcv hA hS F x)

/-- The gap is nonnegative at every feasible point. -/
theorem value_nonneg (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hA : A.IsCoercive) (hS : A.IsSymmetric) (F : E → E) {x : E} (hx : x ∈ K) :
    0 ≤ value K A F x := by
  simpa only [objective, sub_self, inner_zero_right, mul_zero] using
    objective_le_value hne hcl hcv hA hS F x hx

/-- A fixed point of the gap maximizer is exactly a solution of the original VI. -/
theorem maximizer_eq_self_iff (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hA : A.IsCoercive) (F : E → E) (x : E) :
    maximizer hne hcl hcv hA F x = x ↔ IsVariationalInequalitySolution F 0 0 K x :=
  isVariationalInequalitySolution_iff_weightedProjectionStep_eq_self hne hcl hcv hA |>.symm

/-- The feasible zeros of the regularized gap are precisely the VI solutions. -/
theorem value_eq_zero_iff (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hA : A.IsCoercive) (hS : A.IsSymmetric) (F : E → E) (x : E) :
    (x ∈ K ∧ value K A F x = 0) ↔ IsVariationalInequalitySolution F 0 0 K x := by
  let y := maximizer hne hcl hcv hA F x
  have hvalue : value K A F x = objective A F x y :=
    value_eq_objective_maximizer hne hcl hcv hA hS F x
  constructor
  · rintro ⟨hx, hv⟩
    have hb := (maximizer_spec hne hcl hcv hA F x).2 x hx
    change 0 ≤ inner ℝ (F x + A (y - x)) (x - y) at hb
    rw [inner_add_left, ← neg_sub x y, map_neg, inner_neg_left] at hb
    have hv' : inner ℝ (F x) (x - y) - (1 / 2 : ℝ) * inner ℝ (A (x - y)) (x - y) = 0 :=
      hvalue.symm.trans hv
    apply (maximizer_eq_self_iff hne hcl hcv hA F x).mp
    change y = x
    by_contra hne'
    have hp : 0 < inner ℝ (A (x - y)) (x - y) :=
      hA.inner_self_pos (sub_ne_zero.mpr (Ne.symm hne'))
    linarith only [hb, hv', hp]
  · intro h
    have hy : y = x := (maximizer_eq_self_iff hne hcl hcv hA F x).mpr h
    exact ⟨(isVariationalInequalitySolution_zero_zero_iff.mp h).1, by
      rw [hvalue, hy]
      simp [objective]⟩

end RegularizedGap
