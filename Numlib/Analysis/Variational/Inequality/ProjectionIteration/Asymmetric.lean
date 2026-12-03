/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.SplitResidual

/-!
# Asymmetric projection steps

An invertible linear change of coordinates transforms an asymmetric
projection step into a forward–backward step on the image feasible set.
-/

open ConvexAnalysis Metric Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {F : E → E} {D : E →L[ℝ] E} {x w : E}

/-- An asymmetric projection trajectory solves a VI with the current
field value and the linearized displacement at each step. -/
def IsAsymmetricProjectionIteration (K : Set E) (F : E → E) (D : E →L[ℝ] E)
    (u : ℕ → E) : Prop :=
  u 0 ∈ K ∧ ∀ k,
    IsVariationalInequalitySolution (fun z ↦ F (u k) + D (z - u k)) 0 0 K (u (k + 1))

variable [CompleteSpace E]

/-- The transformed field in coordinates given by an invertible continuous
linear map. The adjoint inverse preserves the VI pairing. -/
noncomputable def linearChangeVIField (T : E ≃L[ℝ] E) (F : E → E) (z : E) : E :=
  (T.symm : E →L[ℝ] E).adjoint (F (T.symm z))

/-- The transformed operator with the identity part removed. If the
coordinate map factors the quadratic form of the original operator,
this operator is skew-symmetric. -/
noncomputable def normalizedSkewPart (T : E ≃L[ℝ] E) (D : E →L[ℝ] E) : E →L[ℝ] E :=
  ((T.symm : E →L[ℝ] E).adjoint.comp (D.comp (T.symm : E →L[ℝ] E))) -
    ContinuousLinearMap.id ℝ E

/-- The linear change of coordinates carries solutions to the transformed VI
on the image set and gives all its solutions. -/
theorem isVariationalInequalitySolution_linearChange_iff (T : E ≃L[ℝ] E) :
    IsVariationalInequalitySolution (linearChangeVIField T F) 0 0 (T '' K) (T x) ↔
      IsVariationalInequalitySolution F 0 0 K x := by
  simp only [isVariationalInequalitySolution_zero_zero_iff]
  have hinner (z : E) :
      inner ℝ (linearChangeVIField T F (T x)) (T z - T x) = inner ℝ (F x) (z - x) := by
    rw [linearChangeVIField, ContinuousLinearMap.adjoint_inner_left]
    simp only [ContinuousLinearEquiv.coe_coe, map_sub, T.symm_apply_apply]
  constructor
  · rintro ⟨⟨y, hy, he⟩, h⟩
    refine ⟨T.injective he ▸ hy, fun z hz ↦ ?_⟩
    rw [← hinner z]
    exact h (T z) (mem_image_of_mem T hz)
  · rintro ⟨hx, h⟩
    refine ⟨mem_image_of_mem T hx, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [hinner]
    exact h z hz

/-- Factoring the quadratic form of the original metric makes the transformed
nonidentity part have zero quadratic form. -/
theorem inner_normalizedSkewPart_self_eq_zero (T : E ≃L[ℝ] E)
    (hmetric : ∀ z, inner ℝ (D z) z = ‖T z‖ ^ 2) (z : E) :
    inner ℝ (normalizedSkewPart T D z) z = 0 := by
  change inner ℝ ((T.symm : E →L[ℝ] E).adjoint (D (T.symm z)) - z) z = _
  rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearEquiv.coe_coe, hmetric, T.apply_symm_apply,
    real_inner_self_eq_norm_sq, sub_self]

/-- The asymmetric projection step is a unit-step forward–backward resolvent
in the transformed coordinates. -/
theorem asymmetricProjectionStep_iff_resolventRel (T : E ≃L[ℝ] E) :
    let C := normalizedSkewPart T D
    let H := fun z ↦ linearChangeVIField T F z - C z
    (T x - H (T x), T w) ∈ resolventRel (normalFieldRel (T '' K) (fun z ↦ C z)) 1 ↔
      IsVariationalInequalitySolution (fun z ↦ F x + D (z - x)) 0 0 K w := by
  dsimp only
  rw [mem_resolventRel_normalFieldRel_iff one_pos]
  refine Iff.trans ?_ (isVariationalInequalitySolution_linearChange_iff T)
  have he : (fun z : E ↦ z - (T x -
      (linearChangeVIField T F (T x) - normalizedSkewPart T D (T x))) +
        (1 : ℝ) • normalizedSkewPart T D z) =
      linearChangeVIField T (fun z ↦ F x + D (z - x)) := by
    funext z
    simp only [linearChangeVIField, normalizedSkewPart, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
      T.symm_apply_apply, map_sub, map_add, one_smul]
    abel
  rw [he]

/-- The natural residual at the starting point is bounded by the displacement
in an asymmetric projection step. -/
theorem norm_naturalMap_le_asymmetric_step (hcl : IsClosed K) (hK : Convex ℝ K)
    (hw : IsVariationalInequalitySolution (fun z ↦ F x + D (z - x)) 0 0 K w) :
    ‖variationalInequalityNaturalMap K F x‖ ≤
      (1 + ‖ContinuousLinearMap.id ℝ E - D‖) * dist x w := by
  obtain ⟨hwK, hVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hw
  have hne : K.Nonempty := ⟨w, hwK⟩
  let p := bestApprox K (x - F x)
  let v := w - (F x + D (w - x))
  have hp : bestApprox K v = w := by
    apply (bestApprox_eq_iff hne hcl hK).mpr
    refine ⟨hwK, fun z hz ↦ ?_⟩
    rw [show v - w = -(F x + D (w - x)) by dsimp only [v]; abel, inner_neg_left, neg_nonpos]
    exact hVI z hz
  have hh := norm_bestApprox_sub_bestApprox_le hne hcl hK v (x - F x)
  have he : v - (x - F x) = (ContinuousLinearMap.id ℝ E - D) (w - x) := by
    simp only [v, sub_apply, ContinuousLinearMap.id_apply]
    abel
  rw [hp, he] at hh
  change ‖x - p‖ ≤ _
  rw [dist_eq_norm]
  have hn := hh.trans ((ContinuousLinearMap.id ℝ E - D).le_opNorm (w - x))
  rw [norm_sub_rev w x] at hn
  linarith only [hn, norm_sub_le_norm_sub_add_norm_sub x w p]
