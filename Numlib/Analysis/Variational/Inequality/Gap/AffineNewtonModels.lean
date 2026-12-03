/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.AffineNewtonModels
import Numlib.Analysis.Variational.Inequality.Gap.GradientNewton

/-!
# Affine constraints and the scaled natural residual Newton models
-/

open Constrained ContinuousLinearMap Set

namespace DGap

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {g : κ → E → ℝ} {F : E → E} {a : ℝ} {x : E} {r : κ → E} {b : κ → ℝ}

local notation "I" => ContinuousLinearMap.id ℝ E

/-- The Newton models of the natural residual with a positive scalar weight
in the projected input. -/
noncomputable def naturalNewtonModels (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (F : E → E) (a : ℝ) (x : E) :
    Set (E →L[ℝ] E) :=
  (fun A => I - A.comp (I - a⁻¹ • fderiv ℝ F x)) '' projectionNewtonOperators hg hcv
    (projectedInput F a x)

/-- At a VI solution, positive scaling of the normal residual preserves every
independent support that carries a projection multiplier. -/
theorem supportedProjectionBlocks_projectedInput_eq
    (hcl : IsClosed (inequalityFeasible g)) (hconv : Convex ℝ (inequalityFeasible g))
    (ha : 0 < a) (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x) :
    supportedProjectionBlocks g (projectedInput F a x) =
      supportedProjectionBlocks g (projectedInput F 1 x) := by
  let K := inequalityFeasible g
  have hne : K.Nonempty := ⟨x, hx.1⟩
  have hp {c : ℝ} (hc : 0 < c) : bestApprox K (projectedInput F c x) = x := by
    have hI := isSymmetricCoercive_id (E := E)
    have hcI := RegularizedGap.isCoercive_smul hI.isCoercive hc
    have he := (RegularizedGap.maximizer_eq_self_iff hne hcl hconv hcI F x).mpr hx
    change point hne hcl hconv hI.isCoercive hc F x = x at he
    rwa [point_eq_bestApprox hne hcl hconv hc] at he
  have hS (c : ℝ) : projectedInput F c x - x = -(c⁻¹ • F x) := by simp [projectedInput]
  have transfer {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (J : Finset κ) :
      J ∈ supportedProjectionBlocks g (projectedInput F c x) →
      J ∈ supportedProjectionBlocks g (projectedInput F d x) := by
    rintro ⟨hI, l, hl⟩
    change LinearIndependent ℝ
      (fun j : J => gradient (g j) (bestApprox K (projectedInput F c x))) at hI
    refine ⟨?_, (c * d⁻¹) • l, ?_⟩
    · change LinearIndependent ℝ (fun j : J => gradient (g j) (bestApprox K (projectedInput F d x)))
      rwa [hp hd, ← hp hc]
    · have ha' := hl.1
      change (J : Set κ) ⊆ activeSet g (bestApprox K (projectedInput F c x)) at ha'
      change (J : Set κ) ⊆ activeSet g (bestApprox K (projectedInput F d x)) ∧ _
      rw [hp hd]
      refine ⟨by rwa [hp hc] at ha', fun j => ?_, ?_⟩
      · exact mul_nonneg (mul_nonneg hc.le (inv_nonneg.mpr hd.le)) (hl.2.1 j)
      · have ht := hl.2.2
        change supportedGradientMap g J (bestApprox K (projectedInput F c x)) l =
          projectedInput F c x - bestApprox K (projectedInput F c x) at ht
        rw [hp hc, hS] at ht
        rw [map_smul, ht, hS, smul_neg, smul_smul]
        have he : (c * d⁻¹) * c⁻¹ = d⁻¹ := by field_simp
        rw [he]
  ext J
  exact ⟨transfer ha one_pos J, transfer one_pos ha J⟩

/-- For affinely constrained variational inequalities, the projection models at any
positively scaled projection input at a solution have the same row-kernel formula. -/
theorem projectionNewtonOperators_affine_projectedInput_eq
    (hcl : IsClosed (inequalityFeasible (affineInequalities r b)))
    (hconv : Convex ℝ (inequalityFeasible (affineInequalities r b))) (ha : 0 < a)
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible (affineInequalities r b)) x) :
    projectionNewtonOperators (affineInequalities_contDiff r b) (affineInequalities_convexOn r b)
        (projectedInput F a x) =
      {A | ∃ J ∈ supportedProjectionBlocks (affineInequalities r b) (projectedInput F 1 x),
        A = (affineBlockKernel r J).starProjection} := by
  rw [projectionNewtonOperators_affine_eq_orthogonal,
    supportedProjectionBlocks_projectedInput_eq hcl hconv ha hx]

/-- Nonsingularity of each compressed Jacobian implies injectivity of each
scaled natural residual Newton model. -/
theorem naturalNewtonModels_injective_of_affineBlock
    (hcl : IsClosed (inequalityFeasible (affineInequalities r b)))
    (hconv : Convex ℝ (inequalityFeasible (affineInequalities r b))) (ha : 0 < a)
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible (affineInequalities r b)) x)
    (hn : ∀ J ∈ supportedProjectionBlocks (affineInequalities r b) (projectedInput F 1 x),
      ∀ v ∈ affineBlockKernel r J, (affineBlockKernel r J).starProjection (fderiv ℝ F x v) = 0 →
        v = 0)
    {H : E →L[ℝ] E} (hH : H ∈ naturalNewtonModels (affineInequalities_contDiff r b)
      (affineInequalities_convexOn r b) F a x) : Function.Injective H := by
  obtain ⟨A, hA, rfl⟩ := hH
  rw [projectionNewtonOperators_affine_projectedInput_eq hcl hconv ha hx] at hA
  obtain ⟨J, hJ, rfl⟩ := hA
  let L := affineBlockKernel r J
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have he : v = L.starProjection (v - a⁻¹ • fderiv ℝ F x v) := sub_eq_zero.mp hv
  have hm : v ∈ L := he.symm ▸ Submodule.starProjection_apply_mem L _
  rw [map_sub, map_smul, L.starProjection_eq_self_iff.mpr hm] at he
  have hzero : a⁻¹ • L.starProjection (fderiv ℝ F x v) = 0 := sub_eq_self.mp he.symm
  exact hn J hJ v hm ((smul_eq_zero.mp hzero).resolve_left (inv_ne_zero ha.ne'))

end DGap
