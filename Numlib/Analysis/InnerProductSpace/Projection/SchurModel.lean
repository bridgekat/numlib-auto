/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Saddle.Differential
import Numlib.Analysis.InnerProductSpace.Coercive
import Numlib.Analysis.InnerProductSpace.MonotonicityDerivative
import Numlib.Analysis.InnerProductSpace.Projection.MultiplierStability
import Numlib.Optimization.Optimality.Approximate

/-!
# Schur-complement operators for the Newton models of a projector

The model indexed by an independent multiplier support is the upper-left block
of the inverse equality-constrained saddle matrix. Its primal block is the
identity plus a nonnegative combination of Hessians of convex constraints.
-/

open InnerProductSpace Set
open scoped BigOperators

namespace Constrained

section Schur

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]

private theorem isCoercive_schurComplement (G : E ≃ₗ[ℝ] E)
    (hG : G.toLinearMap.IsCoercive) (T : U →ₗ[ℝ] E) (hT : Function.Injective T) :
    (T.adjoint ∘ₗ G.symm.toLinearMap ∘ₗ T).IsCoercive := by
  apply (LinearMap.isCoercive_iff_forall_pos _).mpr
  intro u hu
  have hn : G.symm (T u) ≠ 0 := by
    intro he
    apply hu
    apply hT
    rw [map_zero, ← G.apply_symm_apply (T u), he, map_zero]
  change 0 < inner ℝ (T.adjoint (G.symm (T u))) u
  rw [T.adjoint_inner_left, real_inner_comm]
  have h := hG.inner_self_pos hn
  change 0 < inner ℝ (G (G.symm (T u))) (G.symm (T u)) at h
  rwa [G.apply_symm_apply] at h

/-- The Schur formula for the upper-left saddle inverse block with constraint
adjoint pair T and T*. The formula is G⁻¹ − G⁻¹ T (T* G⁻¹ T)⁻¹ T* G⁻¹. -/
noncomputable def schurProjectionOperator (G : E →ₗ[ℝ] E) (hG : G.IsCoercive)
    (T : U →ₗ[ℝ] E) (hT : Function.Injective T) : E →L[ℝ] E :=
  let e := LinearEquiv.ofInjectiveEndo G hG.injective
  let Q := T.adjoint ∘ₗ e.symm.toLinearMap ∘ₗ T
  let q := LinearEquiv.ofInjectiveEndo Q (isCoercive_schurComplement e hG T hT).injective
  (e.symm.toLinearMap -
    e.symm.toLinearMap ∘ₗ T ∘ₗ q.symm.toLinearMap ∘ₗ T.adjoint ∘ₗ
      e.symm.toLinearMap).toContinuousLinearMap

/-- The Schur operator gives the primal component of the saddle-system
solution with a specified primal right-hand side and zero constraint residual. -/
theorem schurProjectionOperator_exists_multiplier (G : E →ₗ[ℝ] E) (hG : G.IsCoercive)
    (T : U →ₗ[ℝ] E) (hT : Function.Injective T) (z : E) :
    let v := schurProjectionOperator G hG T hT z
    ∃ l : U, G v + T l = z ∧ T.adjoint v = 0 := by
  let e := LinearEquiv.ofInjectiveEndo G hG.injective
  let Q := T.adjoint ∘ₗ e.symm.toLinearMap ∘ₗ T
  let q := LinearEquiv.ofInjectiveEndo Q (isCoercive_schurComplement e hG T hT).injective
  let l := q.symm (T.adjoint (e.symm z))
  change ∃ l' : U, G (e.symm z - e.symm (T l)) + T l' = z ∧
    T.adjoint (e.symm z - e.symm (T l)) = 0
  have he (w : E) : G (e.symm w) = w := e.apply_symm_apply _
  have hq : T.adjoint (e.symm (T l)) = T.adjoint (e.symm z) := q.apply_symm_apply _
  exact ⟨l, by rw [map_sub, he, he, sub_add_cancel], by rw [map_sub, hq, sub_self]⟩

/-- If the symmetric primal block is bounded below by the identity, the Schur
operator and its complement are positive, and the Schur operator is nonexpansive. -/
theorem schurProjectionOperator_properties (G : E →ₗ[ℝ] E)
    (hG : G.IsCoerciveWith 1) (hGs : G.IsSymmetric)
    (T : U →ₗ[ℝ] E) (hT : Function.Injective T) :
    let A := schurProjectionOperator G ⟨1, one_pos, hG⟩ T hT
    A.IsPositive ∧ ‖A‖ ≤ 1 ∧ (ContinuousLinearMap.id ℝ E - A).IsPositive := by
  let hcoer : G.IsCoercive := ⟨1, one_pos, hG⟩
  let e := LinearEquiv.ofInjectiveEndo G hcoer.injective
  let Q := T.adjoint ∘ₗ e.symm.toLinearMap ∘ₗ T
  let q := LinearEquiv.ofInjectiveEndo Q (isCoercive_schurComplement e hcoer T hT).injective
  let A := schurProjectionOperator G hcoer T hT
  let k (z : E) := q.symm (T.adjoint (e.symm z))
  have hA (z : E) : A z = e.symm z - e.symm (T (k z)) := rfl
  have hQA (z : E) : T.adjoint (e.symm (T (k z))) = T.adjoint (e.symm z) :=
    q.apply_symm_apply _
  have hker (z : E) : T.adjoint (A z) = 0 := by
    rw [hA, map_sub, hQA, sub_self]
  have hGe (z : E) : G (e.symm z) = z := e.apply_symm_apply z
  have hGA (z : E) : G (A z) = z - T (k z) := by
    rw [hA, map_sub, hGe, hGe]
  have hp (z w : E) : inner ℝ (G (A z)) (A w) = inner ℝ z (A w) := by
    rw [hGA, inner_sub_left, ← T.adjoint_inner_right, hker, inner_zero_right, sub_zero]
  have hAs : A.IsSymmetric := by
    intro z w
    calc
      inner ℝ (A z) w = inner ℝ w (A z) := real_inner_comm _ _
      _ = inner ℝ (G (A w)) (A z) := (hp w z).symm
      _ = inner ℝ (A w) (G (A z)) := hGs _ _
      _ = inner ℝ (G (A z)) (A w) := real_inner_comm _ _
      _ = inner ℝ z (A w) := hp _ _
  have hb (z : E) : ‖A z‖ ^ 2 ≤ inner ℝ z (A z) := by
    have h := hG (A z)
    change 1 * ‖A z‖ ^ 2 ≤ inner ℝ (G (A z)) (A z) at h
    rwa [one_mul, hp] at h
  have hn (z : E) : ‖A z‖ ≤ ‖z‖ := by
    by_cases hz : A z = 0
    · simp [hz]
    · exact (le_of_mul_le_mul_right
        ((by rw [← sq]; exact hb z : ‖A z‖ * ‖A z‖ ≤ inner ℝ z (A z)).trans
          (real_inner_le_norm _ _)) (norm_pos_iff.mpr hz))
  refine ⟨⟨hAs, fun z => (sq_nonneg _).trans ((hb z).trans_eq (real_inner_comm _ _))⟩,
    A.opNorm_le_bound zero_le_one (fun z => by simpa using hn z), ?_⟩
  have hDs : (ContinuousLinearMap.id ℝ E - A).IsSymmetric := by
    intro z w
    change inner ℝ (z - A z) w = inner ℝ z (w - A w)
    have e : inner ℝ (A z) w = inner ℝ z (A w) := hAs z w
    rw [inner_sub_left, inner_sub_right, e]
  refine ⟨hDs, fun z => ?_⟩
  change 0 ≤ inner ℝ (z - A z) z
  rw [inner_sub_left, sub_nonneg, real_inner_self_eq_norm_sq, sq]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hn _) (norm_nonneg _))

end Schur

section Projection

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {g : κ → E → ℝ}

private theorem hessianOperator_nonneg_of_convex (f : E → ℝ)
    (hcv : ConvexOn ℝ univ f) (x v : E) (hf : ContDiffAt ℝ 2 f x) :
    0 ≤ inner ℝ (Optimization.hessianOperator f x v) v := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hf.eventually (by decide))
  let U := Metric.ball x r
  have hU : IsOpen U := Metric.isOpen_ball
  have hD : DifferentiableOn ℝ (gradient f) U := fun z hz =>
    (Optimization.hasFDerivAt_gradient_hessianOperator (hball hz)).differentiableAt
      |>.differentiableWithinAt
  have hm : IsMonotoneOperatorOn (gradient f) U := by
    rw [isMonotoneOperatorOn_iff]
    intro p hp q hq
    have hd (z : E) (hz : z ∈ U) : HasFDerivAt f (fderiv ℝ f z) z :=
      ((show ContDiffAt ℝ 2 f z from hball hz).differentiableAt (by decide)).hasFDerivAt
    have hh₁ := ConvexAnalysis.le_add_of_hasFDerivAt_of_convexOn isOpen_univ hcv (mem_univ p)
      (hd p hp) (mem_univ q)
    have hh₂ := ConvexAnalysis.le_add_of_hasFDerivAt_of_convexOn isOpen_univ hcv (mem_univ q)
      (hd q hq) (mem_univ p)
    rw [← inner_gradient_left, inner_sub_right] at hh₁ hh₂
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    linarith only [hh₁, hh₂]
  have h := (isMonotoneOperatorOn_iff_fderiv_nonneg hU (convex_ball _ _) hD).mp hm
    x (Metric.mem_ball_self hr) v
  rwa [(Optimization.hasFDerivAt_gradient_hessianOperator hf).fderiv] at h

/-- The identity and the multiplier-weighted Hessians form the primal block
of the projector's differentiated multiplier equations. -/
noncomputable def projectionNewtonMetric (g : κ → E → ℝ) (J : Finset κ) (p : E)
    (l : EuclideanSpace ℝ J) : E →ₗ[ℝ] E :=
  LinearMap.id + ∑ j : J, l j • (Optimization.hessianOperator (g j) p : E →ₗ[ℝ] E)

/-- Twice continuously differentiable constraints give a symmetric primal block. -/
theorem projectionNewtonMetric_isSymmetric (hg : ∀ j, ContDiff ℝ 2 (g j))
    (J : Finset κ) (p : E) (l : EuclideanSpace ℝ J) :
    (projectionNewtonMetric g J p l).IsSymmetric := by
  intro u v
  simp only [projectionNewtonMetric, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, inner_add_left, inner_add_right,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, add_right_inj]
  exact Finset.sum_congr rfl fun j _ => congrArg (fun t : ℝ => l j * t)
    (Optimization.hessianOperator_isSymmetric (hg j).contDiffAt u v)

/-- Nonnegative multipliers and convex constraints bound the primal block below by the identity. -/
theorem projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (J : Finset κ) (p : E)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) p) (l : EuclideanSpace ℝ J) (hl : ∀ j, 0 ≤ l j) :
    (projectionNewtonMetric g J p l).IsCoerciveWith 1 := by
  intro v
  change 1 * ‖v‖ ^ 2 ≤ inner ℝ (projectionNewtonMetric g J p l v) v
  simp only [projectionNewtonMetric, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, inner_add_left, sum_inner,
    real_inner_smul_left, real_inner_self_eq_norm_sq, one_mul, le_add_iff_nonneg_right]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (hl j) (hessianOperator_nonneg_of_convex _ (hcv j) p v (hg j))

/-- Nonnegative multipliers and convex constraints bound the primal block below by the identity. -/
theorem projectionNewtonMetric_isCoerciveWith_one (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (J : Finset κ) (p : E)
    (l : EuclideanSpace ℝ J) (hl : ∀ j, 0 ≤ l j) :
    (projectionNewtonMetric g J p l).IsCoerciveWith 1 :=
  projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt hcv J p (fun j => (hg j).contDiffAt) l hl

variable [FiniteDimensional ℝ E]

/-- The projection Newton family from the Schur expression for each supported block. -/
noncomputable def projectionNewtonOperators (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (x : E) : Set (E →L[ℝ] E) :=
  let p := bestApprox (inequalityFeasible g) x
  {A | ∃ (J : Finset κ) (l : EuclideanSpace ℝ J)
      (hI : LinearIndependent ℝ (fun j : J => gradient (g j) p))
      (hl : IsSupportedProjectionMultiplier g J x l),
    A = schurProjectionOperator (projectionNewtonMetric g J p l)
      ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one hg hcv J p l hl.2.1⟩
      (supportedGradientMap g J p : EuclideanSpace ℝ J →ₗ[ℝ] E)
      ((supportedGradientMap_injective_iff g J p).mpr hI)}

/-- Every projection Newton operator and its complement are positive, and the
operator norm of every model is at most one. -/
theorem projectionNewtonOperators_properties (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (x : E) {A : E →L[ℝ] E}
    (hA : A ∈ projectionNewtonOperators hg hcv x) :
    A.IsPositive ∧ ‖A‖ ≤ 1 ∧ (ContinuousLinearMap.id ℝ E - A).IsPositive := by
  obtain ⟨J, l, hi, hl, rfl⟩ := hA
  exact schurProjectionOperator_properties _ (projectionNewtonMetric_isCoerciveWith_one
    hg hcv J _ l hl.2.1) (projectionNewtonMetric_isSymmetric hg J _ l) _
    ((supportedGradientMap_injective_iff g J _).mpr hi)

end Projection

end Constrained
