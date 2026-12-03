/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Numlib.Analysis.Convex.Polyhedral.NormalCone
import Numlib.Analysis.InnerProductSpace.Projection.NewtonApproximation
import Numlib.Analysis.Variational.Inequality.Projection

/-!
# Projection Newton models for affine inequality systems
-/

open InnerProductSpace Set

namespace Constrained

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An affine constraint specified by a row normal and an upper bound. -/
noncomputable def affineInequalities (r : κ → E) (b : κ → ℝ) (j : κ) (v : E) : ℝ :=
  inner ℝ (r j) v - b j

/-- Every affine constraint is twice continuously differentiable. -/
theorem affineInequalities_contDiff (r : κ → E) (b : κ → ℝ) :
    ∀ j, ContDiff ℝ 2 (affineInequalities r b j) :=
  fun j => (innerSL ℝ (r j)).contDiff.sub contDiff_const

/-- Every affine constraint is convex. -/
theorem affineInequalities_convexOn (r : κ → E) (b : κ → ℝ) :
    ∀ j, ConvexOn ℝ univ (affineInequalities r b j) := by
  intro j
  refine ⟨convex_univ, fun x _ y _ α β _ _ hsum => ?_⟩
  simp only [affineInequalities, inner_add_right, real_inner_smul_right, smul_eq_mul]
  have he : (α + β) * b j = b j := by rw [hsum, one_mul]
  nlinarith only [he]

/-- The common kernel of the rows in a block of affine constraints. -/
noncomputable def affineBlockKernel (r : κ → E) (J : Finset κ) : Submodule ℝ E :=
  ⨅ j : J, (innerSL ℝ (r j)).toLinearMap.ker

variable [CompleteSpace E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem gradient_affineInequalities (r : κ → E) (b : κ → ℝ) (j : κ) (v : E) :
    gradient (affineInequalities r b j) v = r j := by
  have he := ((innerSL ℝ (r j)).hasFDerivAt (x := v)).sub_const (b j)
  change HasFDerivAt (affineInequalities r b j) (innerSL ℝ (r j)) v at he
  rw [gradient, he.fderiv]
  exact (toDual ℝ E).symm_apply_apply (r j)

private theorem supportedGradientMap_adjoint_ker_eq_affineBlockKernel
    (r : κ → E) (b : κ → ℝ) (J : Finset κ) (p : E) :
    (supportedGradientMap (affineInequalities r b) J p :
      EuclideanSpace ℝ J →ₗ[ℝ] E).adjoint.ker =
      affineBlockKernel r J := by
  classical
  let T : EuclideanSpace ℝ J →ₗ[ℝ] E := supportedGradientMap (affineInequalities r b) J p
  have hT (l : EuclideanSpace ℝ J) : T l = ∑ j : J, l j • r j := by
    change supportedGradientMap (affineInequalities r b) J p l = _
    simp only [supportedGradientMap_apply, gradient_affineInequalities]
  ext v
  simp only [affineBlockKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  change T.adjoint v = 0 ↔ ∀ j : J, inner ℝ (r j) v = 0
  constructor
  · intro hv j
    have he := T.adjoint_inner_right (EuclideanSpace.single j 1) v
    have hj : T (EuclideanSpace.single j 1) = r j := by
      rw [hT, Finset.sum_eq_single j]
      · rw [PiLp.single_eq_same, one_smul]
      · intro k _ hk
        rw [PiLp.single_eq_of_ne 2 hk, zero_smul]
      · simp
    rw [hv, inner_zero_right, hj] at he
    exact he.symm
  · intro hv
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [T.adjoint_inner_left, hT, inner_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [real_inner_smul_right]
    have he : inner ℝ v (r j) = 0 := by rw [real_inner_comm]; exact hv j
    rw [he, mul_zero]

omit [CompleteSpace E] in
private theorem schurProjectionOperator_id_eq_starProjection {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    (T : U →ₗ[ℝ] E) (hT : Function.Injective T)
    (hI : (LinearMap.id : E →ₗ[ℝ] E).IsCoercive) :
    schurProjectionOperator LinearMap.id hI T hT = T.adjoint.ker.starProjection := by
  apply ContinuousLinearMap.ext
  intro z
  let A := schurProjectionOperator LinearMap.id hI T hT
  obtain ⟨l, h₁, h₂⟩ := schurProjectionOperator_exists_multiplier LinearMap.id hI T hT z
  change A z + T l = z at h₁
  change T.adjoint (A z) = 0 at h₂
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_ker.mpr h₂)
  intro v hv
  have he : z - A z = T l := by
    simpa only [add_sub_cancel_left] using (congrArg (fun u => u - A z) h₁).symm
  rw [he, ← T.adjoint_inner_right, LinearMap.mem_ker.mp hv, inner_zero_right]

omit [FiniteDimensional ℝ E] in
private theorem projectionNewtonMetric_affineInequalities (r : κ → E) (b : κ → ℝ)
    (J : Finset κ) (p : E) (l : EuclideanSpace ℝ J) :
    projectionNewtonMetric (affineInequalities r b) J p l = LinearMap.id := by
  have hess (j : κ) : Optimization.hessianOperator (affineInequalities r b j) p = 0 := by
    rw [Optimization.hessianOperator, show gradient (affineInequalities r b j) = fun _ => r j
      from funext (gradient_affineInequalities r b j)]
    exact (hasFDerivAt_const (r j) p).fderiv
  simp [projectionNewtonMetric, hess]

/-- The affine constraint Hessians vanish, and the Schur projector for each independent
multiplier block is the ordinary orthogonal projector onto its row kernel. -/
theorem projectionNewtonOperators_affine_eq_orthogonal (r : κ → E) (b : κ → ℝ) (u : E) :
    projectionNewtonOperators
        (affineInequalities_contDiff r b) (affineInequalities_convexOn r b) u =
      {A | ∃ J ∈ supportedProjectionBlocks (affineInequalities r b) u,
        A = (affineBlockKernel r J).starProjection} := by
  let g := affineInequalities r b
  let p := bestApprox (inequalityFeasible g) u
  have hJ (J : Finset κ) (l : EuclideanSpace ℝ J)
      (hG : (projectionNewtonMetric g J p l).IsCoercive)
      (hT : Function.Injective (supportedGradientMap g J p)) :
      schurProjectionOperator (projectionNewtonMetric g J p l) hG
        (supportedGradientMap g J p : EuclideanSpace ℝ J →ₗ[ℝ] E) hT =
          (affineBlockKernel r J).starProjection := by
    have he : projectionNewtonMetric g J p l = LinearMap.id :=
      projectionNewtonMetric_affineInequalities r b J p l
    let T : EuclideanSpace ℝ J →ₗ[ℝ] E := supportedGradientMap g J p
    have hh (G : E →ₗ[ℝ] E) (hG : G.IsCoercive) (he : G = LinearMap.id) :
        schurProjectionOperator G hG T hT = (affineBlockKernel r J).starProjection := by
      subst G
      rw [schurProjectionOperator_id_eq_starProjection T hT hG]
      congr 1
      exact supportedGradientMap_adjoint_ker_eq_affineBlockKernel r b J p
    exact hh _ hG he
  ext A
  constructor
  · rintro ⟨J, l, hi, hl, rfl⟩
    exact ⟨J, ⟨hi, l, hl⟩, hJ J l _ _⟩
  · rintro ⟨J, ⟨hi, l, hl⟩, rfl⟩
    exact ⟨J, l, hi, hl, (hJ J l _ _).symm⟩

omit [FiniteDimensional ℝ E] in
/-- Every feasible point of an affine system satisfies the inequality CRCQ because the
constraint gradients are constant. -/
theorem affineInequalities_CRCQ (r : κ → E) (b : κ → ℝ) {p : E}
    (hp : p ∈ inequalityFeasible (affineInequalities r b)) :
    IsInequalityCRCQPoint (affineInequalities r b) p :=
  ⟨hp, Filter.Eventually.of_forall fun q J _ => by
    have he : (fun j : J => gradient (affineInequalities r b j) q) =
        (fun j : J => gradient (affineInequalities r b j) p) := by
      funext j
      rw [gradient_affineInequalities, gradient_affineInequalities]
    rw [he]⟩

/-- The normal of a projection onto an affine inequality system has a nonnegative
multiplier supported on the active rows. -/
theorem affineInequalities_hasProjectionMultiplier [Fintype κ]
    (r : κ → E) (b : κ → ℝ) (u : E)
    (hne : (inequalityFeasible (affineInequalities r b)).Nonempty)
    (hcl : IsClosed (inequalityFeasible (affineInequalities r b)))
    (hconv : Convex ℝ (inequalityFeasible (affineInequalities r b))) :
    HasProjectionMultiplier (affineInequalities r b) u := by
  let g := affineInequalities r b
  let K := inequalityFeasible g
  let p := bestApprox K u
  have hp : p ∈ K := bestApprox_mem hne hcl hconv u
  have he : K = {y | ∀ j, inner ℝ y (r j) ≤ b j} := by
    ext y
    change (∀ j, inner ℝ (r j) y - b j ≤ 0) ↔ _
    simp only [sub_nonpos, mem_ofPred_eq]
    exact forall_congr' fun j => by rw [real_inner_comm]
  have hp' : ∀ j, inner ℝ p (r j) ≤ b j := by
    change p ∈ {y | ∀ j, inner ℝ y (r j) ≤ b j}
    rwa [← he]
  have hn := (bestApprox_eq_iff_sub_mem_normalCone hne hcl hconv hp).mp rfl
  change u - p ∈ ConvexAnalysis.normalCone (innerₗ E) K p at hn
  rw [he] at hn
  obtain ⟨l, hl, hsum, hslack⟩ := (ConvexAnalysis.mem_normalCone_halfspaces_iff
    (B := innerₗ E) hp').mp hn
  refine ⟨l, hl, ?_, ?_⟩
  · intro j hj
    refine (mul_eq_zero.mp (hslack j)).resolve_right fun h => hj ?_
    apply mem_activeSet.mpr
    change b j - inner ℝ p (r j) = 0 at h
    change inner ℝ (r j) p - b j = 0
    rw [real_inner_comm]
    linarith only [h]
  · simpa only [g, gradient_affineInequalities] using hsum

end Constrained
