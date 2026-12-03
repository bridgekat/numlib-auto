/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Numlib.Analysis.Calculus.ContDiff.Operations
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Smooth
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Basic

/-!
# Smooth merits of complementarity residuals
-/

open InnerProductSpace Set

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-- The squared-residual merit attached to a scalar complementarity function. -/
noncomputable def euclideanResidualMerit (ψ : ℝ × ℝ → ℝ) (F : E → E) (x : E) : ℝ :=
  ‖euclideanResidual ψ F x‖ ^ 2 / 2

/-- The merit is the sum of the squared scalar residuals divided by two. -/
theorem euclideanResidualMerit_eq_sum (ψ : ℝ × ℝ → ℝ) (F : E → E) (x : E) :
    euclideanResidualMerit ψ F x = ∑ i, ψ (x i, F x i) ^ 2 / 2 := by
  rw [euclideanResidualMerit, EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
  simp only [euclideanResidual_apply]

/-- A coordinate row is obtained by applying a scalar Clarke derivative
to the derivative of the pair of coordinates. -/
def IsClarkeResidualModel (ψ : ℝ × ℝ → ℝ) (F : E → E) (x : E) (A : E →L[ℝ] E) : Prop :=
  ∃ J : ι → (ℝ × ℝ) →L[ℝ] ℝ, (∀ i, J i ∈ clarkeJacobianWithin ψ univ (x i, F x i)) ∧
    ∀ i v, A v i = J i (v i, fderiv ℝ F x v i)

variable {ψ : ℝ × ℝ → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

private theorem differentiable_halfSq (hψ : LocallyLipschitz ψ)
    (h : ∀ p, ψ p ≠ 0 → DifferentiableAt ℝ ψ p) :
    Differentiable ℝ (fun p ↦ ψ p ^ 2 / 2) := by
  intro p
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ ψ q ^ 2) p := by
    by_cases hp : ψ p = 0
    · exact (hψ.hasFDerivAt_sq_of_eq_zero hp).differentiableAt
    · exact (h p hp).pow 2
  convert hd.const_mul (1 / 2 : ℝ) using 1
  funext q
  ring

/-- A locally Lipschitz scalar residual differentiable at its nonzeros
gives an everywhere differentiable squared-residual merit. -/
theorem differentiable_euclideanResidualMerit (hF : Differentiable ℝ F)
    (hψ : LocallyLipschitz ψ) (h : ∀ p, ψ p ≠ 0 → DifferentiableAt ℝ ψ p) :
    Differentiable ℝ (euclideanResidualMerit ψ F) := by
  rw [funext (euclideanResidualMerit_eq_sum ψ F)]
  intro x
  refine DifferentiableAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
  exact (differentiable_halfSq hψ h _).comp x
    (L.differentiableAt.prodMk (L.differentiableAt.comp x (hF x)))

/-- Continuous differentiability at nonzero scalar residuals makes the
squared-residual merit continuously differentiable. -/
theorem contDiff_euclideanResidualMerit (hF : ContDiff ℝ 1 F) (hψ : LocallyLipschitz ψ)
    (h : ∀ p, ψ p ≠ 0 → ContDiffAt ℝ 1 ψ p) :
    ContDiff ℝ 1 (euclideanResidualMerit ψ F) := by
  rw [funext (euclideanResidualMerit_eq_sum ψ F)]
  refine ContDiff.sum fun i _ ↦ ?_
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
  have hpair : ContDiff ℝ 1 (fun x : E ↦ (x i, F x i)) :=
    L.contDiff.prodMk (L.contDiff.comp hF)
  exact ((hψ.contDiff_one_sq_of_ne_zero h).comp hpair).div_const 2

private theorem hasFDerivAt_halfSq_of_clarke (hψ : LocallyLipschitz ψ)
    (h : ∀ p, ψ p ≠ 0 → ContDiffAt ℝ 1 ψ p)
    {p : ℝ × ℝ} {J : (ℝ × ℝ) →L[ℝ] ℝ} (hJ : J ∈ clarkeJacobianWithin ψ univ p) :
    HasFDerivAt (fun q ↦ ψ q ^ 2 / 2) (ψ p • J) p := by
  by_cases hp : ψ p = 0
  · have hd := (hψ.hasFDerivAt_sq_of_eq_zero hp).const_mul (1 / 2 : ℝ)
    convert hd using 1
    · funext q
      ring
    · simp [hp]
  · have hp' := h p hp
    rw [hp'.clarkeJacobianWithin_eq_singleton (mem_univ p), mem_singleton_iff] at hJ
    have hd := ((hp'.differentiableAt one_ne_zero).hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)
    rw [hJ]
    convert hd using 1
    · funext q
      ring
    · apply ContinuousLinearMap.ext
      intro v
      simp [smul_eq_mul]
      ring

/-- The adjoint of any rowwise Clarke model maps the residual to the
gradient of the squared-residual merit. -/
theorem gradient_euclideanResidualMerit_eq_adjoint_of_model
    {x : EuclideanSpace ℝ ι} {A : E →L[ℝ] E}
    (hF : DifferentiableAt ℝ F x) (hψ : LocallyLipschitz ψ)
    (h : ∀ p, ψ p ≠ 0 → ContDiffAt ℝ 1 ψ p) (hA : IsClarkeResidualModel ψ F x A) :
    gradient (euclideanResidualMerit ψ F) x = A.adjoint (euclideanResidual ψ F x) := by
  classical
  obtain ⟨J, hJ, hRows⟩ := hA
  let L (i : ι) : E →L[ℝ] ℝ := EuclideanSpace.proj i
  let P (i : ι) := (L i).prod ((L i).comp (fderiv ℝ F x))
  let B (i : ι) := (ψ (x i, F x i) • J i).comp (P i)
  have hp (i : ι) : HasFDerivAt (fun y : E ↦ (y i, F y i)) (P i) x :=
    (L i).hasFDerivAt.prodMk ((L i).hasFDerivAt.comp x hF.hasFDerivAt)
  have hs (i : ι) : HasFDerivAt (fun y : E ↦ ψ (y i, F y i) ^ 2 / 2) (B i) x :=
    (hasFDerivAt_halfSq_of_clarke hψ h (hJ i)).comp
      (f := fun y : E ↦ (y i, F y i)) (g := fun q ↦ ψ q ^ 2 / 2) x (hp i)
  have he : euclideanResidualMerit ψ F = (∑ i, fun y : E ↦ ψ (y i, F y i) ^ 2 / 2) := by
    funext y
    rw [Finset.sum_apply]
    exact euclideanResidualMerit_eq_sum ψ F y
  have hd : HasFDerivAt (euclideanResidualMerit ψ F) (∑ i, B i) x :=
    he.symm ▸ (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hs i)
  refine (ext_iff_inner_right (𝕜 := ℝ)).mpr fun v ↦ ?_
  rw [inner_gradient_left, ContinuousLinearMap.adjoint_inner_left, hd.fderiv,
    sum_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [B, P, L, smul_eq_mul, hRows, RCLike.inner_apply, mul_comm]

end Complementarity
