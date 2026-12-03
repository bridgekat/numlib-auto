/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.ParametricAVI
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Active constraints of a differentiable feasible branch
-/

open Filter InnerProductSpace Set Topology
open scoped RealInnerProductSpace

namespace Constrained

variable {κ ι : Type*} [Fintype κ] [Fintype ι]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "E" => EuclideanSpace ℝ κ
local notation "M" => EuclideanSpace ℝ ι

/-- An inequality active at an interior parameter is stationary to first
order along a differentiable feasible selection. -/
theorem active_linearization_eq_zero_of_hasFDerivAt_feasible_branch
    {g : E × P → ℝ} {u : P → E} {p : P} {L : P →L[ℝ] E}
    (hu : HasFDerivAt u L p) (hg : DifferentiableAt ℝ g (u p, p))
    (h0 : g (u p, p) = 0) (hfeas : ∀ᶠ q in 𝓝 p, g (u q, q) ≤ 0)
    (v : P) : ⟪partialGradient g (u p, p), L v⟫ + fderiv ℝ g (u p, p) (0, v) = 0 := by
  let q₀ := (u p, p)
  have hMax : IsLocalMax (fun q => g (u q, q)) p :=
    hfeas.mono fun q hq => by simpa only [h0] using hq
  have hDer : HasFDerivAt (fun q => g (u q, q))
      ((fderiv ℝ g q₀).comp (L.prod (ContinuousLinearMap.id ℝ P))) p :=
    HasFDerivAt.comp (f := fun q => (u q, q)) p hg.hasFDerivAt (hu.prodMk (hasFDerivAt_id p))
  have hz := congrArg (fun A : P →L[ℝ] ℝ => A v) (hMax.hasFDerivAt_eq_zero hDer)
  change fderiv ℝ g q₀ (L v, v) = 0 at hz
  have hSlice : fderiv ℝ (fun y => g (y, p)) (u p) =
      (fderiv ℝ g q₀).comp (ContinuousLinearMap.inl ℝ E P) :=
    (hg.hasFDerivAt.comp (u p)
      ((hasFDerivAt_id (u p)).prodMk (hasFDerivAt_const p (u p)))).fderiv
  rw [partialGradient, inner_gradient_left, hSlice, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ← map_add]
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using hz

/-- If the direction satisfies all active linearized equalities, the
directional objective has the same value at every base multiplier. -/
theorem directionalCriticalMultipliers_eq_of_active_linearization_eq_zero
    (I : Set ι) (a : ι → E) (b : ι → ℝ) (f w : E)
    (hw : ∀ i ∈ I, ⟪a i, w⟫ + b i = 0) :
    directionalCriticalMultipliers I a b f = inequalityMultiplierSet I a f := by
  classical
  have h (ell : M) (hell : ell ∈ inequalityMultiplierSet I a f) :
      ∑ i, ell i * b i = ⟪f, w⟫ := by
    have he := congrArg (fun e : E => ⟪e, w⟫) hell.2.2
    simp only [inner_add_left, sum_inner, real_inner_smul_left, inner_zero_left] at he
    have heq : ∑ i, ell i * b i = ∑ i, -(ell i * ⟪a i, w⟫) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ I
      · rw [eq_neg_of_add_eq_zero_right (hw i hi), mul_neg]
      · simp only [hell.2.1 i hi, zero_mul, neg_zero]
    rwa [heq, Finset.sum_neg_distrib, eq_comm, ← add_eq_zero_iff_eq_neg]
  ext ell
  constructor
  · exact And.left
  · intro hell
    refine ⟨hell, isMaxOn_iff.mpr fun μ hμ => ?_⟩
    rw [h _ hell, h _ hμ]

end Constrained
