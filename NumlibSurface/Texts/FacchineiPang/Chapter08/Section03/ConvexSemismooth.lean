/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.LinearEquiv
import Numlib.Optimization.LineSearch.ConvexSemismooth

/-!
# Section 8.3. Regularized Newton steps for convex SC¹ objectives
-/

open Filter Set Topology Optimization Optimization.LineSearch LineSearch Newton
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter08

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 8.3.19** of [facchinei2003finite]. For a convex SC¹ objective,
if the limiting gradient Jacobians at a cluster point are nonsingular, the
regularized quadratic line search eventually takes full steps and converges
Q-superlinearly to the unique constrained minimizer. -/
theorem theorem_8_3_19 {θ : E → ℝ} {X : Set E} {a : E}
    {ε : ℕ → ℝ} {V : ℕ → E →L[ℝ] E} {x d : ℕ → E} {i : ℕ → ℕ} {γ : ℝ}
    (hX : IsClosed X) (hXc : Convex ℝ X) (hconv : ConvexOn ℝ univ θ)
    (hθ : ContDiff ℝ 1 θ) (hSC : ∀ y, IsSemismoothDifferentiableAt θ y)
    (hε : ∀ k, 0 < ε k) (hεl : Tendsto ε atTop (𝓝 0)) (hγ : γ ∈ Ioo (0 : ℝ) (1 / 2))
    (hV : ∀ k, V k ∈ limitingJacobianWithin (gradient θ) univ (x k))
    (h : BouligandQuadraticArmijoRun θ X
      (fun k => V k + ε k • ContinuousLinearMap.id ℝ E) γ x d i)
    (ha : MapClusterPt a atTop x)
    (hreg : ∀ A ∈ limitingJacobianWithin (gradient θ) univ a, Function.Injective A) :
    a ∈ X ∧ IsMinOn θ X a ∧ (∀ b ∈ X, IsMinOn θ X b → b = a) ∧
      (∀ᶠ k in atTop, dyadicStep (i k) = 1) ∧ ConvergesSuperlinearly x a := by
  let J := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv
  let B (k : ℕ) := J.toContinuousLinearMap.comp (V k)
  let H (k : ℕ) := V k + ε k • ContinuousLinearMap.id ℝ E
  have hJ : J ∘ gradient θ = fderiv ℝ θ := toDual_comp_gradient
  have hJ' : J.symm ∘ fderiv ℝ θ = gradient θ := by
    funext y
    change J.symm (fderiv ℝ θ y) = gradient θ y
    rw [← congrFun hJ y]
    exact J.symm_apply_apply _
  have hB (k : ℕ) : B k ∈ limitingJacobianWithin (fderiv ℝ θ) univ (x k) := by
    rw [← hJ]
    exact J.comp_mem_limitingJacobianWithin (hV k)
  have hregex : ∀ A ∈ limitingJacobianWithin (fderiv ℝ θ) univ a, Function.Injective A := by
    intro A hA u v huv
    have hh := J.symm.comp_mem_limitingJacobianWithin hA
    rw [hJ'] at hh
    exact hreg _ hh (congrArg J.symm huv)
  have hmodel (k : ℕ) (v w : E) : ⟪H k v, w⟫ = B k v w + ε k * ⟪v, w⟫ := by
    simp only [H, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      real_inner_smul_left, B, ContinuousLinearMap.comp_apply]
    rfl
  have hγ1 : γ ∈ Ioo (0 : ℝ) 1 := ⟨hγ.1, hγ.2.trans (by norm_num)⟩
  obtain ⟨haX, hmin, hunique, hlim, hdir⟩ :=
    h.tendsto_convex_semismooth hX hconv hXc hθ (hSC a) hγ1 ha hregex hε hεl hB hmodel
  have hfull := h.eventually_full_step_convex_semismooth hXc hconv hθ (hSC a) hγ haX hmin
    hlim hdir hregex hε hεl hB hmodel
  have hθD := hθ.differentiable one_ne_zero
  have hVI (z : E) (hz : z ∈ X) : 0 ≤ fderiv ℝ θ a (z - a) :=
    (isMinOn_iff_forall_lineDeriv_nonneg (hconv.subset (subset_univ X) hXc)
      (fun y _ => (hθD y).hasFDerivAt.hasLineDerivAt) haX).mp hmin z hz
  have hstat : IsDiniStationary θ X a :=
    (isDiniStationary_iff_bouligand_nonneg hXc haX
      (hθ.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero).hasStrongBouligandDerivativeAt.1).mpr
      (fun v hv => by simpa only [add_sub_cancel_left] using hVI (a + v) hv)
  have hne (k : ℕ) : x k ≠ a := fun he => h.1.nonstationary k (he.symm ▸ hstat)
  refine ⟨haX, hmin, hunique, hfull, ⟨fun k => ‖x (k + 1) - a‖ / ‖x k - a‖, ?_, ?_⟩⟩
  · apply hdir.congr'
    filter_upwards [hfull] with k hk
    change ‖x k + d k - a‖ / ‖x k - a‖ = ‖x (k + 1) - a‖ / ‖x k - a‖
    rw [h.1.next, hk, one_smul]
  · intro k
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne k)))]

end FacchineiPang.Chapter08
