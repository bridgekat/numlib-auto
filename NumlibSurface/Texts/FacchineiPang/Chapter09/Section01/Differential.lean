/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Differential
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Semismooth

/-!
# Differential properties of the Fischer–Burmeister residual and merit

Source: [facchinei2003finite], Volume II, §9.1.1.
-/

open Complementarity InnerProductSpace Set

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {U : Set (EuclideanSpace ℝ (Fin n))}

/-- Proposition 9.1.4(a). Every Clarke Jacobian has a diagonal-coefficient
representation with each pair of coefficients chosen jointly. -/
theorem proposition_9_1_4_a (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) {x : E} (hx : x ∈ U) :
    clarkeJacobianWithin (fischerBurmeisterResidual F) U x ⊆
      {H | IsFischerBurmeisterLinearModel F x H} :=
  clarkeJacobianWithin_fischerBurmeisterResidual_subset hU hx hF

/-- Proposition 9.1.4(b). The FB residual is semismooth on the open domain. -/
theorem proposition_9_1_4_b (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) :
    ∀ x ∈ U, IsSemismoothAt (fischerBurmeisterResidual F) x :=
  fun x hx ↦ isSemismoothAt_fischerBurmeisterResidual
    ((hF x hx).contDiffAt (hU.mem_nhds hx))

/-- Proposition 9.1.4(c). The merit is continuously differentiable and
the adjoint of any Clarke Jacobian maps the residual to its gradient. -/
theorem proposition_9_1_4_c (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) :
    ContDiffOn ℝ 1 (fischerBurmeisterMerit F) U ∧
      ∀ x ∈ U, ∀ H ∈ clarkeJacobianWithin (fischerBurmeisterResidual F) U x,
        gradient (fischerBurmeisterMerit F) x = H.adjoint (fischerBurmeisterResidual F x) := by
  refine ⟨fun x hx ↦ (contDiffAt_fischerBurmeisterMerit
    ((hF x hx).contDiffAt (hU.mem_nhds hx))).contDiffWithinAt, ?_⟩
  intro x hx H hH
  apply (ext_iff_inner_right (𝕜 := ℝ)).mpr
  intro v
  rw [inner_gradient_left, ContinuousLinearMap.adjoint_inner_left]
  exact fischerBurmeisterMerit_fderiv_eq_inner_clarke hU hx hF hH v

/-- Proposition 9.1.4(d). A locally Lipschitz Jacobian gives strong
semismoothness of the FB residual. -/
theorem proposition_9_1_4_d (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hD : LocallyLipschitzOn U (fderiv ℝ F)) :
    ∀ x ∈ U, IsStronglySemismoothAt (fischerBurmeisterResidual F) x := by
  intro x hx
  obtain ⟨K, V, hV, hLip⟩ := hD hx
  exact isStronglySemismoothAt_fischerBurmeisterResidual
    ((hF x hx).contDiffAt (hU.mem_nhds hx)) (by
      rwa [hU.nhdsWithin_eq hx] at hV) hLip

/-- Proposition 9.1.4. The diagonal Jacobian representation, semismoothness,
smooth merit gradient formula, and strong semismoothness criterion. -/
theorem proposition_9_1_4 (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) :
    (∀ x ∈ U, clarkeJacobianWithin (fischerBurmeisterResidual F) U x ⊆
      {H | IsFischerBurmeisterLinearModel F x H}) ∧
    (∀ x ∈ U, IsSemismoothAt (fischerBurmeisterResidual F) x) ∧
    (ContDiffOn ℝ 1 (fischerBurmeisterMerit F) U ∧
      ∀ x ∈ U, ∀ H ∈ clarkeJacobianWithin (fischerBurmeisterResidual F) U x,
        gradient (fischerBurmeisterMerit F) x = H.adjoint (fischerBurmeisterResidual F x)) ∧
    (LocallyLipschitzOn U (fderiv ℝ F) →
      ∀ x ∈ U, IsStronglySemismoothAt (fischerBurmeisterResidual F) x) :=
  ⟨fun _ hx ↦ proposition_9_1_4_a hU hF hx, proposition_9_1_4_b hU hF,
    proposition_9_1_4_c hU hF, proposition_9_1_4_d hU hF⟩

end FacchineiPang.Chapter09
