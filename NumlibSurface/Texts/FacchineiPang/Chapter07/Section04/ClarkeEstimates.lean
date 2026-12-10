/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Compactness
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Clarke
import NumlibSurface.Texts.FacchineiPang.Chapter07.Section01.Clarke

/-!
# Generalized Jacobian estimates for semismooth maps
-/

open Asymptotics Filter Metric Set Topology

namespace FacchineiPang.Chapter07

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- **Theorem 7.4.3(a) implies (b)** of [facchinei2003finite]. Semismoothness
gives an asymptotically exact directional estimate for all Clarke Jacobians. -/
theorem theorem_7_4_3_semismooth_imp {G : E → F} {U : Set E} {a : E}
    (hG : IsSemismoothAt G a) :
    ∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 a, ∀ A ∈ definition_7_1_1 U G x,
      ‖A (x - a) - bouligandDerivative G a (x - a)‖ ≤ ε * ‖x - a‖ := by
  intro ε hε
  simpa only [zero_add, pow_one] using
    (eventually_norm_sub_clarke_apply_le (k := 0) (U := U) hG.1.self_of_nhds
      (by simpa only [zero_add, pow_one] using hG.2.bound hε))

/-- **Theorem 7.4.3(b) iff (c)** of [facchinei2003finite]. The directional
Clarke estimate is equivalent to the residual estimate. -/
theorem theorem_7_4_3_b_iff_c {G : E → F} {U : Set E} {a : E}
    (hG : BouligandDifferentiableAt G a) :
    (∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 a, ∀ A ∈ definition_7_1_1 U G x,
      ‖A (x - a) - bouligandDerivative G a (x - a)‖ ≤ ε * ‖x - a‖) ↔
    (∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 a, ∀ A ∈ definition_7_1_1 U G x,
      ‖G x - G a - A (x - a)‖ ≤ ε * ‖x - a‖) :=
  clarke_directional_iff_clarke_residual hG

/-- **Theorem 7.4.3** of [facchinei2003finite]. At a point of nearby
Bouligand differentiability, semismoothness is equivalent to both
uniform first-order Clarke estimates. -/
theorem theorem_7_4_3 {G : E → F} {U : Set E} {a : E} (hU : IsOpen U) (ha : a ∈ U)
    (hB : ∀ᶠ y in 𝓝 a, BouligandDifferentiableAt G y) :
    (IsSemismoothAt G a ↔
      (∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 a, ∀ A ∈ definition_7_1_1 U G x,
        ‖A (x - a) - bouligandDerivative G a (x - a)‖ ≤ ε * ‖x - a‖)) ∧
    ((∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 a, ∀ A ∈ definition_7_1_1 U G x,
        ‖A (x - a) - bouligandDerivative G a (x - a)‖ ≤ ε * ‖x - a‖) ↔
      (∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 a, ∀ A ∈ definition_7_1_1 U G x,
        ‖G x - G a - A (x - a)‖ ≤ ε * ‖x - a‖)) :=
  ⟨⟨theorem_7_4_3_semismooth_imp, isSemismoothAt_of_clarke_directional hU ha hB⟩,
    theorem_7_4_3_b_iff_c hB.self_of_nhds⟩

/-- The two quadratic estimates in **Theorem 7.4.3** of [facchinei2003finite].
Strong semismoothness controls the Bouligand model error and all Clarke residuals. -/
theorem theorem_7_4_3_stronglySemismooth {G : E → F} {U : Set E} {a : E}
    (hG : IsStronglySemismoothAt G a) :
    (fun x ↦ radialFunctionError G a x) =O[𝓝 a] (fun x ↦ ‖x - a‖ ^ 2) ∧
    ∃ C ≥ (0 : ℝ), ∀ᶠ x in 𝓝 a, ∀ A ∈ definition_7_1_1 U G x,
      ‖G x - G a - A (x - a)‖ ≤ C * ‖x - a‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := hG.2
  refine ⟨hG.isBigO_radialFunctionError, 2 * C, by positivity, ?_⟩
  have hJac := eventually_norm_sub_clarke_apply_le (k := 1) (U := U) hG.1.self_of_nhds hb
  have hVal := eventually_norm_radialFunctionError_le (k := 1) hC hG.1 hb
  filter_upwards [hJac, hVal] with x hx hval A hA
  have he : G x - G a - A (x - a) =
      radialFunctionError G a x - (A (x - a) - bouligandDerivative G a (x - a)) := by
    dsimp [radialFunctionError]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add hval (hx A hA)).trans_eq (by ring))

/-- **Proposition 7.4.11** of [facchinei2003finite]. The limiting Jacobian is
nonempty and compact, and its nearby values lie in any open set containing
the value at the base point. -/
theorem proposition_7_4_11 {U : Set E} {G : E → E} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hG : LocallyLipschitzOn U G) :
    (limitingJacobianWithin G U a).Nonempty ∧
    IsCompact (limitingJacobianWithin G U a) ∧
    ∀ V, IsOpen V → limitingJacobianWithin G U a ⊆ V →
      ∀ᶠ x in 𝓝 a, limitingJacobianWithin G U x ⊆ V := by
  obtain ⟨K, W, hW, hLip⟩ := hG ha
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds ha)] at hW
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
  have hK := hLip.mono hrW
  exact ⟨limitingJacobianWithin_nonempty_of_lipschitzOnWith hU ha hW hLip,
    isCompact_limitingJacobianWithin isOpen_ball (mem_ball_self hr) hK,
    fun V hV hsub ↦ limitingJacobianWithin_eventually_subset_of_isOpen
      isOpen_ball (mem_ball_self hr) hK hV hsub⟩

end FacchineiPang.Chapter07
