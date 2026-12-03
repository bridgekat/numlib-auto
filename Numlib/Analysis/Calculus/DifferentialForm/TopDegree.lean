/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Top-degree pullbacks and extension by zero of closed forms
-/

open Filter Set Topology
open scoped ContDiff

namespace ContinuousAlternatingMap

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ}

/-- A continuous alternating map with arity exceeding the dimension of
its domain vanishes. -/
theorem eq_zero_of_finrank_lt (h : Module.finrank ℝ E < n)
    (ωform : E [⋀^Fin n]→L[ℝ] F) : ωform = 0 := by
  ext v
  have hdep : ¬ LinearIndependent ℝ v := fun hv ↦ by
    have h' := hv.fintype_card_le_finrank
    exact (not_le_of_gt h) (by simpa only [Fintype.card_fin] using h')
  exact ωform.toAlternatingMap.map_linearDependent v hdep

/-- Pulling back a differentiable form of at least top degree along a
smooth map produces a closed form. -/
theorem extDeriv_pullback_eq_zero_of_finrank_le
    (hn : Module.finrank ℝ E ≤ n) {g : X → E}
    {ωform : E → E [⋀^Fin n]→L[ℝ] F} {x : X}
    (hωform : DifferentiableAt ℝ ωform (g x)) (hg : ContDiffAt ℝ ∞ g x) :
    extDeriv (fun y ↦ (ωform (g y)).compContinuousLinearMap (fderiv ℝ g y)) x = 0 := by
  rw [extDeriv_pullback hωform hg (by simp),
    eq_zero_of_finrank_lt (hn.trans_lt (Nat.lt_succ_self n)) (extDeriv ωform (g x))]
  ext v
  simp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A closed form that vanishes locally at the frontier of an open set
extends by zero as a closed form of class C¹. -/
theorem contDiffAt_extDeriv_indicator_eq_zero {U : Set X} (ho : IsOpen U)
    {α : X → X [⋀^Fin n]→L[ℝ] F} {x : X} (hd : ContDiffAt ℝ 1 α x)
    (hc : extDeriv α x = 0) (hvanish : x ∈ frontier U → α =ᶠ[𝓝 x] fun _ ↦ 0) :
    ContDiffAt ℝ 1 (U.indicator α) x ∧ extDeriv (U.indicator α) x = 0 := by
  classical
  by_cases hx : x ∈ U
  · have hu : ∀ᶠ y in 𝓝 x, y ∈ U := ho.mem_nhds hx
    have he : U.indicator α =ᶠ[𝓝 x] α := hu.mono fun y hy ↦ indicator_of_mem hy α
    exact ⟨hd.congr_of_eventuallyEq he, he.extDeriv_eq.trans hc⟩
  · have he : U.indicator α =ᶠ[𝓝 x] fun _ ↦ 0 := by
      by_cases hcl : x ∈ closure U
      · have hf : x ∈ frontier U := by rw [frontier, ho.interior_eq]; exact ⟨hcl, hx⟩
        filter_upwards [hvanish hf] with y hy
        rw [indicator_apply]
        exact ite_eq_right_iff.mpr fun _ ↦ hy
      · have hnear : ∀ᶠ y in 𝓝 x, y ∉ closure U := isClosed_closure.isOpen_compl.mem_nhds hcl
        exact hnear.mono fun y hy ↦ indicator_of_notMem (fun h ↦ hy (subset_closure h)) α
    have hd₀ : ContDiffAt ℝ 1 (fun _ : X ↦ (0 : X [⋀^Fin n]→L[ℝ] F)) x :=
      contDiffAt_const
    refine ⟨hd₀.congr_of_eventuallyEq he, he.extDeriv_eq.trans ?_⟩
    simp [extDeriv, ← alternatizeUncurryFinCLM_apply]

end ContinuousAlternatingMap
