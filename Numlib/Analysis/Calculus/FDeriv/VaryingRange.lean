/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Derivatives of vectors in smoothly varying linear ranges
-/

open ContinuousLinearMap Filter Function Set Topology

variable {X W E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If a differentiable vector field vanishes at the base point and lies
in the range of a differentiable family of linear embeddings nearby,
its derivative lies in the base range. -/
theorem HasFDerivAt.range_le_of_eventually_mem_range
    {x : X} {h : X → E} {L : X →L[ℝ] E} (hh : HasFDerivAt h L x) (h₀ : h x = 0)
    {A : X → W →L[ℝ] E} (hA : DifferentiableAt ℝ A x) (hInj : Injective (A x))
    (hr : ∀ᶠ q in 𝓝 x, h q ∈ (A q).range) : L.range ≤ (A x).range := by
  obtain ⟨B, hB⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hInj
  let C (q : X) := B.comp (A q)
  have hC₀ : C x = ContinuousLinearMap.id ℝ W := by
    ext w
    exact hB w
  have hCInv : (C x).IsInvertible := by
    rw [hC₀]
    exact ⟨ContinuousLinearEquiv.refl ℝ W, rfl⟩
  have hC : DifferentiableAt ℝ C x := (differentiableAt_const B).clm_comp hA
  have heInv := hC.continuousAt.tendsto.eventually hCInv.eventually_nhds
  let T (q : X) := (C q).inverse.comp B
  have hT : DifferentiableAt ℝ T x :=
    ((hCInv.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero |>.comp x hC).clm_comp
      (differentiableAt_const B)
  let v (q : X) := T q (h q)
  have hv : DifferentiableAt ℝ v x := hT.clm_apply hh.differentiableAt
  have hv0 : v x = 0 := by dsimp only [v]; rw [h₀, map_zero]
  have hEq : h =ᶠ[𝓝 x] fun q => A q (v q) := by
    filter_upwards [hr, heInv] with q hq hinv
    obtain ⟨w, hw⟩ := hq
    change h q = A q ((C q).inverse (B (h q)))
    rw [← hw]
    change A q w = A q ((C q).inverse (C q w))
    rw [hinv.inverse_apply_self]
  have hD := (hA.hasFDerivAt.clm_apply hv.hasFDerivAt).congr_of_eventuallyEq hEq
  have hDer := hh.unique hD
  simp only [hv0] at hDer
  rw [hDer]
  rintro _ ⟨z, rfl⟩
  exact ⟨fderiv ℝ v x z, by simp⟩
