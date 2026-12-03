/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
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


/-- A curve along which a vanishing vector field lies in a smoothly varying
linear range gives a directional derivative in the base range. -/
theorem HasFDerivAt.mem_range_of_derivWithinAt_curve
    {x : X} {h : X → E} {L : X →L[ℝ] E} (hh : HasFDerivAt h L x) (h₀ : h x = 0)
    {A : X → W →L[ℝ] E} (hA : DifferentiableAt ℝ A x) (hInj : Injective (A x))
    {q : ℝ → X} {u : X} (hq₀ : q 0 = x) (hq : HasDerivWithinAt q u (Ici 0) 0)
    (hr : ∀ᶠ t in 𝓝[≥] 0, h (q t) ∈ (A (q t)).range) : L u ∈ (A x).range := by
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
  have hqCon : Tendsto q (𝓝[≥] 0) (𝓝 x) := hq₀ ▸ hq.continuousWithinAt.tendsto
  have hEq : (h ∘ q) =ᶠ[𝓝[≥] 0] fun t => A (q t) (v (q t)) := by
    filter_upwards [hr, hqCon.eventually heInv] with t ht hInv
    obtain ⟨w, hw⟩ := ht
    change h (q t) = A (q t) ((C (q t)).inverse (B (h (q t))))
    rw [← hw]
    change A (q t) w = A (q t) ((C (q t)).inverse (C (q t) w))
    rw [hInv.inverse_apply_self]
  have hqv : HasDerivWithinAt (v ∘ q) (fderiv ℝ v x u) (Ici 0) 0 :=
    hv.hasFDerivAt.comp_hasDerivWithinAt_of_eq 0 hq hq₀.symm
  have hqA : HasDerivWithinAt (A ∘ q) (fderiv ℝ A x u) (Ici 0) 0 :=
    hA.hasFDerivAt.comp_hasDerivWithinAt_of_eq 0 hq hq₀.symm
  have hMem : (0 : ℝ) ∈ Ici 0 := Set.mem_Ici.mpr (le_refl 0)
  have h1 := (hqA.clm_apply hqv).congr_of_eventuallyEq_of_mem hEq hMem
  have h2 := hh.comp_hasDerivWithinAt_of_eq 0 hq hq₀.symm
  have he := (h2.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (h1.derivWithin (uniqueDiffWithinAt_Ici 0))
  simp only [Function.comp_apply, hq₀, hv0, map_zero, zero_add] at he
  exact ⟨fderiv ℝ v x u, he.symm⟩
