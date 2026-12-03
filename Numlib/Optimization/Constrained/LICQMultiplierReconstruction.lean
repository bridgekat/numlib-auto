/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Numlib.Analysis.Calculus.FiniteSelection

/-!
# Smooth reconstruction of multipliers on an independent active block
-/

open ContinuousLinearMap Filter Function Set Topology

namespace Constrained

variable {X E M : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]

/-- A smoothly varying injective multiplier synthesis operator allows the
stationary multiplier to be recovered smoothly near a base point. -/
theorem exists_contDiffAt_reconstruct_stationary_multiplier
    {x : X} {F : X → E} {A : X → M →L[ℝ] E}
    (hF : ContDiffAt ℝ 1 F x) (hA : ContDiffAt ℝ 1 A x)
    (hInj : Injective (A x)) :
    ∃ l : X → M, ContDiffAt ℝ 1 l x ∧
      ∀ᶠ y in 𝓝 x, ∀ μ, F y + A y μ = 0 → l y = μ := by
  obtain ⟨B, hB⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hInj
  let C (y : X) := B.comp (A y)
  have hC₀ : C x = ContinuousLinearMap.id ℝ M := by
    ext μ
    exact hB μ
  have hInv : (C x).IsInvertible := by
    rw [hC₀]
    exact ⟨ContinuousLinearEquiv.refl ℝ M, rfl⟩
  have hC : ContDiffAt ℝ 1 C x := (contDiffAt_const (c := B)).clm_comp hA
  have hInvC := hC.continuousAt.tendsto.eventually hInv.eventually_nhds
  let l (y : X) := (C y).inverse (B (-F y))
  have hDiff : ContDiffAt ℝ 1 l x :=
    ((hInv.contDiffAt_map_inverse (n := 1)).comp x hC).clm_apply
      (hF.neg.continuousLinearMap_comp B)
  refine ⟨l, hDiff, hInvC.mono fun y hy μ hμ => ?_⟩
  change (C y).inverse (B (-F y)) = μ
  rw [← eq_neg_of_add_eq_zero_right hμ]
  exact hy.inverse_apply_self μ


omit [FiniteDimensional ℝ E] [CompleteSpace M] in
/-- Composition with a smooth function of the selected value and the input
preserves piecewise C¹ regularity locally. Only pieces active at the base
point are retained. -/
theorem IsPiecewiseC1WithOn.exists_comp_prod_near
    {ι : Type*} [Finite ι] {u : X → E} {P : ι → X → E} {U : Set X} {x : X}
    (hU : IsOpen U) (hx : x ∈ U) (hu : IsPiecewiseC1WithOn u P U)
    {l : E × X → M} (hl : ContDiffAt ℝ 1 l (u x, x)) :
    ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧
      IsPiecewiseC1WithOn (fun y => l (u y, y))
        (fun i : activePieces u P x => fun y => l (P i y, y)) V := by
  obtain ⟨W, hW, hd⟩ := hl.contDiffOn le_rfl (by decide)
  let G (y : X) : E × X := (u y, y)
  let Q (i : activePieces u P x) (y : X) : E × X := (P i y, y)
  have hu_at : ContinuousAt G x :=
    (hu.1.1 x hx).continuousAt (hU.mem_nhds hx) |>.prodMk continuousAt_id
  have hQ_at (i : activePieces u P x) : ContinuousAt (Q i) x :=
    ((hu.2 i).continuousOn x hx).continuousAt (hU.mem_nhds hx) |>.prodMk continuousAt_id
  have hq : ∀ᶠ y in 𝓝 x, ∀ i : activePieces u P x, Q i y ∈ W := by
    rw [eventually_all]
    intro i
    exact (hQ_at i).tendsto.eventually (by
      change W ∈ 𝓝 (P i x, x)
      rw [← show u x = P i x from i.2]
      exact hW)
  have huW : ∀ᶠ y in 𝓝 x, G y ∈ W := hu_at.tendsto.eventually hW
  have ha := hu.1.eventually_activePieces_subset (fun i => (hu.2 i).continuousOn) hx
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)] at ha
  let S := {y | y ∈ U ∧ G y ∈ W ∧ (∀ i : activePieces u P x, Q i y ∈ W) ∧
    activePieces u P y ⊆ activePieces u P x}
  have hS : S ∈ 𝓝 x := by
    filter_upwards [hU.mem_nhds hx, huW, hq, ha] with y hy huW hQW ha
    exact ⟨hy, huW, hQW, ha⟩
  let V := interior S
  have hV (y : X) (hy : y ∈ V) : y ∈ S := interior_subset hy
  have hVU : V ⊆ U := fun y hy => (hV y hy).1
  have hGC : ContinuousOn G V := ((hu.1.1.mono hVU).prodMk continuousOn_id)
  refine ⟨V, hVU, isOpen_interior, mem_interior_iff_mem_nhds.mpr hS,
    ⟨⟨hd.continuousOn.comp hGC (fun y hy => (hV y hy).2.1), ?_⟩, ?_⟩⟩
  · intro y hy
    obtain ⟨i, hi⟩ := hu.1.2 y (hVU hy)
    exact ⟨⟨i, (hV y hy).2.2.2 hi⟩, congrArg (fun v => l (v, y)) hi⟩
  · intro i
    exact hd.comp (((hu.2 i).mono hVU).prodMk contDiffOn_id) fun y hy => (hV y hy).2.2.1 i

end Constrained
