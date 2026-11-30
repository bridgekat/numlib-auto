/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealStokesStability
import Numlib.Analysis.Variational.Galerkin.Stabilized.StabilizedGalerkin

/-!
# Elman, Silvester and Wathen, Chapter 8: Quasi-optimal approximation for the ideally stabilized Stokes pair

This module accompanies Chapter 8 of [elman2014finite]. The coarse constants with the same global
pressure gauge as the fine space.
-/

open MeasureTheory Module TopologicalSpace

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03
open scoped Chapter08
open ContinuousLinearMap

noncomputable section

variable {Ω : Opens (FlowSpace 2)}
  [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace 2)))]
  {I J : Type*} [Fintype I] [Fintype J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Qh" => stokesRectanglePZeroMeanZero M
local notation "Pair" => StokesDiscretePair Ω

/-- The coarse constants with the same global pressure gauge as the fine space. -/
def stokesRectangleCoarseMeanZero : Submodule ℝ P :=
  stokesRectangleMacroelementPressureSpace A ⊓ Q

omit [Fintype J] in
private theorem coarse_le_fine : stokesRectangleCoarseMeanZero A ≤ Qh :=
  inf_le_inf (stokesRectangleMacroelementPressureSpace_le A) le_rfl

set_option maxHeartbeats 4500000 in
-- The continuous, fine, and coarse pairs use distinct subspace types.
/-- Stable ideally jump-stabilized Stokes pairs give a unique discrete
solution and an error bound by fine velocity and coarse pressure best
approximation. The content of the estimate is unchanged by pressure gauge. -/
theorem existsUnique_stokesRectangleIdeal_linearApproximation
    {X Xh : Submodule ℝ U} [FiniteDimensional ℝ Xh] (hX : Xh ≤ X)
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ y : Pair Xh Qh, γ * ‖y‖ ≤
      ‖(stokesDiscreteMixedForm Ω Xh Qh - scaledIdealNavierStokesPressurePenalty Ω Xh Qh A) y‖)
    (x : Pair X Q) :
    let i := stokesConformingPair Ω hX (show Qh ≤ Q from inf_le_right)
    let Ac := stokesDiscreteMixedForm Ω X Q
    let row := fun (y z : Pair Xh Qh) =>
      stokesDiscreteMixedForm Ω Xh Qh y z - scaledIdealNavierStokesPressurePenalty Ω Xh Qh A y z =
        Ac x (i z)
    ∃ y : Pair Xh Qh, (∀ z, row y z) ∧
      ‖i y - x‖ ≤ (1 + ‖Ac‖ / γ) *
        (Metric.infDist x.fst (Set.range (Submodule.inclusion hX)) +
          Metric.infDist x.snd (Set.range (Submodule.inclusion
            (show stokesRectangleCoarseMeanZero A ≤ Q from inf_le_right)))) ∧
      ∀ w : Pair Xh Qh, (∀ z, row w z) → w = y := by
  let Qc := stokesRectangleCoarseMeanZero A
  let i := stokesConformingPair Ω hX (show Qh ≤ Q from inf_le_right)
  let ic := stokesConformingPair Ω hX (show Qc ≤ Q from inf_le_right)
  let j := stokesConformingPair Ω (show Xh ≤ Xh from le_rfl) (coarse_le_fine A)
  let Ac := stokesDiscreteMixedForm Ω X Q
  let Ah := stokesDiscreteMixedForm Ω Xh Qh
  let C := scaledIdealNavierStokesPressurePenalty Ω X Q A
  let Ch := scaledIdealNavierStokesPressurePenalty Ω Xh Qh A
  let W := ic.toLinearMap.range
  let : FiniteDimensional ℝ Qh :=
    Submodule.finiteDimensional_of_le (show Qh ≤ (stokesRectanglePZeroExpansion M).range from inf_le_left)
  let : FiniteDimensional ℝ (Pair Xh Qh) :=
    (WithLp.linearEquiv 1 ℝ (Xh × Qh)).symm.finiteDimensional
  have hW : W ≤ i.toLinearMap.range := by
    rintro w ⟨v, rfl⟩
    exact ⟨j v, rfl⟩
  have hC (w : W) : C w = 0 := by
    obtain ⟨v, hv⟩ := w.property
    have hp : ((w.val).snd : P) ∈ stokesRectangleMacroelementPressureSpace A := by
      have hs : ((ic v).snd : P) = (w.val.snd : P) :=
        congrArg (fun t : Pair X Q => (t.snd : P)) hv
      exact hs ▸ (show ((ic v).snd : P) ∈ stokesRectangleMacroelementPressureSpace A from v.snd.property.1)
    apply ContinuousLinearMap.ext
    intro z
    change stokesRectangleMacroelementPressureForm A (1 / 4) (w.val.snd : P) (z.snd : P) = 0
    rw [stokesRectangleMacroelementPressureForm_eq_zero_of_mem A _ hp, zero_apply]
  have hform (y z : Pair Xh Qh) : Ac (i y) (i z) - C (i y) (i z) = Ah y z - Ch y z := rfl
  have hres : (Ac - C).bilinearComp i.toContinuousLinearMap i.toContinuousLinearMap = Ah - Ch := by
    apply ContinuousLinearMap.ext
    intro y
    apply ContinuousLinearMap.ext
    intro z
    exact hform y z
  have hb (y : Pair Xh Qh) : γ * ‖y‖ ≤
      ‖((Ac - C).bilinearComp i.toContinuousLinearMap i.toContinuousLinearMap) y‖ :=
    (congrArg (fun F : Pair Xh Qh →L[ℝ] Pair Xh Qh →L[ℝ] ℝ => γ * ‖y‖ ≤ ‖F y‖) hres).mpr (hB y)
  obtain ⟨y, hy, he, hu⟩ := NonlinearGalerkin.existsUnique_stabilized_linearGalerkin_isometric
    i Ac C W hW hC hγ hb x
  refine ⟨y, fun z => (hform y z).symm.trans (hy z), ?_, ?_⟩
  · have hdist := stokesConformingPair_infDist Ω hX (show Qc ≤ Q from inf_le_right) x
    exact he.trans_eq (congrArg ((1 + ‖Ac‖ / γ) * ·) hdist)
  · intro w hw
    exact hu w (fun z => (hform w z).trans (hw z))

end
end ElmanSilvesterWathen.Chapter08
