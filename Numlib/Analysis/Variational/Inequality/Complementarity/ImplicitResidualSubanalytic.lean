/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticGraphOperations
import Numlib.Analysis.Variational.Inequality.Complementarity.ImplicitResidual

/-!
# Subanalytic graphs for the implicit orthant residual
-/

open ErrorBound Metric RealAnalyticGeometry Set

namespace Complementarity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

local notation "V" => EuclideanSpace ℝ ι
local notation "X" => EuclideanSpace ℝ ((ι ⊕ ι) ⊕ κ)

/-- The coordinatewise negative-part map has a subanalytic graph. -/
theorem isSubanalytic_graph_negativePart : IsSubanalytic (univ.graphOn (negativePart : V → V)) := by
  let p (i : ι) (q : V × V) := (-(q.1 i), q.2 i)
  have hp (i : ι) : AnalyticOnNhd ℝ (p i) univ := by
    let L : V →L[ℝ] ℝ := EuclideanSpace.proj i
    have h₁ : AnalyticOnNhd ℝ (fun q : V × V ↦ L q.1) univ :=
      (L.analyticOnNhd _).comp analyticOnNhd_fst (mapsTo_univ _ _)
    have h₂ : AnalyticOnNhd ℝ (fun q : V × V ↦ L q.2) univ :=
      (L.analyticOnNhd _).comp analyticOnNhd_snd (mapsTo_univ _ _)
    exact h₁.neg.prod h₂
  convert IsSubanalytic.iInter_finite (fun i ↦
    isSemianalytic_graph_posPart.isSubanalytic.preimage (hp i)) using 1
  ext q
  simp only [mem_graphOn, mem_univ, true_and, mem_iInter, mem_preimage, p]
  exact ⟨fun h i ↦ congrArg (fun w : V ↦ w i) h, fun h ↦ PiLp.ext h⟩

/-- A continuous implicit field with a subanalytic graph induces a continuous
residual whose graph is subanalytic. -/
theorem isSubanalytic_graph_implicitOrthantResidual {H : X → W}
    (hH : Continuous H) (hHs : IsSubanalytic (univ.graphOn H)) :
    IsSubanalytic (univ.graphOn (implicitOrthantResidual H)) := by
  apply isSubanalytic_graphOn_of_local_compact_graphs
  intro x
  let B := closedBall x 1
  have hB : IsCompact B := isCompact_closedBall x 1
  have hBs : IsSubanalytic B := (isSemianalytic_closedBall x 1).isSubanalytic
  let P : X →L[ℝ] V := implicitPrimalBlock
  let D : X →L[ℝ] V := implicitDualBlock
  have hneg (L : X →L[ℝ] V) : IsSubanalytic (B.graphOn (negativePart ∘ L)) :=
    isSubanalytic_graphOn_precomp hBs (L.analyticOnNhd _) (mapsTo_univ _ _)
      isSubanalytic_graph_negativePart
  have h₁ : IsSubanalytic (B.graphOn (fun y ↦ ‖H y‖)) :=
    isSubanalytic_graphOn_postcomp_of_compact hB hH.continuousOn continuous_norm.continuousOn
      (isSubanalytic_graphOn_restrict hBs (subset_univ _) hHs)
      isSemianalytic_graph_norm.isSubanalytic
  have hp : Continuous (negativePart ∘ P) := continuous_negativePart.comp P.continuous
  have hd : Continuous (negativePart ∘ D) := continuous_negativePart.comp D.continuous
  have h₂ : IsSubanalytic (B.graphOn (fun y ↦ ‖negativePart (P y)‖)) :=
    isSubanalytic_graphOn_postcomp_of_compact hB hp.continuousOn continuous_norm.continuousOn
      (hneg P) isSemianalytic_graph_norm.isSubanalytic
  have h₃ : IsSubanalytic (B.graphOn (fun y ↦ ‖negativePart (D y)‖)) :=
    isSubanalytic_graphOn_postcomp_of_compact hB hd.continuousOn continuous_norm.continuousOn
      (hneg D) isSemianalytic_graph_norm.isSubanalytic
  have hi : AnalyticOnNhd ℝ (fun y ↦ inner ℝ (P y) (D y)) univ := by
    intro y _
    exact ((innerSL ℝ).analyticAt_bilinear (P y, D y)).comp₂ (P.analyticAt y) (D.analyticAt y)
  have h₄ := isSubanalytic_graph_abs
    (isSubanalytic_graphOn_restrict hBs (subset_univ _)
      (isSemianalytic_graph_real_analytic hi).isSubanalytic)
  change IsSubanalytic (B.graphOn
    (fun y ↦ ‖H y‖ + ‖negativePart (P y)‖ + ‖negativePart (D y)‖ + |inner ℝ (P y) (D y)|))
  exact isSubanalytic_graphOn_add_of_compact hB
    ((hH.norm.add hp.norm).add hd.norm).continuousOn
    (hi.continuousOn.mono (subset_univ _)).abs
    (isSubanalytic_graphOn_add_of_compact hB (hH.norm.add hp.norm).continuousOn hd.norm.continuousOn
      (isSubanalytic_graphOn_add_of_compact hB hH.norm.continuousOn hp.norm.continuousOn h₁ h₂)
      h₃) h₄

/-- The implicit orthant solution set is subanalytic for a continuous
subanalytic field. -/
theorem isSubanalytic_implicitOrthantSolutions {H : X → W} (hH : Continuous H)
    (hHs : IsSubanalytic (univ.graphOn H)) : IsSubanalytic (implicitOrthantSolutions H) := by
  have hU : IsSubanalytic (univ : Set X) := by
    have h' : IsSemianalytic {x : X | (0 : ℝ) = 0} :=
      isSemianalytic_setOf_eq analyticOnNhd_const analyticOnNhd_const
    simpa using h'.isSubanalytic
  have hZ : IsSubanalytic ({0} : Set ℝ) :=
    (isSemianalytic_setOf_eq analyticOnNhd_id analyticOnNhd_const).isSubanalytic
  have h := isSubanalytic_inter_preimage_of_isClosed isClosed_univ hU
    (continuous_implicitOrthantResidual hH).continuousOn
    (isSubanalytic_graph_implicitOrthantResidual hH hHs) hZ
  convert h using 1
  ext x
  simp only [univ_inter, mem_preimage, mem_singleton_iff]
  exact ((isResidual_implicitOrthantResidual H).2 x).symm

end Complementarity
