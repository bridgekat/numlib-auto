/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Semicontinuity.Defs
import Numlib.Nonlinear.Newton.Model

/-!
# Local linear Newton approximation schemes
-/

open Bornology Filter Metric Set Topology

namespace Newton

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : E → F} {T : E → Set (E →L[ℝ] F)} {a : E}

/-- A linear Newton approximation has nonempty compact model values,
upper hemicontinuity and the first-order model estimate. -/
structure IsLinearApproximationAt (G : E → F) (T : E → Set (E →L[ℝ] F)) (a : E) : Prop where
  locallyLipschitz : ∃ K : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith K G U
  approximation : ApproximationAt G (fun x ↦ (fun A : E →L[ℝ] F ↦ (A : E → F)) '' T x) a
  nonempty : ∀ x, (T x).Nonempty
  compact : ∀ x, IsCompact (T x)
  upperHemicontinuousAt : UpperHemicontinuousAt T a

/-- Upper hemicontinuity and compact model values give a local common
bound for every linear model. -/
theorem IsLinearApproximationAt.eventually_norm_le_models (h : IsLinearApproximationAt G T a) :
    ∃ C > 0, ∀ᶠ x in 𝓝 a, ∀ A ∈ T x, ‖A‖ ≤ C := by
  obtain ⟨M, hM, hbound⟩ := (h.compact a).isBounded.exists_pos_norm_le
  have hsub : T a ⊆ ball 0 (M + 1) := fun A hA ↦
    mem_ball_zero_iff.mpr ((hbound A hA).trans_lt (by linarith))
  have hN : ball (0 : E →L[ℝ] F) (M + 1) ∈ 𝓝ˢ (T a) :=
    mem_nhdsSet_iff_forall.mpr fun A hA ↦ isOpen_ball.mem_nhds (hsub hA)
  have he := (upperHemicontinuousAt_iff.mp h.upperHemicontinuousAt) _ hN
  exact ⟨M + 1, by positivity, he.mono fun x hx A hA ↦
    (mem_ball_zero_iff.mp (mem_of_mem_nhds ((mem_nhdsSet_iff_forall.mp hx) A hA))).le⟩

end Newton
