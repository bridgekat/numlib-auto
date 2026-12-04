/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Numlib.Analysis.Analytic.AnalyticBoundaryBarrier
import Numlib.Analysis.Analytic.AnalyticFiberCriticalSet

/-!
# A boundary barrier attains a critical value in every nonempty fiber
-/

open Bornology Filter Set Topology

namespace RealAnalyticGeometry

variable {E F H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The critical points of an analytic boundary barrier meet each projection
fiber when tangent vectors on that fiber extend to differentiable arcs. -/
theorem image_analyticFiberCriticalSet_eq_of_boundary_barrier
    {S : Set E} (hb : IsBounded S) {G : E → F} (L : E →L[ℝ] H)
    {g : E → ℝ} (hg : AnalyticOnNhd ℝ g (closure S))
    (hpos : ∀ x ∈ S, 0 < g x) (hzero : ∀ x ∈ closure S \ S, g x = 0)
    (harc : ∀ x ∈ S, ∀ v : E, fderiv ℝ G x v = 0 → L v = 0 →
      ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ v 0 ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S ∧ L (γ t) = L x) :
    L '' analyticFiberCriticalSet S G L g = L '' S := by
  refine subset_antisymm (image_mono fun _ hx => hx.1) ?_
  rintro y ⟨a, ha, rfl⟩
  let T := L ⁻¹' {L a}
  have hT : IsClosed T := isClosed_singleton.preimage L.continuous
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_inter_of_boundary_barrier hg.continuousOn hpos hzero
    (hb.isCompact_closure.inter_right hT) ⟨a, ha, rfl⟩
  refine ⟨x, ⟨hx.1, ?_⟩, hx.2⟩
  intro v hGv hLv
  obtain ⟨γ, hγ0, hγ', hγ⟩ := harc x hx.1 v hGv hLv
  have hlocal : IsLocalMax (g ∘ γ) 0 := by
    filter_upwards [hγ] with t ht
    change g (γ t) ≤ g (γ 0)
    rw [hγ0]
    exact hmax ⟨ht.1, ht.2.trans hx.2⟩
  have hd : HasDerivAt (g ∘ γ) (fderiv ℝ g x v) 0 :=
    (hg x (subset_closure hx.1)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ' hγ0.symm
  exact hlocal.hasDerivAt_eq_zero hd

end RealAnalyticGeometry
