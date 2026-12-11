/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.ImplicitResidual
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section06.ErrorBounds

/-!
# Distance bounds for implicit complementarity
-/

open Complementarity Metric Set

namespace FacchineiPang.Chapter06

variable {n m p : ℕ}

local notation "E" => EuclideanSpace ℝ ((Fin n ⊕ Fin n) ⊕ Fin m)
local notation "W" => EuclideanSpace ℝ (Fin p)

/-- The implication from compact power comparison to the Hölder bound in
**Proposition 6.6.6** of [facchinei2003finite]. The residual and distance
are the two scalar functions to which the comparison is applied. -/
theorem proposition_6_6_6_of_compact_comparison {H : E → W} {T : Set E}
    (hcompare : (∀ x ∈ T, implicitOrthantResidual H x = 0 →
      infDist x (implicitOrthantSolutions H) = 0) →
      ∃ ρ > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ x ∈ T,
        ρ * |infDist x (implicitOrthantSolutions H)| ^ N ≤ |implicitOrthantResidual H x|) :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x ∈ T,
      infDist x (implicitOrthantSolutions H) ≤ c * (implicitOrthantResidual H x) ^ γ := by
  have hr := isResidual_implicitOrthantResidual H
  obtain ⟨ρ, hρ, N, hN, hb⟩ :=
    hcompare fun x _ hx ↦ infDist_zero_of_mem ((hr.2 x).mp hx)
  exact corollary_6_6_4_of_power_comparison hρ hN fun x hx ↦
    by simpa only [abs_of_nonneg infDist_nonneg, abs_of_nonneg (hr.1 x)] using hb x hx

/-- For a continuous implicit field on a compact test set, sufficiently
small residual implies arbitrarily small distance to the solution set. -/
theorem proposition_6_6_6_qualitative {H : E → W} {T : Set E}
    (hH : Continuous H) (hT : IsCompact T) :
    ∀ η > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ x ∈ T, implicitOrthantResidual H x < ε →
      infDist x (implicitOrthantSolutions H) < η := by
  intro η hη
  let B := T ∩ {x | η ≤ infDist x (implicitOrthantSolutions H)}
  have hB : IsCompact B := hT.inter_right (isClosed_le continuous_const (continuous_infDist_pt _))
  have hr := isResidual_implicitOrthantResidual H
  have hpos (x : E) (hx : x ∈ B) : 0 < implicitOrthantResidual H x := by
    refine lt_of_le_of_ne (hr.1 x) fun he ↦ ?_
    have hz := infDist_zero_of_mem ((hr.2 x).mp he.symm)
    exact hη.not_ge (hz ▸ hx.2)
  obtain ⟨ε, hε, hbound⟩ :=
    hB.exists_forall_le' (continuous_implicitOrthantResidual hH).continuousOn hpos
  refine ⟨ε, hε, fun x hx hsmall ↦ ?_⟩
  by_contra! hn
  exact hsmall.not_ge (hbound x ⟨hx, hn⟩)

end FacchineiPang.Chapter06
