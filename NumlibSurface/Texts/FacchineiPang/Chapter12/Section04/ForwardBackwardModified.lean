/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.ForwardBackwardModified
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section04.ForwardBackward

/-!
# Modified forward–backward estimates

The minimum-norm value of a graph is taken at points of its domain in
Lemma 12.4.12 and Proposition 12.4.14.
-/

open ConvexAnalysis Set
open scoped InnerProductSpace

namespace FacchineiPang.Chapter12

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Lemma 12.4.11** of [facchinei2003finite]. The modified step obeys
the projected squared-distance inequality and the exact descent identity.
The last pairing has a strong-monotonicity lower bound when available. -/
theorem lemma_12_4_11 {A : SetRel E E} {B : E → E} {D X : Set E}
    {x a : E} {c : ℝ} (hA : IsMaximalMonotoneRel (innerₗ E) A)
    (hB : IsMaximalMonotoneRel (innerₗ E) {p : E × E | p.1 ∈ D ∧ p.2 = B p.1})
    (hAD : Prod.fst '' (A : Set (E × E)) ⊆ D) (_hXD : X ⊆ D) (_hx : x ∈ D)
    (hcl : IsClosed X) (hX : Convex ℝ X) (hc : 0 < c)
    (haX : a ∈ X) (ha : (a, 0) ∈ addOperatorRel A B) :
    let p := equation_12_4_2 hA B hc x
    let z := p - c • (B p - B x)
    ∃ η ≥ (0 : ℝ),
      ‖bestApprox X z - a‖ ^ 2 ≤ ‖z - a‖ ^ 2 ∧
      ‖z - a‖ ^ 2 = ‖x - a‖ ^ 2 + c ^ 2 * ‖B p - B x‖ ^ 2 -
        ‖p - x‖ ^ 2 - 2 * c * η ∧
      (∀ μ > 0, IsStronglyMonotoneRelWith (addOperatorRel A B) μ →
        μ * ‖p - a‖ ^ 2 ≤ η) :=
  modifiedForwardBackward_decrease hA hB.1 hAD hcl hX hc haX ha

/-- **Lemma 12.4.12** of [facchinei2003finite]. At a point of the backward
domain, the minimum-norm sum value bounds the scaled forward–backward
displacement. -/
theorem lemma_12_4_12 {A : SetRel E E} {B : E → E} {x : E} {c : ℝ}
    (hA : IsMaximalMonotoneRel (innerₗ E) A) (hc : 0 < c)
    (hx : x ∈ Prod.fst '' (A : Set (E × E))) :
    ∃ u ∈ {v | (x, v) ∈ addOperatorRel A B},
      IsMinOn norm {v | (x, v) ∈ addOperatorRel A B} u ∧
      c⁻¹ * ‖equation_12_4_2 hA B hc x - x‖ ≤ ‖u‖ := by
  let S := {v | (x, v) ∈ addOperatorRel A B}
  have hScl : IsClosed S := by
    change IsClosed ((fun v : E => (x, v - B x)) ⁻¹' (A : Set (E × E)))
    exact hA.isClosed.preimage (continuous_const.prodMk (continuous_id.sub continuous_const))
  have hSne : S.Nonempty := by
    obtain ⟨⟨y, w⟩, hw, rfl⟩ := hx
    exact ⟨w + B y, by simpa [S, addOperatorRel] using hw⟩
  obtain ⟨u, hu, hmin⟩ := exists_minimum_norm_of_isClosed hScl hSne
  exact ⟨u, hu, hmin, norm_forwardBackward_step_le_of_mem hA hc hu⟩

/-- **Proposition 12.4.14** of [facchinei2003finite]. A maximal
strongly monotone graph has a unique zero. On its domain, the distance
to that zero is bounded by a constant times the minimum graph norm. -/
theorem proposition_12_4_14 {T : SetRel E E} {μ : ℝ}
    (hT : IsMaximalMonotoneRel (innerₗ E) T)
    (hμ : 0 < μ) (hs : IsStronglyMonotoneRelWith T μ) :
    ∃ a, (a, 0) ∈ T ∧ (∀ z, (z, 0) ∈ T → z = a) ∧
      ∃ C > (0 : ℝ), ∀ x ∈ Prod.fst '' (T : Set (E × E)),
        ∃ u ∈ {v | (x, v) ∈ T}, IsMinOn norm {v | (x, v) ∈ T} u ∧ ‖x - a‖ ≤ C * ‖u‖ := by
  obtain ⟨a, ha, huniq⟩ := hs.existsUnique_zero hμ hT
  refine ⟨a, ha, huniq, μ⁻¹, inv_pos.mpr hμ, fun x hx => ?_⟩
  let S := {v | (x, v) ∈ T}
  have hScl : IsClosed S := by
    change IsClosed ((fun v : E => (x, v)) ⁻¹' (T : Set (E × E)))
    exact hT.isClosed.preimage (continuous_const.prodMk continuous_id)
  have hSne : S.Nonempty := by
    obtain ⟨⟨y, w⟩, hw, rfl⟩ := hx
    exact ⟨w, hw⟩
  obtain ⟨u, hu, hmin⟩ := exists_minimum_norm_of_isClosed hScl hSne
  exact ⟨u, hu, hmin, hs.norm_sub_le_of_mem hμ ha hu⟩

end FacchineiPang.Chapter12
