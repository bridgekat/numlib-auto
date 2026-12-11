/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.RealOpenInjection
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section06.WeakUnivalence

/-!
# Weak univalence on the Euclidean line
-/

open Bornology Filter Metric Set Topology
open scoped Pointwise

namespace FacchineiPang.Chapter03

local notation "Line" => EuclideanSpace ℝ (Fin 1)

private theorem openEmbedding_approximation_of_weaklyUnivalent_one {f : Line → Line}
    (hf : IsWeaklyUnivalentOn f univ) :
    ∃ G : ℕ → Line → Line, (∀ n, IsOpenEmbedding (G n)) ∧
      ∀ S : Set Line, IsBounded S → TendstoUniformlyOn G f atTop S := by
  obtain ⟨_, G, hG, hlim⟩ := hf
  refine ⟨G, fun n ↦ isOpenEmbedding_of_continuous_injective_euclidean_one
    (continuousOn_univ.mp (hG n).1) (injOn_univ.mp (hG n).2), fun S ↦ hlim S (subset_univ _)⟩

/-- **Corollary 3.6.5** of [facchinei2003finite] in one Euclidean dimension.
The intermediate value theorem gives the open-embedding property needed for
the approximation argument. -/
theorem corollary_3_6_5_euclidean_one_degree_free
    {f : Line → Line} (hf : IsWeaklyUnivalentOn f univ) (hne : (f ⁻¹' {0}).Nonempty) :
    let S := f ⁻¹' {0}
    (IsCompact S → IsConnected S) ∧
      (∀ a ∈ S, IsOpen ((Subtype.val : S → Line) ⁻¹' {a}) → S = {a}) ∧
      (IsCompact S → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        (∀ h : Line → Line, IsWeaklyUnivalentOn h univ →
          (∀ x ∈ closure (S + ball 0 ε), ‖h x - f x‖ ≤ δ) →
          (h ⁻¹' {0}).Nonempty ∧ h ⁻¹' {0} ⊆ S + ball 0 ε ∧ IsConnected (h ⁻¹' {0})) ∧
        IsCompact {x | ‖f x‖ ≤ δ}) := by
  obtain ⟨G, hG, hlim⟩ := openEmbedding_approximation_of_weaklyUnivalent_one hf
  obtain ⟨hconn, hiso, hstab⟩ := corollary_3_6_5_of_openEmbedding_approximation
    (continuousOn_univ.mp hf.1) hG hlim hne
  refine ⟨hconn, hiso, fun hc ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hloc, hlevel⟩ := hstab hc ε hε
  refine ⟨δ, hδ, fun h hh hclose ↦ ?_, hlevel⟩
  obtain ⟨H, hH, hHlim⟩ := openEmbedding_approximation_of_weaklyUnivalent_one hh
  exact hloc h H (continuousOn_univ.mp hh.1) hH hHlim hclose

end FacchineiPang.Chapter03
