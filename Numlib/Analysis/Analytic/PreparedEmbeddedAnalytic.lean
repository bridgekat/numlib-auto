/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.EmbeddedAnalyticCovers
import Numlib.Analysis.Analytic.EmbeddedAnalyticSignCovers
import Numlib.Analysis.Analytic.PolynomialSignStrata
import Numlib.Analysis.Analytic.RegularSemianalyticDecomposition

/-!
# Local embedded analytic covers for prepared polynomial signs
-/

open Polynomial Set SignType
open scoped BigOperators Polynomial

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Finite embedded analytic covers of the horizontal root-count strata
give finite embedded analytic covers of every prepared sign predicate on a
common vertical cylinder. -/
theorem exists_embedded_analytic_covers_of_bounded_monic_signs {T : Set E} {ι : Type*} [Finite ι]
    (hT : IsClosed T) (hTs : IsSemianalytic T) (l u : ℝ)
    (d : ι → ℕ) (a : ι → ℕ → analyticOnNhdSubring T)
    (hbase : ∀ C : Finset (Set E), (∀ V ∈ C, IsSemianalytic V) →
      ∃ W : Set E, IsOpen W ∧ (0 : E) ∈ W ∧ W ⊆ T ∧
        ∀ V ∈ C, (V ∩ W).HasFiniteEmbeddedAnalyticCover) :
    ∃ W : Set E, IsOpen W ∧ (0 : E) ∈ W ∧ W ⊆ T ∧
      ∀ P : (ι → SignType) → Prop,
        {z : E × ℝ | z.1 ∈ W ∧ z.2 ∈ Ioo l u ∧
          P (fun i => sign ((monicWithLowerCoefficients (d i)
            (fun j => (a i j).val z.1)).eval z.2))}.HasFiniteEmbeddedAnalyticCover := by
  have hbase' (C : Finset (Set E)) (hC : ∀ V ∈ C, IsSemianalytic V) :
      ∃ W : Set E, IsOpen W ∧ (0 : E) ∈ W ∧ W ⊆ T ∧
        ∀ V ∈ C, (V ∩ W).HasFiniteRegularAnalyticCover := by
    obtain ⟨V, hV, hV₀, hVT, _⟩ := hbase C hC
    obtain ⟨W, hW, hW₀, hWV, hWc⟩ :=
      exists_finite_regular_analytic_covers_near C hC 0 (hV.mem_nhds hV₀)
    exact ⟨W, hW, hW₀, hWV.trans hVT, hWc⟩
  obtain ⟨W, hW, hW₀, hWT, hC⟩ :=
    exists_regular_analytic_covers_of_bounded_monic_signs hT hTs l u d a hbase'
  exact ⟨W, hW, hW₀, hWT, fun P => (hC P).hasFiniteEmbeddedAnalyticCover⟩

end RealAnalyticGeometry
