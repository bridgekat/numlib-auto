/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SemianalyticClosure

/-!
# Semianalytic graphs on closed domains
-/

open Set

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem semianalytic_univ : IsSemianalytic (univ : Set E) := by
  simpa using isSemianalytic_setOf_eq
    (analyticOnNhd_const (v := (0 : ℝ)) (s := (univ : Set E)))
      (analyticOnNhd_const (v := (0 : ℝ)))

/-- Semianalytic sets are closed under finite indexed unions. -/
theorem IsSemianalytic.iUnion_finite {ι : Type*} [Finite ι] {S : ι → Set E}
    (hS : ∀ i, IsSemianalytic (S i)) : IsSemianalytic (⋃ i, S i) := by
  classical
  have h (s : Finset ι) : IsSemianalytic (⋃ i ∈ s, S i) := by
    induction s using Finset.induction_on with
    | empty => simpa using isSemianalytic_empty (E := E)
    | insert j J hj h =>
        rw [Finset.set_biUnion_insert]
        exact (hS j).union h
  let := Fintype.ofFinite ι
  simpa using h Finset.univ

/-- Semianalytic sets are closed under finite indexed intersections. -/
theorem IsSemianalytic.iInter_finite {ι : Type*} [Finite ι] {S : ι → Set E}
    (hS : ∀ i, IsSemianalytic (S i)) : IsSemianalytic (⋂ i, S i) := by
  classical
  have h (s : Finset ι) : IsSemianalytic (⋂ i ∈ s, S i) := by
    induction s using Finset.induction_on with
    | empty => simpa using semianalytic_univ (E := E)
    | insert j J hj h =>
        rw [Finset.set_biInter_insert]
        exact (hS j).inter h
  let := Fintype.ofFinite ι
  simpa using h Finset.univ

/-- An analytic scalar function on a closed semianalytic domain has a
semianalytic graph there. -/
theorem isSemianalytic_graphOn_real_analytic {T : Set E} {f : E → ℝ}
    (hT : IsClosed T) (hs : IsSemianalytic T) (hf : AnalyticOnNhd ℝ f T) :
    IsSemianalytic (T.graphOn f) := by
  have ha : AnalyticOnNhd ℝ (fun p : E × ℝ => f p.1) (T ×ˢ (univ : Set ℝ)) :=
    hf.comp (analyticOnNhd_fst.mono (subset_univ _)) (fun _ hp => hp.1)
  convert isSemianalytic_closed_inter_setOf_eq (hT.prod isClosed_univ)
    (hs.prod semianalytic_univ) ha (analyticOnNhd_snd.mono (subset_univ _)) using 1
  ext ⟨x, y⟩
  simp only [mem_graphOn, mem_inter_iff, mem_prod, mem_univ, and_true, mem_ofPred_eq]

end RealAnalyticGeometry
