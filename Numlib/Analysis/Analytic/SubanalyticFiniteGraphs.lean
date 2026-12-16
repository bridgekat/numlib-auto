/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Order.Lattice
import Numlib.Analysis.Analytic.ArcFrontierComplement
import Numlib.Analysis.Analytic.SemianalyticSetClosure
import Numlib.Analysis.Analytic.SubanalyticGraphOperations

/-!
# Finite piecewise analytic graphs and finite subanalytic suprema
-/

open Metric Set

namespace RealAnalyticGeometry

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A graph obtained from finitely many analytic formulas on semianalytic
pieces is semianalytic when each formula extends across the piece closure. -/
theorem isSemianalytic_graphOn_of_finite_analytic_pieces
    {ι : Type*} (I : Finset ι) {D : Set E} {D₀ : ι → Set E}
    (hD : D = ⋃ i ∈ I, D₀ i) (hS : ∀ i ∈ I, IsSemianalytic (D₀ i))
    {f : E → F} {g : ι → E → F}
    (hg : ∀ i ∈ I, AnalyticOnNhd ℝ (g i) (closure (D₀ i)))
    (he : ∀ i ∈ I, EqOn f (g i) (D₀ i)) :
    IsSemianalytic (D.graphOn f) := by
  have hEq : D.graphOn f = ⋃ i ∈ I, (D₀ i).graphOn (g i) := by
    ext z
    simp only [mem_graphOn, hD, mem_iUnion₂]
    constructor
    · rintro ⟨⟨i, hi, hx⟩, hy⟩
      exact ⟨i, hi, hx, (he i hi hx).symm.trans hy⟩
    · rintro ⟨i, hi, hx, hy⟩
      exact ⟨⟨i, hi, hx⟩, (he i hi hx).trans hy⟩
  rw [hEq]
  refine IsSemianalytic.biUnion_finset fun i hi => ?_
  have h₀ := isSemianalytic_graphOn_analytic_of_isClosed isClosed_closure
    (hS i hi).closure (hg i hi)
  have h₁ : (D₀ i).graphOn (g i) = (closure (D₀ i)).graphOn (g i) ∩ Prod.fst ⁻¹' D₀ i := by
    ext z
    simp only [mem_graphOn, mem_inter_iff, mem_preimage]
    exact ⟨fun h => ⟨⟨subset_closure h.1, h.2⟩, h.1⟩,
      fun h => ⟨h.2, h.1.2⟩⟩
  exact h₁ ▸ h₀.inter ((hS i hi).preimage analyticOnNhd_fst)

/-- The maximum of two real coordinates has a semianalytic graph. -/
theorem isSemianalytic_graph_max_coordinates :
    IsSemianalytic (univ.graphOn (fun p : ℝ × ℝ => max p.1 p.2)) := by
  have h₁ : AnalyticOnNhd ℝ (fun z : (ℝ × ℝ) × ℝ => z.1.1) univ :=
    analyticOnNhd_fst.comp analyticOnNhd_fst (mapsTo_univ _ _)
  have h₂ : AnalyticOnNhd ℝ (fun z : (ℝ × ℝ) × ℝ => z.1.2) univ :=
    analyticOnNhd_snd.comp analyticOnNhd_fst (mapsTo_univ _ _)
  have hL := (isSemianalytic_setOf_le h₂ h₁).inter (isSemianalytic_setOf_eq h₁ analyticOnNhd_snd)
  have hR := (isSemianalytic_setOf_le h₁ h₂).inter (isSemianalytic_setOf_eq h₂ analyticOnNhd_snd)
  convert hL.union hR using 1
  ext z
  simp only [mem_graphOn, mem_univ, true_and, mem_union, mem_inter_iff, mem_ofPred_eq]
  rcases le_total z.1.1 z.1.2 with h | h
  · rw [max_eq_right h]
    constructor
    · intro h'
      exact Or.inr ⟨h, h'⟩
    · rintro (⟨h', hp⟩ | ⟨_, hp⟩)
      · exact (h.antisymm h').symm.trans hp
      · exact hp
  · rw [max_eq_left h]
    constructor
    · intro h'
      exact Or.inl ⟨h, h'⟩
    · rintro (⟨_, hp⟩ | ⟨h', hp⟩)
      · exact hp
      · exact (h'.antisymm h).trans hp

/-- A continuous subanalytic pair has subanalytic coordinatewise maximum on
a compact test set. -/
theorem isSubanalytic_graphOn_max_of_compact {X : Set E} {f g : E → ℝ}
    (hX : IsCompact X) (hf : ContinuousOn f X) (hg : ContinuousOn g X)
    (hfs : IsSubanalytic (X.graphOn f)) (hgs : IsSubanalytic (X.graphOn g)) :
    IsSubanalytic (X.graphOn (fun x => max (f x) (g x))) :=
  isSubanalytic_graphOn_postcomp_of_compact (f := fun x => (f x, g x))
    (g := fun z : ℝ × ℝ => max z.1 z.2) hX (hf.prodMk hg)
    (continuous_fst.max continuous_snd).continuousOn (isSubanalytic_graph_pair hfs hgs)
    isSemianalytic_graph_max_coordinates.isSubanalytic

/-- The supremum of a nonempty finite family of continuous subanalytic
functions has a subanalytic graph. -/
theorem isSubanalytic_graphOn_finset_sup' {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (I : Finset ι) (hI : I.Nonempty)
    (f : ι → H → ℝ) (hf : ∀ i ∈ I, Continuous (f i))
    (hfs : ∀ i ∈ I, IsSubanalytic (univ.graphOn (f i))) :
    IsSubanalytic (univ.graphOn (fun x => I.sup' hI (fun i => f i x))) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hI).elim
  | insert i J hi ih =>
    by_cases hJ : J.Nonempty
    · have hS := ih hJ (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (fun j hj => hfs j (Finset.mem_insert_of_mem hj))
      have hC : Continuous (fun x => J.sup' hJ (fun j => f j x)) :=
        Continuous.finset_sup'_apply hJ fun j hj => hf j (Finset.mem_insert_of_mem hj)
      apply isSubanalytic_graphOn_of_local_compact_graphs
      intro x
      let X := closedBall x 1
      have hXs : IsSubanalytic X := (isSemianalytic_closedBall _ _).isSubanalytic
      have hXi := isSubanalytic_graphOn_restrict hXs (subset_univ _)
        (hfs i (Finset.mem_insert_self _ _))
      have hXJ := isSubanalytic_graphOn_restrict hXs (subset_univ _) hS
      have hM := isSubanalytic_graphOn_max_of_compact (isCompact_closedBall x 1)
        (hf i (Finset.mem_insert_self _ _)).continuousOn hC.continuousOn hXi hXJ
      have he : (fun y : H => (insert i J).sup' hI (fun j => f j y)) =
          fun y => max (f i y) (J.sup' hJ (fun j => f j y)) := by
        funext y
        exact Finset.sup'_insert hJ (fun j => f j y)
      rw [he]
      exact hM
    · have he : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
      subst J
      have he : (fun y : H => (insert i (∅ : Finset ι)).sup' hI (fun j => f j y)) = f i := by
        funext y
        simp only [Finset.insert_empty, Finset.sup'_singleton]
      rw [he]
      exact hfs i (Finset.mem_insert_self _ _)

end RealAnalyticGeometry
