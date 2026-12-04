/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.EmbeddedAnalyticDimensionCovers
import Numlib.Analysis.Analytic.OrderedRootComparisonCells
import Numlib.Analysis.Analytic.PolynomialSignStrata
import Numlib.Analysis.Analytic.RootMultiplicityContinuity

/-!
# Dimension bounds for real roots of monic families
-/

open Bornology Polynomial Set SignType

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The real-root relation of a monic analytic-coefficient family over a
bounded semianalytic base has a finite cover of the same dimension bound
as the base. -/
theorem _root_.Set.HasFiniteEmbeddedAnalyticCoverOfDimensionLE.monic_root_relation
    {S T : Set E} {k : ℕ} (hS : S.HasFiniteEmbeddedAnalyticCoverOfDimensionLE k)
    (hSs : IsSemianalytic S) (hb : IsBounded S) (hT : IsClosed T) (hTs : IsSemianalytic T)
    (hST : S ⊆ T) (d : ℕ) (a : ℕ → analyticOnNhdSubring T) :
    HasFiniteEmbeddedAnalyticCoverOfDimensionLE
      {z : E × ℝ | z.1 ∈ S ∧ (monicWithLowerCoefficients d (fun j => (a j).val z.1)).eval z.2 = 0}
      k := by
  classical
  let p (x : E) := monicWithLowerCoefficients d (fun j => (a j).val x)
  let R (V : Set E) : Set (E × ℝ) := {z | z.1 ∈ V ∧ (p z.1).eval z.2 = 0}
  change (R S).HasFiniteEmbeddedAnalyticCoverOfDimensionLE k
  obtain ⟨C, hC, heC, hcount⟩ :=
    exists_finite_semianalytic_root_strata hT hTs (fun _ : Unit => d) (fun _ => a)
  have heS : R S = ⋃ V ∈ C, R (S ∩ V) := by
    ext z
    constructor
    · intro hz
      obtain ⟨V, hV, hzV⟩ := mem_iUnion₂.mp (heC ▸ hST hz.1)
      exact mem_iUnion₂.mpr ⟨V, hV, ⟨hz.1, hzV⟩, hz.2⟩
    · intro hz
      obtain ⟨V, hV, hzV⟩ := mem_iUnion₂.mp hz
      exact ⟨hzV.1.1, hzV.2⟩
  rw [heS]
  apply HasFiniteEmbeddedAnalyticCoverOfDimensionLE.biUnion_finset
  intro V hV
  obtain ⟨D, hD, heD⟩ := hS.of_isSemianalytic_subset (hSs.inter (hC V hV))
    (hb.subset inter_subset_left) inter_subset_left
  have heV : R (S ∩ V) = ⋃ U ∈ D, R U := by
    ext z
    simp only [R, heD, mem_ofPred_eq, mem_iUnion₂]
    constructor
    · rintro ⟨⟨U, hU, hzU⟩, hz⟩
      exact ⟨U, hU, hzU, hz⟩
    · rintro ⟨U, hU, hzU, hz⟩
      exact ⟨⟨U, hU, hzU⟩, hz⟩
  rw [heV]
  apply HasFiniteEmbeddedAnalyticCoverOfDimensionLE.biUnion_finset
  intro U hU
  obtain ⟨hUs, hUp, n, hn, hchart⟩ := hD U hU
  have hUV : U ⊆ S ∩ V := heD.symm ▸ subset_iUnion₂_of_subset U hU subset_rfl
  have hUT : U ⊆ T := hUV.trans (inter_subset_left.trans hST)
  obtain ⟨m, l, hcounts⟩ := hcount V hV ()
  have hm (x : E) (hx : x ∈ U) : (p x).roots.toFinset.card = m :=
    (hcounts x (hUV hx).2).1
  have hl (x : E) (hx : x ∈ U) : (p x).roots.card = l :=
    (hcounts x (hUV hx).2).2
  obtain ⟨b, hbcont, hroots⟩ := exists_ordered_real_roots_with_analytic_germs
    d (fun j _ => (a j).property.mono hUT) hl hm
  let G (i : Fin m) := U.graphOn (fun x => b x i)
  have hp0 (x : E) : p x ≠ 0 := (monic_monicWithLowerCoefficients _ _).ne_zero
  have heG : R U = ⋃ i ∈ (Finset.univ : Finset (Fin m)), G i := by
    ext z
    simp only [R, G, mem_ofPred_eq, mem_iUnion₂, Finset.mem_univ, mem_graphOn]
    constructor
    · rintro ⟨hz, hroot⟩
      have hzmem : z.2 ∈ (p z.1).roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hp0 z.1)).mpr hroot)
      have hzRange : z.2 ∈ range (b z.1) := (hroots z.1 hz).2.1.symm ▸
        (show z.2 ∈ ((p z.1).roots.toFinset : Set ℝ) from hzmem)
      obtain ⟨i, hi⟩ := hzRange
      exact ⟨i, trivial, hz, hi⟩
    · rintro ⟨i, _, hz, he⟩
      refine ⟨hz, ?_⟩
      rw [← he]
      have hi : b z.1 i ∈ ((p z.1).roots.toFinset : Set ℝ) :=
        (hroots z.1 hz).2.1 ▸ mem_range_self i
      exact (Polynomial.mem_roots (hp0 z.1)).mp (Multiset.mem_toFinset.mp hi)
  rw [heG]
  apply HasFiniteEmbeddedAnalyticCoverOfDimensionLE.biUnion_finset
  intro i _
  apply HasFiniteEmbeddedAnalyticCoverOfDimensionLE.mono _ hn
  apply HasFiniteEmbeddedAnalyticCoverOfDimensionLE.of_piece
  · let q := monicWithLowerCoefficients d a
    have hmap (x : E) : q.map (evalAnalyticOnNhdSubring T x) = p x := by
      change (monicWithLowerCoefficients d a).map (evalAnalyticOnNhdSubring T x) = p x
      rw [Polynomial.map_monicWithLowerCoefficients]
      rfl
    have hrootEval (x : E) (hx : x ∈ U) (j : Fin m) :
        q.eval₂ (evalAnalyticOnNhdSubring T x) (b x j) = 0 := by
      rw [← Polynomial.eval_map, hmap]
      have hj : b x j ∈ ((p x).roots.toFinset : Set ℝ) :=
        (hroots x hx).2.1 ▸ mem_range_self j
      exact (Polynomial.mem_roots (hp0 x)).mp (Multiset.mem_toFinset.mp hj)
    convert isSemianalytic_vertical_comparison_cell_of_polynomial_roots hT hTs hUs hUT q
      (fun x _ => hmap x ▸ hp0 x) (fun x hx => hmap x ▸ hm x hx)
      (fun x hx => ⟨(hroots x hx).1, hrootEval x hx⟩) (fun s => s i = 0) using 1
    ext z
    simp only [G, mem_graphOn, mem_ofPred_eq, sign_eq_zero_iff, sub_eq_zero]
    exact and_congr_right (fun _ => eq_comm)
  · exact hUp.image _ (continuousOn_id.prodMk ((continuous_apply i).comp_continuousOn hbcont))
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := mem_graphOn.mp hxy
    change b x i = y at hy
    subst y
    exact (hchart x hx).graphOn hx (fun z hz => (hroots z hz).2.2 i)

end RealAnalyticGeometry
