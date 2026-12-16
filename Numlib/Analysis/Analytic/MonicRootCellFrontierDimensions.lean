/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Instances.Sign
import Numlib.Analysis.Analytic.MonicRootRelationDimensions
import Numlib.Analysis.Analytic.SemianalyticSetClosure

/-!
# Dimension bounds for the boundaries of monic root cells
-/

open Bornology Filter Polynomial Set SignType
open scoped Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closure of a comparison cell outside the cell lies above the base
boundary or on a root over the base. For an equality cell it lies on a
root over the base boundary. -/
theorem monic_root_comparison_cell_closureDiff_subsets
    {S T : Set E} (hT : IsClosed T) (hST : S ⊆ T) (d : ℕ)
    (a : ℕ → analyticOnNhdSubring T)
    {n : ℕ} {b : E → Fin n → ℝ} (hb : ContinuousOn b S)
    (hr : ∀ x ∈ S, StrictMono (b x) ∧
      range (b x) = ((monicWithLowerCoefficients d (fun j => (a j).val x)).roots.toFinset : Set ℝ))
    (σ : Fin n → SignType) :
    let C : Set (E × ℝ) := {z | z.1 ∈ S ∧ ∀ i, sign (z.2 - b z.1 i) = σ i}
    let B := _root_.closure S \ S
    let p (z : E × ℝ) := (monicWithLowerCoefficients d (fun j => (a j).val z.1)).eval z.2
    (_root_.closure C \ C) ⊆ (B ×ˢ univ) ∪ {z | z.1 ∈ S ∧ p z = 0} ∧
      ((∃ i, σ i = 0) → (_root_.closure C \ C) ⊆ {z | z.1 ∈ B ∧ p z = 0}) := by
  dsimp only
  let δ (z : E × ℝ) (i : Fin n) := z.2 - b z.1 i
  let C : Set (E × ℝ) := {z | z.1 ∈ S ∧ ∀ i, sign (δ z i) = σ i}
  let B := _root_.closure S \ S
  let p (z : E × ℝ) := (monicWithLowerCoefficients d (fun j => (a j).val z.1)).eval z.2
  change (_root_.closure C \ C) ⊆ (B ×ˢ univ) ∪ {z | z.1 ∈ S ∧ p z = 0} ∧
    ((∃ i, σ i = 0) → (_root_.closure C \ C) ⊆ {z | z.1 ∈ B ∧ p z = 0})
  let A : Set (E × ℝ) := Prod.fst ⁻¹' S
  have hCA : C ⊆ A := fun _ hz => hz.1
  have hproj : MapsTo (Prod.fst : E × ℝ → E) (_root_.closure C) (_root_.closure S) :=
    closure_minimal (hCA.trans (preimage_mono subset_closure))
      (isClosed_closure.preimage continuous_fst)
  have hcont (i : Fin n) : ContinuousOn (fun z : E × ℝ => δ z i) A :=
    continuous_snd.continuousOn.sub
      (((continuous_apply i).comp_continuousOn hb).comp continuous_fst.continuousOn
        fun _ hz => hz)
  have hsgn (z : E × ℝ) (hz : z ∈ _root_.closure C) (hzS : z.1 ∈ S) (i : Fin n)
      (hnz : δ z i ≠ 0) : sign (δ z i) = σ i := by
    let : NeBot (𝓝[C] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
    have hδ : ContinuousWithinAt (fun w : E × ℝ => δ w i) C z :=
      (hcont i z hzS).mono hCA
    have hsign : ContinuousWithinAt (fun w : E × ℝ => sign (δ w i)) C z :=
      (continuousAt_sign_of_ne_zero hnz).comp_continuousWithinAt_of_eq hδ rfl
    exact isClosed_singleton.mem_of_tendsto hsign.tendsto
      ((eventually_mem_nhdsWithin (a := z) (s := C)).mono fun w hw => hw.2 i)
  have hpzero (z : E × ℝ) (hzS : z.1 ∈ S) : p z = 0 ↔ ∃ i, δ z i = 0 := by
    have h := (Polynomial.mem_roots (a := z.2) (monic_monicWithLowerCoefficients d
      (fun j => (a j).val z.1)).ne_zero)
    have hr' : z.2 ∈ ((monicWithLowerCoefficients d (fun j => (a j).val z.1)).roots.toFinset :
        Set ℝ) ↔ p z = 0 := Multiset.mem_toFinset.trans h
    rw [← hr', ← (hr z.1 hzS).2]
    simp only [mem_range, δ, sub_eq_zero, eq_comm]
  constructor
  · rintro z ⟨hz, hnot⟩
    by_cases hzS : z.1 ∈ S
    · refine Or.inr ⟨hzS, ?_⟩
      by_contra hpz
      exact hnot ⟨hzS, fun i => hsgn z hz hzS i
        (fun hz0 => hpz ((hpzero z hzS).mpr ⟨i, hz0⟩))⟩
    · exact Or.inl ⟨⟨hproj hz, hzS⟩, mem_univ _⟩
  · rintro ⟨i, hi⟩ z ⟨hz, hnot⟩
    let : NeBot (𝓝[C] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
    have hzB : z.1 ∈ B := by
      refine ⟨hproj hz, ?_⟩
      intro hzS
      apply hnot
      have hz0 : δ z i = 0 := isClosed_singleton.mem_of_tendsto
        ((hcont i z hzS).mono hCA).tendsto
        ((eventually_mem_nhdsWithin (a := z) (s := C)).mono fun w hw =>
          sign_eq_zero_iff.mp ((hw.2 i).trans hi))
      refine ⟨hzS, fun j => ?_⟩
      by_cases hji : j = i
      · subst j
        exact (sign_eq_zero_iff.mpr hz0).trans hi.symm
      · refine hsgn z hz hzS j fun hzj => hji ((hr z.1 hzS).1.injective ?_)
        exact (sub_eq_zero.mp hzj).symm.trans (sub_eq_zero.mp hz0)
    have hmaps : MapsTo (Prod.fst : E × ℝ → E) (T ×ˢ (univ : Set ℝ)) T := fun _ hw => hw.1
    have hp : AnalyticOnNhd ℝ p (T ×ˢ (univ : Set ℝ)) := by
      simp only [p, eval_monicWithLowerCoefficients]
      have hsum : AnalyticOnNhd ℝ
          (fun z : E × ℝ => ∑ j ∈ Finset.range d, (a j).val z.1 * z.2 ^ j)
          (T ×ˢ (univ : Set ℝ)) := by
        refine Finset.analyticOnNhd_fun_sum _ fun j _ => ?_
        exact ((a j).property.comp analyticOnNhd_fst hmaps).mul
          (analyticOnNhd_snd.pow j)
      exact (analyticOnNhd_snd.pow d).fun_add hsum
    have hpc : ContinuousWithinAt p C z :=
      (hp z ⟨closure_minimal hST hT (hproj hz), mem_univ _⟩).continuousAt.continuousWithinAt
    exact ⟨hzB, isClosed_singleton.mem_of_tendsto hpc.tendsto
      ((eventually_mem_nhdsWithin (a := z) (s := C)).mono fun w hw =>
        (hpzero w hw.1).mpr ⟨i, sign_eq_zero_iff.mp ((hw.2 i).trans hi)⟩)⟩

/-- The boundary outside a bounded monic comparison cell has dimension at
most the base dimension bound if the base boundary has a smaller bound.
For an equality cell the smaller bound also holds on its boundary. -/
theorem _root_.Set.HasFiniteEmbeddedAnalyticCoverOfDimensionLE.monic_root_cell_closureDiff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S T : Set E} {k : ℕ} (hS : S.HasFiniteEmbeddedAnalyticCoverOfDimensionLE k)
    (hSs : IsSemianalytic S) (hSb : IsBounded S)
    (hT : IsClosed T) (hTs : IsSemianalytic T) (hST : S ⊆ T)
    (d : ℕ) (a : ℕ → analyticOnNhdSubring T)
    {n : ℕ} {b : E → Fin n → ℝ} (hb : ContinuousOn b S)
    (hcount : ∀ x ∈ S,
      (monicWithLowerCoefficients d (fun j => (a j).val x)).roots.toFinset.card = n)
    (hr : ∀ x ∈ S, StrictMono (b x) ∧
      range (b x) = ((monicWithLowerCoefficients d (fun j => (a j).val x)).roots.toFinset : Set ℝ))
    (σ : Fin n → SignType)
    (hC : IsBounded {z : E × ℝ | z.1 ∈ S ∧ ∀ i, sign (z.2 - b z.1 i) = σ i})
    (hB : (_root_.closure S \ S).HasFiniteEmbeddedAnalyticCoverOfDimensionLE (k - 1)) :
    let C : Set (E × ℝ) := {z | z.1 ∈ S ∧ ∀ i, sign (z.2 - b z.1 i) = σ i}
    let D := _root_.closure C \ C
    D.HasFiniteEmbeddedAnalyticCoverOfDimensionLE k ∧
      ((∃ i, σ i = 0) → D.HasFiniteEmbeddedAnalyticCoverOfDimensionLE (k - 1)) := by
  dsimp only
  let C : Set (E × ℝ) := {z | z.1 ∈ S ∧ ∀ i, sign (z.2 - b z.1 i) = σ i}
  let D := _root_.closure C \ C
  let B := _root_.closure S \ S
  let R (U : Set E) : Set (E × ℝ) :=
    {z | z.1 ∈ U ∧ (monicWithLowerCoefficients d (fun j => (a j).val z.1)).eval z.2 = 0}
  change D.HasFiniteEmbeddedAnalyticCoverOfDimensionLE k ∧
    ((∃ i, σ i = 0) → D.HasFiniteEmbeddedAnalyticCoverOfDimensionLE (k - 1))
  have hCs : IsSemianalytic C := isSemianalytic_monic_root_comparison_cell
    hT hTs hSs hST d a hcount hr σ
  have hDs : IsSemianalytic D := hCs.closure.sdiff hCs
  have hDb : IsBounded D := hC.closure.subset sdiff_subset
  obtain ⟨hsub, hsubEq⟩ := monic_root_comparison_cell_closureDiff_subsets hT hST d a hb hr σ
  have hR : (R S).HasFiniteEmbeddedAnalyticCoverOfDimensionLE k :=
    hS.monic_root_relation hSs hSb hT hTs hST d a
  have hProd : (B ×ˢ (univ : Set ℝ)).HasFiniteEmbeddedAnalyticCoverOfDimensionLE k := by
    by_cases hk : k = 0
    · have hfin : S.Finite := (show S.HasFiniteEmbeddedAnalyticCoverOfDimensionLE 0 from
        hk ▸ hS).finite_of_zero
      have hBempty : B = ∅ := by simp only [B, hfin.isClosed.closure_eq, sdiff_self]
      rw [hBempty, empty_prod]
      exact HasFiniteEmbeddedAnalyticCoverOfDimensionLE.empty k
    · simpa only [Module.finrank_self, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)] using
        (hB.prod_univ (F := ℝ))
  refine ⟨(hProd.union hR).of_isSemianalytic_subset hDs hDb hsub, fun hEq => ?_⟩
  have hRs : (R B).HasFiniteEmbeddedAnalyticCoverOfDimensionLE (k - 1) :=
    hB.monic_root_relation (hSs.closure.sdiff hSs) (hSb.closure.subset sdiff_subset)
      hT hTs (sdiff_subset.trans (closure_minimal hST hT)) d a
  exact hRs.of_isSemianalytic_subset hDs hDb (hsubEq hEq)

end RealAnalyticGeometry
