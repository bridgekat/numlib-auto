/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Monotonicity
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section03.Dual
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section04.Cone

/-!
# Strict feasibility of pseudomonotone complementarity

The strict feasibility, compact solvability and recession conditions for a
pseudomonotone conic complementarity problem are equivalent. The last condition
can be written using the transpose when the field is affine.
-/

open Filter Set ConvexAnalysis FacchineiPang.Chapter01
open scoped Pointwise Topology

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "D" => (PointedCone.dual (innerₗ E))

/-- **Theorem 2.4.4** of [facchinei2003finite]. For a continuous pseudomonotone conic
complementarity problem, strict feasibility is equivalent to compact nonempty solvability
with a solid dual, and to the trivial recession condition with a solid dual. -/
theorem theorem_2_4_4 (K : PointedCone ℝ E) (hcl : IsClosed (K : Set E)) (F : E → E)
    (hF : ContinuousOn F K) (hp : IsPseudoMonotoneOn F K) :
    List.TFAE [
      ∃ x, IsStrictlyFeasible K F x,
      (interior (D K : Set E)).Nonempty ∧
        ({x | definition_1_1_2 K F x} : Set E).Nonempty ∧
        IsCompact ({x | definition_1_1_2 K F x} : Set E),
      (interior (D K : Set E)).Nonempty ∧ (K : Set E) ∩ -(D (F '' K) : Set E) = {0}] := by
  have hK := (K : ConvexCone ℝ E).convex
  have hKne : (K : Set E).Nonempty := ⟨0, K.zero_mem⟩
  have heq : solutionSet (K : Set E) F = {x | definition_1_1_2 K F x} := by
    ext x
    exact proposition_1_1_3 (isCone_coe_pointedCone K) K.zero_mem
  tfae_have 1 → 2 := by
    rintro ⟨x, hx, hi⟩
    have hi' : F x ∈ interior (D (recessionCone (K : Set E)) : Set E) := by simpa using hi
    have hs := compact_nonempty_setOf_isVariationalInequalitySolution_of_mem_interior_dual
      hcl hK hF hp hx hi'
    change (solutionSet (K : Set E) F).Nonempty ∧ IsCompact (solutionSet (K : Set E) F) at hs
    rw [heq] at hs
    exact ⟨⟨F x, hi⟩, hs⟩
  tfae_have 2 → 3 := by
    rintro ⟨hi, hn, hc⟩
    refine ⟨hi, ?_⟩
    have hr := (theorem_2_3_16 hKne hcl hK hF hp).mp
      ⟨heq.symm ▸ hn, heq.symm ▸ hc.isBounded⟩
    simpa using hr
  tfae_have 3 → 1 := by
    rintro ⟨⟨w, hw⟩, h⟩
    have hpair (d : E) (hd : d ∈ recessionCone (K : Set E))
        (hn : ∀ y ∈ (K : Set E), inner ℝ (F y) d ≤ 0) : d = 0 := by
      have hdK : d ∈ (K : Set E) := by simpa using hd
      have hdD : d ∈ -(D (F '' K) : Set E) := by
        rw [Set.mem_neg, SetLike.mem_coe, PointedCone.mem_dual]
        simpa only [forall_mem_image, innerₗ_apply_apply, inner_neg_right, neg_nonneg] using hn
      exact mem_singleton_iff.mp (h ▸ (show d ∈ (K : Set E) ∩ -(D (F '' K) : Set E) from
        ⟨hdK, hdD⟩))
    have he := eventually_exists_isVariationalInequalitySolution_sub_of_recession
      hKne hcl hK hF hp hpair
    have ht : Tendsto (fun t : ℝ => t • w) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ => t • w) := continuous_id.smul continuous_const
      simpa only [zero_smul] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, x, hx⟩ := (eventually_mem_nhdsWithin.and (ht.eventually he)).exists
    have ht' : 0 < t := ht
    have hcp := (proposition_1_1_3 (isCone_coe_pointedCone K) K.zero_mem).mp hx
    obtain ⟨hxK, hxD, -⟩ := Complementarity.isSolution_iff.mp hcp
    have hint : t • w ∈ interior (D K : Set E) := by
      have heq := smul_coe_pointedCone (D K) t ht'
      rw [← heq, interior_smul₀ ht'.ne']
      exact smul_mem_smul_set hw
    have hplus : (D K : Set E) + (D K : Set E) ⊆ D K := by
      rintro _ ⟨u, hu, v, hv, rfl⟩
      exact (D K).add_mem hu hv
    refine ⟨x, hxK, interior_mono hplus (subset_interior_add_right ?_)⟩
    exact ⟨F x - t • w, hxD, t • w, hint, sub_add_cancel _ _⟩
  tfae_finish

/-- **Corollary 2.4.5** of [facchinei2003finite]. In the affine case, the recession test
on the full field image reduces to one inequality for the constant term and one dual
cone membership for the transpose. -/
theorem corollary_2_4_5 (K : PointedCone ℝ E) (hcl : IsClosed (K : Set E)) (q : E)
    (M : Matrix (Fin n) (Fin n) ℝ) (hp : IsPseudoMonotoneOn (equation_1_1_6 q M) K) :
    List.TFAE [
      ∃ x, IsStrictlyFeasible K (equation_1_1_6 q M) x,
      (interior (D K : Set E)).Nonempty ∧
        ({x | definition_1_1_2 K (equation_1_1_6 q M) x} : Set E).Nonempty ∧
        IsCompact ({x | definition_1_1_2 K (equation_1_1_6 q M) x} : Set E),
      (interior (D K : Set E)).Nonempty ∧
        ∀ d ∈ (K : Set E), M.transpose.toEuclideanLin d ∈ -(D K : Set E) →
          inner ℝ q d ≤ 0 → d = 0] := by
  let F := equation_1_1_6 q M
  have hF : Continuous F := continuous_const.add M.toEuclideanLin.continuous_of_finiteDimensional
  have h := theorem_2_4_4 K hcl F hF.continuousOn hp
  have hmem (d : E) : d ∈ -(D (F '' K) : Set E) ↔
      M.transpose.toEuclideanLin d ∈ -(D K : Set E) ∧ inner ℝ q d ≤ 0 := by
    rw [Set.mem_neg, SetLike.mem_coe, PointedCone.mem_dual, Set.mem_neg, SetLike.mem_coe,
      PointedCone.mem_dual]
    simp only [forall_mem_image, innerₗ_apply_apply, inner_neg_right, neg_nonneg]
    have ht (z : E) :
        inner ℝ z (M.transpose.toEuclideanLin d) = inner ℝ (M.toEuclideanLin z) d := by
      rw [M.toEuclideanLin_transpose_eq_adjoint, LinearMap.adjoint_inner_right]
    constructor
    · intro hall
      have hq : inner ℝ q d ≤ 0 := by
        simpa only [F, equation_1_1_6, map_zero, add_zero] using hall (x := 0) K.zero_mem
      refine ⟨fun z hz => ?_, hq⟩
      rw [ht]
      by_contra! hpos
      let t := (1 - inner ℝ q d) / inner ℝ (M.toEuclideanLin z) d
      have ht' : 0 ≤ t := div_nonneg (by linarith) hpos.le
      have huv := hall (K.smul_mem ht' hz)
      simp only [F, equation_1_1_6, map_smul, inner_add_left, real_inner_smul_left] at huv
      dsimp only [t] at huv
      rw [div_mul_cancel₀ _ hpos.ne'] at huv
      linarith
    · rintro ⟨hd, hq⟩ y hy
      change inner ℝ (q + M.toEuclideanLin y) d ≤ 0
      rw [inner_add_left, ← ht]
      exact add_nonpos hq (hd hy)
  have hc : (K : Set E) ∩ -(D (F '' K) : Set E) = {0} ↔
      ∀ d ∈ (K : Set E), M.transpose.toEuclideanLin d ∈ -(D K : Set E) →
        inner ℝ q d ≤ 0 → d = 0 := by
    constructor
    · intro heq d hd hM hq
      have hmemD : d ∈ (K : Set E) ∩ -(D (F '' K) : Set E) := ⟨hd, (hmem d).mpr ⟨hM, hq⟩⟩
      rw [heq] at hmemD
      exact hmemD
    · intro hz
      refine subset_antisymm (fun d hd => ?_) ?_
      · have he := (hmem d).mp hd.2
        exact mem_singleton_iff.mpr (hz d hd.1 he.1 he.2)
      · exact singleton_subset_iff.mpr ⟨K.zero_mem, (hmem 0).mpr (by simp)⟩
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 2 ↔ 3 := (h.out 2 3).trans (and_congr_right fun _ => hc)
  tfae_finish

/-- **Theorem 2.4.8** of [facchinei2003finite]. A strictly monotone continuous field
on a pointed closed convex cone is feasible exactly when it is strictly feasible.
Either condition gives a unique complementarity solution. -/
theorem theorem_2_4_8 (K : PointedCone ℝ E) (hcl : IsClosed (K : Set E))
    (hpoint : definition_2_4_2_pointed K) (F : E → E) (hF : ContinuousOn F K) :
    let Feasible := IsStrictlyMonotoneOn F K ∧ (equation_1_1_4 K F).Nonempty
    let StrictlyFeasible := IsStrictlyMonotoneOn F K ∧ ∃ x, IsStrictlyFeasible K F x
    (Feasible ↔ StrictlyFeasible) ∧
      (StrictlyFeasible → ∃! x, definition_1_1_2 K F x) := by
  dsimp only
  constructor
  · constructor
    · rintro ⟨hmono, z, hz⟩
      obtain ⟨hzK, hzD⟩ := Complementarity.mem_feasibleSet_iff.mp hz
      have hrec : (K : Set E) ∩ -(D (F '' K) : Set E) = {0} := by
        refine subset_antisymm (fun d hd => mem_singleton_iff.mpr ?_)
          (singleton_subset_iff.mpr ⟨K.zero_mem, by simp⟩)
        by_contra hne
        have hzd : z + d ∈ K := K.add_mem hzK hd.1
        have hd' := hmono hzd hzK (by simpa using hne)
        rw [add_sub_cancel_left, inner_sub_left] at hd'
        have hnonneg : 0 ≤ inner ℝ (F z) d := by
          rw [real_inner_comm d (F z)]
          exact PointedCone.mem_dual.mp hzD hd.1
        have hneg : inner ℝ (F (z + d)) d ≤ 0 := by
          have hp := PointedCone.mem_dual.mp (Set.mem_neg.mp hd.2)
            (mem_image_of_mem F hzd)
          simpa only [innerₗ_apply_apply, inner_neg_right, neg_nonneg] using hp
        linarith
      have himp : (interior (D K : Set E)).Nonempty ∧
          (K : Set E) ∩ -(D (F '' K) : Set E) = {0} → ∃ x, IsStrictlyFeasible K F x :=
        ((theorem_2_4_4 K hcl F hF hmono.isMonotoneOperatorOn.isPseudoMonotoneOn).out 3 1).mp
      exact ⟨hmono, himp ⟨(proposition_2_4_3 K hcl).2.mp hpoint, hrec⟩⟩
    · rintro ⟨hmono, x, hxK, hxD⟩
      exact ⟨hmono, x, Complementarity.mem_feasibleSet_iff.mpr ⟨hxK, interior_subset hxD⟩⟩
  · rintro ⟨hmono, hx⟩
    obtain ⟨_, ⟨x, hx⟩, _⟩ := ((theorem_2_4_4 K hcl F hF
      hmono.isMonotoneOperatorOn.isPseudoMonotoneOn).out 1 2).mp hx
    refine ⟨x, hx, fun y hy => ?_⟩
    have hvi (v : E) := proposition_1_1_3 (isCone_coe_pointedCone K) K.zero_mem (F := F) (x := v)
    exact (subsingleton_setOf_isVariationalInequalitySolution_of_strictlyMonotoneOn hmono)
      ((hvi y).mpr hy) ((hvi x).mpr hx)

end FacchineiPang.Chapter02
