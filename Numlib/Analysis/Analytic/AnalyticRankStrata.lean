/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Numlib.Analysis.Analytic.SemianalyticClosure

/-!
# Semianalytic rank strata of analytic linear maps
-/

open Module Set
open scoped BigOperators

namespace RealAnalyticGeometry

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem rank_ge_iff_exists_independent_basis_images {ι : Type*} [Finite ι]
    (b : Basis ι ℝ E) (L : E →L[ℝ] F) (k : ℕ) :
    k ≤ Module.finrank ℝ L.range ↔
      ∃ j : Fin k → ι, LinearIndependent ℝ (fun i => L (b (j i))) := by
  classical
  let v : ι → L.range := fun i => ⟨L (b i), ⟨b i, rfl⟩⟩
  have hspan : Submodule.span ℝ (range v) = ⊤ := by
    have he : Submodule.map L.range.subtype (Submodule.span ℝ (range v)) = L.range := by
      rw [Submodule.map_span, ← range_comp, show (L.range.subtype ∘ v) = L ∘ b from rfl,
        range_comp]
      change Submodule.span ℝ (Set.image (L : E →ₗ[ℝ] F) (range b)) = L.range
      rw [Submodule.span_image, b.span_eq, Submodule.map_top]
    exact (Submodule.map_injective_of_injective L.range.subtype_injective)
      (he.trans (Submodule.map_subtype_top L.range).symm)
  constructor
  · intro hk
    obtain ⟨t, ht, hts, htli⟩ := exists_linearIndependent ℝ (range v)
    have htfin : t.Finite := (finite_range v).subset ht
    let : Fintype t := htfin.fintype
    have hcard : Fintype.card t = Module.finrank ℝ L.range := by
      rw [← finrank_span_eq_card htli, Subtype.range_coe, hts, hspan, finrank_top]
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := t)
      (by simpa only [Fintype.card_fin, hcard] using hk)
    choose j hj using fun i : Fin k => ht (e i).property
    refine ⟨j, ?_⟩
    have hli := htli.comp e e.injective
    have heq : (fun i : Fin k => v (j i)) = fun i => (e i : L.range) :=
      funext hj
    have hli' : LinearIndependent ℝ (fun i => v (j i)) := heq.symm ▸ hli
    exact hli'.map' L.range.subtype (LinearMap.ker_eq_bot.mpr L.range.subtype_injective)
  · rintro ⟨j, hj⟩
    have hli : LinearIndependent ℝ (fun i => v (j i)) :=
      LinearIndependent.of_comp L.range.subtype hj
    simpa using hli.fintype_card_le_finrank

private theorem analyticOnNhd_det_real_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Set X} {v : X → ι → F} (hv : ∀ i, AnalyticOnNhd ℝ (fun x => v x i) T) :
    AnalyticOnNhd ℝ (fun x => (Matrix.gram ℝ (v x)).det) T := by
  classical
  simp only [Matrix.det_apply]
  refine Finset.analyticOnNhd_fun_sum _ fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  apply analyticOnNhd_const.mul
  refine Finset.analyticOnNhd_fun_prod _ fun i _ => ?_
  change AnalyticOnNhd ℝ (fun x => inner ℝ (v x (σ i)) (v x i)) T
  have hn {a : X → F} (ha : AnalyticOnNhd ℝ a T) :
      AnalyticOnNhd ℝ (fun x => ‖a x‖ ^ 2) T :=
    analyticOnNhd_norm_sq.comp ha (mapsTo_univ _ _)
  have h := (analyticOnNhd_const (v := (1 / 2 : ℝ)) (s := T)).mul
    (((hn ((hv (σ i)).add (hv i))).sub (hn (hv (σ i)))).sub (hn (hv i)))
  convert h using 1
  ext x
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [norm_add_sq_real]
  ring

/-- A nonnegative analytic function which is positive exactly where the
rank meets the specified lower bound. -/
theorem exists_analyticOnNhd_rank_test {T : Set X} {L : X → E →L[ℝ] F}
    (hL : AnalyticOnNhd ℝ L T) (k : ℕ) :
    ∃ q : X → ℝ, AnalyticOnNhd ℝ q T ∧ (∀ x, 0 ≤ q x) ∧
      ∀ x, 0 < q x ↔ k ≤ Module.finrank ℝ (L x).range := by
  classical
  let b := Module.finBasis ℝ E
  let D (j : Fin k → Fin (Module.finrank ℝ E)) (x : X) :=
    (Matrix.gram ℝ (fun i => L x (b (j i)))).det
  let q (x : X) := ∑ j, D j x ^ 2
  have hA (j : Fin k → Fin (Module.finrank ℝ E)) : AnalyticOnNhd ℝ (D j) T :=
    analyticOnNhd_det_real_gram (v := fun x i => L x (b (j i))) fun i =>
      ((ContinuousLinearMap.apply ℝ F (b (j i))).analyticOnNhd univ).comp hL (mapsTo_univ _ _)
  have hn (x : X) : 0 ≤ q x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨q, Finset.analyticOnNhd_fun_sum _ fun j _ => (hA j).pow 2, hn, ?_⟩
  intro x
  rw [rank_ge_iff_exists_independent_basis_images b]
  simp only [← Matrix.det_gram_ne_zero_iff_linearIndependent]
  constructor
  · intro hx
    by_contra! h
    have hzero : q x = 0 := Finset.sum_eq_zero fun j _ => by simp [D, h j]
    exact hx.ne' hzero
  · rintro ⟨j, hj⟩
    have hle : D j x ^ 2 ≤ q x := Finset.single_le_sum (f := fun j => D j x ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    exact (sq_pos_of_ne_zero hj).trans_le hle

/-- Rank at least a given integer is a semianalytic condition for an analytic
family of linear operators on a closed semianalytic domain. -/
theorem isSemianalytic_rank_ge_of_analyticOnNhd {T : Set X} (hT : IsClosed T)
    (hTs : IsSemianalytic T) {L : X → E →L[ℝ] F}
    (hL : AnalyticOnNhd ℝ L T) (k : ℕ) :
    IsSemianalytic {x ∈ T | k ≤ Module.finrank ℝ (L x).range} := by
  classical
  let b := Module.finBasis ℝ E
  let U (j : Fin k → Fin (Module.finrank ℝ E)) :=
    {x ∈ T | (Matrix.gram ℝ (fun i => L x (b (j i)))).det ≠ 0}
  have he : {x ∈ T | k ≤ Module.finrank ℝ (L x).range} = ⋃ j, U j := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, U, Matrix.det_gram_ne_zero_iff_linearIndependent]
    rw [rank_ge_iff_exists_independent_basis_images b]
    constructor
    · rintro ⟨hx, j, hj⟩
      exact ⟨j, hx, hj⟩
    · rintro ⟨j, hx, hj⟩
      exact ⟨hx, j, hj⟩
  rw [he]
  suffices h : IsSemianalytic
      (⋃ j ∈ (Finset.univ : Finset (Fin k → Fin (Module.finrank ℝ E))), U j) by
    simpa using h
  refine IsSemianalytic.biUnion_finset fun j _ => ?_
  have hg := analyticOnNhd_det_real_gram
    (v := fun x i => L x (b (j i))) fun i =>
      ((ContinuousLinearMap.apply ℝ F (b (j i))).analyticOnNhd univ).comp hL (mapsTo_univ _ _)
  have hs := isSemianalytic_closed_inter_setOf_eq hT hTs hg (analyticOnNhd_const (v := (0 : ℝ)))
  convert hTs.sdiff hs using 1
  ext x
  simp only [U, mem_ofPred_eq, mem_sdiff, mem_inter_iff]
  tauto

/-- Each exact rank stratum of an analytic family of linear operators is
semianalytic on a closed semianalytic domain. -/
theorem isSemianalytic_rank_eq_of_analyticOnNhd {T : Set X} (hT : IsClosed T)
    (hTs : IsSemianalytic T) {L : X → E →L[ℝ] F}
    (hL : AnalyticOnNhd ℝ L T) (k : ℕ) :
    IsSemianalytic {x ∈ T | Module.finrank ℝ (L x).range = k} := by
  convert (isSemianalytic_rank_ge_of_analyticOnNhd hT hTs hL k).sdiff
    (isSemianalytic_rank_ge_of_analyticOnNhd hT hTs hL (k + 1)) using 1
  ext x
  simp only [mem_ofPred_eq, mem_sdiff]
  symm
  constructor
  · rintro ⟨⟨hx, hr⟩, hn⟩
    exact ⟨hx, le_antisymm (Nat.lt_succ_iff.mp (not_le.mp (fun h => hn ⟨hx, h⟩))) hr⟩
  · rintro ⟨hx, hr⟩
    exact ⟨⟨hx, hr.ge⟩, fun h => by omega⟩

end RealAnalyticGeometry
