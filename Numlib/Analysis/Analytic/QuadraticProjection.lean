/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Algebra.Polynomial.QuadraticSignElimination
import Numlib.Analysis.Analytic.LocalSemianalyticGraphs
import Numlib.Analysis.Analytic.SemianalyticClosure

/-!
# Semianalytic projection of quadratic fibers
-/

open Set SignType

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem isSemianalytic_closed_inter_sign {T : Set E} {q : E → ℝ}
    (hT : IsClosed T) (hs : IsSemianalytic T) (hq : AnalyticOnNhd ℝ q T)
    (s : SignType) : IsSemianalytic (T ∩ {x | sign (q x) = s}) := by
  have heq := isSemianalytic_closed_inter_setOf_eq hT hs hq
    (analyticOnNhd_const : AnalyticOnNhd ℝ (fun _ : E => (0 : ℝ)) T)
  cases s with
  | zero => simpa only [zero_eq_zero, sign_eq_zero_iff] using heq
  | neg =>
    have hle := isSemianalytic_closed_inter_setOf_le hT hs hq
      (analyticOnNhd_const : AnalyticOnNhd ℝ (fun _ : E => (0 : ℝ)) T)
    convert hle.inter heq.compl using 1
    ext x
    simp only [neg_eq_neg_one, sign_eq_neg_one_iff, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    rw [lt_iff_le_and_ne]
    tauto
  | pos =>
    have hle := isSemianalytic_closed_inter_setOf_le hT hs
      (analyticOnNhd_const : AnalyticOnNhd ℝ (fun _ : E => (0 : ℝ)) T) hq
    convert hle.inter heq.compl using 1
    ext x
    simp only [pos_eq_one, sign_eq_one_iff, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    rw [lt_iff_le_and_ne, ne_comm]
    tauto

/-- A predicate on a closed semianalytic domain is semianalytic if finitely
many signs of locally analytic functions determine its truth value. -/
theorem isSemianalytic_closed_set_of_sign_tests {T : Set E} {ι : Type*} [Finite ι]
    {q : ι → E → ℝ} (hT : IsClosed T) (hs : IsSemianalytic T)
    (hq : ∀ i, AnalyticOnNhd ℝ (q i) T) {P : E → Prop}
    (hdet : ∀ x ∈ T, ∀ y ∈ T, (∀ i, sign (q i x) = sign (q i y)) → (P x ↔ P y)) :
    IsSemianalytic (T ∩ {x | P x}) := by
  classical
  let I := {s : ι → SignType // ∃ x ∈ T, P x ∧ ∀ i, sign (q i x) = s i}
  let S (s : I) := T ∩ ⋂ i, T ∩ {x | sign (q i x) = s.val i}
  have hS : ∀ s : I, IsSemianalytic (S s) := fun s =>
    hs.inter (IsSemianalytic.iInter_finite fun i =>
      isSemianalytic_closed_inter_sign hT hs (hq i) (s.val i))
  convert IsSemianalytic.iUnion_finite hS using 1
  ext x
  simp only [S, mem_iUnion, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hxP⟩
    exact ⟨⟨fun i => sign (q i x), x, hx, hxP, fun _ => rfl⟩,
      hx, fun _ => ⟨hx, rfl⟩⟩
  · rintro ⟨s, hx, hxs⟩
    obtain ⟨y, hy, hyP, hys⟩ := s.property
    exact ⟨hx, (hdet x hx y hy fun i => (hxs i).2.trans (hys i).symm).mpr hyP⟩

/-- The ring of real-valued coefficient functions analytic in a neighborhood
of every point of the domain. -/
def analyticOnNhdSubring (T : Set E) : Subring (E → ℝ) where
  carrier := {f | AnalyticOnNhd ℝ f T}
  zero_mem' := analyticOnNhd_const
  one_mem' := analyticOnNhd_const
  add_mem' := fun hf hg => hf.add hg
  neg_mem' := fun hf => hf.neg
  mul_mem' := fun hf hg => hf.mul hg

/-- Evaluation at a base point is a real specialization of the analytic
coefficient ring. -/
def evalAnalyticOnNhdSubring (T : Set E) (x : E) : analyticOnNhdSubring T →+* ℝ where
  toFun a := a.val x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Projecting away a real variable constrained by a monic quadratic
equation and finitely many polynomial sign tests preserves semianalyticity
when all coefficients are locally analytic on a closed semianalytic base.
The acceptance predicate may combine the signs by arbitrary Boolean tests. -/
theorem isSemianalytic_quadratic_projection {T : Set E} {ι : Type*} [Finite ι]
    (hT : IsClosed T) (hs : IsSemianalytic T)
    (b c : analyticOnNhdSubring T) (q : ι → Polynomial (analyticOnNhdSubring T))
    (P : (ι → SignType) → Prop) :
    IsSemianalytic (T ∩ {x | ∃ y : ℝ, y ^ 2 + b.val x * y + c.val x = 0 ∧
      P (fun i => sign ((q i).eval₂ (evalAnalyticOnNhdSubring T x) y))}) := by
  classical
  obtain ⟨F, hF⟩ := Polynomial.exists_finset_sign_tests_monicQuadratic b c q
  refine isSemianalytic_closed_set_of_sign_tests (ι := F)
    (q := fun a x => a.val.val x) hT hs (fun a => a.val.property) ?_
  intro x _ y _ hxy
  exact hF (evalAnalyticOnNhdSubring T x) (evalAnalyticOnNhdSubring T y)
    (fun a ha => hxy ⟨a, ha⟩) P

end RealAnalyticGeometry
