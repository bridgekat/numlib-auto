/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PlanarWitnessReduction
import Numlib.Analysis.Analytic.QuadraticProjection
import Numlib.Analysis.Analytic.ScalarFiberArcLift

/-!
# Analytic curve selection on quadratic fibers over a two-dimensional base
-/

open Bornology Filter Polynomial Set SignType Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem analyticOnNhd_eval₂_coefficient_functions {T : Set E}
    (q : Polynomial (analyticOnNhdSubring T)) :
    AnalyticOnNhd ℝ (fun z : E × ℝ => q.eval₂ (evalAnalyticOnNhdSubring T z.1) z.2)
      (T ×ˢ (univ : Set ℝ)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1
    funext z
    exact Polynomial.eval₂_add _ _
  | monomial d c =>
    simp only [Polynomial.eval₂_monomial]
    have hfst : AnalyticOnNhd ℝ (Prod.fst : E × ℝ → E) (T ×ˢ (univ : Set ℝ)) :=
      analyticOnNhd_fst.mono (subset_univ _)
    exact (c.property.comp hfst (fun _ hz => hz.1)).mul
      ((analyticOnNhd_snd.mono (subset_univ _)).pow _)

/-- Points in a real scalar fiber defined by a quadratic equation and a
Boolean combination of polynomial signs. -/
def quadraticSignSet (T : Set E) {ι : Type*}
    (b c : analyticOnNhdSubring T) (q : ι → Polynomial (analyticOnNhdSubring T))
    (P : (ι → SignType) → Prop) : Set (E × ℝ) :=
  {z | z.1 ∈ T ∧ z.2 ^ 2 + b.val z.1 * z.2 + c.val z.1 = 0 ∧
    P (fun i => sign ((q i).eval₂ (evalAnalyticOnNhdSubring T z.1) z.2))}

/-- A closed semianalytic base and analytic coefficients give a
semianalytic quadratic sign set upstairs. -/
theorem isSemianalytic_quadraticSignSet {T : Set E} {ι : Type*} [Finite ι]
    (hT : IsClosed T) (hTs : IsSemianalytic T)
    (b c : analyticOnNhdSubring T) (q : ι → Polynomial (analyticOnNhdSubring T))
    (P : (ι → SignType) → Prop) : IsSemianalytic (quadraticSignSet T b c q P) := by
  let U := T ×ˢ (univ : Set ℝ)
  have hU : IsClosed U := hT.prod isClosed_univ
  have hUniv : IsSemianalytic (univ : Set ℝ) := by
    simpa using (isSemianalytic_empty (E := ℝ)).compl
  have hUs : IsSemianalytic U := hTs.prod hUniv
  let G (z : E × ℝ) := z.2 ^ 2 + b.val z.1 * z.2 + c.val z.1
  have hfst : AnalyticOnNhd ℝ (Prod.fst : E × ℝ → E) U :=
    analyticOnNhd_fst.mono (subset_univ _)
  have hsnd : AnalyticOnNhd ℝ (Prod.snd : E × ℝ → ℝ) U :=
    analyticOnNhd_snd.mono (subset_univ _)
  have hG : AnalyticOnNhd ℝ G U := ((hsnd.pow 2).add
    ((b.property.comp hfst (fun _ hz => hz.1)).mul hsnd)).add
      (c.property.comp hfst (fun _ hz => hz.1))
  have hQ : IsSemianalytic (U ∩ {z | P
      (fun i => sign ((q i).eval₂ (evalAnalyticOnNhdSubring T z.1) z.2))}) := by
    apply isSemianalytic_closed_set_of_sign_tests (ι := ι)
      hU hUs (fun i => analyticOnNhd_eval₂_coefficient_functions (q i))
    intro x _ y _ he
    rw [funext he]
  have hZ := isSemianalytic_closed_inter_setOf_eq hU hUs hG
    (analyticOnNhd_const (v := (0 : ℝ)))
  have he : quadraticSignSet T b c q P =
      (U ∩ {z | G z = 0}) ∩ (U ∩ {z | P
        (fun i => sign ((q i).eval₂ (evalAnalyticOnNhdSubring T z.1) z.2))}) := by
    ext z
    simp only [quadraticSignSet, G, U, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true]
    tauto
  exact he.symm ▸ hZ.inter hQ

/-- A bounded quadratic sign set over a base of dimension at most two
admits analytic curve selection at the missing distinguished root. -/
theorem hasAnalyticArcWithinAt_quadraticSignSet
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E ≤ 2) {T : Set E} {ι : Type*} [Finite ι]
    (hT : IsClosed T) (hTs : IsSemianalytic T)
    (b c : analyticOnNhdSubring T) (q : ι → Polynomial (analyticOnNhdSubring T))
    (P : (ι → SignType) → Prop) (hb₀ : b.val 0 = 0) (hc₀ : c.val 0 = 0)
    (hBound : IsBounded (quadraticSignSet T b c q P))
    (hcl : (0, 0) ∈ closure (quadraticSignSet T b c q P))
    (hmiss : (0, 0) ∉ quadraticSignSet T b c q P) :
    HasAnalyticArcWithinAt (quadraticSignSet T b c q P) (0, 0) := by
  let S := quadraticSignSet T b c q P
  have hS : IsSemianalytic S := isSemianalytic_quadraticSignSet hT hTs b c q P
  have hT₀ : (0 : E) ∈ T := by
    have hsub : S ⊆ T ×ˢ (univ : Set ℝ) := fun _ hz => ⟨hz.1, mem_univ _⟩
    exact (closure_minimal hsub (hT.prod isClosed_univ) hcl).1
  have hprojEq : Prod.fst '' S = T ∩ {x | ∃ y : ℝ, y ^ 2 + b.val x * y + c.val x = 0 ∧
      P (fun i => sign ((q i).eval₂ (evalAnalyticOnNhdSubring T x) y))} := by
    ext x
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy, hP⟩, rfl⟩
      exact ⟨hx, y, hy, hP⟩
    · rintro ⟨hx, y, hy, hP⟩
      exact ⟨(x, y), ⟨hx, hy, hP⟩, rfl⟩
  have hProj : IsSemianalytic (Prod.fst '' S) :=
    hprojEq.symm ▸ isSemianalytic_quadratic_projection hT hTs b c q P
  have hProjcl : (0 : E) ∈ closure (Prod.fst '' S) :=
    mem_closure_image continuous_fst.continuousAt hcl
  have hProjmiss : (0 : E) ∉ Prod.fst '' S := by
    rintro ⟨⟨x, y⟩, hyS, rfl⟩
    have hy : y ^ 2 = 0 := by simpa only [hb₀, hc₀, zero_mul, add_zero] using hyS.2.1
    exact hmiss ((pow_eq_zero_iff two_ne_zero).mp hy ▸ hyS)
  have hArc := hProj.hasAnalyticArcWithinAt_of_finrank_le_two hE hProjcl hProjmiss
  let a (j : ℕ) := if j = 0 then c.val else b.val
  have ha (j : ℕ) (_hj : j < 2) : ContinuousAt (a j) 0 := by
    dsimp only [a]
    split_ifs
    · exact (c.property 0 hT₀).continuousAt
    · exact (b.property 0 hT₀).continuousAt
  have ha₀ (j : ℕ) (_hj : j < 2) : a j 0 = 0 := by
    dsimp only [a]
    split_ifs <;> assumption
  have hzero (z : E × ℝ) (hz : z ∈ S) :
      z.2 ^ 2 + ∑ j ∈ Finset.range 2, a j z.1 * z.2 ^ j = 0 := by
    have he := hz.2.1
    change z.2 ^ 2 + b.val z.1 * z.2 + c.val z.1 = 0 at he
    simpa [a, Finset.sum_range_succ, add_assoc, add_comm, add_left_comm] using he
  exact hS.hasAnalyticArcWithinAt_of_prepared_scalar_projection hBound (by decide) ha ha₀ hzero
    hArc

end RealAnalyticGeometry
