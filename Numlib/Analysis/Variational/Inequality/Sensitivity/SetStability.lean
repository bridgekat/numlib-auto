/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Projection

/-!
# Semistability and stability of VI solution sets

A uniform perturbation estimate on open localizations is equivalent to a bound
for constant shifts and to an error bound expressed using the normal map.
-/

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F : E → E}

/-- Uniform semistability of the solution set in open localizations. The distance
inequality corresponds to a closed ball of perturbation radius, including radius zero. -/
def IsVariationalInequalitySemistable (K : Set E) (F : E → E) : Prop :=
  ∀ U, IsOpen U → {x | IsVariationalInequalitySolution F 0 0 K x} ⊆ U →
    ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ G : E → E, Continuous G →
      (∀ x ∈ K ∩ closure U, ‖G x - F x‖ < ε) →
      ∀ x ∈ U, IsVariationalInequalitySolution G 0 0 K x →
        infDist x {y | IsVariationalInequalitySolution F 0 0 K y} ≤
          c * sSup ((fun y => ‖G y - F y‖) '' (K ∩ closure U))

/-- Stability adds existence of a localized solution for every sufficiently
small continuous field perturbation. -/
def IsVariationalInequalityStable (K : Set E) (F : E → E) : Prop :=
  IsVariationalInequalitySemistable K F ∧
    ∀ U, IsOpen U → {x | IsVariationalInequalitySolution F 0 0 K x} ⊆ U →
      ∃ ε > (0 : ℝ), ∀ G : E → E, Continuous G →
        (∀ x ∈ K ∩ closure U, ‖G x - F x‖ < ε) →
        ∃ x ∈ U, IsVariationalInequalitySolution G 0 0 K x

/-- Semistability, the constant-shift error bound, and the normal-map error bound
are equivalent for a continuous VI field over a nonempty closed convex set. -/
theorem variationalInequalitySemistable_tfae [CompleteSpace E]
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K) (hF : Continuous F) :
    let S := {x | IsVariationalInequalitySolution F 0 0 K x}
    List.TFAE [IsVariationalInequalitySemistable K F,
      ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ q : E, ‖q‖ < ε → ∀ x : E,
        IsVariationalInequalitySolution (fun y => q + F y) 0 0 K x →
          infDist x S ≤ c * ‖q‖,
      ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ z : E, ‖variationalInequalityNormalMap K F z‖ < ε →
        infDist (bestApprox K z) S ≤ c * ‖variationalInequalityNormalMap K F z‖] := by
  dsimp only
  tfae_have 1 → 2 := by
    intro h
    obtain ⟨c, hc, ε, hε, h⟩ := h univ isOpen_univ (subset_univ _)
    refine ⟨c, hc, ε, hε, fun q hq x hx => ?_⟩
    have hG : Continuous (fun y => q + F y) := continuous_const.add hF
    have hQ (y : E) (_ : y ∈ K ∩ closure univ) : ‖q + F y - F y‖ < ε := by
      rwa [add_sub_cancel_right]
    have hh := h _ hG hQ x (mem_univ _) hx
    have hsingle : (fun y => ‖q + F y - F y‖) '' (K ∩ closure univ) = {‖q‖} := by
      simp only [add_sub_cancel_right, closure_univ, inter_univ]
      exact hne.image_const _
    simpa only [hsingle, csSup_singleton] using hh
  tfae_have 2 → 3 := by
    rintro ⟨c, hc, ε, hε, h⟩
    refine ⟨c, hc, ε, hε, fun z hz => ?_⟩
    let q := -variationalInequalityNormalMap K F z
    have hz0 : variationalInequalityNormalMap K (fun y => q + F y) z = 0 := by
      rw [variationalInequalityNormalMap_add_const]; simp [q]
    have hx := ((variationalInequalityNormalMap_eq_zero_iff hne hcl hK).mp hz0).1
    have hq : ‖q‖ = ‖variationalInequalityNormalMap K F z‖ := norm_neg _
    simpa only [hq] using h q (by rwa [hq]) _ hx
  tfae_have 3 → 1 := by
    rintro ⟨c, hc, ε, hε, h⟩ U hU hsub
    refine ⟨c, hc, ε, hε, fun G hG hGclose x hxU hx => ?_⟩
    let z := x - G x
    have hxK := (isVariationalInequalitySolution_zero_zero_iff.mp hx).1
    have hzNat := (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mp hx
    have hxP : bestApprox K z = x := (sub_eq_zero.mp hzNat).symm
    have he : variationalInequalityNormalMap K F z = F x - G x := by
      rw [variationalInequalityNormalMap, hxP]
      dsimp only [z]
      abel
    have hxDom : x ∈ K ∩ closure U := ⟨hxK, subset_closure hxU⟩
    have hze : ‖variationalInequalityNormalMap K F z‖ < ε := by
      rw [he, norm_sub_rev]; exact hGclose x hxDom
    have hdist := h z hze
    rw [hxP, he, norm_sub_rev] at hdist
    have hB : BddAbove ((fun y => ‖G y - F y‖) '' (K ∩ closure U)) := by
      refine ⟨ε, ?_⟩
      rintro v ⟨y, hy, heq⟩
      rw [← heq]
      exact (hGclose y hy).le
    exact hdist.trans (mul_le_mul_of_nonneg_left (le_csSup hB (mem_image_of_mem _ hxDom)) hc.le)
  tfae_finish
