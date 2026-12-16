/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Recession
import Numlib.Topology.Degree.Brouwer

/-!
# Degree of pseudomonotone variational inequalities

If the pseudomonotone VI has nonempty bounded solutions, its natural map has
degree one on every bounded open domain enclosing the solution set.
-/

open Bornology Metric Set

/-- The natural map of a continuous pseudomonotone field with nonempty bounded VI
solutions is admissible and has degree one on any bounded open set containing them. -/
theorem admissible_and_naturalMap_value_eq_one_of_pseudomonotone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (d : BrouwerDegree E) {K U : Set E} {F : E → E} (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : Continuous F) (hP : IsPseudoMonotoneOn F K)
    (hne : {x | IsVariationalInequalitySolution F 0 0 K x}.Nonempty)
    (ho : IsOpen U) (hb : IsBounded U)
    (hcover : {x | IsVariationalInequalitySolution F 0 0 K x} ⊆ U) :
    BrouwerDegree.Admissible (variationalInequalityNaturalMap K F) U 0 ∧
      d.value (variationalInequalityNaturalMap K F) U 0 = 1 := by
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨a, haVI⟩ := hne
  have ha : a ∈ K := (isVariationalInequalitySolution_zero_zero_iff.mp haVI).1
  have haU : a ∈ U := hcover haVI
  let G (t : ℝ) (x : E) := t • F x + (1 - t) • (x - a)
  let H (p : ℝ × E) := variationalInequalityNaturalMap K (G p.1) p.2
  let B := {x | ∃ t ∈ Icc (0 : ℝ) 1, IsVariationalInequalitySolution (G t) 0 0 K x}
  have hB : IsBounded B := isBounded_radialHomotopy_solutions_of_pseudomonotone
    hcl hK hF.continuousOn hP ha ⟨a, haVI⟩ (hb.subset hcover)
  obtain ⟨r, hr, hR⟩ := (hb.union hB).subset_ball_lt 0 a
  let V := ball a r
  have haV : a ∈ V := mem_ball_self hr
  have hVB : B ⊆ V := fun _ hx => hR (Or.inr hx)
  have hUV : U ⊆ V := fun _ hx => hR (Or.inl hx)
  have hV : IsOpen V := isOpen_ball
  have hbV : IsBounded V := isBounded_ball
  have hG : Continuous (fun p : ℝ × E => G p.1 p.2) :=
    (continuous_fst.smul (hF.comp continuous_snd)).add
      ((continuous_const.sub continuous_fst).smul (continuous_snd.sub continuous_const))
  have hproj := (lipschitzWith_bestApprox ⟨a, ha⟩ hcl hK).continuous
  have hH : Continuous H :=
    continuous_snd.sub (hproj.comp (continuous_snd.sub hG))
  have hH1 : (fun x => H (1, x)) = variationalInequalityNaturalMap K F := by
    funext x
    simp only [H, G, one_smul, sub_self, zero_smul, add_zero]
  have hH0 : (fun x => H (0, x)) = fun x => x - a := by
    funext x
    simp only [H, G, variationalInequalityNaturalMap, zero_smul, sub_zero, one_smul, zero_add,
      sub_sub_cancel, bestApprox_eq_self_of_mem hK ha]
  have havoid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ frontier V) :
      H (t, x) ≠ 0 := by
    intro hzero
    have hVI := (isVariationalInequalitySolution_iff_naturalMap_eq_zero ⟨a, ha⟩ hcl hK).mpr hzero
    exact hx.2 (hV.interior_eq.symm ▸ hVB ⟨t, ht, hVI⟩)
  have hid : BrouwerDegree.Admissible id V a := by
    refine ⟨hV, hbV, continuousOn_id, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact hx.2 (hV.interior_eq.symm ▸ haV)
  have hchange := d.homotopy_invariance hV hbV hH.continuousOn continuousOn_const havoid
    0 (by simp) 1 (by simp)
  rw [hH0, hH1] at hchange
  have hdeg : d.value (variationalInequalityNaturalMap K F) V 0 = 1 :=
    hchange.symm.trans ((d.value_sub_target hid).symm.trans (d.normalization hV hbV haV))
  have hnat : Continuous (variationalInequalityNaturalMap K F) :=
    continuous_id.sub (hproj.comp (continuous_id.sub hF))
  have had : BrouwerDegree.Admissible (variationalInequalityNaturalMap K F) V 0 := by
    refine ⟨hV, hbV, hnat.continuousOn, ?_⟩
    rintro ⟨x, hx, he⟩
    exact havoid 1 (by simp) x hx ((congrFun hH1 x).trans he)
  have hzero (x : E) (hx : variationalInequalityNaturalMap K F x = 0) : x ∈ U :=
    hcover ((isVariationalInequalitySolution_iff_naturalMap_eq_zero ⟨a, ha⟩ hcl hK).mpr hx)
  refine ⟨⟨ho, hb, hnat.continuousOn, ?_⟩,
    (d.excision had hUV ho (fun x _ => hzero x)).symm.trans hdeg⟩
  rintro ⟨x, hx, he⟩
  exact hx.2 (ho.interior_eq.symm ▸ hzero x he)
