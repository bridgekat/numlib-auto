/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.LocalShiftExistence
import Numlib.Analysis.Variational.Inequality.Sensitivity.DegreeStability

/-!
# Normal-map degree of a bounded product VI solution set
-/

open Bornology Metric Set

namespace ProductVI

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

local notation "V" => PiLp 2 E

/-- A continuous P₀ field on a closed convex product with a nonempty bounded
solution set has normal-map degree one on a bounded open neighborhood of
its zeros. The radial homotopy is anchored at an original solution. -/
theorem IsPZeroOn.exists_normalMap_degree_eq_one_of_isBounded_solutions
    {K : ∀ i, Set (E i)} {F : V → V} (hP₀ : IsPZeroOn F (feasible K))
    (hF : ContinuousOn F (feasible K)) (hcl : ∀ i, IsClosed (K i))
    (hK : ∀ i, Convex ℝ (K i)) (d : BrouwerDegree V)
    (hne : {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}.Nonempty)
    (hb : IsBounded {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}) :
    ∃ U : Set V, IsOpen U ∧ IsBounded U ∧
      (variationalInequalityNormalMap (feasible K) F) ⁻¹' {0} ⊆ U ∧
      d.value (variationalInequalityNormalMap (feasible K) F) U 0 = 1 := by
  let _ := FiniteDimensional.completeSpace ℝ V
  obtain ⟨a, ha⟩ := hne
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  have hKne : (feasible K).Nonempty := ⟨a, haK⟩
  have hKcl := isClosed_feasible hcl
  have hKcv := convex_feasible hK
  let P := bestApprox (feasible K)
  let S := {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}
  let N := variationalInequalityNormalMap (feasible K) F
  have hSc : IsCompact S := isCompact_of_isClosed_isBounded
    (isClosed_setOf_isVariationalInequalitySolution_zero_zero hKcl hF) hb
  have hZc : IsCompact (N ⁻¹' {0}) := by
    rw [variationalInequalityNormalMap_zeroSet_eq_image_solutions hKne hKcl hKcv]
    exact hSc.image_of_continuousOn (continuousOn_id.sub (hF.mono fun _ hx =>
      (isVariationalInequalitySolution_zero_zero_iff.mp hx).1))
  let W := (fun t : ℝ => a - t • F a) '' Icc 0 1
  have hW : IsCompact W := isCompact_Icc.image
    (continuous_const.sub (continuous_id.smul continuous_const))
  obtain ⟨R, hR, hsub⟩ := (hZc.union hW).isBounded.subset_ball_lt 0 a
  let U := ball a R
  have haU : a ∈ U := mem_ball_self hR
  have hU : IsOpen U := isOpen_ball
  have hUb : IsBounded U := isBounded_ball
  have hUZ : N ⁻¹' {0} ⊆ U := subset_union_left.trans hsub
  refine ⟨U, hU, hUb, hUZ, ?_⟩
  let G (t : ℝ) (x : V) := t • F x + (1 - t) • (x - a)
  let H (p : ℝ × V) := variationalInequalityNormalMap (feasible K) (G p.1) p.2
  have hP : Continuous P := (lipschitzWith_bestApprox hKne hKcl hKcv).continuous
  have hFP : Continuous (F ∘ P) := continuousOn_univ.mp
    (hF.comp hP.continuousOn fun z _ => bestApprox_mem hKne hKcl hKcv z)
  have hq : Continuous (fun p : ℝ × V => P p.2) := hP.comp continuous_snd
  have hH : Continuous H := by
    change Continuous (fun p : ℝ × V =>
      p.1 • F (P p.2) + (1 - p.1) • (P p.2 - a) + p.2 - P p.2)
    have hrad : Continuous (fun p : ℝ × V => (1 - p.1) • (P p.2 - a)) :=
      (continuous_const.sub continuous_fst).smul (hq.sub continuous_const)
    exact (((continuous_fst.smul (hFP.comp continuous_snd)).add hrad).add continuous_snd).sub hq
  have hanchor (t : ℝ) (ht : 0 ≤ t) :
      IsVariationalInequalitySolution (G t) 0 0 (feasible K) a := by
    refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨haK, fun y hy => ?_⟩
    simpa only [G, sub_self, smul_zero, add_zero, real_inner_smul_left] using
      mul_nonneg ht ((isVariationalInequalitySolution_zero_zero_iff.mp ha).2 y hy)
  have hH₁ : (fun z => H (1, z)) = N := by
    funext z
    simp [H, N, G, variationalInequalityNormalMap]
  have hH₀ : (fun z => H (0, z)) = (fun z : V => id z - a) := by
    funext z
    simp only [H, G, variationalInequalityNormalMap, zero_smul, sub_zero, one_smul, zero_add, id_eq]
    abel
  have havoid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : V) (hz : z ∈ frontier U) :
      H (t, z) ≠ 0 := by
    intro hzero
    have hzU : z ∈ U := by
      by_cases ht₁ : t = 1
      · subst t
        apply hUZ
        change N z = 0
        rw [← congrFun hH₁ z]
        exact hzero
      · obtain ⟨hx, he⟩ := (variationalInequalityNormalMap_eq_zero_iff hKne hKcl hKcv).mp hzero
        have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht₁⟩
        have hPa : P z = a :=
          (hP₀.isPOn_radialHomotopy t ht' a).subsingleton_solutions hx (hanchor t ht.1)
        rw [show bestApprox (feasible K) z = a from hPa] at he
        have hzW : z ∈ W := ⟨t, ht, by simpa only [G, sub_self, smul_zero, add_zero] using he.symm⟩
        exact hsub (Or.inr hzW)
    exact hz.2 (hU.interior_eq.symm ▸ hzU)
  have hdeg := d.homotopy_invariance hU hUb hH.continuousOn (continuousOn_const (c := (0 : V)))
    havoid 1 (by simp) 0 (by simp)
  have hid : BrouwerDegree.Admissible (id : V → V) U a := by
    refine ⟨hU, hUb, continuousOn_id, ?_⟩
    rintro ⟨z, hz, rfl⟩
    exact hz.2 (hU.interior_eq.symm ▸ haU)
  rw [hH₁, hH₀, ← d.value_sub_target hid] at hdeg
  exact hdeg.trans (d.normalization hU hUb haU)

end ProductVI
