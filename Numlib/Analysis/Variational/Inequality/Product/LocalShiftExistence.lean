/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.NaturalMap

/-!
# Local shift solvability for P₀ fields

When a P₀ field is defined only on its feasible set, compactness of its
solution set still gives solvability after small constant shifts. The
radial homotopy is anchored at an original solution.
-/

open Bornology Metric Set

namespace ProductVI

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

local notation "V" => PiLp 2 E

/-- Compact nonempty solutions of a continuous P₀ field on a closed convex
product imply solvability after every sufficiently small constant shift.
The P₀ and continuity conditions are needed only on the feasible product. -/
theorem IsPZeroOn.exists_solution_add_const_of_isCompact
    {K : ∀ i, Set (E i)} {F : V → V}
    (hP : IsPZeroOn F (feasible K)) (hF : ContinuousOn F (feasible K))
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hne : {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}.Nonempty)
    (hcomp : IsCompact {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}) :
    ∃ ε > (0 : ℝ), ∀ q : V, ‖q‖ < ε →
      ∃ x, IsVariationalInequalitySolution (fun y => F y + q) 0 0 (feasible K) x := by
  let := FiniteDimensional.complete ℝ V
  obtain ⟨a, ha⟩ := hne
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  have hKne : (feasible K).Nonempty := ⟨a, haK⟩
  have hKcl := isClosed_feasible hcl
  have hKcv := convex_feasible hc
  obtain ⟨r, hr, hR⟩ := hcomp.isBounded.subset_ball_lt 0 a
  let U := ball a r
  have haU : a ∈ U := mem_ball_self hr
  have hU : IsOpen U := isOpen_ball
  have hUb : IsBounded U := isBounded_ball
  let G (t : ℝ) (x : V) := t • F x + (1 - t) • (x - a)
  have hanchor (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      IsVariationalInequalitySolution (G t) 0 0 (feasible K) a := by
    refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨haK, fun y hy => ?_⟩
    simpa only [G, sub_self, smul_zero, add_zero, real_inner_smul_left] using
      mul_nonneg ht.1 ((isVariationalInequalitySolution_zero_zero_iff.mp ha).2 y hy)
  have hGs (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : IsPOn (G t) (feasible K) := by
    intro x hx y hy hxy
    obtain ⟨i, hi, hp⟩ := hP hx hy hxy
    have he : G t x - G t y = t • (F x - F y) + (1 - t) • (x - y) := by
      dsimp only [G]
      module
    refine ⟨i, ?_⟩
    change 0 < inner ℝ ((G t x - G t y) i) (x i - y i)
    rw [he, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.sub_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ht.1 hp)
      (mul_pos (sub_pos.mpr ht.2) (real_inner_self_pos.mpr (sub_ne_zero.mpr hi)))
  let D : Set (V × ℝ) := (feasible K ∩ frontier U) ×ˢ Icc 0 1
  let M (p : V × ℝ) := variationalInequalityNaturalMap (feasible K) (G p.2) p.1
  have hFront : IsCompact (frontier U) :=
    hUb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hDc : IsCompact D := (hFront.inter_left hKcl).prod isCompact_Icc
  have hFst : ContinuousOn (fun p : V × ℝ => F p.1) D :=
    hF.comp continuousOn_fst fun _ hp => hp.1.1
  have hGc : ContinuousOn (fun p : V × ℝ => G p.2 p.1) D :=
    (continuousOn_snd.smul hFst).add
      ((continuousOn_const.sub continuousOn_snd).smul (continuousOn_fst.sub continuousOn_const))
  have hMc : ContinuousOn M D :=
    continuousOn_fst.sub
      ((lipschitzWith_bestApprox hKne hKcl hKcv).continuous.comp_continuousOn
        (continuousOn_fst.sub hGc))
  have hM (p : V × ℝ) (hp : p ∈ D) : 0 < ‖M p‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hpVI := (isVariationalInequalitySolution_iff_naturalMap_eq_zero hKne hKcl hKcv).mpr hz
    have hn : p.1 ∉ U := fun h => hp.1.2.2 (hU.interior_eq.symm ▸ h)
    by_cases ht : p.2 = 1
    · apply hn
      apply hR
      simpa only [mem_ofPred_eq, G, ht, one_smul, sub_self, zero_smul, add_zero] using hpVI
    · have ht' : p.2 ∈ Ico (0 : ℝ) 1 := ⟨hp.2.1, lt_of_le_of_ne hp.2.2 ht⟩
      exact hn ((hGs p.2 ht').subsingleton_solutions hpVI (hanchor p.2 hp.2) ▸ haU)
  obtain ⟨ε, hε, hbound⟩ := hDc.exists_forall_le' hMc.norm hM
  refine ⟨ε, hε, fun q hq => ?_⟩
  have hqF : ContinuousOn (fun x => F x + q) (feasible K) := hF.add continuousOn_const
  refine (exists_isVariationalInequalitySolution_of_no_radialHomotopy_frontier
    hKcl hKcv hqF hU hUb haK haU ?_).imp (fun _ hx => hx.2)
  intro x hxf t ht htVI
  have hxK := (isVariationalInequalitySolution_zero_zero_iff.mp htVI).1
  let Hq (y : V) := t • (F y + q) + (1 - t) • (y - a)
  have he : variationalInequalityNaturalMap (feasible K) Hq x = 0 :=
    (isVariationalInequalitySolution_iff_naturalMap_eq_zero hKne hKcl hKcv).mp htVI
  have hd : dist (variationalInequalityNaturalMap (feasible K) Hq x) (M (x, t)) ≤ ‖q‖ := by
    refine (dist_naturalMap_le hKne hKcl hKcv x).trans ?_
    have he' : Hq x - G t x = t • q := by dsimp only [Hq, G]; module
    rw [dist_eq_norm, he', norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  rw [he, dist_zero_left] at hd
  exact (hbound (x, t) ⟨⟨hxK, hxf⟩, ht.1, ht.2.le⟩).not_gt (hd.trans_lt hq)

end ProductVI
