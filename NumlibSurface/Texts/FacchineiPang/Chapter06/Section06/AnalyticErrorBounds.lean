/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.FinitePowerComparison
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section06.ErrorBounds

/-!
# Hölder error bounds for real analytic constraint systems on the line
-/

open Bornology ErrorBound Metric RealAnalyticGeometry Set

namespace FacchineiPang.Chapter06

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {g : ι → ℝ → ℝ} {h : κ → ℝ → ℝ}

private def constraintResidual (g : ι → ℝ → ℝ) (h : κ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ i, max 0 (g i x)) + ∑ j, |h j x|

private theorem constraintResidual_nonneg (x : ℝ) : 0 ≤ constraintResidual g h x :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private theorem constraintResidual_eq_zero_iff (x : ℝ) :
    constraintResidual g h x = 0 ↔ (∀ i, g i x ≤ 0) ∧ ∀ j, h j x = 0 := by
  have hg : (∑ i, max 0 (g i x)) = 0 ↔ ∀ i, g i x ≤ 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ le_max_left _ _)]
    simp only [Finset.mem_univ, true_implies, max_eq_left_iff]
  have hh : (∑ j, |h j x|) = 0 ↔ ∀ j, h j x = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
    simp only [Finset.mem_univ, true_implies, abs_eq_zero]
  rw [constraintResidual, add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), hg, hh]

private theorem continuousOn_constraintResidual {T : Set ℝ}
    (hg : ∀ i, ContinuousOn (g i) T) (hh : ∀ j, ContinuousOn (h j) T) :
    ContinuousOn (constraintResidual g h) T :=
  (continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.sup (hg i)).add
    (continuousOn_finsetSum _ fun j _ ↦ (hh j).abs)

private def constraintResidualPiece (g : ι → ℝ → ℝ) (h : κ → ℝ → ℝ)
    (b : (ι → Bool) × (κ → Bool)) (x : ℝ) : ℝ :=
  (∑ i, if b.1 i then g i x else 0) + ∑ j, if b.2 j then h j x else -h j x

private theorem constraintResidual_finiteSelection {T : Set ℝ}
    (hg : ∀ i, ContinuousOn (g i) T) (hh : ∀ j, ContinuousOn (h j) T) :
    IsFiniteSelectionOn (constraintResidual g h) (constraintResidualPiece g h) T := by
  classical
  refine ⟨continuousOn_constraintResidual hg hh, fun x _ ↦ ?_⟩
  let b : (ι → Bool) × (κ → Bool) :=
    (fun i ↦ decide (0 ≤ g i x), fun j ↦ decide (0 ≤ h j x))
  refine ⟨b, ?_⟩
  change constraintResidual g h x = constraintResidualPiece g h b x
  unfold constraintResidual constraintResidualPiece
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hp : 0 ≤ g i x
    · simp [b, hp]
    · simp [b, hp, max_eq_left (le_of_not_ge hp)]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hp : 0 ≤ h j x
    · simp [b, hp, abs_of_nonneg hp]
    · simp [b, hp, abs_of_nonpos (le_of_not_ge hp)]

private theorem analyticOnNhd_constraintResidualPiece {T : Set ℝ}
    (hg : ∀ i, AnalyticOnNhd ℝ (g i) T) (hh : ∀ j, AnalyticOnNhd ℝ (h j) T)
    (b : (ι → Bool) × (κ → Bool)) : AnalyticOnNhd ℝ (constraintResidualPiece g h b) T := by
  apply (Finset.analyticOnNhd_fun_sum Finset.univ ?_).add
    (Finset.analyticOnNhd_fun_sum Finset.univ ?_)
  · intro i _
    by_cases hi : b.1 i
    · simpa only [ite_eq_left hi] using hg i
    · simpa only [ite_eq_right hi] using (analyticOnNhd_const (v := (0 : ℝ)) (s := T))
  · intro j _
    by_cases hj : b.2 j
    · simpa only [ite_eq_left hj] using hh j
    · simpa only [ite_eq_right hj] using (hh j).fun_neg

/-- **Corollary 6.6.4** of [facchinei2003finite] for real analytic
constraints on the line. Analyticity is needed near the compact test set. -/
theorem corollary_6_6_4_analytic_real {X T : Set ℝ} (hT : IsCompact T) (hTX : T ⊆ X)
    (hg : ∀ i, AnalyticOnNhd ℝ (g i) T) (hh : ∀ j, AnalyticOnNhd ℝ (h j) T) :
    ∃ C > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x ∈ T,
      infDist x {y ∈ X | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} ≤
        C * ((∑ i, max 0 (g i x)) + ∑ j, |h j x|) ^ γ := by
  let S := {y ∈ X | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}
  have hzero (x : ℝ) (hx : x ∈ T) (he : constraintResidual g h x = 0) : x ∈ S :=
    ⟨hTX hx, (constraintResidual_eq_zero_iff x).mp he⟩
  obtain ⟨ρ, hρ, N, hN, hpow⟩ :=
    exists_compact_distance_power_comparison_of_analytic_finiteSelection_real hT
      (constraintResidual_finiteSelection (fun i ↦ (hg i).continuousOn)
        (fun j ↦ (hh j).continuousOn))
      (analyticOnNhd_constraintResidualPiece hg hh) (fun x _ ↦ constraintResidual_nonneg x) hzero
  exact corollary_6_6_4_of_power_comparison hρ hN hpow

/-- **Corollary 6.6.5** of [facchinei2003finite] for convex analytic
inequalities on the line, including systems without a strictly feasible point. -/
theorem corollary_6_6_5_analytic_real (hg : ∀ i, AnalyticOnNhd ℝ (g i) univ)
    (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hne : {x | ∀ i, g i x ≤ 0}.Nonempty) (hbdd : IsBounded {x | ∀ i, g i x ≤ 0}) :
    ∃ C > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x,
      infDist x {y | ∀ i, g i y ≤ 0} ≤ C * ((∑ i, max 0 (g i x)) + (∑ i, max 0 (g i x)) ^ γ) := by
  let r (x : ℝ) := ∑ i, max 0 (g i x)
  have hr (x : ℝ) : constraintResidual g (fun j : Fin 0 ↦ j.elim0) x = r x := by
    simp [constraintResidual, r]
  have hres : IsResidual r {x | ∀ i, g i x ≤ 0} :=
    ⟨fun x ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _, fun x ↦ by
      simpa only [hr, IsEmpty.forall_iff, and_true, mem_ofPred_eq] using
        (constraintResidual_eq_zero_iff (g := g) (h := fun j : Fin 0 ↦ j.elim0) x)⟩
  have hcont : Continuous r := continuous_finsetSum _ fun i _ ↦
    continuous_const.max (continuousOn_univ.mp (hg i).continuousOn)
  have hconv : ConvexOn ℝ univ r := by
    classical
    unfold r
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((convexOn_const (0 : ℝ) convex_univ).sup (hcv i)).add ih
  refine corollary_6_6_5_of_compact_bounds hne hbdd hres hcont hconv fun T hT ↦ ?_
  have hl := corollary_6_6_4_analytic_real (h := fun j : Fin 0 ↦ j.elim0)
    hT (subset_univ T) (fun i ↦ (hg i).mono (subset_univ T)) (fun j ↦ j.elim0)
  simpa only [mem_univ, IsEmpty.forall_iff, and_true, true_and,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hl

end FacchineiPang.Chapter06
