/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.MovingSetStability

/-!
# Parametric VI stability for moving sets
-/

open Bornology Filter Set Topology

namespace FacchineiPang.Chapter05

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)

/-- **Proposition 5.4.1** of [facchinei2003finite], with the bounded
localization needed for the conclusion concerning all localized solutions.
Joint continuity and compactness give existence and convergence under the
source's set convergence and index hypotheses. The admissible parameter
set carries its subspace topology. -/
theorem proposition_5_4_1 (d : BrouwerDegree E) {Pset : Set P} {p₀ : Pset}
    {K : Pset → Set E} {F : E × P → E} {x : E}
    (hcl : ∀ p, IsClosed (K p)) (hcv : ∀ p, Convex ℝ (K p)) (hF : Continuous F)
    (hlim : Multifunction.innerLimit K p₀ = K p₀ ∧ Multifunction.outerLimit K p₀ = K p₀)
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K p₀) x)
    (hi : d.index (variationalInequalityNormalMap (K p₀) (fun y => F (y, p₀)))
      (x - F (x, p₀)) ≠ 0) {N : Set E} (hN : N ∈ 𝓝 x) :
    let S (p : Pset) := {y | IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K p) y} ∩ N
    (∀ᶠ p in 𝓝 p₀, (S p).Nonempty) ∧
      (IsBounded N → {y | IsVariationalInequalitySolution (fun w => F (w, p₀)) 0 0 (K p₀) y} ∩
        closure N = {x} → Tendsto (fun p => sSup ((fun y => ‖y - x‖) '' S p)) (𝓝 p₀) (𝓝 0)) := by
  let F' (q : E × Pset) := F (q.1, q.2)
  have hF' : Continuous F' := hF.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))
  have hex := eventually_exists_isVariationalInequalitySolution_of_movingSet_index_ne_zero d
    hcl hcv hF' hlim hx hi hN
  refine ⟨hex.mono (fun p ⟨y, hy, hsol⟩ => ⟨y, hsol, hy⟩), fun hB huniq => ?_⟩
  exact tendsto_sSup_norm_sub_movingSet_solutions hcl hcv hF' hlim hx hB huniq.subset hex

/-- In the one-dimensional VI with the feasible set equal to the line,
the field x − p x² has a unique base solution at zero with index one.
The unbounded localization contains solutions whose distance from
the base stays above one for all small positive parameters. -/
theorem counterexample_5_4_1_unbounded (d : BrouwerDegree ℝ) :
    let F (x p : ℝ) := x - p * x ^ 2
    let S (p : ℝ) := {x : ℝ | IsVariationalInequalitySolution (fun y => F y p) 0 0 univ x}
    Continuous (fun q : ℝ × ℝ => F q.1 q.2) ∧ S 0 = {0} ∧
      d.index (variationalInequalityNormalMap univ (fun y => F y 0)) 0 = 1 ∧
      (∀ p x, |x| < 1 → ‖F x p - F x 0‖ ≤ ‖p‖) ∧
      (∀ p : ℝ, 0 < p → p ≤ 1 → 1 ≤ sSup ((fun x => ‖x‖) '' S p)) := by
  let F (x p : ℝ) := x - p * x ^ 2
  let S (p : ℝ) := {x : ℝ | IsVariationalInequalitySolution (fun y => F y p) 0 0 univ x}
  have h0 : ∀ x, F x 0 = x := by simp [F]
  have hN : variationalInequalityNormalMap univ (fun y => F y 0) = id := by
    funext y
    rw [variationalInequalityNormalMap, h0, add_comm, add_sub_cancel_right]
    rfl
  refine ⟨by dsimp only [F]; fun_prop, ?_, ?_, ?_, ?_⟩
  · ext y
    change IsVariationalInequalitySolution (fun w => F w 0) 0 0 univ y ↔ y ∈ ({0} : Set ℝ)
    rw [isVariationalInequalitySolution_zero_zero_univ_iff, h0, mem_singleton_iff]
  · rw [hN]
    have h := (d.isolatingNeighborhood_and_index_eq_one_of_homotopy
      (U := Metric.ball (0 : ℝ) 1) Metric.isOpen_ball Metric.isBounded_ball
      (Metric.mem_ball_self zero_lt_one)
      (continuous_snd.continuousOn :
        ContinuousOn (fun q : ℝ × ℝ => q.2) (Icc 0 1 ×ˢ closure (Metric.ball 0 1)))
      (fun _ _ _ _ => Iff.rfl) (fun y => (sub_zero y).symm)).2
    exact h
  · intro p y hy
    have h : F y p - F y 0 = -(p * y ^ 2) := by simp [F]
    rw [h, norm_neg, norm_mul, norm_pow]
    have hn : ‖y‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hy.le
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hn) (norm_nonneg _)).trans_eq
      (mul_one _)
  · intro p hp hp'
    have hS : S p = ({0, p⁻¹} : Set ℝ) := by
      ext y
      change IsVariationalInequalitySolution (fun w => F w p) 0 0 univ y ↔
        y ∈ ({0, p⁻¹} : Set ℝ)
      rw [isVariationalInequalitySolution_zero_zero_univ_iff, Set.mem_insert_iff, mem_singleton_iff,
        show F y p = y * (1 - p * y) by dsimp only [F]; ring, mul_eq_zero]
      apply or_congr_right
      constructor
      · intro hy
        calc
          y = p⁻¹ * (p * y) := by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
          _ = p⁻¹ := by rw [← sub_eq_zero.mp hy, mul_one]
      · rintro rfl
        rw [mul_inv_cancel₀ hp.ne', sub_self]
    have hdim : BddAbove ((fun y : ℝ => ‖y‖) '' S p) := by
      rw [hS]
      exact ((finite_insert.mpr (finite_singleton _)).image _).bddAbove
    calc
      1 ≤ ‖p⁻¹‖ := by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le), ← one_div, le_div_iff₀ hp, one_mul]
        exact hp'
      _ ≤ _ := le_csSup hdim ⟨p⁻¹, hS.symm ▸ by simp, rfl⟩

end FacchineiPang.Chapter05
