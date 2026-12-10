/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.EReal.Basic
import Numlib.Nonlinear.Newton.ModelConvergence

/-!
# Basic nonlinear Newton methods

This module formalizes the convergence rates, Newton approximation schemes, and
the exact and inexact model algorithms from §7.2 of [facchinei2003finite].
Local assertions use functions on the ambient spaces and restrict them to a
neighborhood of the point under consideration.
-/

open Set Filter Metric Topology
open scoped NNReal

namespace FacchineiPang.Chapter07

variable {m n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- **Definition 7.2.1(a)** of [facchinei2003finite]. The printed Q-linear condition is a
finite limsup of consecutive error ratios. The limsup is taken in the extended reals. -/
def definition_7_2_1_a (x : ℕ → E) (a : E) : Prop :=
  Tendsto x atTop (𝓝 a) ∧ (∀ k, x k ≠ a) ∧
    Filter.limsup (fun k ↦ (↑(‖x (k + 1) - a‖ / ‖x k - a‖) : EReal)) atTop < ⊤

/-- **Definition 7.2.1(b)** of [facchinei2003finite]. Q-superlinear convergence
has consecutive error ratios tending to zero. -/
def definition_7_2_1_b (x : ℕ → E) (a : E) : Prop :=
  Tendsto x atTop (𝓝 a) ∧ (∀ k, x k ≠ a) ∧
    Tendsto (fun k ↦ ‖x (k + 1) - a‖ / ‖x k - a‖) atTop (𝓝 0)

/-- **Definition 7.2.1(c)** of [facchinei2003finite]. Q-quadratic convergence
has a finite limsup of the next error divided by the square of the current error. -/
def definition_7_2_1_c (x : ℕ → E) (a : E) : Prop :=
  Tendsto x atTop (𝓝 a) ∧ (∀ k, x k ≠ a) ∧
    Filter.limsup (fun k ↦ (↑(‖x (k + 1) - a‖ / ‖x k - a‖ ^ 2) : EReal)) atTop < ⊤

/-- **Definition 7.2.1(d)** of [facchinei2003finite]. The printed R-linear condition
has the limsup of the $k$th roots of the errors strictly between zero and one. -/
noncomputable def definition_7_2_1_d (x : ℕ → E) (a : E) : Prop :=
  Tendsto x atTop (𝓝 a) ∧ (∀ k, x k ≠ a) ∧
    let q := Filter.limsup (fun k ↦ (↑(‖x k - a‖ ^ (1 / (k : ℝ))) : EReal)) atTop
    0 < q ∧ q < 1

/-- Away from finite termination, the source ratio criterion and the eventual
superlinear step bound are equivalent. -/
theorem definition_7_2_1_b_iff {x : ℕ → E} {a : E} (hne : ∀ k, x k ≠ a) :
    definition_7_2_1_b x a ↔ ConvergesSuperlinearly x a := by
  rw [convergesSuperlinearly_iff_tendsto_ratio hne]
  refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨?_, hne, h⟩⟩
  exact ((convergesSuperlinearly_iff_tendsto_ratio hne).mpr h).tendsto

private theorem limsup_ratio_lt_top_of_convergesWithOrder {x : ℕ → E} {a : E} {p : ℝ}
    (hne : ∀ k, x k ≠ a) (h : ConvergesWithOrder x a p) :
    Filter.limsup (fun k ↦ (↑(‖x (k + 1) - a‖ / ‖x k - a‖ ^ p) : EReal)) atTop < ⊤ := by
  obtain ⟨_, C, _, hC⟩ := h
  refine lt_of_le_of_lt (limsup_le_of_le (a := (C : EReal)) (by isBoundedDefault) ?_)
    (EReal.coe_lt_top C)
  filter_upwards [hC] with k hk
  exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne k))) _)).mpr hk)

/-- An eventual linear step bound implies the printed Q-linear condition for nonterminating
sequences. -/
theorem definition_7_2_1_a_of_convergesWithOrder {x : ℕ → E} {a : E}
    (hne : ∀ k, x k ≠ a) (h : ConvergesWithOrder x a 1) : definition_7_2_1_a x a := by
  exact ⟨h.tendsto, hne, by simpa only [Real.rpow_one] using
    limsup_ratio_lt_top_of_convergesWithOrder hne h⟩

/-- An eventual quadratic step bound implies the printed Q-quadratic condition for nonterminating
sequences. -/
theorem definition_7_2_1_c_of_convergesWithOrder {x : ℕ → E} {a : E}
    (hne : ∀ k, x k ≠ a) (h : ConvergesWithOrder x a 2) : definition_7_2_1_c x a := by
  refine ⟨h.tendsto, hne, ?_⟩
  simpa only [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] using
    limsup_ratio_lt_top_of_convergesWithOrder hne h

/-- **Definition 7.2.2(a,b)** of [facchinei2003finite]. A locally Lipschitz map
has a Newton approximation when a family of models gives the uniform first-order estimate. -/
def definition_7_2_2 (G : E → F) (A : E → Set (E → F)) (a : E) : Prop :=
  (∃ S ∈ 𝓝 a, ∃ L : ℝ≥0, LipschitzOnWith L G S) ∧ Newton.ApproximationAt G A a

/-- **Definition 7.2.2(b')** of [facchinei2003finite]. A strong Newton approximation has a
quadratic remainder bound. -/
def definition_7_2_2_strong (G : E → F) (A : E → Set (E → F)) (a : E) : Prop :=
  (∃ S ∈ 𝓝 a, ∃ L : ℝ≥0, LipschitzOnWith L G S) ∧ Newton.StrongApproximationAt G A a

/-- **Definition 7.2.2(c)** of [facchinei2003finite]. A nonsingular Newton approximation
has uniformly inverse-Lipschitz model charts. -/
def definition_7_2_2_nonsingular (G : E → E) (A : E → Set (E → E)) (a : E)
    (ρ : ℝ) (K : ℝ≥0) : Prop :=
  definition_7_2_2 G A a ∧ 0 < ρ ∧ 0 < K ∧ Newton.NonsingularAt A a ρ K

/-- **Definition 7.2.2** of [facchinei2003finite]. A single-valued scheme has exactly one model
at every point in a neighborhood of the base. -/
def definition_7_2_2_singleValued (A : E → Set (E → F)) (a : E) : Prop :=
  ∀ᶠ x in 𝓝 a, ∃! M, M ∈ A x

/-- **Algorithm 7.2.4** of [facchinei2003finite]. At each iterate, choose an admissible
model and solve the Newton model equation exactly in the direction ball.
A trajectory that reaches a zero is continued by zero steps under nonsingularity. -/
abbrev algorithm_7_2_4 (G : E → E) (A : E → Set (E → E)) (ε : ℝ) :=
  Newton.IsInexactModelTrajectory G A ε (fun _ ↦ 0)

/-- **Algorithm 7.2.6** of [facchinei2003finite]. The chosen model and direction
must satisfy the residual-relative forcing condition. -/
abbrev algorithm_7_2_6 (G : E → E) (A : E → Set (E → E)) (ε : ℝ) (η : ℕ → ℝ) :=
  Newton.IsInexactModelTrajectory G A ε η

variable {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))}
  {a : EuclideanSpace ℝ (Fin n)} {ρ ε : ℝ} {K : ℝ≥0}

private theorem continuousAt_and_residual_bound
    (ha : G a = 0) (h : definition_7_2_2 G A a) :
    ContinuousAt G a ∧ ∃ L > 0, ∀ᶠ x in 𝓝 a, ‖G x‖ ≤ L * ‖x - a‖ := by
  obtain ⟨S, hS, L, hL⟩ := h.1
  refine ⟨hL.continuousOn.continuousAt hS, (L : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [Newton.eventually_norm_le_of_lipschitzOnWith ha hS hL] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- **Theorem 7.2.5** of [facchinei2003finite]. Exact model Newton converges
superlinearly and, for a strong approximation, quadratically. Uniqueness is for prescribed
model choices, since Algorithm 7.2.4 permits selecting a different model at each step. -/
theorem theorem_7_2_5 (ha : G a = 0) (hA : definition_7_2_2_nonsingular G A a ρ K)
    (hε : 0 < ε) (hερ : ε ≤ ρ) :
    ∃ δ > 0,
      (∀ x₀ ∈ ball a δ, (∃ x, algorithm_7_2_4 G A ε x₀ x) ∧
        (∀ x, algorithm_7_2_4 G A ε x₀ x → ConvergesSuperlinearly x a ∧
          (definition_7_2_2_strong G A a → ConvergesWithOrder x a 2))) ∧
      (∀ S : ℕ → E → E → E, (∀ k x, x ∈ ball a δ → S k x ∈ A x) →
        ∀ x₀ ∈ ball a δ, ∃! x, Newton.IsExactModelTrajectory G S ε x₀ x) := by
  obtain ⟨hG, L, hL, hLip⟩ := continuousAt_and_residual_bound ha hA.1
  obtain ⟨δ, hδ, hconv, huniq⟩ := Newton.existsUnique_exactModelTrajectory_and_convergence
    ha hG hA.1.2 hA.2.2.2 hL hLip hε hερ
  refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_, huniq⟩
  obtain ⟨hex, hrate⟩ := hconv x₀ hx₀
  exact ⟨hex, fun x hx ↦ ⟨(hrate x hx).1, fun hstrong ↦ (hrate x hx).2 hstrong.2⟩⟩

/-- **Lemma 7.2.7** of [facchinei2003finite]. Every prescribed admissible residual and model
has exactly one direction in the chosen small ball about zero. -/
theorem lemma_7_2_7 (ha : G a = 0) (hA : definition_7_2_2_nonsingular G A a ρ K)
    (hε : 0 < ε) (hερ : ε ≤ ρ) {ηbar : ℝ} (hηbar : 0 < ηbar) :
    ∃ δ > 0, ∀ x ∈ ball a δ, ∀ M ∈ A x, ∀ η ∈ Ioc 0 ηbar, ∀ r : E,
      ‖r‖ ≤ η * ‖G x‖ → ∃! d : E, d ∈ ball 0 ε ∧ G x + M d = r := by
  obtain ⟨δ, hδ, hsolve⟩ := Newton.existsUnique_inexactModelDirection ha
    (continuousAt_and_residual_bound ha hA.1).1 hA.1.2 hA.2.2.2 hε hερ hηbar.le
  exact ⟨δ, hδ, fun x hx M hM η hη ↦ hsolve x hx M hM η hη.2⟩

/-- **Theorem 7.2.8** of [facchinei2003finite]. Inexact trajectories exist and contract
linearly. Vanishing forcing yields superlinear convergence, and residual-proportional forcing
with a strong approximation yields quadratic convergence. -/
theorem theorem_7_2_8 (ha : G a = 0) (hA : definition_7_2_2_nonsingular G A a ρ K) :
    ∃ ηbar > 0, ∀ ε > 0, ε ≤ ρ → ∃ δ > 0, ∀ (η : ℕ → ℝ),
      (∀ k, 0 ≤ η k ∧ η k ≤ ηbar) → ∀ x₀ ∈ ball a δ,
        (∃ x, algorithm_7_2_6 G A ε η x₀ x) ∧
        (∀ x, algorithm_7_2_6 G A ε η x₀ x →
          (∀ k, x k ∈ ball a δ ∧ ‖x (k + 1) - a‖ ≤ 1 / 2 * ‖x k - a‖) ∧
          ConvergesWithOrder x a 1 ∧
          (Tendsto η atTop (𝓝 0) → ConvergesSuperlinearly x a) ∧
          (definition_7_2_2_strong G A a → (∃ C > 0, ∀ k, η k ≤ C * ‖G (x k)‖) →
            ConvergesWithOrder x a 2)) := by
  obtain ⟨hG, L, hL, hLip⟩ := continuousAt_and_residual_bound ha hA.1
  obtain ⟨ηbar, hηbar, hconv⟩ := Newton.exists_inexactModelTrajectory_and_convergence
    ha hG hA.1.2 hA.2.2.2 hL hLip
  refine ⟨ηbar, hηbar, fun ε hε hερ ↦ ?_⟩
  obtain ⟨δ, hδ, hlocal⟩ := hconv ε hε hερ
  refine ⟨δ, hδ, fun η hη x₀ hx₀ ↦ ?_⟩
  obtain ⟨hex, hconverges⟩ := hlocal η hη x₀ hx₀
  refine ⟨hex, fun x hx ↦ ?_⟩
  obtain ⟨hball, hlin, hsuper, hquad⟩ := hconverges x hx
  exact ⟨hball, hlin, hsuper, fun hstrong ↦ hquad hstrong.2⟩

/-- **Theorem 7.2.10** of [facchinei2003finite]. A Newton approximation with uniform
lower growth yields a pointwise error bound and a locally unique zero. -/
theorem theorem_7_2_10 (ha : G a = 0) (hA : definition_7_2_2 G A a)
    {c : ℝ} (hc : 0 < c) {N U : Set E} (hN : N ∈ 𝓝 a) (hU : U ∈ 𝓝 (0 : E))
    (hlower : ∀ x ∈ N, ∃ M ∈ A x, ∀ d ∈ U, c * ‖d‖ ≤ ‖M d‖) :
    ∃ N' ∈ 𝓝 a, ∃ c' > 0,
      (∀ x ∈ N', ‖x - a‖ ≤ c' * ‖G x‖) ∧
      (∀ x ∈ N', G x = 0 → x = a) := by
  have hbound := hA.2.eventually_norm_sub_le_mul_norm ha hc hU
    (Filter.mem_of_superset hN fun x hx ↦ hlower x hx)
  refine ⟨{x | ‖x - a‖ ≤ 2 / c * ‖G x‖}, hbound, 2 / c, by positivity,
    fun _ hx ↦ hx, fun x hx hzero ↦ ?_⟩
  have hz : ‖x - a‖ ≤ 0 := by simpa [hzero] using hx
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)

end FacchineiPang.Chapter07
