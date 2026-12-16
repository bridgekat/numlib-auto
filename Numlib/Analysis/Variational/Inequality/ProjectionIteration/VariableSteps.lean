/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Projection
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.Cocoercive

/-!
# Projection iteration with variable step sizes
-/

open Filter Metric Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F : E → E}

/-- A positive scaling of the field preserves the VI solution set, hence
the scaled natural map has exactly the original solutions as zeros. -/
theorem isVariationalInequalitySolution_iff_scaledNaturalMap_eq_zero [CompleteSpace E]
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K) {τ : ℝ} (hτ : 0 < τ) {x : E} :
    IsVariationalInequalitySolution F 0 0 K x ↔
      variationalInequalityNaturalMap K (fun y => τ • F y) x = 0 := by
  rw [← isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK]
  simp only [isVariationalInequalitySolution_zero_zero_iff, real_inner_smul_left,
    mul_nonneg_iff_of_pos_left hτ]

/-- The scaled natural residual of a cocoercive field inherits a
cocoercivity estimate from firm nonexpansiveness of the projector. -/
theorem IsCocoerciveOnWith.scaledNaturalMap [CompleteSpace E]
    {c τ : ℝ} (hF : IsCocoerciveOnWith F K c) (hc : 0 < c) (hτ : 0 ≤ τ)
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K) :
    IsCocoerciveOnWith (variationalInequalityNaturalMap K (fun y => τ • F y)) K
      (1 - τ / (4 * c)) := by
  intro x hx y hy
  let d := x - y
  let v := F x - F y
  let p := bestApprox K (x - τ • F x) - bestApprox K (y - τ • F y)
  let r := d - p
  change (1 - τ / (4 * c)) *
    ‖(x - bestApprox K (x - τ • F x)) - (y - bestApprox K (y - τ • F y))‖ ^ 2 ≤
      inner ℝ ((x - bestApprox K (x - τ • F x)) - (y - bestApprox K (y - τ • F y))) d
  have her : (x - bestApprox K (x - τ • F x)) - (y - bestApprox K (y - τ • F y)) = r := by
    dsimp only [r, d, p]
    abel
  rw [her]
  have hP := norm_bestApprox_sub_sq_le_inner_sub hne hcl hK (x - τ • F x) (y - τ • F y)
  have hd : x - τ • F x - (y - τ • F y) = d - τ • v := by dsimp only [d, v]; module
  rw [hd] at hP
  change ‖p‖ ^ 2 ≤ inner ℝ p (d - τ • v) at hP
  have hp : p = d - r := by dsimp only [r]; abel
  rw [hp, norm_sub_sq_real] at hP
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hP
  simp only [real_inner_comm r d, real_inner_comm v d] at hP
  have hineq : ‖r‖ ^ 2 + τ * inner ℝ v d - τ * inner ℝ r v ≤ inner ℝ r d := by
    linarith only [hP]
  have hyoung : τ * inner ℝ r v ≤ τ * c * ‖v‖ ^ 2 + τ / (4 * c) * ‖r‖ ^ 2 := by
    have hsq := sq_nonneg ‖r - (2 * c) • v‖
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos zero_lt_two hc)] at hsq
    have hmul := mul_nonneg (div_nonneg hτ (by positivity : 0 ≤ 4 * c)) hsq
    have he : τ / (4 * c) * (‖r‖ ^ 2 - 2 * ((2 * c) * inner ℝ r v) + (2 * c * ‖v‖) ^ 2) =
        τ * c * ‖v‖ ^ 2 + τ / (4 * c) * ‖r‖ ^ 2 - τ * inner ℝ r v := by
      field_simp
      ring
    rw [he] at hmul
    linarith only [hmul]
  have hm := mul_le_mul_of_nonneg_left (hF hx hy) hτ
  change τ * (c * ‖v‖ ^ 2) ≤ τ * inner ℝ v d at hm
  linarith only [hineq, hyoung, hm]

/-- The projected iterates with positive steps. After a solution is reached,
the same recursion continues it by a constant sequence. -/
def IsProjectionIteration (K : Set E) (F : E → E) (τ : ℕ → ℝ) (x : ℕ → E) : Prop :=
  x 0 ∈ K ∧ ∀ k, 0 < τ k ∧ x (k + 1) = bestApprox K (x k - τ k • F (x k))

/-- Positive steps bounded away from zero and twice the cocoercivity
modulus give convergence of the projected iterates to a VI solution. -/
theorem IsProjectionIteration.exists_tendsto_solution_of_cocoercive [FiniteDimensional ℝ E]
    (hcl : IsClosed K) (hK : Convex ℝ K) {c : ℝ} (hc : 0 < c) (hF : IsCocoerciveOnWith F K c)
    (hne : {x | IsVariationalInequalitySolution F 0 0 K x}.Nonempty)
    {τ : ℕ → ℝ} {x : ℕ → E} (hx : IsProjectionIteration K F τ x)
    {τmin τmax : ℝ} (hmin : 0 < τmin) (hmax : τmax < 2 * c)
    (ht : ∀ k, τ k ∈ Icc τmin τmax) :
    ∃ a, IsVariationalInequalitySolution F 0 0 K a ∧ Tendsto x atTop (𝓝 a) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hneK : K.Nonempty := ⟨x 0, hx.1⟩
  let S := {x | IsVariationalInequalitySolution F 0 0 K x}
  let G (k : ℕ) := variationalInequalityNaturalMap K (fun y => τ k • F y)
  let ρ := 1 - τmax / (4 * c)
  have hpos : 0 < 4 * c := by positivity
  have hρ : 1 / 2 < ρ := by
    have h := (div_lt_iff₀ hpos).mpr (show τmax < (1 / 2) * (4 * c) by linarith only [hmax])
    dsimp only [ρ]
    linarith only [h]
  have hG (k : ℕ) : IsCocoerciveOnWith (G k) K ρ := by
    intro u hu v hv
    have hdom : ρ ≤ 1 - τ k / (4 * c) :=
      sub_le_sub_left (div_le_div_of_nonneg_right (ht k).2 hpos.le) _
    exact (mul_le_mul_of_nonneg_right hdom (sq_nonneg _)).trans
      ((hF.scaledNaturalMap hc (hx.2 k).1.le hneK hcl hK) hu hv)
  have hzero (k : ℕ) (a : E) (ha : a ∈ S) : G k a = 0 :=
    (isVariationalInequalitySolution_iff_scaledNaturalMap_eq_zero hneK hcl hK (hx.2 k).1).mp ha
  have hgap (a : E) (_ha : a ∈ K) (hno : a ∉ S) : ∃ b > (0 : ℝ), ∀ k, b ≤ ‖G k a‖ := by
    let R (t : ℝ) := variationalInequalityNaturalMap K (fun y => t • F y) a
    have hR : Continuous R := continuous_const.sub
      ((lipschitzWith_bestApprox hneK hcl hK).continuous.comp
        (continuous_const.sub (continuous_id.smul continuous_const)))
    have hRpos (t : ℝ) (ht : t ∈ Icc τmin τmax) : 0 < ‖R t‖ :=
      norm_pos_iff.mpr fun he =>
        hno ((isVariationalInequalitySolution_iff_scaledNaturalMap_eq_zero hneK hcl hK
          (hmin.trans_le ht.1)).mpr he)
    obtain ⟨b, hb, hbound⟩ := isCompact_Icc.exists_forall_le' hR.norm.continuousOn hRpos
    exact ⟨b, hb, fun k => hbound (τ k) (ht k)⟩
  have hxK : ∀ k, x k ∈ K := by
    intro k
    cases k with
    | zero => exact hx.1
    | succ k =>
      rw [(hx.2 k).2]
      exact bestApprox_mem hneK hcl hK _
  have hstep (k : ℕ) : x (k + 1) = x k - G k (x k) := by
    rw [(hx.2 k).2]
    simp only [G, variationalInequalityNaturalMap, sub_sub_cancel]
  exact exists_tendsto_mem_of_cocoerciveIteration hcl
    (fun _ ha => (isVariationalInequalitySolution_zero_zero_iff.mp ha).1) hne
    hρ hG hzero hgap hxK hstep
