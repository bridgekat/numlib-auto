/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.Inexact

/-!
# Feasible-set P₀ and ambient inexact trial points

A polynomial field can be P₀ on its feasible product while accepting an
unbounded sequence of ambient trial points with vanishing natural residual.
-/

open Bornology Filter Set Topology ProductVI

namespace FacchineiPang.Chapter12

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def lineBlocks (i : Fin 2) : Set ℝ := if i = 0 then univ else {0}

private def coordPair (a b : ℝ) : Plane := WithLp.toLp 2 ![a, b]

@[local simp] private theorem coordPair_zero (a b : ℝ) : coordPair a b 0 = a := rfl

@[local simp] private theorem coordPair_one (a b : ℝ) : coordPair a b 1 = b := rfl

private theorem mem_line {x : Plane} : x ∈ feasible lineBlocks ↔ x 1 = 0 := by
  constructor
  · intro hx
    simpa [lineBlocks] using hx (1 : Fin 2)
  · intro hx i
    fin_cases i
    · simp [lineBlocks]
    · simpa [lineBlocks] using hx

private theorem line_isClosed (i : Fin 2) : IsClosed (lineBlocks i) := by
  by_cases hi : i = 0
  · simp [lineBlocks, hi]
  · simp [lineBlocks, hi]

private theorem line_convex (i : Fin 2) : Convex ℝ (lineBlocks i) := by
  by_cases hi : i = 0
  · simp [lineBlocks, hi, convex_univ]
  · simp [lineBlocks, hi]

private theorem line_nonempty : (feasible lineBlocks).Nonempty :=
  ⟨0, mem_line.mpr (by simp)⟩

private theorem bestApprox_line (x : Plane) :
    bestApprox (feasible lineBlocks) x = coordPair (x 0) 0 := by
  refine (bestApprox_eq_iff line_nonempty (isClosed_feasible line_isClosed)
    (convex_feasible line_convex)).mpr ⟨mem_line.mpr (by simp), fun y hy => ?_⟩
  simp [PiLp.inner_apply, Fin.sum_univ_two, mem_line.mp hy]

private def lineField (x : Plane) : Plane := coordPair (x 0 - x 0 ^ 2 * x 1) 0

private theorem continuous_lineField : Continuous lineField := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous (fun x : Plane => x 0 - x 0 ^ 2 * x 1)
    have h (i : Fin 2) : Continuous (fun x : Plane => x i) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
    exact (h 0).sub (((h 0).pow 2).mul (h 1))
  · exact continuous_const

private theorem lineField_pzero : IsPZeroOn lineField (feasible lineBlocks) := by
  intro x hx y hy hxy
  have hx1 := mem_line.mp hx
  have hy1 := mem_line.mp hy
  have h0 : x 0 ≠ y 0 := by
    intro he
    apply hxy
    ext i
    fin_cases i
    · exact he
    · exact hx1.trans hy1.symm
  refine ⟨0, h0, ?_⟩
  simp only [blockPairing, lineField, coordPair_zero, hx1, hy1, mul_zero, sub_zero,
    RCLike.inner_apply, conj_trivial]
  exact mul_self_nonneg _

private theorem line_solution_iff (x : Plane) :
    IsVariationalInequalitySolution lineField 0 0 (feasible lineBlocks) x ↔ x = 0 := by
  constructor
  · intro hx
    have h := isVariationalInequalitySolution_zero_zero_iff.mp hx
    have hx1 := mem_line.mp h.1
    have htest := h.2 0 (mem_line.mpr (by simp))
    simp [PiLp.inner_apply, Fin.sum_univ_two, lineField, hx1] at htest
    have hx0 : x 0 = 0 := by nlinarith
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
  · rintro rfl
    apply isVariationalInequalitySolution_zero_zero_iff.mpr
    exact ⟨mem_line.mpr (by simp), fun y _ => by
      have hf : lineField 0 = 0 := by ext i; fin_cases i <;> simp [lineField]
      simp [hf]⟩

private noncomputable def invScale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private noncomputable def lineTrial (n : ℕ) : Plane :=
  coordPair ((n : ℝ) + 1) (invScale n)

private theorem invScale_pos (n : ℕ) : 0 < invScale n := by
  unfold invScale
  positivity

private theorem invScale_antitone : Antitone invScale := by
  intro i j h
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add (Nat.cast_le.mpr h) le_rfl)

private theorem lineField_trial (n : ℕ) : lineField (lineTrial n) = 0 := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  ext i
  fin_cases i
  · change (n : ℝ) + 1 - ((n : ℝ) + 1) ^ 2 * invScale n = 0
    rw [invScale, one_div]
    field_simp
    ring
  · rfl

private theorem lineTrial_residual (n : ℕ) :
    variationalInequalityNaturalMap (feasible lineBlocks)
      (fun x => lineField x + invScale n ^ 2 • x) (lineTrial n) =
        coordPair (invScale n) (invScale n) := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  change lineTrial n - bestApprox (feasible lineBlocks)
    (lineTrial n - (lineField (lineTrial n) + invScale n ^ 2 • lineTrial n)) = _
  rw [lineField_trial, zero_add, bestApprox_line]
  ext i
  fin_cases i
  · change (n : ℝ) + 1 - ((n : ℝ) + 1 - invScale n ^ 2 * ((n : ℝ) + 1)) = invScale n
    rw [sub_sub_cancel, invScale, one_div]
    field_simp
  · simp [lineTrial]

private theorem norm_coordPair_same_le (q : ℝ) (hq : 0 ≤ q) : ‖coordPair q q‖ ≤ 2 * q := by
  have hs := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) (coordPair q q)
  simp only [Fin.sum_univ_two, coordPair_zero, coordPair_one, Real.norm_of_nonneg hq] at hs
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith [sq_nonneg q])

/-- The boundedness claim in Theorem 12.2.10 fails for a continuous field
that is P₀ only on the feasible product. On the line $y=0$ the field is
$(x-x^2y,0)$, and the ambient trial points $(n+1,1/(n+1))$ pass vanishing
natural residual tests. -/
theorem not_isBounded_inexactTikhonovRun_onK_counterexample :
    ∃ (K : Fin 2 → Set ℝ) (F : Plane → Plane) (ε ρ : ℕ → ℝ) (u : ℕ → Plane),
      (∀ i, IsClosed (K i)) ∧ (∀ i, Convex ℝ (K i)) ∧ Continuous F ∧
      IsPZeroOn F (feasible K) ∧
      {a | IsVariationalInequalitySolution F 0 0 (feasible K) a} = {0} ∧
      IsInexactTikhonovRun (feasible K) F ε ρ u ∧ ¬ IsBounded (range u) := by
  let r n := invScale (n + 1)
  have hr (n : ℕ) : 0 < r n := invScale_pos _
  have hrA : Antitone r := fun _ _ h => invScale_antitone (Nat.succ_le_succ h)
  have hr0 : Tendsto r atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mpr
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨lineBlocks, lineField, fun n => r n ^ 2, fun n => 2 * r n, lineTrial,
    line_isClosed, line_convex, continuous_lineField, lineField_pzero, ?_, ?_, ?_⟩
  · ext x
    exact line_solution_iff x
  · constructor
    · exact fun n => sq_pos_of_pos (hr n)
    · exact fun i j hij => (sq_le_sq₀ (hr j).le (hr i).le).mpr (hrA hij)
    · simpa only [zero_pow two_ne_zero] using hr0.pow 2
    · exact fun n => mul_nonneg (by norm_num) (hr n).le
    · exact fun i j hij => mul_le_mul_of_nonneg_left (hrA hij) (by norm_num)
    · simpa only [mul_zero] using hr0.const_mul (2 : ℝ)
    · intro n hn
      exact (invScale_pos n).ne' (by
        simpa only [lineTrial, coordPair_one, PiLp.zero_apply] using
          congrArg (fun x : Plane => x 1) ((line_solution_iff _).mp hn))
    · intro n
      rw [lineTrial_residual]
      exact norm_coordPair_same_le _ (hr n).le
  · intro hb
    obtain ⟨B, hB⟩ := hb.exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_gt B
    have h1 : (n : ℝ) + 1 ≤ B := by
      have h := (PiLp.norm_apply_le (lineTrial n) 0).trans (hB _ (mem_range_self n))
      change ‖(n : ℝ) + 1‖ ≤ B at h
      rwa [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (n : ℝ) + 1)] at h
    linarith

end FacchineiPang.Chapter12
