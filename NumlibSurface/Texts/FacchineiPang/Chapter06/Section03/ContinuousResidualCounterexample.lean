/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.GlobalMinResidual
import Numlib.Analysis.Variational.Inequality.Product.Connectedness
import Numlib.Analysis.Variational.Inequality.Sensitivity.PointwiseStability

/-!
# Continuity and global complementarity error bounds

Theorem 6.3.8 and Corollary 6.3.9 of [facchinei2003finite] apply a local
Lipschitzian error-bound theorem under continuity alone. A continuous
monotone field with a unique semistable solution disproves both printed
statements. The obstruction comes from tests on the infeasible side of
the orthant.
-/

open Bornology Complementarity Filter Metric ProductVI Set
open scoped Topology

namespace FacchineiPang.Chapter06

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Orthant" => nonnegOrthant (Fin 2)

private noncomputable def twoVector (a b : ℝ) : E := WithLp.toLp 2 ![a, b]

@[simp] private theorem twoVector_zero (a b : ℝ) : twoVector a b 0 = a := rfl
@[simp] private theorem twoVector_one (a b : ℝ) : twoVector a b 1 = b := rfl

private noncomputable def fourthPart (x : ℝ) : ℝ := √(√(max 0 (-x)))

private theorem fourthPart_nonneg (x : ℝ) : 0 ≤ fourthPart x := Real.sqrt_nonneg _

private theorem fourthPart_pow_four (x : ℝ) : fourthPart x ^ 4 = max 0 (-x) := by
  unfold fourthPart
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (le_max_left _ _)]

private theorem fourthPart_eq_zero {x : ℝ} (hx : 0 ≤ x) : fourthPart x = 0 := by
  simp [fourthPart, max_eq_left (neg_nonpos.mpr hx)]

private theorem fourthPart_antitone : Antitone fourthPart := by
  intro x y hxy
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (max_le_max le_rfl (neg_le_neg hxy)))

private noncomputable def cuspField (x : E) : E :=
  twoVector (x 0 - fourthPart (x 1) ^ 3) (1 - fourthPart (x 1) ^ 2)

@[simp] private theorem cuspField_zero_coordinate (x : E) :
    cuspField x 0 = x 0 - fourthPart (x 1) ^ 3 := rfl

@[simp] private theorem cuspField_one_coordinate (x : E) :
    cuspField x 1 = 1 - fourthPart (x 1) ^ 2 := rfl

private theorem cuspField_continuous : Continuous cuspField := by
  have hpart : Continuous fourthPart := by unfold fourthPart; fun_prop
  have h₀ : Continuous (fun x : E ↦ x 0 - fourthPart (x 1) ^ 3) :=
    (PiLp.continuous_apply 2 _ 0).sub ((hpart.comp (PiLp.continuous_apply 2 _ 1)).pow 3)
  have h₁ : Continuous (fun x : E ↦ 1 - fourthPart (x 1) ^ 2) :=
    continuous_const.sub ((hpart.comp (PiLp.continuous_apply 2 _ 1)).pow 2)
  unfold cuspField twoVector
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
  exact continuous_pi (fun i ↦ by fin_cases i <;> assumption)

private theorem cuspField_on_orthant {x : E} (hx : x ∈ Orthant) :
    cuspField x = twoVector (x 0) 1 := by
  have h := fourthPart_eq_zero (hx 1)
  ext i
  fin_cases i <;> simp [h]

private theorem cube_sub_sq_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ 3 - b ^ 3) ^ 2 ≤ 2 * (a ^ 4 - b ^ 4) * (a ^ 2 - b ^ 2) := by
  have h₁ : a ^ 2 + a * b + b ^ 2 ≤ (a + b) ^ 2 := by nlinarith only [mul_nonneg ha hb]
  have h₂ := pow_le_pow_left₀ (show 0 ≤ a ^ 2 + a * b + b ^ 2 by positivity) h₁ 2
  have h₃ : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith only [sq_nonneg (a - b)]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg (a + b))
  calc
    (a ^ 3 - b ^ 3) ^ 2 = (a - b) ^ 2 * (a ^ 2 + a * b + b ^ 2) ^ 2 := by ring
    _ ≤ (a - b) ^ 2 * ((a + b) ^ 2 * (2 * (a ^ 2 + b ^ 2))) :=
      mul_le_mul_of_nonneg_left (h₂.trans (by simpa only [pow_two] using h₄))
        (sq_nonneg _)
    _ = 2 * (a ^ 4 - b ^ 4) * (a ^ 2 - b ^ 2) := by ring

private theorem fourthPart_secant (x y : ℝ) :
    (fourthPart x ^ 4 - fourthPart y ^ 4) * (fourthPart x ^ 2 - fourthPart y ^ 2) ≤
      (x - y) * (fourthPart y ^ 2 - fourthPart x ^ 2) := by
  wlog hyx : y ≤ x generalizing x y
  · have h := this y x (le_of_not_ge hyx)
    linarith only [h]
  have h₂ : 0 ≤ fourthPart y ^ 2 - fourthPart x ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (fourthPart_nonneg x) (fourthPart_antitone hyx) 2)
  have h₄ : fourthPart y ^ 4 - fourthPart x ^ 4 ≤ x - y := by
    rw [fourthPart_pow_four, fourthPart_pow_four]
    by_cases hx : 0 ≤ x
    · rw [max_eq_left (neg_nonpos.mpr hx), sub_zero]
      exact max_le (sub_nonneg.mpr hyx) (by linarith only [hx])
    · have hy : y < 0 := hyx.trans_lt (lt_of_not_ge hx)
      rw [max_eq_right (neg_nonneg.mpr (le_of_lt hy)),
        max_eq_right (neg_nonneg.mpr (le_of_not_ge hx))]
      linarith
  calc
    _ = (fourthPart y ^ 4 - fourthPart x ^ 4) * (fourthPart y ^ 2 - fourthPart x ^ 2) := by
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₄ h₂

private theorem cuspField_monotone : IsMonotoneOperatorOn cuspField (univ : Set E) := by
  apply isMonotoneOperatorOn_iff.mpr
  intro x _ y _
  let a := fourthPart (x 1)
  let b := fourthPart (y 1)
  let u := x 0 - y 0
  let v := x 1 - y 1
  have hg : (a ^ 3 - b ^ 3) ^ 2 ≤ 2 * (v * (b ^ 2 - a ^ 2)) := by
    have h₁ := cube_sub_sq_le a b (fourthPart_nonneg _) (fourthPart_nonneg _)
    have h₂ := fourthPart_secant (x 1) (y 1)
    dsimp only [a, b, v] at h₁ h₂ ⊢
    linarith only [h₁, h₂]
  have hv : 0 ≤ v * (b ^ 2 - a ^ 2) := by linarith only [hg, sq_nonneg (a ^ 3 - b ^ 3)]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Real.inner_apply, PiLp.sub_apply, cuspField_zero_coordinate,
    cuspField_one_coordinate]
  change 0 ≤ (x 0 - fourthPart (x 1) ^ 3 - (y 0 - fourthPart (y 1) ^ 3)) * u +
    (1 - a ^ 2 - (1 - b ^ 2)) * v
  have he : x 0 - fourthPart (x 1) ^ 3 - (y 0 - fourthPart (y 1) ^ 3) =
      u - (a ^ 3 - b ^ 3) := by dsimp only [a, b, u]; ring
  rw [he]
  nlinarith only [sq_nonneg (u - (a ^ 3 - b ^ 3) / 2), hg, hv]

private theorem cuspField_solution_iff (x : E) : IsNonlinearSolution cuspField x ↔ x = 0 := by
  rw [isNonlinearSolution_iff]
  constructor
  · intro h
    have hx : x ∈ Orthant := fun i ↦ (h i).1
    rw [cuspField_on_orthant hx] at h
    have h₀ : x 0 = 0 := (mul_eq_zero.mp (h 0).2.2).elim id id
    have h₁ : x 1 = 0 := by simpa using (h 1).2.2
    ext i
    fin_cases i <;> assumption
  · rintro rfl i
    have h := cuspField_on_orthant (x := (0 : E)) (fun _ ↦ le_rfl)
    rw [h]
    fin_cases i
    · change (0 : ℝ) ≤ 0 ∧ 0 ≤ (0 : ℝ) ∧ 0 * 0 = (0 : ℝ)
      norm_num
    · change (0 : ℝ) ≤ 0 ∧ 0 ≤ (1 : ℝ) ∧ 0 * 1 = (0 : ℝ)
      norm_num

private theorem cuspField_semistable : IsVISemistableSolution Orthant cuspField (0 : E) := by
  apply (isVISemistableSolution_iff_isVISemiregularSolution cuspField_continuous).mpr
  refine ⟨isVariationalInequalitySolution_iff_isNonlinearSolution.mpr
    ((cuspField_solution_iff 0).mpr rfl), 1, zero_lt_one, 1, zero_lt_one,
    1 / 2, by norm_num, fun q hq x _ hx ↦ ?_⟩
  have hn := isNonlinearSolution_iff.mp
    (isVariationalInequalitySolution_iff_isNonlinearSolution.mp hx)
  have hxK : x ∈ Orthant := fun i ↦ (hn i).1
  have hq₁ := (PiLp.norm_apply_le q (1 : Fin 2)).trans_lt hq
  have hq₁' : 0 < q 1 + 1 := by linarith only [(abs_lt.mp hq₁).1]
  rw [cuspField_on_orthant hxK] at hn
  have h₁ : x 1 = 0 := (mul_eq_zero.mp (hn 1).2.2).resolve_right hq₁'.ne'
  have hnorm : ‖x‖ = |x 0| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h₁, sq_abs]
    ring
  rw [sub_zero, one_mul, hnorm]
  rcases mul_eq_zero.mp (hn 0).2.2 with h₀ | h₀
  · simp [h₀]
  · have he : x 0 = -q 0 := by
      change q 0 + x 0 = 0 at h₀
      linarith
    rw [he, abs_neg]
    exact PiLp.norm_apply_le q 0

private theorem cuspField_test (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) :
    let x := twoVector (t ^ 3) (-(t ^ 4))
    t ^ 3 ≤ ‖x‖ ∧ ‖x‖ ≤ t ^ 3 + t ^ 4 ∧
      ‖minResidual id cuspField x‖ = t ^ 4 ∧
      (∑ i, max 0 (x i * cuspField x i)) = 0 := by
  dsimp only
  let x := twoVector (t ^ 3) (-(t ^ 4))
  have ht₀ := ht.le
  have hpart : fourthPart (x 1) = t := by
    have hp := fourthPart_pow_four (x 1)
    simp only [x, twoVector_one, neg_neg, max_eq_right (pow_nonneg ht₀ 4)] at hp
    exact (pow_left_inj₀ (fourthPart_nonneg _) ht₀ (by norm_num : (4 : ℕ) ≠ 0)).mp hp
  have hx₀ : x 0 = t ^ 3 := rfl
  have hx₁ : x 1 = -(t ^ 4) := rfl
  have hF₀ : cuspField x 0 = 0 := by rw [cuspField_zero_coordinate, hx₀, hpart, sub_self]
  have hF₁ : cuspField x 1 = 1 - t ^ 2 := by rw [cuspField_one_coordinate, hpart]
  have ht₂ : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr (pow_le_one₀ ht₀ ht₁)
  have hm₀ : minResidual id cuspField x 0 = 0 := by
    simp [hx₀, hF₀, min_eq_right (pow_nonneg ht₀ 3)]
  have hm₁ : minResidual id cuspField x 1 = -(t ^ 4) := by
    simp [hx₁, hF₁, min_eq_left ((neg_nonpos.mpr (pow_nonneg ht₀ 4)).trans ht₂)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hx₀, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht₀ 3)] using
      PiLp.norm_apply_le x 0
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hx₀, hx₁, neg_sq]
    nlinarith only [mul_nonneg (pow_nonneg ht₀ 3) (pow_nonneg ht₀ 4)]
  · apply (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg ht₀ 4)).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hm₀, hm₁, neg_sq]
    ring
  · rw [Fin.sum_univ_two, hF₀, hF₁, hx₁, mul_zero, max_self, zero_add]
    exact max_eq_left (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg ht₀ 4)) ht₂)

private theorem cuspField_no_bound {r : E → ℝ}
    (hr : ∀ x, ‖x‖ ≤ 1 → r x = 0) :
    ¬ ∃ C > (0 : ℝ), ∀ x, ‖x‖ ≤ C * (‖minResidual id cuspField x‖ + r x) := by
  rintro ⟨C, hC, hb⟩
  let t := min (1 / 2) (1 / (2 * (C + 1)))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht₁ : t ≤ 1 / 2 := min_le_left _ _
  let x := twoVector (t ^ 3) (-(t ^ 4))
  obtain ⟨hl, hu, hm, _⟩ := cuspField_test t ht (ht₁.trans (by norm_num))
  have hx : ‖x‖ ≤ 1 := hu.trans (by
    have h₃ := pow_le_pow_left₀ ht.le ht₁ 3
    have h₄ := pow_le_pow_left₀ ht.le ht₁ 4
    norm_num at h₃ h₄
    linarith only [h₃, h₄])
  have h := hb x
  rw [hr x hx, add_zero, hm] at h
  have hCt : C * t < 1 := by
    have h' := (le_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp
      (min_le_right (1 / 2) (1 / (2 * (C + 1))))
    nlinarith only [h', ht]
  have hlt := mul_lt_mul_of_pos_right hCt (pow_pos ht 3)
  nlinarith only [hl, h, hlt]

/-- Corollary 6.3.9 fails for continuous P-star fields. The counterexample
is monotone and has a unique semistable solution at zero. -/
theorem counterexample_6_3_9_continuity :
    ∃ F : E → E, Continuous F ∧ IsMonotoneOperatorOn F univ ∧
      IsPStarOnWith F univ 1 ∧ IsVISemistableSolution Orthant F 0 ∧
      {x | IsNonlinearSolution F x} = {(0 : E)} ∧
      ¬ ∃ C > (0 : ℝ), ∀ x, ‖x‖ ≤ C * (‖minResidual id F x‖ +
        ∑ i, max 0 (x i * F x i)) := by
  refine ⟨cuspField, cuspField_continuous, cuspField_monotone,
    isPStarOnWith_of_monotone cuspField_monotone zero_lt_one, cuspField_semistable,
    Set.ext fun x ↦ cuspField_solution_iff x, ?_⟩
  rintro ⟨C, hC, hb⟩
  let t := 1 / (2 * (C + 1))
  have ht : 0 < t := by positivity
  have ht₁ : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let x := twoVector (t ^ 3) (-(t ^ 4))
  obtain ⟨hl, _, hm, hp⟩ := cuspField_test t ht ht₁
  have h := hb x
  rw [hm, hp, add_zero] at h
  have htC : C * t < 1 := by
    dsimp [t]
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  have hlt := mul_lt_mul_of_pos_right htC (pow_pos ht 3)
  nlinarith only [hl, h, hlt]

/-- Theorem 6.3.8 fails under its printed premises, even when every solution
is semistable. A growing auxiliary term can be zero near the solution. -/
theorem counterexample_6_3_8_continuity :
    ∃ (F : E → E) (r : E → ℝ),
      Continuous F ∧ (∀ x, 0 ≤ r x) ∧ IsVISemistableSolution Orthant F 0 ∧
      {x | IsNonlinearSolution F x} = {(0 : E)} ∧
      (∃ ε > (0 : ℝ), IsBounded {x | ‖minResidual id F x‖ ≤ ε}) ∧
      (∀ x : ℕ → E, Tendsto (fun k ↦ ‖x k‖) atTop atTop →
        ¬ Tendsto (fun k ↦ r (x k) / ‖x k‖) atTop (𝓝 0)) ∧
      ¬ ∃ C > (0 : ℝ), ∀ x,
        infDist x {y | IsNonlinearSolution F y} ≤ C * (‖minResidual id F x‖ + r x) := by
  let r (x : E) := max 0 (‖x‖ - 1)
  have hS : {x | IsNonlinearSolution cuspField x} = {(0 : E)} :=
    Set.ext fun x ↦ cuspField_solution_iff x
  refine ⟨cuspField, r, cuspField_continuous, (fun x ↦ le_max_left _ _),
    cuspField_semistable, hS, ?_, ?_, ?_⟩
  · let A (_ : Fin 2) := Ici (0 : ℝ)
    have hK : feasible A = Orthant := by ext x; simp [feasible, A, nonnegOrthant]
    have hA : {x | IsVariationalInequalitySolution cuspField 0 0 (feasible A) x} =
        {(0 : E)} := by
      rw [hK]
      exact (Set.ext fun _ ↦ isVariationalInequalitySolution_iff_isNonlinearSolution).trans hS
    have hP := (isPStarOnWith_of_monotone cuspField_monotone zero_lt_one).isPZeroOn
    have hne : {x | IsVariationalInequalitySolution cuspField 0 0 (feasible A) x}.Nonempty :=
      hA.symm ▸ singleton_nonempty 0
    have hCompact : IsCompact {x | IsVariationalInequalitySolution cuspField
        0 0 (feasible A) x} := hA.symm ▸ isCompact_singleton
    obtain ⟨ε, hε, hB⟩ := ProductVI.IsPZeroOn.exists_pos_isBounded_naturalMap_sublevel
      (K := A) hP cuspField_continuous (fun _ ↦ isClosed_Ici) (fun _ ↦ convex_Ici _) hne hCompact
    exact ⟨ε, hε, by simpa only [hK, naturalMap_orthant_eq_minResidual] using hB⟩
  · intro x hx hz
    obtain ⟨k, hk, hz'⟩ := ((hx.eventually_ge_atTop 2).and
      (hz.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
    have hn : 0 < ‖x k‖ := by linarith
    have hr : ‖x k‖ - 1 ≤ r (x k) := le_max_right _ _
    have hlt := (div_lt_iff₀ hn).mp hz'
    linarith only [hk, hr, hlt]
  · rw [hS]
    simp only [infDist_singleton, dist_zero_right]
    exact cuspField_no_bound fun x hx ↦ max_eq_left (sub_nonpos.mpr hx)

end FacchineiPang.Chapter06
