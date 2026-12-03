/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Complementarity.Coercivity
import Numlib.Analysis.Variational.Inequality.Sensitivity.PseudomonotoneStability

/-!
# A stable LCP solution without strong stability
-/

open Complementarity Metric Set

namespace FacchineiPang.Chapter05

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- **Example 5.3.5** of [facchinei2003finite]. The two-dimensional LCP
with the all-ones matrix and zero load has a unique stable solution at
zero. A small negative constant shift gives two nearby solutions. -/
theorem example_5_3_5 :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    let K := nonnegOrthant (Fin 2)
    IsMonotoneOperatorOn M.toEuclideanLin K ∧
      {x | IsVariationalInequalitySolution M.toEuclideanLin 0 0 K x} = {0} ∧
      IsVIStableSolution K M.toEuclideanLin 0 ∧
      ¬IsVIStronglyStableSolution K M.toEuclideanLin 0 := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
  let F := M.toEuclideanLin
  let K := nonnegOrthant (Fin 2)
  have hF (x : E) (i : Fin 2) : F x i = x 0 + x 1 := by
    fin_cases i <;> simp [F, M, Matrix.toEuclideanLin_apply, dotProduct, Fin.sum_univ_two]
  have hFc : Continuous F := F.continuous_of_finiteDimensional
  have hn (x : E) : ‖x‖ ≤ |x 0| + |x 1| := by
    have he := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) x
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs] at he
    nlinarith only [he, mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
      norm_nonneg x, abs_nonneg (x 0), abs_nonneg (x 1)]
  have hKc : IsClosed K := by
    have he : K = ⋂ i : Fin 2, {x : E | 0 ≤ x i} := by
      ext x
      simp only [mem_nonnegOrthant_iff, mem_iInter, mem_ofPred_eq, K]
    rw [he]
    exact isClosed_iInter fun i => isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
  have hKv : Convex ℝ K := by
    intro x hx y hy a b ha hb _ i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (mem_nonnegOrthant_iff.mp hx i))
      (mul_nonneg hb (mem_nonnegOrthant_iff.mp hy i))
  have hmono : IsMonotoneOperatorOn F K := by
    apply isMonotoneOperatorOn_iff.mpr
    intro x _ y _
    rw [← map_sub]
    generalize x - y = v
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      starRingEnd_apply, star_trivial]
    rw [hF v 0, hF v 1]
    nlinarith only [sq_nonneg (v 0 + v 1)]
  have hzero : IsVariationalInequalitySolution F 0 0 K 0 := by
    rw [isVariationalInequalitySolution_iff_isNonlinearSolution, isNonlinearSolution_iff]
    intro i
    simp
  have hsemi : IsVISemiregularSolution K F 0 := by
    refine ⟨hzero, 1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun q _ x _ hsol => ?_⟩
    simp only [sub_zero, one_mul]
    by_cases hzero' : x = 0
    · simp [hzero']
    rw [isVariationalInequalitySolution_iff_isNonlinearSolution, isNonlinearSolution_iff] at hsol
    have hnonneg (i : Fin 2) := (hsol i).1
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hzero' (PiLp.ext (fun j => by simp [h j]))
    have hprod := (hsol i).2.2
    change x i * (q i + F x i) = 0 at hprod
    have he := (mul_eq_zero.mp hprod).resolve_left hi
    rw [hF x i] at he
    have hne : x 0 + x 1 ≤ ‖q‖ := by
      have hi' := PiLp.norm_apply_le q i
      rw [Real.norm_eq_abs] at hi'
      exact (show x 0 + x 1 ≤ |q i| by linarith only [he, neg_le_abs (q i)]).trans hi'
    exact (by simpa only [abs_of_nonneg (hnonneg 0), abs_of_nonneg (hnonneg 1)] using hn x :
      ‖x‖ ≤ x 0 + x 1).trans hne
  obtain ⟨hS, hs⟩ := hsemi.unique_and_isVIStableSolution_of_isPseudoMonotoneOn hKc hKv hFc
    hmono.isPseudoMonotoneOn
  refine ⟨hmono, hS, hs, ?_⟩
  rintro ⟨_, c, _, R, hR, ε, hε, _, hpair⟩
  let t := min (R / 2) (ε / 4)
  have ht : 0 < t := lt_min (half_pos hR) (by positivity)
  have htb : t < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have htε : t + t < ε := by
    have hc : t ≤ ε / 4 := min_le_right _ _
    linarith only [hc, hε]
  let x : E := WithLp.toLp 2 ![t, 0]
  let y : E := WithLp.toLp 2 ![0, t]
  let q : E := WithLp.toLp 2 ![-t, -t]
  let G (w : E) := q + F w
  have hq : ‖q‖ < ε := by
    have hqt := hn q
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg, abs_of_pos ht]
      at hqt
    exact hqt.trans_lt htε
  have hG : VIFieldPerturbationWithin K F 0 R ε G :=
    ⟨continuous_const.add hFc, fun w _ => by simpa only [G, add_sub_cancel_right] using hq⟩
  have hx : x ∈ ball (0 : E) R := by
    have hh := hn x
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one,
      abs_of_pos ht, abs_zero, add_zero] at hh
    simpa only [mem_ball, dist_zero_right] using hh.trans_lt htb
  have hy : y ∈ ball (0 : E) R := by
    have hh := hn y
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one,
      abs_of_pos ht, abs_zero, zero_add] at hh
    simpa only [mem_ball, dist_zero_right] using hh.trans_lt htb
  have hxs : IsVariationalInequalitySolution G 0 0 K x := by
    rw [isVariationalInequalitySolution_iff_isNonlinearSolution, isNonlinearSolution_iff]
    intro i
    change 0 ≤ x i ∧ 0 ≤ q i + F x i ∧ x i * (q i + F x i) = 0
    rw [hF]
    fin_cases i <;> simp [x, q, ht.le]
  have hys : IsVariationalInequalitySolution G 0 0 K y := by
    rw [isVariationalInequalitySolution_iff_isNonlinearSolution, isNonlinearSolution_iff]
    intro i
    change 0 ≤ y i ∧ 0 ≤ q i + F y i ∧ y i * (q i + F y i) = 0
    rw [hF]
    fin_cases i <;> simp [y, q, ht.le]
  have hle := hpair G hG G hG x hx y hy hxs hys
  change ‖x - y‖ ≤ c * ‖(G x - F x) - (G y - F y)‖ at hle
  simp only [G, add_sub_cancel_right, sub_self, norm_zero, mul_zero, norm_le_zero_iff,
    sub_eq_zero] at hle
  have he := congrArg (fun v : E => v 0) hle
  exact ht.ne' (by simpa [x, y] using he)

end FacchineiPang.Chapter05
