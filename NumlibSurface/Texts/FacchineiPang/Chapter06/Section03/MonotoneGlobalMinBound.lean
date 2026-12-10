/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.PseudomonotoneStability
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section03.ContinuousResidualCounterexample
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section03.GlobalMinResidual

/-!
# The aggregate complementarity residual for monotone fields
-/

open Complementarity Filter Metric ProductVI Set
open scoped NNReal Topology

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Orthant" => nonnegOrthant (Fin n)

private theorem aggregate_positive_le_sum (u v : E) :
    max 0 (inner ℝ u v) ≤ ∑ i, max 0 (u i * v i) := by
  refine max_le (Finset.sum_nonneg fun i _ => le_max_left _ _) ?_
  simp only [PiLp.inner_apply, Real.inner_apply]
  exact Finset.sum_le_sum fun i _ => le_max_right _ _

/-- The aggregate residual in **Remark 6.3.10** of [facchinei2003finite]
can fail under continuity even for a monotone field with a unique
semistable solution. -/
theorem counterexample_6_3_10_continuity :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    ∃ F : E₂ → E₂, Continuous F ∧ IsMonotoneOperatorOn F univ ∧
      IsVISemistableSolution (nonnegOrthant (Fin 2)) F 0 ∧
      {x | IsNonlinearSolution F x} = {(0 : E₂)} ∧
      ¬ ∃ C > (0 : ℝ), ∀ x,
        ‖x‖ ≤ C * (‖minResidual id F x‖ + max 0 (inner ℝ x (F x))) := by
  obtain ⟨F, hF, hmon, _, ha, hs, hbad⟩ := counterexample_6_3_9_continuity
  refine ⟨F, hF, hmon, ha, hs, ?_⟩
  rintro ⟨C, hC, h⟩
  exact hbad ⟨C, hC, fun x => (h x).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (aggregate_positive_le_sum x (F x)) _) hC.le)⟩

private theorem monotone_aggregate_growth {F : E → E} (hM : IsMonotoneOperatorOn F univ)
    {y : E} (hy : ∀ i, 0 ≤ y i) (hFy : ∀ i, 0 < F y i) :
    ∃ m > (0 : ℝ), ∃ A B D : ℝ, ∀ x : E,
      m * ‖x‖ ≤ max 0 (inner ℝ x (F x)) + A * ‖negativePart x‖ +
        B * ‖negativePart (F x)‖ + D := by
  classical
  obtain ⟨m, hm, hmF⟩ : ∃ m > (0 : ℝ), ∀ i, m ≤ F y i := by
    by_cases hn : Nonempty (Fin n)
    · obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
        (fun j => F y j) Finset.univ_nonempty
      exact ⟨F y i, hFy i, fun j => hi j (Finset.mem_univ j)⟩
    · exact ⟨1, one_pos, fun i => (hn ⟨i⟩).elim⟩
  refine ⟨m, hm, ∑ i, (F y i + m), ∑ i, y i, ∑ i, y i * F y i, fun x => ?_⟩
  have hneg (z : E) (i : Fin n) : - z i ≤ ‖negativePart z‖ := by
    have h := PiLp.norm_apply_le (negativePart z) i
    rw [Real.norm_eq_abs, negativePart_apply, abs_of_nonneg (le_max_left _ _)] at h
    exact (le_max_right _ _).trans h
  have hterm (i : Fin n) :
      m * |x i| + (F x i - F y i) * (x i - y i) ≤ x i * F x i +
        (F y i + m) * ‖negativePart x‖ + y i * ‖negativePart (F x)‖ + y i * F y i := by
    have ha : m * |x i| - x i * F y i ≤ (F y i + m) * ‖negativePart x‖ := by
      by_cases hi : 0 ≤ x i
      · rw [abs_of_nonneg hi]
        have hmxi : m * x i ≤ x i * F y i := by
          simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hmF i) hi
        exact (sub_nonpos.mpr hmxi).trans
          (mul_nonneg (add_nonneg (hFy i).le hm.le) (norm_nonneg _))
      · rw [abs_of_neg (lt_of_not_ge hi)]
        calc
          _ = (F y i + m) * (-x i) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hneg x i) (add_nonneg (hFy i).le hm.le)
    have hb := mul_le_mul_of_nonneg_left (hneg (F x) i) (hy i)
    calc
      _ = x i * F x i + (m * |x i| - x i * F y i) + y i * (-F x i) + y i * F y i := by ring
      _ ≤ _ := by linarith only [ha, hb]
  have hM' := (isMonotoneOperatorOn_iff.mp hM) (mem_univ x) (mem_univ y)
  simp only [PiLp.inner_apply, PiLp.sub_apply, Real.inner_apply] at hM'
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  have hnorm : ‖x‖ ≤ ∑ i, |x i| := by
    apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun i => |x i|) (fun _ _ => abs_nonneg _)
  have hxF : (∑ i, x i * F x i) = inner ℝ x (F x) := by
    simp only [PiLp.inner_apply, Real.inner_apply]
  rw [hxF] at hsum
  simp only [Finset.sum_add_distrib]
  linarith only [hsum, hM', mul_le_mul_of_nonneg_left hnorm hm.le,
    le_max_right 0 (inner ℝ x (F x))]

private theorem monotone_aggregate_not_sublinear {F : E → E} (hM : IsMonotoneOperatorOn F univ)
    {y : E} (hy : ∀ i, 0 ≤ y i) (hFy : ∀ i, 0 < F y i)
    (x : ℕ → E) (hEscape : Tendsto (fun k => ‖x k‖) atTop atTop)
    (hx : Tendsto (fun k => ‖negativePart (x k)‖ / ‖x k‖) atTop (𝓝 0))
    (hFx : Tendsto (fun k => ‖negativePart (F (x k))‖ / ‖x k‖) atTop (𝓝 0)) :
    ¬ Tendsto (fun k => max 0 (inner ℝ (x k) (F (x k))) / ‖x k‖) atTop (𝓝 0) := by
  intro h
  obtain ⟨m, hm, A, B, D, hbound⟩ := monotone_aggregate_growth hM hy hFy
  have hD : Tendsto (fun k => D / ‖x k‖) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hEscape).const_mul D
  have hT := ((h.add (hx.const_mul A)).add (hFx.const_mul B)).add hD
  simp only [mul_zero, zero_add] at hT
  have hm₀ : m ≤ 0 := ge_of_tendsto hT (by
    filter_upwards [hEscape.eventually_ge_atTop 1] with k hk
    have hk₀ : 0 < ‖x k‖ := zero_lt_one.trans_le hk
    have he := div_le_div_of_nonneg_right (hbound (x k)) hk₀.le
    simpa only [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hk₀.ne'] using he)
  exact hm.not_ge hm₀

/-- The smaller residual in **Remark 6.3.10** of [facchinei2003finite]
gives the global estimate for a continuous monotone field that is
locally Lipschitz at the semistable solution. -/
theorem remark_6_3_10_of_locally_lipschitz {F : E → E}
    (hF : Continuous F) (hM : IsMonotoneOperatorOn F univ) {a : E}
    (ha : IsVISemistableSolution Orthant F a) {δ : ℝ} (hδ : 0 < δ)
    {L : ℝ≥0} (hLip : LipschitzOnWith L F (ball a δ)) :
    ∃ C > (0 : ℝ), ∀ x,
      ‖x - a‖ ≤ C * (‖minResidual id F x‖ + max 0 (inner ℝ x (F x))) := by
  let A (_ : Fin n) := Ici (0 : ℝ)
  let S := {x | IsVariationalInequalitySolution F 0 0 (feasible A) x}
  have hK : feasible A = Orthant := by ext x; simp [feasible, A, nonnegOrthant]
  have hAcl (i : Fin n) : IsClosed (A i) := isClosed_Ici
  have hAc (i : Fin n) : Convex ℝ (A i) := convex_Ici _
  have haS : a ∈ S := by dsimp only [S]; rw [hK]; exact ha.1
  have hP : IsPZeroOn F univ := (isPStarOnWith_of_monotone hM one_pos).isPZeroOn
  have hP₀ : IsPZeroOn F (feasible A) := fun _ _ _ _ hxy =>
    hP (mem_univ _) (mem_univ _) hxy
  have hMono : IsMonotoneOperatorOn F (feasible A) :=
    isMonotoneOperatorOn_iff.mpr fun _ _ _ _ =>
      (isMonotoneOperatorOn_iff.mp hM) (mem_univ _) (mem_univ _)
  have hSemi : IsVISemiregularSolution (feasible A) F a :=
    hK.symm ▸ (isVISemistableSolution_iff_isVISemiregularSolution hF).mp ha
  have hs : S = {a} :=
    (hSemi.unique_and_isVIStableSolution_of_isPseudoMonotoneOn (isClosed_feasible hAcl)
      (convex_feasible hAc) hF hMono.isPseudoMonotoneOn).1
  have hS : {x | IsNonlinearSolution F x} = {a} := by
    simpa only [S, hK, isVariationalInequalitySolution_iff_isNonlinearSolution] using hs
  have hcomp : IsCompact S := hs.symm ▸ isCompact_singleton
  have hsmall :=
    hP.exists_pos_isBounded_naturalMap_sublevel hF hAcl hAc ⟨a, haS⟩ hcomp
  obtain ⟨ε, hε, hshift⟩ :=
    hP₀.exists_solution_add_const_of_isCompact hF.continuousOn hAcl hAc ⟨a, haS⟩ hcomp
  let e : E := WithLp.toLp 2 (fun _ => 1)
  let t := ε / (2 * (1 + ‖e‖))
  have ht : 0 < t := by positivity
  have hshiftSmall : ‖-(t • e)‖ < ε := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_comm]
    change ‖e‖ * (ε / (2 * (1 + ‖e‖))) < ε
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith only [hε, mul_nonneg hε.le (norm_nonneg e)]
  obtain ⟨y, hy⟩ := hshift (-(t • e)) hshiftSmall
  rw [hK, isVariationalInequalitySolution_iff_isNonlinearSolution, isNonlinearSolution_iff] at hy
  have hyF (i : Fin n) : 0 < F y i := by
    have h := (hy i).2.1
    rw [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply] at h
    have he : e i = 1 := rfl
    rw [he, smul_eq_mul, mul_one] at h
    linarith only [h, ht]
  have hne : {x | IsNonlinearSolution F x}.Nonempty := hS.symm ▸ singleton_nonempty a
  have hstable (z : E) (hz : IsNonlinearSolution F z) : IsVISemistableSolution Orthant F z := by
    have hz' : z ∈ ({a} : Set E) := hS ▸ hz
    simpa only [mem_singleton_iff.mp hz'] using ha
  have hLA (z : E) (hz : IsNonlinearSolution F z) :
      ∃ δ > (0 : ℝ), ∃ L : ℝ≥0, LipschitzOnWith L F (ball z δ) := by
    have hz' : z ∈ ({a} : Set E) := hS ▸ hz
    exact ⟨δ, hδ, L, (mem_singleton_iff.mp hz').symm ▸ hLip⟩
  obtain ⟨C, hC, hb⟩ := theorem_6_3_8_of_semistable_solutions hF
    (r := fun x => max 0 (inner ℝ x (F x))) (fun _ => le_max_left _ _) hne hstable hLA
    (by simpa only [hK, naturalMap_orthant_eq_minResidual] using hsmall)
    (fun x _ => monotone_aggregate_not_sublinear hM (fun i => (hy i).1) hyF x)
  exact ⟨C, hC, by simpa only [hS, infDist_singleton, dist_eq_norm] using hb⟩

end FacchineiPang.Chapter06
