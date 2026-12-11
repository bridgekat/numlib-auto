/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.ConstrainedLineSearch

/-!
# Localized LCP selection in the constrained FB line search

Source: [facchinei2003finite], Volume II, Algorithm 9.1.39 and
Theorem 9.1.40(c), pp. 847–848. A remote linearized solution can be rejected
at every iterate if the algorithm is allowed to select any LCP solution.
-/

open Complementarity Filter InnerProductSpace Metric Optimization LineSearch Set Topology
  Numlib.Optimization

namespace FacchineiPang.Chapter09

local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "K" => nonnegOrthant (Fin 1)

private noncomputable def column : ℝ →L[ℝ] E :=
  (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap

@[simp] private theorem column_apply (t : ℝ) (j : Fin 1) : column t j = t := rfl

private noncomputable def scalarField (t : ℝ) : ℝ := (1 - t ^ 2) / 2

private noncomputable def selectionField (x : E) : E := column (scalarField (x 0))

private noncomputable def scalarMerit (t : ℝ) : ℝ := (t ^ 2 - t) ^ 2 / 2

private noncomputable def slope (t : ℝ) : ℝ := t * (1 - t) * (1 - 2 * t)

private theorem contDiff_selectionField : ContDiff ℝ 1 selectionField := by
  unfold selectionField scalarField
  fun_prop

private theorem fderiv_selectionField (x d : E) (j : Fin 1) :
    fderiv ℝ selectionField x d j = -(x 0) * d 0 := by
  let P : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hf : HasDerivAt scalarField (-(x 0)) (x 0) := by
    unfold scalarField
    convert (((hasDerivAt_pow 2 (x 0)).const_sub 1).div_const 2) using 1; ring
  have hC := hf.comp_hasFDerivAt x P.hasFDerivAt
  have hD := column.hasFDerivAt.comp x hC
  change fderiv ℝ (column ∘ scalarField ∘ P) x d j = _
  rw [hD.fderiv]
  simp [P, smul_eq_mul]

private theorem merit_eq_scalarMerit (x : E) :
    fischerBurmeisterMerit selectionField x = scalarMerit (x 0) := by
  rw [fischerBurmeisterMerit_eq_sum, Fin.sum_univ_one]
  unfold selectionField scalarField scalarMerit fischerBurmeister
  rw [column_apply]
  have hsq : x 0 ^ 2 + ((1 - x 0 ^ 2) / 2) ^ 2 = ((1 + x 0 ^ 2) / 2) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  ring

private theorem fderiv_selection_merit (x d : E) :
    fderiv ℝ (fischerBurmeisterMerit selectionField) x d = slope (x 0) * d 0 := by
  let P : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hs : HasDerivAt scalarMerit (slope (x 0)) (x 0) := by
    unfold scalarMerit slope
    convert ((((hasDerivAt_pow 2 (x 0)).sub (hasDerivAt_id (x 0))).pow 2).div_const 2)
      using 1
    · funext t
      simp only [Pi.pow_apply, Pi.sub_apply, id_eq]
    · simp only [Pi.sub_apply, id_eq]
      ring
  rw [funext merit_eq_scalarMerit]
  change fderiv ℝ (scalarMerit ∘ P) x d = _
  rw [(hs.comp_hasFDerivAt x P.hasFDerivAt).fderiv]
  simp [P, smul_eq_mul]

private theorem gradient_selection_merit (x : E) (j : Fin 1) :
    gradient (fischerBurmeisterMerit selectionField) x j = slope (x 0) := by
  have h := inner_gradient_left (f := fischerBurmeisterMerit selectionField)
    (x := x) (y := column 1)
  simp only [PiLp.inner_apply, Fin.sum_univ_one, Real.inner_apply, column_apply,
    fderiv_selection_merit, mul_one] at h
  have hj : j = 0 := Subsingleton.elim _ _
  rwa [hj]

private theorem selectionField_stronglyStable : IsVIStronglyStableSolution K selectionField 0 := by
  have hfield0 : IsVariationalInequalitySolution selectionField 0 0 K 0 := by
    apply isVariationalInequalitySolution_iff_isNonlinearSolution.mpr
    exact isNonlinearSolution_iff.mpr (by intro j; norm_num [selectionField, scalarField])
  have hpos {G : E → E}
      (hG : VIFieldPerturbationWithin K selectionField 0 (1 / 2) (1 / 4) G)
      {z : E} (hz : z ∈ K) (hb : z ∈ closedBall 0 (1 / 2)) : 0 < G z 0 := by
    have hz' : ‖z‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hb
    have hz0 : |z 0| ≤ 1 / 2 := (show |z 0| ≤ ‖z‖ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (0 : Fin 1)).trans hz'
    have hquad : (z 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs (z 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) hz0 2
    have hf : 3 / 8 ≤ selectionField z 0 := by
      simp only [selectionField, column_apply, scalarField]
      linarith only [hquad]
    have hδ := hG.2 z ⟨hz, hb⟩
    have hx := (PiLp.norm_apply_le (G z - selectionField z) (0 : Fin 1)).trans_lt hδ
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hx
    linarith only [hx.1, hf]
  have hunique {G : E → E}
      (hG : VIFieldPerturbationWithin K selectionField 0 (1 / 2) (1 / 4) G)
      {z : E} (hb : z ∈ ball 0 (1 / 2)) (hz : IsVariationalInequalitySolution G 0 0 K z) :
      z = 0 := by
    have hN := isNonlinearSolution_iff.mp
      (isVariationalInequalitySolution_iff_isNonlinearSolution.mp hz)
    have hp := hpos hG (fun j ↦ (hN j).1) (ball_subset_closedBall hb)
    ext j
    have hj : j = 0 := Subsingleton.elim _ _
    rw [hj, PiLp.zero_apply]
    exact (mul_eq_zero.mp (hN 0).2.2).resolve_right hp.ne'
  refine ⟨hfield0, 1, by norm_num, 1 / 2, by norm_num, 1 / 4, by norm_num, ?_, ?_⟩
  · intro G hG
    refine ⟨0, mem_ball_self (by norm_num),
      isVariationalInequalitySolution_iff_isNonlinearSolution.mpr
      (isNonlinearSolution_iff.mpr fun j ↦ ?_)⟩
    have hp := hpos hG (z := 0) (by intro k; simp) (mem_closedBall_self (by norm_num))
    have hj : j = 0 := Subsingleton.elim _ _
    rw [hj, PiLp.zero_apply, zero_mul]
    exact ⟨le_rfl, hp.le, rfl⟩
  · intro G hG J hJ z hz w hw hzs hws
    rw [hunique hG hz hzs, hunique hJ hw hws, sub_self, norm_zero, one_mul]
    exact norm_nonneg _

private noncomputable def selectionSequence : ℕ → ℝ
  | 0 => 1 / 16
  | k + 1 => selectionSequence k ^ 2 * (3 - 2 * selectionSequence k)

private theorem selection_one_step {s : ℝ} (hs : 0 < s) (hb : s ≤ 1 / 16) :
    0 < s ^ 2 * (3 - 2 * s) ∧ s ^ 2 * (3 - 2 * s) ≤ s / 4 := by
  constructor
  · exact mul_pos (sq_pos_of_pos hs) (by linarith)
  · have hh := mul_le_mul_of_nonneg_left hb hs.le
    have hp := mul_nonneg (sq_nonneg s) hs.le
    nlinarith only [hh, hp, hs.le]

private theorem selection_range (k : ℕ) : selectionSequence k ∈ Ioc 0 (1 / 16) := by
  induction k with
  | zero => norm_num [selectionSequence]
  | succ k ih =>
    exact ⟨(selection_one_step ih.1 ih.2).1,
      (selection_one_step ih.1 ih.2).2.trans (by linarith only [ih.2])⟩

private theorem selection_tendsto : Tendsto selectionSequence atTop (𝓝 0) := by
  have hB (k : ℕ) : selectionSequence k ≤ (1 / 16) * (1 / 4 : ℝ) ^ k := by
    induction k with
    | zero => norm_num [selectionSequence]
    | succ k ih =>
      have hr := selection_range k
      calc
        selectionSequence (k + 1) ≤ selectionSequence k / 4 :=
          (selection_one_step hr.1 hr.2).2
        _ ≤ _ := by rw [pow_succ]; linarith only [ih]
  refine squeeze_zero (fun k ↦ (selection_range k).1.le) hB ?_
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (1 / 4 : ℝ) by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (1 / 16)
  rwa [mul_zero] at h

/-- The eventual LCP-selection assertion of Theorem 9.1.40(c) fails for unrestricted
selection in Algorithm 9.1.39, even in one dimension at a strongly stable solution. -/
theorem counterexample_9_1_40_c_unrestricted_selection :
    ∃ (F : E → E) (x d : ℕ → E) (i : ℕ → ℕ),
      ContDiff ℝ 1 F ∧ IsVIStronglyStableSolution K F 0 ∧
      algorithm_9_1_39 F 1 3 (1 / 4) x d i ∧ Tendsto x atTop (𝓝 0) ∧
      ∀ k, ¬ IsNonlinearSolution (fun _ ↦ F (x k) + fderiv ℝ F (x k) (d k)) (x k + d k) := by
  let F := selectionField
  let x k := column (selectionSequence k)
  let d k := column (-slope (selectionSequence k))
  let i (_ : ℕ) : ℕ := 0
  have hx (k : ℕ) (j : Fin 1) : x k j = selectionSequence k := column_apply _ _
  have hd (k : ℕ) (j : Fin 1) : d k j = -slope (selectionSequence k) := column_apply _ _
  have hslope {s : ℝ} (hs : s ∈ Ioc 0 (1 / 16)) : 0 < slope s ∧ slope s ≤ s := by
    unfold slope
    have hb : 0 < 1 - s := by linarith only [hs.2]
    have hc : 0 < 1 - 2 * s := by linarith only [hs.2]
    refine ⟨mul_pos (mul_pos hs.1 hb) hc, ?_⟩
    exact (mul_le_of_le_one_right (mul_nonneg hs.1.le hb.le) (by linarith only [hs.1.le])).trans
      (mul_le_of_le_one_right hs.1.le (by linarith only [hs.1.le]))
  have hstep (k : ℕ) : x (k + 1) = x k + d k := by
    ext j
    rw [hx, PiLp.add_apply, hx, hd]
    change selectionSequence k ^ 2 * (3 - 2 * selectionSequence k) =
      selectionSequence k - slope (selectionSequence k)
    unfold slope
    ring
  have hnoLcp (k : ℕ) :
      ¬ IsNonlinearSolution (fun _ ↦ F (x k) + fderiv ℝ F (x k) (d k)) (x k + d k) := by
    intro h
    have hf := (isNonlinearSolution_iff.mp h 0).2.2
    rw [← hstep, hx, PiLp.add_apply, fderiv_selectionField, hx, hd] at hf
    change selectionSequence (k + 1) *
      (scalarField (selectionSequence k) + (-(selectionSequence k)) *
        -(slope (selectionSequence k))) = 0 at hf
    have hh := selection_range k
    have hpos : 0 < scalarField (selectionSequence k) := by
      unfold scalarField
      nlinarith only [pow_le_pow_left₀ hh.1.le hh.2 2]
    exact (mul_pos (selection_range (k + 1)).1 (add_pos_of_pos_of_nonneg hpos
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hh.1.le)
        (neg_nonpos.mpr (hslope hh).1.le)))).ne' hf
  refine ⟨F, x, d, i, contDiff_selectionField, selectionField_stronglyStable, ?_, ?_, hnoLcp⟩
  · refine ⟨fun k j ↦ by rw [hx]; exact (selection_range k).1.le, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have hprod := (isNonlinearSolution_iff.mp hk 0).2.2
      rw [hx, gradient_selection_merit, hx] at hprod
      exact (mul_pos (selection_range k).1 (hslope (selection_range k)).1).ne' hprod
    · intro k
      refine Or.inr ⟨?_, Or.inr ?_⟩
      · ext j
        rw [hd]
        change -slope (selectionSequence k) =
          -min (x k j) (gradient (fischerBurmeisterMerit selectionField) (x k) j)
        rw [hx, gradient_selection_merit, hx, min_eq_right (hslope (selection_range k)).2]
      · let s := selectionSequence k
        let w := column (scalarField s / s)
        have hs := selection_range k
        have hF : 0 < scalarField s := by
          unfold scalarField
          nlinarith only [pow_le_pow_left₀ hs.1.le hs.2 2]
        have hw : 0 < scalarField s / s := div_pos hF hs.1
        refine ⟨w, ?_, ?_⟩
        · apply isNonlinearSolution_iff.mpr
          intro j
          have hlinear : (F (x k) + fderiv ℝ F (x k) w) j = 0 := by
            rw [PiLp.add_apply, fderiv_selectionField, hx, show w 0 = scalarField s / s from rfl]
            change scalarField s + (-s) * (scalarField s / s) = 0
            have hne : s ≠ 0 := hs.1.ne'
            rw [show scalarField s + (-s) * (scalarField s / s) =
              scalarField s - (scalarField s / s) * s by ring, div_mul_cancel₀ _ hne, sub_self]
          simp only [hlinear, le_refl, mul_zero, and_true, PiLp.add_apply, hx]
          exact add_nonneg hs.1.le hw.le
        · have hh : 0 < fderiv ℝ (fischerBurmeisterMerit F) (x k) w := by
            rw [fderiv_selection_merit, hx, show w 0 = scalarField s / s from rfl]
            exact mul_pos (hslope hs).1 hw
          change -(1 : ℝ) * ‖w‖ ^ (3 : ℝ) < _
          exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
            (Real.rpow_nonneg (norm_nonneg _) _)).trans_lt hh
    · intro k
      refine ⟨?_, fun _ _ ↦ Nat.zero_le _⟩
      change ModifiedDiniArmijo (fischerBurmeisterMerit F) (1 / 4)
        (-fderiv ℝ (fischerBurmeisterMerit F) (x k) (d k)) (x k) (d k) (dyadicStep 0)
      rw [dyadicStep, pow_zero]
      simp only [ModifiedDiniArmijo, one_smul, ← hstep]
      have hL : fischerBurmeisterMerit F (x (k + 1)) ≤ 1 / 4 * fischerBurmeisterMerit F (x k) := by
        rw [merit_eq_scalarMerit, merit_eq_scalarMerit, hx, hx]
        let s := selectionSequence k
        let t := selectionSequence (k + 1)
        have hs := selection_range k
        have ht := selection_range (k + 1)
        have hts : t ≤ s / 4 := (selection_one_step hs.1 hs.2).2
        have ht_abs : |t ^ 2 - t| ≤ t := by
          have hb : 0 ≤ 1 - t := by linarith [ht.2]
          have hprod : t ^ 2 ≤ t := by nlinarith only [mul_nonneg ht.1.le hb]
          rw [abs_of_nonpos (sub_nonpos.mpr hprod)]
          linarith only [sq_nonneg t]
        have hs_abs : s / 2 ≤ |s ^ 2 - s| := by
          have hprod := mul_nonneg hs.1.le (show 0 ≤ 1 / 2 - s by linarith [hs.2])
          have hsq : s ^ 2 ≤ s := by nlinarith only [hprod, hs.1.le]
          rw [abs_of_nonpos (sub_nonpos.mpr hsq)]
          nlinarith only [hprod]
        unfold scalarMerit
        change (t ^ 2 - t) ^ 2 / 2 ≤ 1 / 4 * ((s ^ 2 - s) ^ 2 / 2)
        have habs : |t ^ 2 - t| ≤ (1 / 2) * |s ^ 2 - s| := by linarith only [ht_abs, hts, hs_abs]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [mul_pow, sq_abs, sq_abs] at hsq
        linarith only [hsq]
      refine hL.trans ?_
      have hh := min_le_right
        ((1 / 4 : ℝ) * 1 * -fderiv ℝ (fischerBurmeisterMerit F) (x k) (d k))
        ((1 - 1 / 4) * fischerBurmeisterMerit F (x k))
      linarith only [hh]
    · intro k
      simpa only [i, dyadicStep, pow_zero, one_smul] using hstep k
  · change Tendsto (column ∘ selectionSequence) atTop (𝓝 0)
    simpa only [map_zero] using column.continuous.continuousAt.tendsto.comp selection_tendsto

end FacchineiPang.Chapter09
