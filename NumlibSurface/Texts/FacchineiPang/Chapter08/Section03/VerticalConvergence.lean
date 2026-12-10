/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Optimization.LineSearch.Dini
import Numlib.Optimization.LineSearch.QuadraticDirections
import NumlibSurface.Texts.FacchineiPang.Chapter08.Section03.VerticalLineSearch

/-!
# Section 8.3. The vertical complementarity method at a switching boundary
-/

open Filter Metric Optimization Optimization.LineSearch LineSearch Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter08

section Definitions

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Primal feasibility and coordinatewise complementarity for the two fields. -/
def IsConstrainedVerticalSolution (F G : ι → E → ℝ) (X : Set E) (a : E) : Prop :=
  a ∈ X ∧ ∀ j, min (F j a) (G j a) = 0

/-- The conditions (8.3.36). The three values of `b` encode the three
parts of the partition at ties. Strict inequalities fix the corresponding
branch of the linearization. -/
def VerticalPartitionLinearization (F G : ι → E → ℝ) (X : Set E) (a : E) : Prop :=
  ∀ b : ι → Ordering,
    (∀ j, F j a < G j a → b j = .lt) →
    (∀ j, G j a < F j a → b j = .gt) →
    ∃ d ∈ feasibleSteps X a, ∀ j,
      match b j with
      | .lt => F j a + fderiv ℝ (F j) a d = 0
      | .gt => G j a + fderiv ℝ (G j) a d = 0
      | .eq => (min (F j a) (G j a)) ^ 2 +
          max (F j a * fderiv ℝ (F j) a d) (G j a * fderiv ℝ (G j) a d) ≤ 0

omit [Fintype ι] in
/-- The exact solution direction in the reverse implication of Proposition 8.3.21. -/
theorem proposition_8_3_21_solution_implies_linearization {F G : ι → E → ℝ} {X : Set E}
    {a : E} (h : IsConstrainedVerticalSolution F G X a) :
    VerticalPartitionLinearization F G X a := by
  intro b hF hG
  refine ⟨0, zero_mem_feasibleSteps.mpr h.1, fun j => ?_⟩
  have hmin := h.2 j
  cases hj : b j with
  | lt =>
      have hle : F j a ≤ G j a := by
        by_contra! hgt
        exact Ordering.noConfusion (hj.symm.trans (hG j hgt))
      simpa [hj, min_eq_left hle] using hmin
  | gt =>
      have hle : G j a ≤ F j a := by
        by_contra! hlt
        exact Ordering.noConfusion (hj.symm.trans (hF j hlt))
      simpa [hj, min_eq_right hle] using hmin
  | eq => simp [hmin]

/-- The least-index run of the vertical complementarity procedure of
Section 8.3.4 with a uniformly positive and bounded symmetric model. -/
structure VerticalMinimumArmijoRun (F G : ι → E → ℝ) (X : Set E)
    (H : ℕ → E →L[ℝ] E) (γ : ℝ) (x d : ℕ → E) (i : ℕ → ℕ) : Prop where
  parameter : γ ∈ Ioo (0 : ℝ) 1
  feasible : ∀ k, x k ∈ X
  symmetric : ∀ k, (H k : E →ₗ[ℝ] E).IsSymmetric
  bounded : ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ k v, c * ‖v‖ ^ 2 ≤ ⟪H k v, v⟫ ∧
    ⟪H k v, v⟫ ≤ C * ‖v‖ ^ 2
  direction : ∀ k,
    DirectionalQuadraticMinimizer (verticalMinimumMajorant F G (x k)) (H k) X (x k) (d k)
  descent : ∀ k, verticalMinimumMajorant F G (x k) (d k) < 0
  leastIndex : ∀ k, IsDiniArmijoIndex (verticalMinimumMerit F G) γ
    (-verticalMinimumMajorant F G (x k) (d k)) (x k) (d k) (i k)
  next : ∀ k, x (k + 1) = x k + dyadicStep (i k) • d k

end Definitions

section Counterexample

local notation "E" => EuclideanSpace ℝ (Fin 2)

private noncomputable def axis : E := EuclideanSpace.single 0 1

private noncomputable def coord (j : Fin 2) : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) j

private noncomputable def fBranch (_ : Unit) (y : E) : ℝ := coord 0 y - 1

private noncomputable def gBranch (_ : Unit) (y : E) : ℝ := -3 * coord 0 y + coord 1 y - 1

private noncomputable def radius (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (2 * k) / 3

private theorem radius_pos (k : ℕ) : 0 < radius k := by unfold radius; positivity

private theorem radius_le (k : ℕ) : radius k ≤ 1 / 3 := by
  unfold radius
  exact div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)

private theorem radius_succ (k : ℕ) : radius (k + 1) = radius k / 4 := by
  unfold radius
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
  ring

private theorem dyadic_even (k : ℕ) : dyadicStep (2 * k + 2) = (3 / 4) * radius k := by
  unfold dyadicStep radius
  rw [pow_add]
  ring

private theorem coord_apply (j : Fin 2) (y : E) : coord j y = y j := rfl

private theorem axis0 : coord 0 axis = 1 := by simp [coord_apply, axis]

private theorem axis1 : coord 1 axis = 0 := by simp [coord_apply, axis]

private theorem axis_inner (y : E) : ⟪axis, y⟫ = coord 0 y := by
  simp [axis, coord_apply, EuclideanSpace.inner_single_left]

private theorem axis_norm : ‖axis‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, axis_inner, axis0]

private theorem f_axis (s : ℝ) : fBranch () (s • axis) = s - 1 := by
  simp [fBranch, map_smul, smul_eq_mul, axis0]

private theorem g_axis (s : ℝ) : gBranch () (s • axis) = -3 * s - 1 := by
  simp [gBranch, map_smul, smul_eq_mul, axis0, axis1]

private theorem f_deriv (y : E) : fderiv ℝ (fBranch ()) y = coord 0 :=
  ((coord 0).hasFDerivAt.sub_const 1).fderiv

private theorem g_deriv (y : E) : fderiv ℝ (gBranch ()) y = (-3 : ℝ) • coord 0 + coord 1 := by
  let L := (-3 : ℝ) • coord 0 + coord 1
  have hg : gBranch () = fun z => L z - 1 := by
    ext z
    simp only [L, gBranch, add_apply, smul_apply, smul_eq_mul]
  rw [hg]
  exact (L.hasFDerivAt.sub_const 1).fderiv

private theorem majorant_neg_axis (r : ℝ) (hr : 0 < r) (d : E) :
    verticalMinimumMajorant fBranch gBranch ((-r) • axis) d = (-r - 1) * coord 0 d := by
  have hfg : fBranch () ((-r) • axis) < gBranch () ((-r) • axis) := by
    rw [f_axis, g_axis]
    linarith
  unfold verticalMinimumMajorant
  rw [Fintype.sum_unique]
  change verticalMinimumMajorantComponent (fBranch ()) (gBranch ()) _ d = _
  rw [verticalMinimumMajorantComponent, ite_eq_left hfg, f_deriv, f_axis]

private theorem merit_axis (s : ℝ) :
    verticalMinimumMerit fBranch gBranch (s • axis) = (min (s - 1) (-3 * s - 1)) ^ 2 / 2 := by
  simp [verticalMinimumMerit, f_axis, g_axis]

/-- The forward implication of Proposition 8.3.21 fails for the printed
line search. Its least accepted steps approach a tie at which the branch
linearizations have a common feasible corrective direction, while the
two residual values at the limit are both negative. -/
theorem proposition_8_3_21_counterexample :
    ∃ (F G : Unit → E → ℝ) (H : ℕ → E →L[ℝ] E) (x d : ℕ → E) (i : ℕ → ℕ) (a : E),
      (∀ j, ContDiff ℝ 1 (F j) ∧ ContDiff ℝ 1 (G j)) ∧
      VerticalMinimumArmijoRun F G univ H (1 / 2) x d i ∧
      Tendsto x atTop (𝓝 a) ∧ VerticalPartitionLinearization F G univ a ∧
      ¬ IsConstrainedVerticalSolution F G univ a := by
  let x k := (-radius k) • axis
  let d (_ : ℕ) := axis
  let i k := 2 * k + 2
  let H k := (radius k + 1) • ContinuousLinearMap.id ℝ E
  have hxlim : Tendsto x atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (x := (1 / 2 : ℝ)) (by norm_num)
    have hr : Tendsto radius atTop (𝓝 0) := by
      have hmul : Tendsto (fun k : ℕ => 2 * k) atTop atTop := by
        exact tendsto_atTop_mono (fun k => show k ≤ 2 * k by omega) tendsto_id
      have hh := (hp.comp hmul).div_const (3 : ℝ)
      rw [zero_div] at hh
      exact hh
    simpa only [x, neg_zero, zero_smul] using hr.neg.smul (tendsto_const_nhds (x := axis))
  have hcont (j : Unit) : ContDiff ℝ 1 (fBranch j) ∧ ContDiff ℝ 1 (gBranch j) :=
    ⟨(coord 0).contDiff.sub contDiff_const,
      ((contDiff_const.mul (coord 0).contDiff).add (coord 1).contDiff).sub contDiff_const⟩
  have hquad (k : ℕ) (v : E) : ⟪H k v, v⟫ = (radius k + 1) * ‖v‖ ^ 2 := by
    simp [H, real_inner_smul_left]
  have htrial (k : ℕ) (t : ℝ) : x k + t • d k = (t - radius k) • axis := by
    dsimp only [x, d]
    rw [← add_smul, neg_add_eq_sub]
  have hbase (k : ℕ) : verticalMinimumMerit fBranch gBranch (x k) = (radius k + 1) ^ 2 / 2 := by
    have hr := radius_pos k
    rw [show x k = (-radius k) • axis from rfl, merit_axis, min_eq_left (by linarith)]
    ring
  have hdir (k : ℕ) : verticalMinimumMajorant fBranch gBranch (x k) (d k) = -radius k - 1 := by
    rw [show x k = (-radius k) • axis from rfl, majorant_neg_axis _ (radius_pos k)]
    simp only [d, axis0, mul_one]
  refine ⟨fBranch, gBranch, H, x, d, i, 0, hcont, ?_, hxlim, ?_, ?_⟩
  · refine ⟨by norm_num, fun _ => mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k u v
      change ⟪H k u, v⟫ = ⟪u, H k v⟫
      simp [H, real_inner_smul_left, real_inner_smul_right]
    · refine ⟨1, one_pos, 2, by norm_num, fun k v => ?_⟩
      rw [hquad, one_mul]
      exact ⟨by nlinarith only [mul_nonneg (radius_pos k).le (sq_nonneg ‖v‖)],
        mul_le_mul_of_nonneg_right (by linarith [radius_le k]) (sq_nonneg _)⟩
    · intro k
      refine ⟨mem_univ _, ?_⟩
      intro v _
      have hp := mul_nonneg (radius_pos k).le (sq_nonneg ‖v - axis‖)
      have hd := sq_nonneg ‖v - axis‖
      rw [norm_sub_sq_real, real_inner_comm axis v, axis_inner, axis_norm] at hp hd
      change directionalQuadratic _ _ _ ≤ directionalQuadratic _ _ v
      unfold directionalQuadratic
      rw [hquad, hquad, hdir, show x k = (-radius k) • axis from rfl,
        majorant_neg_axis _ (radius_pos k)]
      simp only [d, axis_norm]
      nlinarith only [hp, hd]
    · intro k
      rw [hdir]
      linarith [radius_pos k]
    · intro k
      have hp := radius_pos k
      have hr := radius_le k
      refine ⟨?_, ?_⟩
      · change DiniArmijo (verticalMinimumMerit fBranch gBranch) (1 / 2)
          (-verticalMinimumMajorant fBranch gBranch (x k) (d k)) (x k) (d k) (dyadicStep (i k))
        rw [DiniArmijo, htrial, hdir, hbase, merit_axis,
          show dyadicStep (i k) = _ from dyadic_even k,
          min_eq_left (by linarith)]
        nlinarith only [hp, hr, mul_nonneg hp.le (show 0 ≤ 1 / 3 - radius k by linarith)]
      · intro j hj
        by_contra! hlt
        have hj' : j ≤ 2 * k + 1 := by dsimp only [i] at hlt; omega
        have ht0 : dyadicStep (2 * k + 2) * 2 = dyadicStep (2 * k + 1) := by
          rw [mul_comm, show 2 * k + 2 = (2 * k + 1) + 1 by omega, two_mul_dyadicStep_succ]
        have ht : (3 / 2) * radius k ≤ dyadicStep j := by
          rw [show (3 / 2) * radius k = dyadicStep (2 * k + 1) by
            rw [← ht0, dyadic_even]; ring]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj'
        change DiniArmijo (verticalMinimumMerit fBranch gBranch) (1 / 2)
          (-verticalMinimumMajorant fBranch gBranch (x k) (d k)) (x k) (d k) (dyadicStep j) at hj
        rw [DiniArmijo, htrial, hdir, hbase, merit_axis, min_eq_right (by linarith)] at hj
        have hmore : radius k + 1 < 3 * (dyadicStep j - radius k) + 1 := by linarith
        have hsq := (sq_lt_sq₀ (by positivity) (by linarith)).mpr hmore
        nlinarith only [hsq, hj, mul_nonneg (dyadicStep_pos j).le
          (show 0 ≤ radius k + 1 by positivity)]
    · intro k
      rw [htrial, show dyadicStep (i k) = _ from dyadic_even k]
      dsimp only [x]
      rw [radius_succ]
      congr 1
      ring
  · intro b _ _
    let w : E := axis + EuclideanSpace.single 1 4
    have hw0 : coord 0 w = 1 := by simp [w, coord_apply, axis]
    have hw1 : coord 1 w = 4 := by simp [w, coord_apply, axis]
    refine ⟨w, mem_univ _, fun j => ?_⟩
    cases j
    cases h : b () <;>
      norm_num [h, fBranch, gBranch, f_deriv, g_deriv, hw0, hw1, add_apply, smul_apply, smul_eq_mul]
  · intro h
    have hh := h.2 ()
    norm_num [fBranch, gBranch] at hh

end Counterexample

end FacchineiPang.Chapter08
