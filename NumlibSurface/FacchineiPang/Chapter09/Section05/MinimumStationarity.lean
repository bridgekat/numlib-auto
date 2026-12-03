/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand.Operations
import Numlib.Analysis.Variational.Inequality.Complementarity
import Numlib.Analysis.Variational.Inequality.Complementarity.MinSelection
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.General

/-!
# Stationarity of the minimum residual merit

Source: [facchinei2003finite], Volume II, Exercise 9.5.14, printed page 881.
-/

open Complementarity Filter Set Topology

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

local notation "θmin" => euclideanResidualMerit (fun p : ℝ × ℝ ↦ min (Prod.fst p) (Prod.snd p))

/-- The mixed linearized system for the strict primal branch, tied branch,
and strict field branch of the scalar minimum at each coordinate. -/
def IsMinimumMeritLinearizedDirection (F : E → E) (x d : E) : Prop :=
  ∀ i, (x i < F x i → x i + d i = 0) ∧
    (x i = F x i → 0 ≤ x i + d i ∧ 0 ≤ F x i + fderiv ℝ F x d i ∧
      (x i + d i) * (F x i + fderiv ℝ F x d i) = 0) ∧
    (F x i < x i → F x i + fderiv ℝ F x d i = 0)

private theorem hasRightLineDerivAt_scalar_min_of_direction {F : E → E} {x d : E}
    (hF : ContDiffAt ℝ 1 F x) (hd : IsMinimumMeritLinearizedDirection F x d) (i : Fin n) :
    HasRightLineDerivAt (fun y ↦ min (y i) (F y i)) (-min (x i) (F x i)) x d := by
  let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
  have hX : HasFDerivAt (fun y ↦ y i) P x := P.hasFDerivAt
  have hF' := (hF.differentiableAt one_ne_zero).hasFDerivAt
  have hY : HasFDerivAt (fun y ↦ F y i) (P.comp (fderiv ℝ F x)) x :=
    P.hasFDerivAt.comp x hF'
  rcases lt_trichotomy (x i) (F x i) with hlt | he | hgt
  · have hmin : HasFDerivAt (fun y ↦ min (y i) (F y i)) P x := by
      apply hX.congr_of_eventuallyEq
      filter_upwards [hX.continuousAt.eventually_lt hY.continuousAt hlt] with y hy
      exact min_eq_left hy.le
    have hz : d i = -x i := by linarith [(hd i).1 hlt]
    simpa [min_eq_left hlt.le, P, hz] using hmin.hasRightLineDerivAt d
  · let Q : E →L[ℝ] ℝ × ℝ := P.prod (P.comp (fderiv ℝ F x))
    have hQ : HasFDerivAt (fun y ↦ (y i, F y i)) Q x := hX.prodMk hY
    have hQc : ContDiffAt ℝ 1 (fun y ↦ (y i, F y i)) x :=
      P.contDiff.contDiffAt.prodMk (P.contDiff.contDiffAt.comp x hF)
    obtain ⟨_, _, hs, hL⟩ :=
      (hQc.bouligandDifferentiableAt one_ne_zero).hasBouligandDerivativeAt.1
    have hbq := hQ.hasBouligandDerivativeAt_of_lipschitzOnWith hs hL
    have hmin := (hasStrongBouligandDerivativeAt_min_diag (x i)).1
    have hmin' : HasBouligandDerivativeAt (fun p : ℝ × ℝ ↦ min p.1 p.2)
        (fun p : ℝ × ℝ ↦ min p.1 p.2) (x i, F x i) := by
      rwa [← he]
    have hline := (hmin'.comp (f := fun y : E ↦ (y i, F y i)) (x := x) hbq).2 d
    have hzero : min (x i + d i) (F x i + fderiv ℝ F x d i) = 0 :=
      (isComplementarityFunction_min _ _).2 ((hd i).2.1 he)
    have hval : min (d i) (fderiv ℝ F x d i) = -x i := by
      rw [← he, min_add_add_left] at hzero
      linarith
    simpa [Function.comp_def, Q, P, hval, min_eq_left he.le] using hline
  · have hmin : HasFDerivAt (fun y ↦ min (y i) (F y i)) (P.comp (fderiv ℝ F x)) x := by
      apply hY.congr_of_eventuallyEq
      filter_upwards [hY.continuousAt.eventually_lt hX.continuousAt hgt] with y hy
      exact min_eq_right hy.le
    have hz : fderiv ℝ F x d i = -F x i := by linarith [(hd i).2.2 hgt]
    simpa [min_eq_right hgt.le, P, hz] using hmin.hasRightLineDerivAt d

private theorem hasRightLineDerivAt_minimumMerit_of_direction {F : E → E} {x d : E}
    (hF : ContDiffAt ℝ 1 F x) (hd : IsMinimumMeritLinearizedDirection F x d) :
    HasRightLineDerivAt (θmin F) (-(∑ i, min (x i) (F x i) ^ 2)) x d := by
  have hterm (i : Fin n) : HasDerivWithinAt
      (fun t : ℝ ↦ min ((x + t • d) i) (F (x + t • d) i) ^ 2 / 2)
      (-(min (x i) (F x i) ^ 2)) (Ici 0) 0 := by
    have h := (((hasRightLineDerivAt_scalar_min_of_direction hF hd i).pow 2).div_const 2)
    convert h using 1
    simp [pow_two]
    ring
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  change HasDerivWithinAt (fun t : ℝ ↦ θmin F (x + t • d)) _ (Ici 0) 0
  simpa only [euclideanResidualMerit_eq_sum, Finset.sum_neg_distrib] using hsum

/-- Exercise 9.5.14. At a point with nonnegative right directional merit
derivative in every direction, the linearized mixed complementarity
system is solvable exactly when the original NCP is solved. -/
theorem exercise_9_5_14 {F : E → E} {x : E} (hF : ContDiffAt ℝ 1 F x)
    (hS : ∀ d : E, 0 ≤ bouligandDerivative (θmin F) x d) :
    IsNonlinearSolution F x ↔ ∃ d, IsMinimumMeritLinearizedDirection F x d := by
  constructor
  · intro hx
    have h := isNonlinearSolution_iff.mp hx
    refine ⟨0, fun i ↦ ⟨?_, ?_, ?_⟩⟩
    · intro hi
      simpa only [PiLp.zero_apply, add_zero] using
        (mul_eq_zero.mp (h i).2.2).resolve_right ((h i).1.trans_lt hi).ne'
    · intro _
      simpa only [map_zero, PiLp.zero_apply, add_zero] using h i
    · intro hi
      simpa only [map_zero, PiLp.zero_apply, add_zero] using
        (mul_eq_zero.mp (h i).2.2).resolve_left ((h i).2.1.trans_lt hi).ne'
  · rintro ⟨d, hd⟩
    have h := hS d
    rw [(hasRightLineDerivAt_minimumMerit_of_direction hF hd).bouligandDerivative_eq] at h
    have hz : (∑ i, min (x i) (F x i) ^ 2) = 0 :=
      le_antisymm (neg_nonneg.mp h) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have hcoord := (Fintype.sum_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)).mp hz
    exact isNonlinearSolution_iff.mpr (fun i ↦
      (isComplementarityFunction_min _ _).mp (eq_zero_of_pow_eq_zero
        (congrFun hcoord i)))

end FacchineiPang.Chapter09
