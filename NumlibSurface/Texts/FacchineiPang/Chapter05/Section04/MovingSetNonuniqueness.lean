/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.CriticalCone
import Numlib.Analysis.Variational.Inequality.Sensitivity.StrongStability
import Numlib.Analysis.Variational.Inequality.AffineKernel

/-!
# A moving feasible set can lose local uniqueness
-/

open AffineVI Complementarity ConvexAnalysis Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "I" => Option (Fin 2)

private abbrev coordinate (i : Fin 2) : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i

private def normal (i : I) : E →L[ℝ] ℝ :=
  match i with
  | none => -(coordinate 0 + coordinate 1)
  | some j => -coordinate j

private def rhs (i : I) : ℝ →L[ℝ] ℝ :=
  match i with
  | none => ContinuousLinearMap.id ℝ ℝ
  | some _ => 0

private def g (i : I) (q : E × ℝ) : ℝ := normal i q.1 + rhs i q.2

private def feasible (p : ℝ) : Set E := {x | ∀ i, g i (x, p) ≤ 0}

private def ones : E := WithLp.toLp 2 (fun _ => 1)

private def field (x : E) : E := ones - x

private theorem mem_feasible {x : E} {p : ℝ} :
    x ∈ feasible p ↔ (∀ i, 0 ≤ x i) ∧ p ≤ x 0 + x 1 := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have hh := h (some i)
      simpa [g, normal, rhs] using hh
    · have hh := h none
      change -(x 0 + x 1) + p ≤ 0 at hh
      linarith
  · rintro ⟨hx, hp⟩ (_ | i)
    · change -(x 0 + x 1) + p ≤ 0
      linarith
    · simpa [g, normal, rhs] using hx i

private theorem feasible_zero : feasible 0 = nonnegOrthant (Fin 2) := by
  ext x
  rw [mem_feasible, mem_nonnegOrthant_iff]
  exact ⟨And.left, fun h => ⟨h, add_nonneg (h 0) (h 1)⟩⟩

private theorem stronglyStable : IsVIStronglyStableSolution (feasible 0) field 0 := by
  rw [feasible_zero]
  have hsol (G : E → E) (hg : ∀ i, 0 < G 0 i) :
      IsVariationalInequalitySolution G 0 0 (nonnegOrthant (Fin 2)) 0 := by
    apply isVariationalInequalitySolution_iff_isNonlinearSolution.mpr
    apply isNonlinearSolution_iff.mpr
    exact fun i => ⟨by simp, (hg i).le, by simp⟩
  have hpos (G : E → E)
      (hG : VIFieldPerturbationWithin (nonnegOrthant (Fin 2)) field 0 (1 / 4) (1 / 4) G)
      (x : E) (hx : x ∈ closedBall 0 (1 / 4)) (hxK : x ∈ nonnegOrthant (Fin 2))
      (i : Fin 2) : 0 < G x i := by
    have h0 := (PiLp.norm_apply_le x i).trans (mem_closedBall_zero_iff.mp hx)
    have h1 := (PiLp.norm_apply_le (G x - field x) i).trans_lt (hG.2 x ⟨hxK, hx⟩)
    change |x i| ≤ (1 / 4 : ℝ) at h0
    change |G x i - (1 - x i)| < (1 / 4 : ℝ) at h1
    linarith [(abs_le.mp h0).2, (abs_lt.mp h1).1]
  have hzero : (0 : E) ∈ nonnegOrthant (Fin 2) := mem_nonnegOrthant_iff.mpr (by simp)
  refine ⟨hsol field (fun _ => by norm_num [field, ones]), 1, one_pos, 1 / 4, by norm_num,
    1 / 4, by norm_num, ?_, ?_⟩
  · intro G hG
    exact ⟨0, mem_ball_self (by norm_num), hsol G
      (hpos G hG 0 (mem_closedBall_self (by norm_num)) hzero)⟩
  · intro G hG H hH x hx y hy hxV hyV
    have huz (J : E → E) (hJ : VIFieldPerturbationWithin (nonnegOrthant (Fin 2)) field 0
        (1 / 4) (1 / 4) J) (z : E) (hz : z ∈ ball 0 (1 / 4))
        (hzV : IsVariationalInequalitySolution J 0 0 (nonnegOrthant (Fin 2)) z) : z = 0 := by
      have hs := isNonlinearSolution_iff.mp
        (isVariationalInequalitySolution_iff_isNonlinearSolution.mp hzV)
      ext i
      exact (mul_eq_zero.mp (hs i).2.2).resolve_right
        (hpos J hJ z (ball_subset_closedBall hz) hzV.1 i).ne'
    rw [huz G hG x hx hxV, huz H hH y hy hyV, sub_self, norm_zero, one_mul]
    exact norm_nonneg _

private theorem critical_eq : criticalConeAt (feasible 0) 0 (-field 0) = {0} := by
  rw [feasible_zero]
  have hsol := (isVariationalInequalitySolution_iff_isNonlinearSolution.mp
    (feasible_zero ▸ stronglyStable.1))
  ext v
  rw [mem_criticalConeAt_nonnegOrthant_iff hsol, mem_singleton_iff]
  constructor
  · intro h
    ext i
    simpa only [PiLp.zero_apply] using h.2 i (by norm_num [field, ones])
  · rintro rfl
    simp

private theorem endpoint_zero {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    IsVariationalInequalitySolution field 0 0 (feasible p) (EuclideanSpace.single 0 p) := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  constructor
  · rw [mem_feasible]
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [hp.le]
    · simp
  · intro x hx
    obtain ⟨hx0, hsum⟩ := mem_feasible.mp hx
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have h00 : (EuclideanSpace.single (0 : Fin 2) p) 0 = p := by simp
    have h01 : (EuclideanSpace.single (0 : Fin 2) p) 1 = 0 := by simp
    simp only [field, star_trivial, PiLp.sub_apply, ones, h00, h01, sub_zero]
    have h := mul_nonneg (sub_nonneg.mpr hp1.le) (sub_nonneg.mpr hsum)
    nlinarith [mul_nonneg hp.le (hx0 1)]

private theorem endpoint_one {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    IsVariationalInequalitySolution field 0 0 (feasible p) (EuclideanSpace.single 1 p) := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  constructor
  · rw [mem_feasible]
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [hp.le]
    · simp
  · intro x hx
    obtain ⟨hx0, hsum⟩ := mem_feasible.mp hx
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have h10 : (EuclideanSpace.single (1 : Fin 2) p) 0 = 0 := by simp
    have h11 : (EuclideanSpace.single (1 : Fin 2) p) 1 = p := by simp
    simp only [field, star_trivial, PiLp.sub_apply, ones, h10, h11, sub_zero]
    have h := mul_nonneg (sub_nonneg.mpr hp1.le) (sub_nonneg.mpr hsum)
    nlinarith [mul_nonneg hp.le (hx0 0)]

/-- The uniqueness conclusion of **Theorem 5.4.6** of [facchinei2003finite]
fails for the cut-off orthant. The constraints are affine with constant
partial gradients and a common strict descent direction, so CRCQ and MFCQ
hold. Every linear operator satisfies the base critical-cone $R_0$ test.
The two endpoints of the new edge are distinct solutions near zero. -/
theorem counterexample_5_4_6 :
    ∃ (a : I → E →L[ℝ] ℝ) (b : I → ℝ →L[ℝ] ℝ) (F : E → E),
      let K (p : ℝ) := {x : E | ∀ i, a i x + b i p ≤ 0}
      ContDiff ℝ 1 F ∧
      (∃ d : E, ∀ i, a i d < 0) ∧
      IsVIStronglyStableSolution (K 0) F 0 ∧
      (∀ A : E →ₗ[ℝ] E, IsRZero (criticalConeAt (K 0) 0 (-F 0)) A) ∧
      ∀ N ∈ 𝓝 (0 : E), ∀ W ∈ 𝓝 (0 : ℝ),
        ∃ p ∈ W, 0 < p ∧ ∃ x ∈ N, ∃ y ∈ N, x ≠ y ∧
          IsVariationalInequalitySolution F 0 0 (K p) x ∧
          IsVariationalInequalitySolution F 0 0 (K p) y := by
  refine ⟨normal, rhs, field, contDiff_const.sub contDiff_id, ?_, stronglyStable, ?_, ?_⟩
  · refine ⟨ones, ?_⟩
    rintro (_ | i)
    · change -(1 + 1 : ℝ) < 0
      norm_num
    · change -(1 : ℝ) < 0
      norm_num
  · intro A
    change IsRZero (criticalConeAt (feasible 0) 0 (-field 0)) A
    rw [critical_eq]
    have hRay : rayDirections ({0} : Set E) = {0} := by
      ext v
      rw [mem_singleton_iff]
      constructor
      · rintro ⟨x, hx⟩
        have h0 := mem_singleton_iff.mp (hx 0 le_rfl)
        have h1 := mem_singleton_iff.mp (hx 1 zero_le_one)
        simp only [zero_smul, add_zero] at h0
        simpa only [h0, one_smul, zero_add] using h1
      · rintro rfl
        exact ⟨0, fun t _ => by simp⟩
    rw [IsRZero, kernel, hRay]
    ext v
    rw [mem_ofPred_eq, isVariationalInequalitySolution_zero_zero_iff]
    exact ⟨And.left, fun h => ⟨h, fun y hy => by
      simp [mem_singleton_iff.mp h, mem_singleton_iff.mp hy]⟩⟩
  · intro N hN W hW
    obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.mp hN
    obtain ⟨s, hs, hsW⟩ := Metric.mem_nhds_iff.mp hW
    let p := min (min r s) 1 / 2
    have hp : 0 < p := half_pos (lt_min (lt_min hr hs) zero_lt_one)
    have hlt : p < min (min r s) 1 := half_lt_self (lt_min (lt_min hr hs) zero_lt_one)
    have hpr := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hps := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hp1 := hlt.trans_le (min_le_right _ _)
    let x : E := EuclideanSpace.single 0 p
    let y : E := EuclideanSpace.single 1 p
    have hmem (i : Fin 2) : EuclideanSpace.single i p ∈ N := by
      apply hrN
      simpa [mem_ball_zero_iff, abs_of_pos hp] using hpr
    refine ⟨p, hsW (by simpa [mem_ball_zero_iff, abs_of_pos hp] using hps), hp,
      x, hmem 0, y, hmem 1, ?_, endpoint_zero hp hp1, endpoint_one hp hp1⟩
    intro h
    have he := congrArg (fun z : E => z 0) h
    exact hp.ne' (by simpa [x, y] using he)

end FacchineiPang.Chapter05
