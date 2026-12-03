/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Regularity
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.RowwiseModels
import Numlib.LinearAlgebra.Matrix.PrincipalSchur
import Numlib.Optimization.FischerBurmeister.Variants

/-!
# The minimum-function endpoint in §9.3

Source: [facchinei2003finite], Volume II, printed pp. 861–862 (PDF pp. 272–273).
-/

open Complementarity Filter InnerProductSpace Numlib.Optimization Set Topology

namespace FacchineiPang.Chapter09

local notation "E" => EuclideanSpace ℝ (Fin 1)

private noncomputable def oneField (_ : E) : E := WithLp.toLp 2 (fun _ ↦ 1)
private noncomputable def twoPoint : E := WithLp.toLp 2 (fun _ ↦ 2)
private noncomputable def kkEndpoint (p : ℝ × ℝ) : ℝ := kanzowKleinmichel 0 p.1 p.2

private theorem kkEndpoint_hasFDerivAt :
    HasFDerivAt kkEndpoint (-ContinuousLinearMap.snd ℝ ℝ ℝ) (2, 1) := by
  have h : IsOpen {p : ℝ × ℝ | p.2 < p.1} := isOpen_lt continuous_snd continuous_fst
  have h₀ : ((2, 1) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.2 < p.1} := by norm_num
  refine (-ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [h.mem_nhds h₀] with p hp
  simp [kkEndpoint, kanzowKleinmichel_zero, min_eq_right hp.le]

private theorem oneField_fderiv (x : E) : fderiv ℝ oneField x = 0 := by
  exact (hasFDerivAt_const (oneField x) x).fderiv

/-- The q = 0 member of the printed Kanzow–Kleinmichel family violates
Theorem 9.3.4, even with a constant one-dimensional field. -/
theorem theorem_9_3_4_kanzowKleinmichel_endpoint_counterexample :
    ∃ (F : E → E) (x : E) (H : E →L[ℝ] E),
      ContDiff ℝ 1 F ∧
      let α := Finset.univ.filter (fun i ↦ x i = 0 ∧ 0 < F x i)
      let β := Finset.univ.filter (fun i ↦ x i = 0 ∧ F x i = 0)
      let γ := Finset.univ.filter (fun i ↦ 0 < x i ∧ F x i = 0)
      let M := Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap
      M.HasComplementarityBlockRegularity α β γ ∧
      H ∈ residualNewtonModels (limitingJacobianWithin kkEndpoint univ) F x ∧ ¬ IsUnit H := by
  classical
  refine ⟨oneField, twoPoint, 0, contDiff_const, ?_, ?_, ?_⟩
  · have hα : (Finset.univ.filter (fun i : Fin 1 ↦ twoPoint i = 0 ∧ 0 < oneField twoPoint i)) =
        ∅ := by
      ext i
      norm_num [twoPoint, oneField, PiLp.toLp_apply]
    have hβ : (Finset.univ.filter (fun i : Fin 1 ↦ twoPoint i = 0 ∧ oneField twoPoint i = 0)) =
        ∅ := by
      ext i
      norm_num [twoPoint, oneField, PiLp.toLp_apply]
    have hγ : (Finset.univ.filter (fun i : Fin 1 ↦ 0 < twoPoint i ∧ oneField twoPoint i = 0)) =
        ∅ := by
      ext i
      norm_num [twoPoint, oneField, PiLp.toLp_apply]
    have hM : Matrix.toEuclideanLin.symm (fderiv ℝ oneField twoPoint).toLinearMap =
        (0 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [oneField_fderiv]
    dsimp only
    rw [hα, hβ, hγ, hM]
    constructor
    · intro s _ hs
      have h : s = ∅ := Finset.subset_empty.mp (by simpa using hs)
      subst s
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_isEmpty]
      exact isUnit_one
    · have he : (0 : Matrix (Fin 1) (Fin 1) ℝ).principalSchur ∅ (Finset.univ \ (∅ ∪ ∅)) = 0 := by
        simp [Matrix.principalSchur]
      rw [he]
      apply (Matrix.hasNonnegPrincipalMinors_iff_mulVec_sign _).mpr
      intro v hv
      obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
        by_contra! hh
        exact hv (funext hh)
      exact ⟨j, hj, by simp⟩
  · refine ⟨fun _ ↦ -ContinuousLinearMap.snd ℝ ℝ ℝ, fun i ↦ ?_, fun i v ↦ ?_⟩
    · change -ContinuousLinearMap.snd ℝ ℝ ℝ ∈ limitingJacobianWithin kkEndpoint univ (2, 1)
      exact ⟨fun _ ↦ (2, 1), fun _ ↦ ⟨mem_univ _, kkEndpoint_hasFDerivAt.differentiableAt⟩,
        tendsto_const_nhds, by
          change Tendsto (fun _ : ℕ ↦ fderiv ℝ kkEndpoint (2, 1)) atTop _
          rw [kkEndpoint_hasFDerivAt.fderiv]
          exact tendsto_const_nhds⟩
    · simp [residualCoordinateModel, oneField_fderiv]
  · exact not_isUnit_zero

/-- The q = 0 member of the printed Kanzow–Kleinmichel family also
violates Theorem 9.3.5. -/
theorem theorem_9_3_5_kanzowKleinmichel_endpoint_counterexample :
    ∃ (F : E → E) (x : E), ContDiff ℝ 1 F ∧
      gradient (euclideanResidualMerit kkEndpoint F) x = 0 ∧
      IsFischerBurmeisterRegular F x ∧ ¬ IsNonlinearSolution F x := by
  refine ⟨oneField, twoPoint, contDiff_const, ?_, ?_, ?_⟩
  · let L : E →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hpos : 1 < L twoPoint := by
      change (1 : ℝ) < 2
      norm_num
    have he : euclideanResidualMerit kkEndpoint oneField =ᶠ[𝓝 twoPoint] fun _ ↦ (1 / 2 : ℝ) := by
      filter_upwards [L.continuous.continuousAt.eventually (lt_mem_nhds hpos)] with y hy
      rw [euclideanResidualMerit_eq_sum, Fin.sum_univ_one]
      change kkEndpoint (y 0, 1) ^ 2 / 2 = _
      change 1 < y 0 at hy
      norm_num [kkEndpoint, kanzowKleinmichel_zero, min_eq_right hy.le]
    have hd : HasFDerivAt (euclideanResidualMerit kkEndpoint oneField) 0 twoPoint :=
      (hasFDerivAt_const (𝕜 := ℝ) (1 / 2 : ℝ) twoPoint).congr_of_eventuallyEq he
    rw [gradient, hd.fderiv, map_zero]
  · intro z hz hC hP hN
    refine ⟨z, hz, hC, fun i hi ↦ (hP i hi).le, fun i hi ↦ (hN i hi).le, ?_⟩
    simp [oneField_fderiv]
  · intro h
    have hh := (isNonlinearSolution_iff.mp h) 0
    change (0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 1 ∧ (2 : ℝ) * 1 = 0 at hh
    norm_num at hh

end FacchineiPang.Chapter09
