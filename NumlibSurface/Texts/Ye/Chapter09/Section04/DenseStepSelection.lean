/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section04.DenseCorrection
import NumlibSurface.Texts.Ye.Chapter09.Section04.BallStep

/-!
# Ye, Section 9.4.3: Correctness of the counted dense step selection

The dense operations produce the candidate verified by the model
error analysis. The eigenvector is used for the proof of the norm
bound, without entering the column scan or model comparisons.
-/

open Matrix WithLp Subproblem
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace Ye

/-- **§9.4.3**, cases (B.1) and (B.2), of [ye1997interior]. The
computed augmented solve and column scan yield a best candidate
meeting the stated relative model-error tolerance. -/
theorem indefiniteQpDenseCorrection_selects_sufficient {r : ℕ} [Nonempty (Fin r)]
    (H : Matrix (Fin r) (Fin r) ℝ) (g : Fin r → ℝ) (hH : H.IsSymm)
    {α μ μstar η : ℝ} {w : Fin r → ℝ} (hα : 0 < α) (hη : 0 < η)
    (hw : ‖(toLp 2 w : EuclideanSpace ℝ (Fin r))‖ = α)
    (hclose : μ - μstar ≤ η) (hwell : η ≤ μstar / 72)
    (hnear : η * (1 + 12 * Real.sqrt (r : ℝ)) ≤ μstar / 6) :
    let T := toEuclideanCLM (n := Fin r) (𝕜 := ℝ) H
    let hT : (T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hH)
    IsTrustRegionMultiplier (toLp 2 g) T α (toLp 2 w) μstar →
    indefiniteQpShiftAccepts (toLp 2 g) T hT α μ →
    ∃ X i, (indefiniteQpDenseCorrectionSolves H g μ).1 = some X ∧
      (indefiniteQpDenseCorrectionIndex X).1 = some i ∧
      let v := fun k ↦ X k 0
      let y := fun k ↦ X k i.succ
      let z := (indefiniteQpDenseBestBoundaryTrial H g v y α).1
      ‖(toLp 2 z : EuclideanSpace ℝ (Fin r))‖ ≤ α ∧
        quadraticProgramObjective H g z - quadraticProgramObjective H g w ≤ α ^ 2 * μstar / 6 := by
  dsimp only
  let T := toEuclideanCLM (n := Fin r) (𝕜 := ℝ) H
  let hT : (T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hH)
  let G := H + μ • (1 : Matrix (Fin r) (Fin r) ℝ)
  let pole := -leftmost hT
  intro hmul hμ
  have hAt : toEuclideanCLM (n := Fin r) (𝕜 := ℝ) G =
      T + μ • (1 : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
    toEuclideanCLM_add_smul_one H μ
  have hGD : G.PosDef := by
    rw [posDef_iff_isSymmetricCoercive]
    change ((toEuclideanCLM (n := Fin r) (𝕜 := ℝ) G :
      EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) :
      EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)).IsSymmetricCoercive
    rw [hAt]
    exact (isSymmetricCoercive_add_smul_iff (hH := hT) μ).mpr hμ.1
  obtain ⟨X, hX, hrawv, hrawy⟩ := indefiniteQpDenseCorrectionSolves_spec H g μ hGD
  obtain ⟨i, hi, hmax⟩ := indefiniteQpDenseCorrectionIndex_spec X
  let v := fun k ↦ X k 0
  let y : Fin r → Fin r → ℝ := fun j k ↦ X k j.succ
  let z := (indefiniteQpDenseBestBoundaryTrial H g v (y i) α).1
  let B := EuclideanSpace.basisFun (Fin r) ℝ
  let V := (toLp 2 v : EuclideanSpace ℝ (Fin r))
  let Y j := (toLp 2 (y j) : EuclideanSpace ℝ (Fin r))
  have hsy (j : Fin r) : (T + μ • (1 : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)))
      (Y j) = B j := by
    rw [← hAt, show Y j = toLp 2 (y j) from rfl, toEuclideanCLM_toLp, hrawy j]
    rw [PiLp.toLp_single, EuclideanSpace.basisFun_apply]
  have hsv : (T + μ • (1 : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r))) V =
      -(toLp 2 g : EuclideanSpace ℝ (Fin r)) := by
    rw [← hAt, show V = toLp 2 v from rfl, toEuclideanCLM_toLp, hrawv, toLp_neg]
  have hvsol := (step_spec (hH := hT) hμ.1).2 V hsv
  have hv : ‖V‖ ≤ α := hvsol ▸ hμ.2
  have hy : y i ≠ 0 := by
    intro hh
    have he := hsy i
    dsimp [Y] at he
    rw [hh, toLp_zero, map_zero] at he
    exact B.orthonormal.ne_zero i he.symm
  obtain ⟨hz, hzv, hzb⟩ := indefiniteQpDenseBestBoundaryTrial_spec H g hy hv
  refine ⟨X, i, hX, hi, hz, ?_⟩
  have hright : 0 ≤ μ - μstar :=
    sub_nonneg.mpr ((indefiniteQpShiftAccepts_iff (toLp 2 g) T hT hα hw hmul).mp hμ).2
  by_cases hsep : pole + 5 * η ≤ μstar
  · have hcoer (u : EuclideanSpace ℝ (Fin r)) : (μ - μstar + 5 * η) * ‖u‖ ^ 2 ≤
        ⟪u, (T + μ • (1 : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r))) u⟫ := by
      rw [real_inner_comm]
      exact (mul_le_mul_of_nonneg_right (by dsimp [pole] at hsep; linarith only [hsep])
        (sq_nonneg ‖u‖)).trans (add_leftmost_mul_norm_sq_le (hH := hT) μ u)
    have herror := (indefiniteQpShiftedSolve_modelError (toLp 2 g) T hT hmul.nonneg hright hclose
      hη hα.le hv hw hsv hmul.shifted hcoer).2
    change quadModel (toLp 2 g) (toEuclideanCLM (n := Fin r) (𝕜 := ℝ) H) (toLp 2 v) -
      quadModel (toLp 2 g) (toEuclideanCLM (n := Fin r) (𝕜 := ℝ) H) (toLp 2 w) ≤ _ at herror
    rw [euclideanQuadModel_eq_quadraticProgramObjective,
      euclideanQuadModel_eq_quadraticProgramObjective] at herror
    nlinarith only [hzv, herror, mul_nonneg (sub_nonneg.mpr hwell) (sq_nonneg α)]
  · have hgap : 0 ≤ μ - pole := sub_nonneg.mpr hμ.1.le
    have hgap' : μ - pole ≤ 6 * η := by linarith only [hclose, le_of_not_ge hsep]
    obtain ⟨j, hj⟩ := exists_eigenvalues_eq_leftmost (hH := hT)
    let q := hT.eigenvectorBasis rfl j
    have hq : ‖q‖ = 1 := (hT.eigenvectorBasis rfl).norm_eq_one j
    have heig : T q = -pole • q := by
      change T (hT.eigenvectorBasis rfl j) = -(-leftmost hT) • (hT.eigenvectorBasis rfl j)
      rw [apply_eigenvectorBasis' (hH := hT), hj, neg_neg]
    obtain ⟨j₀, _, hyj⟩ := indefiniteQp_exists_maxNormShiftedSolve B T hT hq heig hgap Y hsy
    let S := Real.sqrt (Fintype.card (Fin r) : ℝ)
    have hS : 0 < S := by positivity
    have hylarge : 1 ≤ S * (μ - pole) * ‖Y i‖ :=
      hyj.trans (mul_le_mul_of_nonneg_left (hmax j₀) (mul_nonneg hS.le hgap))
    obtain ⟨τ, hτ, _, herror⟩ := indefiniteQpCorrectedShiftedSolve_modelError_of_norm
      (toLp 2 g) T hT hright hclose hα.le hv hw hsv hmul.shifted (hsy i)
      hgap hgap' hS (B.norm_eq_one i) hylarge
    have ht : ‖(toLp 2 (v + τ • y i) : EuclideanSpace ℝ (Fin r))‖ = α := by
      rw [toLp_add, toLp_smul]
      exact hτ
    have hb := hzb τ ht
    have hsum : V + τ • Y i = toLp 2 (v + τ • y i) := by rw [toLp_add, toLp_smul]
    rw [hsum] at herror
    change quadModel (toLp 2 g) (toEuclideanCLM (n := Fin r) (𝕜 := ℝ) H)
      (toLp 2 (v + τ • y i)) -
      quadModel (toLp 2 g) (toEuclideanCLM (n := Fin r) (𝕜 := ℝ) H) (toLp 2 w) ≤ _ at herror
    rw [euclideanQuadModel_eq_quadraticProgramObjective,
      euclideanQuadModel_eq_quadraticProgramObjective] at herror
    have hnear' : η * (1 + 12 * S) ≤ μstar / 6 := by
      simpa only [S, Fintype.card_fin] using hnear
    nlinarith only [hb, herror, mul_nonneg (sub_nonneg.mpr hnear') (sq_nonneg α)]

end Ye
