/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Stationary.BlockRegularSplitting
import NumlibSurface.ElmanSilvesterWathen.Chapter07.Section03

/-! # Exact ordered line sweeps and the two-grid residual factorization -/

open Filter Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace ElmanSilvesterWathen.Chapter07

noncomputable section

variable {n β : Type*} [Fintype n] [DecidableEq n] [LinearOrder β]

/-- The residual response of one forward Gauss–Seidel line sweep. It
solves the block triangular factor in ascending line order. -/
def flowLineResponse (p : n → β) (F : Matrix n n ℝ) :
    Module.End ℝ (EuclideanSpace ℝ n) :=
  (blockDiagPart p F + blockStrictLower p F)⁻¹.toEuclideanLin

/-- A residual correction with the physical line factor equals successive
exact Petrov–Galerkin solves on the individual coordinate lines. -/
theorem flowLineResponse_sweep [Fintype β] (p : n → β) (F : Matrix n n ℝ)
    (hD : IsUnit (blockDiagPart p F)) (b x : EuclideanSpace ℝ n) :
    Projection.multiplicativeStep F.toEuclideanLin b (EuclideanSpace.blockSubspace ℝ p)
      (EuclideanSpace.blockSubspace ℝ p) (Matrix.isNondegeneratePair_blockSubspace hD)
      (Finset.sort (Finset.univ : Finset β)) x =
        Multigrid.residualCorrection F.toEuclideanLin (flowLineResponse p F) b x :=
  blockGaussSeidelSplitting_step_eq_multiplicativeStep hD b x

/-- The accumulated correction solves exactly the lower line factor
against the current assembled residual. -/
theorem flowLineResponse_factor (p : n → β) (F : Matrix n n ℝ)
    (hD : IsUnit (blockDiagPart p F)) (b x : EuclideanSpace ℝ n) :
    let M := blockDiagPart p F + blockStrictLower p F
    M.toEuclideanLin (Multigrid.residualCorrection F.toEuclideanLin (flowLineResponse p F) b x - x)
      = b - F.toEuclideanLin x := by
  intro M
  simp only [Multigrid.residualCorrection, add_sub_cancel_left, flowLineResponse]
  exact toEuclideanLin_mul_nonsing_inv_apply (isUnit_blockDiagPart_add_blockStrictLower hD) _

/-- The error map of the line sweep is the coefficient operator
of the forward block Gauss–Seidel splitting. -/
theorem flowLineResponse_error (p : n → β) (F : Matrix n n ℝ)
    (hD : IsUnit (blockDiagPart p F)) :
    Multigrid.residualError F.toEuclideanLin (flowLineResponse p F) =
      (blockGaussSeidelSplitting p F hD).iterationOperator.toEuclideanLin := by
  have hS : (blockGaussSeidelSplitting p F hD).iterationOperator =
      1 - (blockDiagPart p F + blockStrictLower p F)⁻¹ * F := by
    rw [Stationary.Splitting.iterationOperator, ← nonsing_inv_eq_ringInverse]
    rfl
  rw [hS]
  ext1 x
  simp only [Multigrid.residualError_apply, flowLineResponse, map_sub, toEuclideanLin_one,
    LinearMap.sub_apply, LinearMap.id_apply, toEuclideanLin_mul_apply]

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Equation (7.39) with the forward line factor and an exact coarse
response. The fine and coarse matrices may come from separate
rediscretizations. -/
theorem flowLineTwoGrid_error (p : n → β) (F : Matrix n n ℝ) (Fc : Matrix m m ℝ)
    (P : Matrix n m ℝ) (hF : IsUnit F) (k : ℕ)
    {b solution : EuclideanSpace ℝ n} (hs : F.toEuclideanLin solution = b)
    (x : EuclideanSpace ℝ n) :
    let M := blockDiagPart p F + blockStrictLower p F
    multigridIterationError solution
      (Multigrid.twoGridStep F.toEuclideanLin (convectionDiffusionGridTransfer P)
        Fc⁻¹.toEuclideanLin 1 (flowLineResponse p F) 0 k 0 b x) =
      (F⁻¹ - P * Fc⁻¹ * Pᵀ).toEuclideanLin
        ((F * (1 - M⁻¹ * F) ^ k).toEuclideanLin (multigridIterationError solution x)) :=
  convectionDiffusionTwoGridError_matrix F _ Fc P hF k hs x

/-- A forward line sweep on an M-matrix has the smoothing property at
a fixed level. The bound uses the Euclidean norm of the smoothed residual. -/
theorem flowLineSmoothing_of_isMMatrix (p : n → β) (F : Matrix n n ℝ)
    (hD : IsUnit (blockDiagPart p F)) (hM : F.IsMMatrix) :
    ∃ η, HasNonsymmetricSmoothingProperty F.toEuclideanLin (flowLineResponse p F) η := by
  let S := (blockGaussSeidelSplitting p F hD).iterationOperator
  let η (k : ℕ) := ‖F * S ^ k‖
  have hρ : S.complexSpectralRadius < 1 :=
    blockGaussSeidelSplitting_complexSpectralRadius_lt_one_of_isMMatrix p hD hM
  have hpow := (tendsto_pow_iff_complexSpectralRadius_lt_one S).2 hρ
  have hlim : Tendsto (fun k : ℕ => F * S ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow
  refine ⟨η, by simpa only [norm_zero] using hlim.norm, fun k y => ?_⟩
  rw [flowLineResponse_error p F hD]
  change ‖F.toEuclideanLin ((S.toEuclideanLin ^ k) y)‖ ≤ ‖F * S ^ k‖ * ‖y‖
  rw [← toEuclideanLin_pow, ← toEuclideanLin_mul_apply]
  rw [← l2_opNorm_toEuclideanCLM]
  exact (toEuclideanCLM (𝕜 := ℝ) (F * S ^ k)).le_opNorm y

section LinearCoarseResponse

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- A supplied approximation bound and the line smoothing estimate give
the residual-factorization bound for any linear coarse response. -/
theorem flowLineTwoGrid_contraction_of_approximation (p : n → β) (F : Matrix n n ℝ)
    (hF : IsUnit F) (transfer : Multigrid.TransferPair ℝ (EuclideanSpace ℝ n) W)
    (solve : Module.End ℝ W) (η : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hη : HasNonsymmetricSmoothingProperty F.toEuclideanLin (flowLineResponse p F) η)
    (hA : HasNonsymmetricApproximationProperty F⁻¹.toEuclideanLin
      (transfer.coarseResponse solve 1) C)
    (k : ℕ) {b u : EuclideanSpace ℝ n} (hu : F.toEuclideanLin u = b)
    (x : EuclideanSpace ℝ n) :
    ‖multigridIterationError u
      (Multigrid.twoGridStep F.toEuclideanLin transfer solve 1 (flowLineResponse p F) 0 k 0 b x)‖ ≤
      (C * η k) * ‖multigridIterationError u x‖ := by
  rw [convectionDiffusionTwoGridError _ _ _ (toEuclideanLin_nonsing_inv_mul_apply hF)
    transfer solve k hu]
  exact twoGrid_contraction_of_smoothing_approximation _ _ _ _ η hC hη hA k _

/-- For an M-matrix on the fine level, sufficient presmoothing gives any
positive Euclidean reduction factor with a fixed linear coarse response.
In particular the coarse response can be a V-cycle. -/
theorem flowLineTwoGrid_eventually_contraction_with_coarse_response
    (p : n → β) (F : Matrix n n ℝ) (hD : IsUnit (blockDiagPart p F)) (hM : F.IsMMatrix)
    (transfer : Multigrid.TransferPair ℝ (EuclideanSpace ℝ n) W)
    (solve : Module.End ℝ W) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ k : ℕ in atTop, ∀ b u x : EuclideanSpace ℝ n, F.toEuclideanLin u = b →
      ‖multigridIterationError u
        (Multigrid.twoGridStep F.toEuclideanLin transfer solve 1
          (flowLineResponse p F) 0 k 0 b x)‖ ≤
        q * ‖multigridIterationError u x‖ := by
  obtain ⟨η, hη⟩ := flowLineSmoothing_of_isMMatrix p F hD hM
  let R := LinearMap.toContinuousLinearMap (F⁻¹.toEuclideanLin - transfer.coarseResponse solve 1)
  have hA : HasNonsymmetricApproximationProperty F⁻¹.toEuclideanLin
      (transfer.coarseResponse solve 1) ‖R‖ :=
    fun y => R.le_opNorm y
  have hlim : Tendsto (fun k => ‖R‖ * η k) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hη.1
  filter_upwards [hlim.eventually_lt_const hq] with k hk
  intro b u x hu
  exact (flowLineTwoGrid_contraction_of_approximation p F hM.isUnit
    transfer solve η (norm_nonneg R) hη hA k hu x).trans
      (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))

end LinearCoarseResponse

/-- For a fixed M-matrix fine level and exact coarse solve, sufficiently
many forward line presweeps give any positive Euclidean reduction factor. -/
theorem flowLineTwoGrid_eventually_contraction (p : n → β) (F : Matrix n n ℝ)
    (Fc : Matrix m m ℝ) (P : Matrix n m ℝ) (hD : IsUnit (blockDiagPart p F))
    (hM : F.IsMMatrix) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ k : ℕ in atTop, ∀ b u x : EuclideanSpace ℝ n, F.toEuclideanLin u = b →
      ‖multigridIterationError u
        (Multigrid.twoGridStep F.toEuclideanLin (convectionDiffusionGridTransfer P)
          Fc⁻¹.toEuclideanLin 1 (flowLineResponse p F) 0 k 0 b x)‖ ≤
        q * ‖multigridIterationError u x‖ :=
  flowLineTwoGrid_eventually_contraction_with_coarse_response p F hD hM
    (convectionDiffusionGridTransfer P) Fc⁻¹.toEuclideanLin hq

end

end ElmanSilvesterWathen.Chapter07
