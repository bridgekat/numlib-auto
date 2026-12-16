import Numlib.Analysis.Matrix.OperatorNorm
import Numlib.LinearAlgebra.Matrix.LeastSquares
import Numlib.LinearAlgebra.Matrix.Rank

/-! # Bounding a pseudoinverse by an invertible minor of maximal order -/

open WithLp
open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The Euclidean operator norm of a pseudoinverse is at most that of the
inverse of any maximal nonsingular minor. Project the right-hand side onto
the column space, solve on the selected rows and extend by zero on the
unselected columns to obtain a least-squares competitor. -/
theorem norm_pinv_le_norm_inv_maximalMinor (A : Matrix m n ℝ)
    {r : Fin A.rank → m} {c : Fin A.rank → n} (h : (A.submatrix r c).det ≠ 0) :
    ‖A.pinv‖ ≤ ‖(A.submatrix r c)⁻¹‖ := by
  let M := A.submatrix r c
  let C := A.submatrix id c
  have hMr : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  have hr := A.injective_of_det_submatrix_ne_zero_left h
  have hc := A.injective_of_det_submatrix_ne_zero_right h
  have hRange : LinearMap.range C.mulVecLin = LinearMap.range A.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [range_mulVecLin, range_mulVecLin]
      exact Submodule.span_mono (fun _ ⟨i, hi⟩ ↦ ⟨c i, hi⟩)
    · rw [finrank_range_mulVecLin, finrank_range_mulVecLin]
      apply le_antisymm (rank_submatrix_le _ _ _)
      have hf : (C.submatrix r id).det ≠ 0 := h
      simpa only using C.card_le_rank_of_det_submatrix_ne_zero hf
  apply l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ (norm_nonneg _)
  intro y
  let p := A *ᵥ (A.pinv *ᵥ y.ofLp)
  have hp : p ∈ LinearMap.range C.mulVecLin := by
    rw [hRange]
    exact ⟨A.pinv *ᵥ y.ofLp, rfl⟩
  obtain ⟨u, hu⟩ := hp
  have hu' : C *ᵥ u = p := hu
  have hMu : M *ᵥ u = p ∘ r := congrArg (fun z ↦ z ∘ r) hu'
  have huM : u = M⁻¹ *ᵥ (p ∘ r) := by
    rw [← hMu, mulVec_mulVec, nonsing_inv_mul _ hMr, one_mulVec]
  let uE : EuclideanSpace ℝ n := WithLp.toLp 2 (Function.extend c u 0)
  have huE : A *ᵥ uE.ofLp = p := by
    rw [submatrix_mulVec_eq_comp_mulVec_extend A id hc, Function.comp_id] at hu'
    exact hu'
  have hLS : A.IsLeastSquaresSolution y uE := by
    intro z
    have he : toEuclideanLin A uE = toEuclideanLin A (toEuclideanLin A.pinv y) :=
      congrArg (WithLp.toLp 2) huE
    rw [he]
    exact A.isLeastSquaresSolution_pinv y z
  have hpNorm : ‖(WithLp.toLp 2 p : EuclideanSpace ℝ m)‖ ≤ ‖y‖ := by
    change ‖toEuclideanLin A (toEuclideanLin A.pinv y)‖ ≤ ‖y‖
    rw [← toEuclideanLin_mul_apply, A.mul_pinv_eq_starProjection]
    exact (LinearMap.range (toEuclideanLin A)).norm_starProjection_apply_le y
  calc
    _ ≤ ‖uE‖ := (A.isMinNormLeastSquaresSolution_pinv y).2 _ hLS
    _ = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin A.rank))‖ := PiLp.norm_toLp_extend 2 hc u
    _ ≤ ‖M⁻¹‖ * ‖y‖ := by
      rw [huM]
      exact (M⁻¹.norm_toEuclideanLin_apply_le (WithLp.toLp 2 (p ∘ r))).trans
        (mul_le_mul_of_nonneg_left ((PiLp.norm_toLp_comp_le 2 hr p).trans hpNorm)
          (norm_nonneg _))

/-- Control the ordinary coordinate supremum norm of the pseudoinverse
by its Euclidean operator norm. -/
theorem pinv_mulVec_supNorm_le (A : Matrix m n ℝ) (w : m → ℝ) :
    ‖A.pinv *ᵥ w‖ ≤ ‖A.pinv‖ * Real.sqrt (Fintype.card m) * ‖w‖ := by
  calc
    _ = ‖toLp ∞ (A.pinv *ᵥ w)‖ := (PiLp.norm_toLp _).symm
    _ ≤ ‖toLp 2 (A.pinv *ᵥ w)‖ := PiLp.norm_toLp_top_le_norm_toLp_two _
    _ ≤ ‖A.pinv‖ * ‖toLp 2 w‖ := A.pinv.norm_toEuclideanLin_apply_le (toLp 2 w)
    _ ≤ ‖A.pinv‖ * (Real.sqrt (Fintype.card m) * ‖toLp ∞ w‖) :=
      mul_le_mul_of_nonneg_left (PiLp.norm_toLp_two_le_sqrt_card_mul_norm_toLp_top _)
        (norm_nonneg _)
    _ = _ := by rw [PiLp.norm_toLp, mul_assoc]

/-- Restricting the pseudoinverse to a sup-norm submodule preserves the
same uniform operator bound. -/
theorem norm_pinv_comp_submodule_le (A : Matrix m n ℝ) (S : Submodule ℝ (m → ℝ)) :
    ‖(A.pinv.mulVecLin.comp S.subtype).toContinuousLinearMap‖ ≤
      ‖A.pinv‖ * Real.sqrt (Fintype.card m) :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    fun w ↦ A.pinv_mulVec_supNorm_le w.val

end Matrix
