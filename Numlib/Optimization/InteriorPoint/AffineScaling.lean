/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.DiagonalWeights
import Numlib.LinearAlgebra.Matrix.LeastSquares
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Long-step primal affine scaling

A diagonally weighted least-squares fit to the objective gives a scaled residual. Rescaling
the residual yields a feasible direction for the primal linear equations. Moving along its
negative direction by a fixed fraction of the distance to the boundary preserves strict
primal feasibility and produces a quantitative objective decrease.
-/

namespace InteriorPoint

open Matrix Set

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The affine-scaling multiplier estimate is the minimum-norm solution of the weighted
least-squares problem with matrix $XA^T$, where $X$ is the diagonal matrix of $x$. -/
noncomputable def affineScalingDual (A : Matrix m n ℝ) (c x : n → ℝ) : m → ℝ :=
  (diagonal x * Aᵀ).pinv *ᵥ (diagonal x *ᵥ c)

/-- If the rows of $A$ are independent and the coordinates are positive, the
least-squares multiplier is $(AX^2A^T)^{-1}AX^2c$. -/
theorem affineScalingDual_eq_inv (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A)
    (c x : n → ℝ) (hx : ∀ i, 0 < x i) :
    affineScalingDual A c x =
      (A * diagonal x * diagonal x * Aᵀ)⁻¹ *ᵥ ((A * diagonal x * diagonal x) *ᵥ c) := by
  let B := diagonal x * Aᵀ
  have hAinj : Function.Injective (fun u => Aᵀ *ᵥ u) := by
    apply Matrix.mulVec_injective_iff.mpr
    change LinearIndependent ℝ A
    exact hA
  have hB : LinearIndependent ℝ Bᵀ := by
    change LinearIndependent ℝ B.col
    apply Matrix.mulVec_injective_iff.mp
    intro u v huv
    apply hAinj
    change (diagonal x * Aᵀ) *ᵥ u = (diagonal x * Aᵀ) *ᵥ v at huv
    simp only [← mulVec_mulVec] at huv
    ext i
    have hi := congrFun huv i
    simp only [mulVec_diagonal] at hi
    exact mul_left_cancel₀ (hx i).ne' hi
  have hBt : Bᵀ = A * diagonal x := by simp [B, transpose_mul]
  change B.pinv *ᵥ (diagonal x *ᵥ c) = _
  rw [pinv_eq_inv_conjTranspose_mul_self_mul_conjTranspose hB,
    conjTranspose_eq_transpose_of_trivial, hBt]
  simp only [B, Matrix.mul_assoc, ← mulVec_mulVec]

/-- The affine-scaling residual $X(c-A^Ty)$, where $y$ is the multiplier estimate. -/
noncomputable def affineScalingResidual (A : Matrix m n ℝ) (c x : n → ℝ) : n → ℝ :=
  diagonal x *ᵥ (c - Aᵀ *ᵥ affineScalingDual A c x)

/-- The feasible affine-scaling direction $X p$ for scaled residual $p$. -/
noncomputable def affineScalingDirection (A : Matrix m n ℝ) (c x : n → ℝ) : n → ℝ :=
  diagonal x *ᵥ affineScalingResidual A c x

/-- The long step is $x - (\alpha/\max_i p_i)Xp$, using the largest entry of the
scaled residual $p$. -/
noncomputable def affineScalingStep (A : Matrix m n ℝ) (c : n → ℝ) (α : ℝ) (x : n → ℝ) :
    n → ℝ :=
  x - (α / ⨆ i, affineScalingResidual A c x i) • affineScalingDirection A c x

/-- The affine-scaling direction satisfies the homogeneous primal equations. -/
theorem affineScalingDirection_mulVec_eq_zero (A : Matrix m n ℝ) (c x : n → ℝ) :
    A *ᵥ affineScalingDirection A c x = 0 := by
  let B := diagonal x * Aᵀ
  have h := congrArg (WithLp.ofLp : EuclideanSpace ℝ m → m → ℝ)
    (normalEquations_pinv B (WithLp.toLp 2 (diagonal x *ᵥ c)))
  simp only [toEuclideanLin_toLp, WithLp.ofLp_toLp, conjTranspose_eq_transpose_of_trivial,
    ← mulVec_mulVec] at h
  rw [show Bᵀ = A * diagonal x by simp [B, transpose_mul]] at h
  unfold affineScalingDirection affineScalingResidual affineScalingDual
  rw [mulVec_sub, mulVec_sub, mulVec_sub, sub_eq_zero]
  simpa only [B, ← mulVec_mulVec] using h.symm

/-- The objective paired with the affine-scaling direction equals the squared Euclidean norm
of the scaled residual. -/
theorem dotProduct_affineScalingDirection (A : Matrix m n ℝ) (c x : n → ℝ) :
    c ⬝ᵥ affineScalingDirection A c x = ‖WithLp.toLp 2 (affineScalingResidual A c x)‖ ^ 2 := by
  let y := affineScalingDual A c x
  let s := c - Aᵀ *ᵥ y
  let p := affineScalingResidual A c x
  let d := affineScalingDirection A c x
  have hker : A *ᵥ d = 0 := affineScalingDirection_mulVec_eq_zero A c x
  have hcd : c ⬝ᵥ d = s ⬝ᵥ d := by
    dsimp [s]
    rw [sub_dotProduct, dotProduct_comm (Aᵀ *ᵥ y), dotProduct_transpose_mulVec, hker,
      dotProduct_zero, sub_zero]
  have hsd : s ⬝ᵥ d = p ⬝ᵥ p := by
    change s ⬝ᵥ (diagonal x *ᵥ p) = (diagonal x *ᵥ s) ⬝ᵥ p
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hcd, hsd, dotProduct_self_eq_norm_sq]

private theorem affineScalingResidual_ne_zero {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ}
    (hx : ∀ i, 0 < x i)
    (hnonconst : ∃ u v, A *ᵥ u = b ∧ 0 ≤ u ∧ A *ᵥ v = b ∧ 0 ≤ v ∧ c ⬝ᵥ u ≠ c ⬝ᵥ v) :
    affineScalingResidual A c x ≠ 0 := by
  intro hz
  let y := affineScalingDual A c x
  have hcy : c = Aᵀ *ᵥ y := by
    ext i
    have hi := congrFun hz i
    change (diagonal x *ᵥ (c - Aᵀ *ᵥ y)) i = _ at hi
    simp only [mulVec_diagonal, Pi.sub_apply, Pi.zero_apply] at hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hx i).ne')
  obtain ⟨u, v, hu, _, hv, _, hcv⟩ := hnonconst
  apply hcv
  have hcost (z : n → ℝ) (hz : A *ᵥ z = b) : c ⬝ᵥ z = b ⬝ᵥ y := by
    rw [hcy, dotProduct_comm, dotProduct_transpose_mulVec, hz]
    exact dotProduct_comm _ _
  exact (hcost u hu).trans (hcost v hv).symm

/-- With a bounded and nonconstant primal objective the largest entry of the
affine-scaling residual at a strictly feasible point is positive. -/
theorem affineScalingResidual_iSup_pos {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ}
    (hAx : A *ᵥ x = b) (hx : ∀ i, 0 < x i)
    (hnonconst : ∃ u v, A *ᵥ u = b ∧ 0 ≤ u ∧ A *ᵥ v = b ∧ 0 ≤ v ∧ c ⬝ᵥ u ≠ c ⬝ᵥ v)
    (hbounded : BddBelow ((fun z => c ⬝ᵥ z) '' {z | A *ᵥ z = b ∧ 0 ≤ z})) :
    0 < ⨆ i, affineScalingResidual A c x i := by
  let p := affineScalingResidual A c x
  let d := affineScalingDirection A c x
  have hcd : c ⬝ᵥ d = ‖WithLp.toLp 2 p‖ ^ 2 := dotProduct_affineScalingDirection A c x
  have hdp : 0 < c ⬝ᵥ d := by
    rw [hcd]
    exact sq_pos_of_pos (norm_pos_iff.mpr fun h =>
      affineScalingResidual_ne_zero hx hnonconst (WithLp.toLp_injective 2 (by simpa using h)))
  by_contra! hp
  have hp₀ (i : n) : p i ≤ 0 := (le_ciSup (Set.finite_range p).bddAbove i).trans hp
  have hd₀ (i : n) : d i ≤ 0 := by
    change (diagonal x *ᵥ p) i ≤ 0
    simpa only [mulVec_diagonal] using mul_nonpos_of_nonneg_of_nonpos (hx i).le (hp₀ i)
  obtain ⟨L, hL⟩ := hbounded
  have hxL : L ≤ c ⬝ᵥ x := hL ⟨x, ⟨hAx, fun i => (hx i).le⟩, rfl⟩
  let t := (c ⬝ᵥ x - L + 1) / (c ⬝ᵥ d)
  have ht : 0 ≤ t := div_nonneg (by linarith) hdp.le
  have htcd : t * (c ⬝ᵥ d) = c ⬝ᵥ x - L + 1 := div_mul_cancel₀ _ hdp.ne'
  have hz : A *ᵥ (x - t • d) = b ∧ 0 ≤ x - t • d := by
    constructor
    · simp [mulVec_sub, mulVec_smul, hAx,
        show A *ᵥ d = 0 from affineScalingDirection_mulVec_eq_zero A c x]
    · intro i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith [mul_nonpos_of_nonneg_of_nonpos ht (hd₀ i), hx i]
  have hct : L ≤ c ⬝ᵥ (x - t • d) := hL ⟨x - t • d, hz, rfl⟩
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, htcd] at hct
  linarith

/-- A long affine-scaling step preserves the primal equations and positivity, with
objective decrease at least $\alpha\|p\|_2$, strictly positive when $p\ne 0$. -/
theorem affineScalingStep_properties [Nonempty n] {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ}
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hAx : A *ᵥ x = b) (hx : ∀ i, 0 < x i)
    (hnonconst : ∃ u v, A *ᵥ u = b ∧ 0 ≤ u ∧ A *ᵥ v = b ∧ 0 ≤ v ∧ c ⬝ᵥ u ≠ c ⬝ᵥ v)
    (hbounded : BddBelow ((fun z => c ⬝ᵥ z) '' {z | A *ᵥ z = b ∧ 0 ≤ z})) :
    A *ᵥ affineScalingStep A c α x = b ∧ (∀ i, 0 < affineScalingStep A c α x i) ∧
      0 < α * ‖WithLp.toLp 2 (affineScalingResidual A c x)‖ ∧
      α * ‖WithLp.toLp 2 (affineScalingResidual A c x)‖ ≤
        c ⬝ᵥ x - c ⬝ᵥ affineScalingStep A c α x := by
  let p := affineScalingResidual A c x
  let ρ := ⨆ i, p i
  have hρ : 0 < ρ := affineScalingResidual_iSup_pos hAx hx hnonconst hbounded
  have hnorm : ρ ≤ ‖WithLp.toLp 2 p‖ := by
    change (⨆ i, p i) ≤ ‖WithLp.toLp 2 p‖
    refine ciSup_le fun i => ?_
    have hcoord : (p i) ^ 2 ≤ ‖WithLp.toLp 2 p‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i)
    exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1
      (by simpa only [sq_abs] using hcoord))
  have hnp : 0 < ‖WithLp.toLp 2 p‖ := hρ.trans_le hnorm
  refine ⟨?_, ?_, mul_pos hα hnp, ?_⟩
  · simp [affineScalingStep, mulVec_sub, mulVec_smul, hAx,
      affineScalingDirection_mulVec_eq_zero]
  · intro i
    have hpi : p i ≤ ρ := le_ciSup (Set.finite_range p).bddAbove i
    have hscale : α / ρ * p i ≤ α := by
      calc
        α / ρ * p i ≤ α / ρ * ρ := mul_le_mul_of_nonneg_left hpi (div_nonneg hα.le hρ.le)
        _ = α := div_mul_cancel₀ _ hρ.ne'
    change 0 < (x - (α / ρ) • (diagonal x *ᵥ p)) i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal]
    have hi : 0 < x i * (1 - (α / ρ * p i)) :=
      mul_pos (hx i) (sub_pos.mpr (hscale.trans_lt hα₁))
    nlinarith only [hi]
  · change α * ‖WithLp.toLp 2 p‖ ≤
      c ⬝ᵥ x - c ⬝ᵥ (x - (α / ρ) • affineScalingDirection A c x)
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_sub_cancel,
      dotProduct_affineScalingDirection]
    change α * ‖WithLp.toLp 2 p‖ ≤ α / ρ * ‖WithLp.toLp 2 p‖ ^ 2
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_left hnorm
      (mul_nonneg hα.le hnp.le)

/-- A constant depending only on $A$ and $c$ bounds the norm of the affine-scaling
direction by its objective pairing at every strictly positive diagonal scaling. -/
theorem exists_affineScalingDirection_norm_le (A : Matrix m n ℝ) (c : n → ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : n → ℝ, (∀ i, 0 < x i) →
      ‖WithLp.toLp 2 (affineScalingDirection A c x)‖ ≤ M * (c ⬝ᵥ affineScalingDirection A c x) := by
  let U := LinearMap.ker (toEuclideanLin A)
  let f := (dotProductEquiv ℝ n c).comp (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap
  obtain ⟨M, hM, hrep⟩ := U.exists_norm_le_mul_of_positive_diagonal_representation f
  refine ⟨M, hM, fun x hx => ?_⟩
  let y := affineScalingDual A c x
  let d := WithLp.toLp 2 (affineScalingDirection A c x)
  let w : n → ℝ := fun i => ((x i) ^ 2)⁻¹
  change ‖d‖ ≤ M * f d
  have hdU : d ∈ U := by
    change toEuclideanLin A d = 0
    simp [d, affineScalingDirection_mulVec_eq_zero]
  refine hrep d w hdU (fun i => inv_pos.mpr (sq_pos_of_pos (hx i))) ?_
  intro v hv
  have hvker : A *ᵥ WithLp.ofLp v = 0 := by
    change toEuclideanLin A v = 0 at hv
    simpa only [Matrix.ofLp_toEuclideanLin, WithLp.ofLp_zero] using congrArg WithLp.ofLp hv
  change c ⬝ᵥ WithLp.ofLp v = _
  have hlin : c ⬝ᵥ WithLp.ofLp v = (c - Aᵀ *ᵥ y) ⬝ᵥ WithLp.ofLp v := by
    rw [sub_dotProduct, dotProduct_comm (Aᵀ *ᵥ y), dotProduct_transpose_mulVec, hvker,
      dotProduct_zero, sub_zero]
  rw [hlin]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdi : d i = x i * (x i * (c - Aᵀ *ᵥ y) i) := by
    simp only [d, affineScalingDirection, affineScalingResidual,
      mulVec_diagonal, y]
  rw [hdi]
  dsimp [w]
  field_simp [(hx i).ne']

/-- If an affine-scaling direction satisfies a linear norm-to-objective bound, the
corresponding step distance is bounded by the same multiple of the objective decrease. -/
theorem affineScalingStep_dist_le {A : Matrix m n ℝ} {c x : n → ℝ} {M α : ℝ}
    (hα : 0 ≤ α) (hρ : 0 < ⨆ i, affineScalingResidual A c x i)
    (hbound : ‖WithLp.toLp 2 (affineScalingDirection A c x)‖ ≤
      M * (c ⬝ᵥ affineScalingDirection A c x)) :
    dist (WithLp.toLp 2 x) (WithLp.toLp 2 (affineScalingStep A c α x)) ≤
      M * (c ⬝ᵥ x - c ⬝ᵥ affineScalingStep A c α x) := by
  let ρ := ⨆ i, affineScalingResidual A c x i
  let d := affineScalingDirection A c x
  change dist (WithLp.toLp 2 x) (WithLp.toLp 2 (x - (α / ρ) • d)) ≤
    M * (c ⬝ᵥ x - c ⬝ᵥ (x - (α / ρ) • d))
  rw [dist_eq_norm, ← WithLp.toLp_sub, sub_sub_cancel, WithLp.toLp_smul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg hα hρ.le),
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_sub_cancel]
  calc
    (α / ρ) * ‖WithLp.toLp 2 d‖ ≤ (α / ρ) * (M * (c ⬝ᵥ d)) :=
      mul_le_mul_of_nonneg_left hbound (div_nonneg hα hρ.le)
    _ = M * ((α / ρ) * (c ⬝ᵥ d)) := by ring

end InteriorPoint
