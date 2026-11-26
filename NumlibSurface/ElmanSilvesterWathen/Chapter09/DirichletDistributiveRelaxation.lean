/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section04
import Numlib.FiniteDifference.BoundaryValue
import Numlib.LinearAlgebra.Matrix.SaddlePoint
import Numlib.Analysis.Matrix.OperatorNorm

/-!
# The distributive commutator with homogeneous interval traces

The two scalar fields have the same interior grid and are extended by zero
at the two endpoints. The gradient is the centered difference of this
extension, and the signed divergence is its transpose. Both diffusion
blocks are the ordinary Dirichlet negative second difference.

## Deviations from the source

* **Equation (9.79)** of [elman2014finite]. In this interval model the
  constant-viscosity contribution is supported on the first and last
  interior rows. It survives the $h^2$ scaling and grows like $1/h$.
  Subtracting that explicit term leaves an $O(h)$ defect for Lipschitz
  wind in the induced maximum norm. This is a scalar trace model and
  uses a homogeneous Dirichlet pressure trace. The pressure closure for a
  bounded multidimensional incompressible problem depends on its discretization.
-/

open Matrix
open scoped Matrix.Norms.Operator NNReal

namespace ElmanSilvesterWathen.Chapter09

open FiniteDifference

noncomputable section

variable {n : ℕ}

local notation "I" => Fin n
local notation "Mat" => Matrix I I ℝ

/-- Forward translation of the interior grid with zero exterior entry
at the terminal row. Its transpose translates backward with a zero first row. -/
def dirichletIntervalShift (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i : ℕ) + 1 = j then 1 else 0

local notation "S" => dirichletIntervalShift n

private theorem shift_forward (u : I → ℝ) (i : I) :
    (S *ᵥ u) i = if hi : (i : ℕ) + 1 < n then u ⟨i.val + 1, hi⟩ else 0 := by
  rw [mulVec, dotProduct]
  by_cases hi : i.val + 1 < n
  · rw [dite_eq_left hi, Finset.sum_eq_single (⟨i.val + 1, hi⟩ : I)]
    · simp [dirichletIntervalShift]
    · intro j _ hj
      have h : i.val + 1 ≠ j.val := fun he => hj (Fin.ext he.symm)
      simp [dirichletIntervalShift, h]
    · simp
  · rw [dite_eq_right hi]
    apply Finset.sum_eq_zero
    intro j _
    have hj : i.val + 1 ≠ j.val := fun he => hi (he ▸ j.isLt)
    simp [dirichletIntervalShift, hj]

private theorem shift_backward (u : I → ℝ) (i : I) :
    (Sᵀ *ᵥ u) i = if hi : 0 < (i : ℕ) then u ⟨i.val - 1, by omega⟩ else 0 := by
  rw [mulVec, dotProduct]
  by_cases hi : 0 < i.val
  · rw [dite_eq_left hi, Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : I)]
    · have h : i.val - 1 + 1 = i.val := by omega
      simp [dirichletIntervalShift, h]
    · intro j _ hj
      have h : j.val + 1 ≠ i.val := by
        intro he
        exact hj (Fin.ext (show j.val = i.val - 1 by omega))
      simp [dirichletIntervalShift, h]
    · simp
  · rw [dite_eq_right hi]
    apply Finset.sum_eq_zero
    intro j _
    have hj : j.val + 1 ≠ i.val := by omega
    simp [dirichletIntervalShift, hj]

/-- The centered first difference of the zero-extended interval grid. -/
def dirichletIntervalGradient (n : ℕ) (h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (2 * h)⁻¹ • (dirichletIntervalShift n - (dirichletIntervalShift n)ᵀ)

/-- The positive second-difference matrix on the zero-trace interval grid. -/
def dirichletIntervalLaplacian (n : ℕ) (h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (h ^ 2)⁻¹ • ((2 : ℝ) • 1 - dirichletIntervalShift n - (dirichletIntervalShift n)ᵀ)

/-- The centered stencil evaluates the library's homogeneous extension on
the two adjacent physical grid nodes, including the endpoint at each end. -/
theorem dirichletIntervalGradient_mulVec (h : ℝ) (u : I → ℝ) (i : I) :
    (dirichletIntervalGradient n h *ᵥ u) i =
      (ofInterior n u i.succ.succ - ofInterior n u i.castSucc.castSucc) / (2 * h) := by
  have hf : (S *ᵥ u) i = ofInterior n u i.succ.succ := by
    rw [shift_forward]
    by_cases hi : i.val + 1 < n
    · have he : (⟨i.val + 1, hi⟩ : I).succ.castSucc = i.succ.succ := Fin.ext (by simp)
      rw [dite_eq_left hi, ← he, ofInterior_succ_castSucc]
    · have he : i.succ.succ = Fin.last (n + 1) := Fin.ext (by simp; omega)
      rw [dite_eq_right hi, he, ofInterior_last]
  have hb : (Sᵀ *ᵥ u) i = ofInterior n u i.castSucc.castSucc := by
    rw [shift_backward]
    by_cases hi : 0 < i.val
    · have he : (⟨i.val - 1, by omega⟩ : I).succ.castSucc = i.castSucc.castSucc :=
        Fin.ext (by simp; omega)
      rw [dite_eq_left hi, ← he, ofInterior_succ_castSucc]
    · have he : i.castSucc.castSucc = 0 := Fin.ext (by simp; omega)
      rw [dite_eq_right hi, he, ofInterior_zero]
  rw [dirichletIntervalGradient, smul_mulVec, sub_mulVec, Pi.smul_apply, Pi.sub_apply,
    hf, hb, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem laplacian_eq_tridiagonal (h : ℝ) :
    dirichletIntervalLaplacian n h = (h ^ 2)⁻¹ • symmTridiagonalToeplitz n (-1) 2 := by
  unfold dirichletIntervalLaplacian
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    transpose_apply, dirichletIntervalShift, symmTridiagonalToeplitz_apply', Fin.ext_iff]
  split_ifs <;> norm_num <;> omega

/-- The second-difference matrix acts as the library Dirichlet Laplacian
on the same zero trace extension. -/
theorem dirichletIntervalLaplacian_mulVec (h : ℝ) (u : I → ℝ) :
    dirichletIntervalLaplacian n h *ᵥ u = discreteLaplacian n h (ofInterior n u) := by
  rw [laplacian_eq_tridiagonal, smul_mulVec,
    discreteLaplacian_eq_mulVec h (ofInterior_mem_gridZero u), interior_ofInterior]

/-- The signed divergence used by (9.79) is the adjoint of the gradient
in the uniform interior product. It is the negative centered derivative. -/
def dirichletIntervalDivergence (n : ℕ) (h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (dirichletIntervalGradient n h)ᵀ

/-- Homogeneous extension makes the centered derivative skew-symmetric. -/
theorem dirichletIntervalDivergence_eq_neg (h : ℝ) :
    dirichletIntervalDivergence n h = -dirichletIntervalGradient n h := by
  simp only [dirichletIntervalDivergence, dirichletIntervalGradient, transpose_smul,
    transpose_sub, transpose_transpose]
  rw [← neg_sub, smul_neg]

/-- Discrete adjoint identity in the physical equal-weight interior product. -/
theorem dirichletInterval_gradient_divergence_adjoint (h : ℝ) (u q : I → ℝ) :
    h * (q ⬝ᵥ (dirichletIntervalDivergence n h *ᵥ u)) =
      h * (u ⬝ᵥ (dirichletIntervalGradient n h *ᵥ q)) := by
  rw [dirichletIntervalDivergence, dotProduct_transpose_mulVec]

/-- Both scalar blocks use the same advective central difference, with
constant viscosity and nodal wind. -/
def dirichletIntervalOseen (h ν : ℝ) (w : I → ℝ) : Mat :=
  ν • dirichletIntervalLaplacian n h + diagonal w * dirichletIntervalGradient n h

/-- The upper-right block of the actual distributive product (9.79)
for the homogeneous-interval trace closure. -/
def dirichletDistributiveUpper (h ν : ℝ) (w : I → ℝ) : Mat :=
  (navierStokesSystemMatrix (dirichletIntervalOseen h ν w) (dirichletIntervalDivergence n h) 0 *
    distributiveRelaxationTransform (dirichletIntervalDivergence n h)
      (dirichletIntervalOseen h ν w)).toBlocks₁₂

/-- The block from (9.79) is the commutator with the actual centered gradient. -/
theorem dirichletDistributiveUpper_eq (h ν : ℝ) (w : I → ℝ) :
    dirichletDistributiveUpper h ν w =
      dirichletIntervalOseen h ν w * dirichletIntervalGradient n h -
        dirichletIntervalGradient n h * dirichletIntervalOseen h ν w := by
  unfold dirichletDistributiveUpper
  rw [distributiveRelaxationTransform_mul, dirichletIntervalDivergence, transpose_transpose]
  rfl

/-- The boundary obstruction has sign $+1$ on the first interior node and
$-1$ on the last interior node, with zero on every other row. If there is
only one interior node the two contributions cancel. -/
def dirichletIntervalBoundary (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i => (if i.val = 0 then 1 else 0) - (if i.val + 1 = n then 1 else 0))

private theorem shift_gram_forward :
    S * Sᵀ = diagonal (fun i : I => if i.val + 1 < n then 1 else 0) := by
  apply mulVec_injective
  funext u i
  rw [← mulVec_mulVec, shift_forward, mulVec_diagonal]
  by_cases hi : i.val + 1 < n
  · rw [dite_eq_left hi, ite_eq_left hi, one_mul, shift_backward]
    have hp : 0 < (⟨i.val + 1, hi⟩ : I).val := by simp
    rw [dite_eq_left hp]
    congr 1
  · rw [dite_eq_right hi, ite_eq_right hi, zero_mul]

private theorem shift_gram_backward :
    Sᵀ * S = diagonal (fun i : I => if 0 < i.val then 1 else 0) := by
  apply mulVec_injective
  funext u i
  rw [← mulVec_mulVec, shift_backward, mulVec_diagonal]
  by_cases hi : 0 < i.val
  · rw [dite_eq_left hi, ite_eq_left hi, one_mul, shift_forward]
    have hp : (⟨i.val - 1, by omega⟩ : I).val + 1 < n := by simp; omega
    rw [dite_eq_left hp]
    congr 1
    exact Fin.ext (by simp; omega)
  · rw [dite_eq_right hi, ite_eq_right hi, zero_mul]

private theorem shift_gram_difference : S * Sᵀ - Sᵀ * S = dirichletIntervalBoundary n := by
  rw [shift_gram_forward, shift_gram_backward, diagonal_sub]
  congr 1
  funext i
  have hi := i.isLt
  split_ifs <;> norm_num <;> omega

/-- Diffusion produces exactly the two endpoint-adjacent diagonal entries. -/
theorem dirichletInterval_diffusion_commutator {h : ℝ} (hh : 0 < h) :
    dirichletIntervalLaplacian n h * dirichletIntervalGradient n h -
      dirichletIntervalGradient n h * dirichletIntervalLaplacian n h =
      (h ^ 3)⁻¹ • dirichletIntervalBoundary n := by
  rw [← shift_gram_difference]
  simp only [dirichletIntervalLaplacian, dirichletIntervalGradient, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  have hs : (h ^ 2)⁻¹ * (2 * h)⁻¹ = (2 * h)⁻¹ * (h ^ 2)⁻¹ := mul_comm _ _
  rw [← hs, ← smul_sub]
  have hring :
      ((2 : ℝ) • (1 : Mat) - S - Sᵀ) * (S - Sᵀ) -
        (S - Sᵀ) * ((2 : ℝ) • (1 : Mat) - S - Sᵀ) =
          (2 : ℝ) • (S * Sᵀ - Sᵀ * S) := by
    simp only [two_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul]
    abel
  rw [hring, smul_smul]
  congr 1
  field_simp [hh.ne']

/-- The advective contribution is a multiplication commutator followed by
one discrete pressure derivative. -/
def dirichletIntervalAdvectionCommutator (h : ℝ) (w : I → ℝ) : Mat :=
  (diagonal w * dirichletIntervalGradient n h -
    dirichletIntervalGradient n h * diagonal w) * dirichletIntervalGradient n h

/-- The diffusive scaling of (9.79) separates an explicit boundary matrix
from the advective contribution. -/
theorem dirichletDistributiveUpper_split {h : ℝ} (hh : 0 < h) (ν : ℝ) (w : I → ℝ) :
    (h ^ 2) • dirichletDistributiveUpper h ν w =
      (ν / h) • dirichletIntervalBoundary n +
        (h ^ 2) • dirichletIntervalAdvectionCommutator h w := by
  have hexpand : dirichletDistributiveUpper h ν w =
      ν • (dirichletIntervalLaplacian n h * dirichletIntervalGradient n h -
        dirichletIntervalGradient n h * dirichletIntervalLaplacian n h) +
        dirichletIntervalAdvectionCommutator h w := by
    simp only [dirichletDistributiveUpper_eq, dirichletIntervalOseen,
      dirichletIntervalAdvectionCommutator, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_assoc, smul_sub]
    abel
  have hscale : h ^ 2 * ν * (h ^ 3)⁻¹ = ν / h := by field_simp [hh.ne']
  rw [hexpand, dirichletInterval_diffusion_commutator hh, smul_add, smul_smul, smul_smul, hscale]

/-- Every adjacent interior difference of wind values is bounded by $L h$. -/
def DirichletIntervalWindLipschitz (h L : ℝ) (w : I → ℝ) : Prop :=
  ∀ i j : I, i.val + 1 = j.val → |w i - w j| ≤ L * h

private theorem shift_nonneg (i j : I) : 0 ≤ S i j := by
  unfold dirichletIntervalShift
  split <;> norm_num

private theorem shift_row_sum (i : I) : ∑ j, S i j ≤ (1 : ℝ) := by
  simpa only [mulVec, dotProduct, Pi.one_apply, mul_one] using
    show (S *ᵥ (1 : I → ℝ)) i ≤ 1 by rw [shift_forward]; split <;> norm_num

private theorem transpose_shift_row_sum (i : I) : ∑ j, Sᵀ i j ≤ (1 : ℝ) := by
  simpa only [mulVec, dotProduct, Pi.one_apply, mul_one] using
    show (Sᵀ *ᵥ (1 : I → ℝ)) i ≤ 1 by rw [shift_backward]; split <;> norm_num

private theorem shift_norm : ‖(S : Mat)‖ ≤ 1 := by
  apply linfty_opNorm_le_of_forall_sum_le (by norm_num)
  intro i
  simpa only [abs_of_nonneg (shift_nonneg i _)] using shift_row_sum i

private theorem transpose_shift_norm : ‖(S : Mat)ᵀ‖ ≤ 1 := by
  apply linfty_opNorm_le_of_forall_sum_le (by norm_num)
  intro i
  simpa only [transpose_apply, abs_of_nonneg (shift_nonneg _ i)] using transpose_shift_row_sum i

private theorem gradient_norm {h : ℝ} (hh : 0 < h) :
    ‖dirichletIntervalGradient n h‖ ≤ h⁻¹ := by
  have hr : 0 ≤ (2 * h)⁻¹ := by positivity
  rw [dirichletIntervalGradient, norm_smul, Real.norm_of_nonneg hr]
  calc
    _ ≤ (2 * h)⁻¹ * (‖S‖ + ‖Sᵀ‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr
    _ ≤ (2 * h)⁻¹ * (1 + 1) := mul_le_mul_of_nonneg_left
      (add_le_add shift_norm transpose_shift_norm) hr
    _ = _ := by field_simp; norm_num

private theorem diagonal_commutator_shift_norm (T : Mat) (w : I → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hrow : ∀ i, ∑ j, T i j ≤ 1) (hnon : ∀ i j, 0 ≤ T i j)
    (hwind : ∀ i j, T i j ≠ 0 → |w i - w j| ≤ r) :
    ‖diagonal w * T - T * diagonal w‖ ≤ r := by
  apply linfty_opNorm_le_of_forall_sum_le hr
  intro i
  have hentry (j : I) : |(diagonal w * T - T * diagonal w) i j| ≤ r * T i j := by
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal,
      show w i * T i j - T i j * w j = (w i - w j) * T i j by ring,
      abs_mul, abs_of_nonneg (hnon i j)]
    by_cases ht : T i j = 0
    · simp [ht]
    · exact mul_le_mul_of_nonneg_right (hwind i j ht) (hnon i j)
  calc
    _ ≤ ∑ j, r * T i j := Finset.sum_le_sum fun j _ => hentry j
    _ = r * (∑ j, T i j) := (Finset.mul_sum _ _ _).symm
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left (hrow i) hr
    _ = r := mul_one _

private theorem gradient_coefficient_commutator_norm {h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (w : I → ℝ) (hw : DirichletIntervalWindLipschitz h L w) :
    ‖diagonal w * dirichletIntervalGradient n h -
      dirichletIntervalGradient n h * diagonal w‖ ≤ L := by
  let M := diagonal w
  have hp : ‖M * S - S * M‖ ≤ L * h := by
    apply diagonal_commutator_shift_norm S w (mul_nonneg hL hh.le) shift_row_sum shift_nonneg
    intro i j ht
    refine hw i j ?_
    by_contra hn
    exact ht (ite_eq_right hn)
  have hm : ‖M * Sᵀ - Sᵀ * M‖ ≤ L * h := by
    apply diagonal_commutator_shift_norm Sᵀ w (mul_nonneg hL hh.le) transpose_shift_row_sum
      (fun i j => shift_nonneg j i)
    intro i j ht
    rw [abs_sub_comm]
    refine hw j i ?_
    by_contra hn
    exact ht (ite_eq_right hn)
  have hsplit : M * dirichletIntervalGradient n h - dirichletIntervalGradient n h * M =
      (2 * h)⁻¹ • ((M * S - S * M) - (M * Sᵀ - Sᵀ * M)) := by
    simp only [dirichletIntervalGradient, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul, ← smul_sub]
    congr 1
    abel
  have hr : 0 ≤ (2 * h)⁻¹ := by positivity
  change ‖M * dirichletIntervalGradient n h - dirichletIntervalGradient n h * M‖ ≤ L
  rw [hsplit, norm_smul, Real.norm_of_nonneg hr]
  calc
    _ ≤ (2 * h)⁻¹ * (‖M * S - S * M‖ + ‖M * Sᵀ - Sᵀ * M‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr
    _ ≤ (2 * h)⁻¹ * (L * h + L * h) := mul_le_mul_of_nonneg_left (add_le_add hp hm) hr
    _ = _ := by field_simp; ring

/-- After subtracting the explicit boundary obstruction, the scaled block
from (9.79) is at most $Lh$ in induced maximum norm. -/
theorem dirichletDistributiveUpper_remainder_norm_le {h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (ν : ℝ) (w : I → ℝ) (hw : DirichletIntervalWindLipschitz h L w) :
    ‖(h ^ 2) • dirichletDistributiveUpper h ν w -
      (ν / h) • dirichletIntervalBoundary n‖ ≤ L * h := by
  rw [dirichletDistributiveUpper_split hh, add_sub_cancel_left,
    dirichletIntervalAdvectionCommutator,
    norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have hproduct :
      ‖(diagonal w * dirichletIntervalGradient n h -
        dirichletIntervalGradient n h * diagonal w) * dirichletIntervalGradient n h‖ ≤ L * h⁻¹ :=
    (linfty_opNorm_mul _ _).trans (mul_le_mul (gradient_coefficient_commutator_norm hh hL w hw)
      (gradient_norm hh) (norm_nonneg _) hL)
  calc
    _ ≤ h ^ 2 * (L * h⁻¹) := mul_le_mul_of_nonneg_left hproduct (sq_nonneg _)
    _ = _ := by field_simp [hh.ne']

/-- The first and last interior rows are distinct when there are at least two
interior nodes, and the boundary matrix has norm exactly one. -/
theorem dirichletIntervalBoundary_norm (hn : 1 < n) :
    ‖dirichletIntervalBoundary n‖ = 1 := by
  rw [dirichletIntervalBoundary, linfty_opNorm_diagonal]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    split_ifs <;> norm_num
  · let i : Fin n := ⟨0, by omega⟩
    have hi : i.val + 1 ≠ n := by dsimp [i]; omega
    have hv : ‖(if i.val = 0 then (1 : ℝ) else 0) - (if i.val + 1 = n then 1 else 0)‖ = 1 := by
      simp [hi, i]
    exact hv.ge.trans (norm_le_pi_norm
      (fun j : I => (if j.val = 0 then (1 : ℝ) else 0) - (if j.val + 1 = n then 1 else 0)) i)

/-- For at least two interior nodes the full scaled block has norm within
$Lh$ of $|\nu|/h$. -/
theorem dirichletDistributiveUpper_norm_bounds {h L : ℝ} (hh : 0 < h) (hn : 1 < n)
    (hL : 0 ≤ L) (ν : ℝ) (w : I → ℝ) (hw : DirichletIntervalWindLipschitz h L w) :
    |ν| / h - L * h ≤ ‖(h ^ 2) • dirichletDistributiveUpper h ν w‖ ∧
      ‖(h ^ 2) • dirichletDistributiveUpper h ν w‖ ≤ |ν| / h + L * h := by
  let X := (h ^ 2) • dirichletDistributiveUpper h ν w
  let Y := (ν / h) • dirichletIntervalBoundary n
  have hr : ‖X - Y‖ ≤ L * h := dirichletDistributiveUpper_remainder_norm_le hh hL ν w hw
  have hb : ‖Y‖ = |ν| / h := by
    simp [Y, norm_smul, dirichletIntervalBoundary_norm hn, Real.norm_eq_abs, abs_of_pos hh]
  have hupper : ‖X‖ ≤ ‖Y‖ + ‖X - Y‖ := by
    simpa only [add_sub_cancel] using norm_add_le Y (X - Y)
  have hlower : ‖Y‖ ≤ ‖X‖ + ‖X - Y‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le X (X - Y)
  constructor <;> linarith

/-- Constant wind cancels the advective commutator exactly. The two
diffusive boundary rows remain. -/
theorem dirichletDistributiveUpper_const {h : ℝ} (hh : 0 < h) (ν c : ℝ) :
    (h ^ 2) • dirichletDistributiveUpper (n := n) h ν (fun _ => c) =
      (ν / h) • dirichletIntervalBoundary n := by
  rw [dirichletDistributiveUpper_split hh, dirichletIntervalAdvectionCommutator,
    ← smul_one_eq_diagonal]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, sub_self,
    Matrix.zero_mul, smul_zero, add_zero]

/-- A whole refinement family on the unit interval has an exact growing
defect at fixed nonzero viscosity. Zero wind is an instance. -/
theorem dirichletDistributiveUpper_unit_const_norm (hn : 1 < n) (ν c : ℝ) :
    ‖(gridStep 0 1 n ^ 2) • dirichletDistributiveUpper (n := n) (gridStep 0 1 n) ν
      (fun _ => c)‖ = |ν| * ((n : ℝ) + 1) := by
  have hh : 0 < gridStep 0 1 n := gridStep_pos zero_lt_one
  rw [dirichletDistributiveUpper_const hh, norm_smul, dirichletIntervalBoundary_norm hn,
    mul_one, Real.norm_eq_abs, abs_div, abs_of_pos hh, gridStep, sub_zero, div_div_eq_mul_div,
    div_one]

/-- Samples of the physical wind at the interior nodes of the bounded
interval, with the same node positions as the trace stencils. -/
def dirichletIntervalSampleWind (a b : ℝ) (w : ℝ → ℝ) (i : I) : ℝ :=
  w (uniformGrid a b n i.succ.castSucc)

/-- Lipschitz control on the closed physical interval implies the adjacent
nodal estimate with the exact grid spacing. -/
theorem dirichletIntervalSampleWind_lipschitz {a b : ℝ} (hab : a < b)
    {L : ℝ≥0} {w : ℝ → ℝ} (hw : LipschitzOnWith L w (Set.Icc a b)) :
    DirichletIntervalWindLipschitz (gridStep a b n) (L : ℝ)
      (dirichletIntervalSampleWind (n := n) a b w) := by
  intro i j hij
  have he : j.succ.castSucc = i.succ.succ := Fin.ext (by simpa using hij.symm)
  have hd : dist (uniformGrid a b n i.succ.castSucc) (uniformGrid a b n j.succ.castSucc) =
      gridStep a b n := by
    rw [he, dist_comm, Real.dist_eq, uniformGrid_succ_sub, abs_of_pos (gridStep_pos hab)]
  simpa only [dirichletIntervalSampleWind, ← Real.dist_eq, hd] using
    hw.dist_le_mul
      (uniformGrid a b n i.succ.castSucc) (uniformGrid_mem_Icc hab.le i.succ.castSucc)
      (uniformGrid a b n j.succ.castSucc) (uniformGrid_mem_Icc hab.le j.succ.castSucc)

/-- The nonperiodic commutator bound on the actual sampled physical
interval, with diffusion and wind measured separately. -/
theorem dirichletDistributiveUpper_sample_norm_bounds {a b : ℝ} (hab : a < b) (hn : 1 < n)
    {L : ℝ≥0} {w : ℝ → ℝ} (hw : LipschitzOnWith L w (Set.Icc a b)) (ν : ℝ) :
    let h := gridStep a b n
    let E := dirichletDistributiveUpper h ν (dirichletIntervalSampleWind (n := n) a b w)
    |ν| / h - (L : ℝ) * h ≤ ‖(h ^ 2) • E‖ ∧
      ‖(h ^ 2) • E‖ ≤ |ν| / h + (L : ℝ) * h :=
  dirichletDistributiveUpper_norm_bounds (gridStep_pos hab) hn L.coe_nonneg ν _
    (dirichletIntervalSampleWind_lipschitz hab hw)

/-- The scaling is the usual diffusive one. It keeps either diagonal
Oseen block bounded for wind uniformly bounded by $W$. -/
theorem dirichletIntervalOseen_scaled_norm_le {h W : ℝ} (hh : 0 < h) (hW : 0 ≤ W)
    (ν : ℝ) (w : I → ℝ) (hw : ∀ i, |w i| ≤ W) :
    ‖(h ^ 2) • dirichletIntervalOseen h ν w‖ ≤ 4 * |ν| + W * h := by
  let K : Mat := (2 : ℝ) • 1 - S - Sᵀ
  have hK : ‖K‖ ≤ 4 := by
    have hone : ‖(2 : ℝ) • (1 : Mat)‖ ≤ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      refine mul_le_of_le_one_right (by norm_num) ?_
      rw [← Matrix.diagonal_one, linfty_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by simp
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add hone shift_norm)) transpose_shift_norm) |>.trans
        (by norm_num)
  have hM : ‖diagonal w‖ ≤ W := by
    rw [linfty_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hW).mpr fun i => by simpa only [Real.norm_eq_abs] using hw i
  have he : (h ^ 2) • dirichletIntervalOseen h ν w =
      ν • K + (h ^ 2) • (diagonal w * dirichletIntervalGradient n h) := by
    have hs : h ^ 2 * ν * (h ^ 2)⁻¹ = ν := by field_simp [hh.ne']
    rw [dirichletIntervalOseen, dirichletIntervalLaplacian, smul_add, smul_smul, smul_smul, hs]
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_smul, Real.norm_eq_abs, mul_comm 4]
    exact mul_le_mul_of_nonneg_left hK (abs_nonneg ν)
  · rw [norm_smul, Real.norm_of_nonneg (sq_nonneg h)]
    calc
      _ ≤ h ^ 2 * (‖diagonal w‖ * ‖dirichletIntervalGradient n h‖) :=
        mul_le_mul_of_nonneg_left (linfty_opNorm_mul _ _) (sq_nonneg _)
      _ ≤ h ^ 2 * (W * h⁻¹) := mul_le_mul_of_nonneg_left
        (mul_le_mul hM (gradient_norm hh) (norm_nonneg _) hW) (sq_nonneg _)
      _ = _ := by field_simp [hh.ne']

/-- A bound for the physical wind on the closed interval controls both
sampled convection–diffusion blocks under diffusive scaling. -/
theorem dirichletIntervalOseen_sample_scaled_norm_le {a b W : ℝ} (hab : a < b) (hW : 0 ≤ W)
    (ν : ℝ) {w : ℝ → ℝ} (hw : ∀ x ∈ Set.Icc a b, |w x| ≤ W) :
    let h := gridStep a b n
    ‖(h ^ 2) • dirichletIntervalOseen h ν (dirichletIntervalSampleWind (n := n) a b w)‖ ≤
      4 * |ν| + W * h :=
  dirichletIntervalOseen_scaled_norm_le (gridStep_pos hab) hW ν _ fun i =>
    hw _ (uniformGrid_mem_Icc hab.le i.succ.castSucc)

/-- The lower-right block of (9.79) is uniformly bounded by one after
multiplication by $h^2$ in the same norm. -/
theorem dirichletDistributive_pressure_scaled_norm_le {h : ℝ} (hh : 0 < h)
    (ν : ℝ) (w : I → ℝ) :
    ‖(h ^ 2) • (navierStokesSystemMatrix (dirichletIntervalOseen h ν w)
      (dirichletIntervalDivergence n h) 0 *
        distributiveRelaxationTransform (dirichletIntervalDivergence n h)
          (dirichletIntervalOseen h ν w)).toBlocks₂₂‖ ≤ 1 := by
  rw [distributiveRelaxationTransform_mul]
  change ‖(h ^ 2) • (dirichletIntervalDivergence n h * (dirichletIntervalDivergence n h)ᵀ)‖ ≤ 1
  have ht : (dirichletIntervalDivergence n h)ᵀ = dirichletIntervalGradient n h := by
    simp [dirichletIntervalDivergence]
  rw [ht, dirichletIntervalDivergence_eq_neg, Matrix.neg_mul, norm_smul,
    Real.norm_of_nonneg (sq_nonneg h), norm_neg]
  calc
    _ ≤ h ^ 2 * (‖dirichletIntervalGradient n h‖ * ‖dirichletIntervalGradient n h‖) :=
      mul_le_mul_of_nonneg_left (linfty_opNorm_mul _ _) (sq_nonneg _)
    _ ≤ h ^ 2 * (h⁻¹ * h⁻¹) := mul_le_mul_of_nonneg_left
      (mul_le_mul (gradient_norm hh) (gradient_norm hh) (norm_nonneg _) (by positivity))
      (sq_nonneg _)
    _ = _ := by field_simp [hh.ne']

/-- Restricting to rows strictly between the endpoint-adjacent rows
removes the viscosity obstruction, with all pressure columns retained. -/
theorem dirichletDistributiveUpper_interior_rows_norm_le {h L : ℝ} (hh : 0 < h)
    (hL : 0 ≤ L) (ν : ℝ) (w : I → ℝ) (hw : DirichletIntervalWindLipschitz h L w) :
    ‖((h ^ 2) • dirichletDistributiveUpper h ν w).submatrix
        (fun i : {i : I // 0 < i.val ∧ i.val + 1 < n} => i.val) id‖ ≤ L * h := by
  apply linfty_opNorm_le_of_forall_sum_le (mul_nonneg hL hh.le)
  intro i
  let X := (h ^ 2) • dirichletDistributiveUpper h ν w
  let Y := (ν / h) • dirichletIntervalBoundary n
  have hzero (j : I) : Y i.val j = 0 := by
    have hfirst : i.val.val ≠ 0 := ne_of_gt i.property.1
    have hlast : i.val.val + 1 ≠ n := ne_of_lt i.property.2
    simp [Y, dirichletIntervalBoundary, Matrix.diagonal_apply, hfirst, hlast]
  calc
    _ = ∑ j, |(X - Y) i.val j| := by
      apply Finset.sum_congr rfl
      intro j _
      simp [X, Matrix.sub_apply, hzero j]
    _ ≤ ‖X - Y‖ := sum_abs_apply_le_linfty_opNorm _ _
    _ ≤ L * h := dirichletDistributiveUpper_remainder_norm_le hh hL ν w hw

/-- In zero wind and positive viscosity, the pressure block is positive
definite and the distributive change of variables is invertible. -/
theorem dirichletDistributiveTransform_isUnit_zero_wind {h ν : ℝ} (hh : 0 < h) (hν : 0 < ν) :
    IsUnit (distributiveRelaxationTransform (dirichletIntervalDivergence n h)
      (dirichletIntervalOseen h ν (fun _ => 0))) := by
  have hK : (dirichletIntervalLaplacian n h).PosDef := by
    rw [laplacian_eq_tridiagonal]
    exact (posDef_symmTridiagonalToeplitz_neg_one_two n).smul (by positivity)
  have hF : (dirichletIntervalOseen h ν (fun _ : I => 0)).PosDef := by
    simpa only [dirichletIntervalOseen, Matrix.diagonal_zero, Matrix.zero_mul, add_zero] using
      hK.smul hν
  exact isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, hF.isUnit.neg⟩

/-- With an even number of interior nodes the homogeneous endpoint
conditions kill both parity classes of a centered-gradient null vector. -/
theorem dirichletIntervalGradient_isUnit_of_even {h : ℝ} (hh : 0 < h) (hn : Even n) :
    IsUnit (dirichletIntervalGradient n h) := by
  rw [← mulVec_injective_iff_isUnit]
  intro u v huv
  have hq : dirichletIntervalGradient n h *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
  let f (k : ℕ) := if hk : k < n + 2 then ofInterior n (u - v) ⟨k, hk⟩ else 0
  have hrec (k : ℕ) (hk : k < n) : f (k + 2) = f k := by
    let i : I := ⟨k, hk⟩
    have he := congrFun hq i
    rw [dirichletIntervalGradient_mulVec, Pi.zero_apply, div_eq_zero_iff] at he
    have hz := sub_eq_zero.mp (he.resolve_right (mul_ne_zero two_ne_zero hh.ne'))
    have hnext : (⟨k + 2, by omega⟩ : Fin (n + 2)) = i.succ.succ := Fin.ext (by simp [i])
    have hprev : (⟨k, by omega⟩ : Fin (n + 2)) = i.castSucc.castSucc := Fin.ext (by simp [i])
    simpa only [f, dite_eq_left (show k + 2 < n + 2 by omega),
      dite_eq_left (show k < n + 2 by omega), hnext, hprev] using hz
  have hpar (k : ℕ) (hk : k ≤ n + 1) : f k = f (k % 2) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hsmall : k < 2
      · rw [Nat.mod_eq_of_lt hsmall]
      · have hstep : k - 2 + 2 = k := by omega
        have hmod : (k - 2) % 2 = k % 2 := by omega
        calc
          f k = f (k - 2 + 2) := congrArg f hstep.symm
          _ = f (k - 2) := hrec (k - 2) (by omega)
          _ = f ((k - 2) % 2) := ih (k - 2) (by omega) (by omega)
          _ = f (k % 2) := congrArg f hmod
  have hleft : f 0 = 0 := by
    have hidx : (⟨0, by omega⟩ : Fin (n + 2)) = 0 := Fin.ext (by simp)
    simpa only [f, dite_eq_left (show 0 < n + 2 by omega), hidx] using ofInterior_zero (u - v)
  have hright : f (n + 1) = 0 := by
    have hidx : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext rfl
    simpa only [f, dite_eq_left (Nat.lt_succ_self (n + 1)), hidx] using ofInterior_last (u - v)
  have hparity : (n + 1) % 2 = 1 := by
    obtain ⟨m, hm⟩ := hn
    omega
  have hone : f 1 = 0 := by
    rw [← hparity, ← hpar (n + 1) le_rfl, hright]
  apply sub_eq_zero.mp
  ext i
  change (u - v) i = 0
  have hv : f (i.val + 1) = (u - v) i := by
    have hidx : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = i.succ.castSucc := Fin.ext (by simp)
    simpa only [f, dite_eq_left (show i.val + 1 < n + 2 by omega), hidx] using
      ofInterior_succ_castSucc (u - v) i
  rw [← hv, hpar (i.val + 1) (by omega)]
  have hmod : (i.val + 1) % 2 = 0 ∨ (i.val + 1) % 2 = 1 := by omega
  rcases hmod with hm | hm <;> simp only [hm, hleft, hone]

/-- The original unstabilized saddle matrix is invertible on every even
interval grid, independently of the wind and viscosity in the upper block. -/
theorem dirichletIntervalSaddle_isUnit_of_even {h : ℝ} (hh : 0 < h) (hn : Even n)
    (ν : ℝ) (w : I → ℝ) :
    IsUnit (navierStokesSystemMatrix (dirichletIntervalOseen h ν w)
      (dirichletIntervalDivergence n h) 0) := by
  have hg := mulVec_injective_iff_isUnit.mpr (dirichletIntervalGradient_isUnit_of_even hh hn)
  have hb : IsUnit (dirichletIntervalDivergence n h) := by
    rw [dirichletIntervalDivergence_eq_neg]
    exact (dirichletIntervalGradient_isUnit_of_even hh hn).neg
  rw [isUnit_iff_mulVec_sumElim]
  intro u q he
  rw [navierStokesSystemMatrix, neg_zero, fromBlocks_mulVec_sumElim_eq_zero_iff,
    dirichletIntervalDivergence, transpose_transpose, Matrix.zero_mulVec, add_zero] at he
  have hu : u = 0 := (mulVec_injective_iff_isUnit.mpr hb)
    (by simpa [dirichletIntervalDivergence] using he.2)
  exact ⟨hu, hg (by simpa [hu] using he.1)⟩

/-- At any nonzero fixed viscosity, the unit-interval example has no
uniform upper bound after $h^2$ scaling. Even interior node counts
give the unbounded family, so the saddle matrices can be invertible. -/
theorem dirichletDistributiveUpper_unit_zero_wind_unbounded {ν : ℝ} (hν : ν ≠ 0) (C : ℝ) :
    ∃ n : ℕ, 1 < n ∧ Even n ∧
      C < ‖(gridStep 0 1 n ^ 2) •
        dirichletDistributiveUpper (n := n) (gridStep 0 1 n) ν (fun _ => 0)‖ := by
  have hν' : 0 < |ν| := abs_pos.mpr hν
  obtain ⟨m, hm⟩ := exists_nat_gt (C / |ν|)
  let n := 2 * (m + 1)
  have hn : 1 < n := by dsimp [n]; omega
  refine ⟨n, hn, ⟨m + 1, by dsimp [n]; omega⟩, ?_⟩
  rw [dirichletDistributiveUpper_unit_const_norm hn]
  have hc : C < (m : ℝ) * |ν| := (div_lt_iff₀ hν').mp hm
  dsimp [n]
  push_cast
  nlinarith

end

end ElmanSilvesterWathen.Chapter09
