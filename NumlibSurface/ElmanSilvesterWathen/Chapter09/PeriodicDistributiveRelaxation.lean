/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section04
import Numlib.FiniteDifference.Stencil
import Numlib.Analysis.Matrix.OperatorNorm
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The distributive commutator on a common periodic Cartesian grid

The pressure and both velocity components use the same collocated grid.
Periodic translations supply the central first differences and the usual
five-point negative Laplacian. Both pressure and velocity use the
advective form of the discretized wind. At constant viscosity the
diffusive part cancels exactly.

## Deviations from the source

* **Equation (9.79)** of [elman2014finite]. The estimates use the maximum
  norm and the $h^2$-scaled transformed matrix. The Lipschitz condition
  includes the periodic seam. Other boundary closures need their own
  commutator calculation. The estimate concerns the matrix blocks and
  makes no assumption about invertibility or discrete pressure stability.
-/

open Matrix
open scoped Matrix.Norms.Operator NNReal

namespace ElmanSilvesterWathen.Chapter09

noncomputable section

/-- A square periodic Cartesian grid has two cyclic coordinates. -/
abbrev PeriodicCartesianGrid (N : ℕ) := ZMod N × ZMod N

variable {N : ℕ} [NeZero N]

local notation "X" => PeriodicCartesianGrid N
local notation "V" => (PeriodicCartesianGrid N × Fin 2)
local notation "Mat" => Matrix X X ℝ

/-- Positive unit step along an axis of the grid, with cyclic addition. -/
def periodicCartesianAxis (i : Fin 2) : X :=
  if i = 0 then (1, 0) else (0, 1)

/-- The row action of the permutation translates the grid argument forward. -/
def periodicCartesianShift (s : X) : Mat :=
  (Equiv.addRight s).permMatrix ℝ

/-- A wrapped translation evaluates the same grid function at the translated point. -/
@[simp] theorem periodicCartesianShift_mulVec (s : X) (q : X → ℝ) (x : X) :
    (periodicCartesianShift s *ᵥ q) x = q (x + s) := by
  rw [periodicCartesianShift, permMatrix_mulVec]
  rfl

omit [NeZero N] in
private theorem shift_entry (s x y : X) :
    periodicCartesianShift s x y = if x + s = y then 1 else 0 := by
  simp [periodicCartesianShift, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

private theorem shift_mul (s t : X) :
    periodicCartesianShift s * periodicCartesianShift t = periodicCartesianShift (s + t) := by
  apply Matrix.mulVec_injective
  funext q x
  rw [← mulVec_mulVec, periodicCartesianShift_mulVec, periodicCartesianShift_mulVec,
    periodicCartesianShift_mulVec, add_assoc]

private theorem shift_commute (s t : X) :
    Commute (periodicCartesianShift s) (periodicCartesianShift t) := by
  rw [Commute, SemiconjBy, shift_mul, shift_mul, add_comm s t]

private theorem shift_norm (s : X) : ‖periodicCartesianShift s‖ ≤ 1 := by
  apply linfty_opNorm_le_of_forall_sum_le (by norm_num)
  intro x
  have hf (y : X) : |periodicCartesianShift s x y| =
      if y = x + s then (1 : ℝ) else 0 := by
    by_cases hy : y = x + s
    · rw [shift_entry, ite_eq_left hy.symm, abs_one, ite_eq_left hy]
    · rw [shift_entry, ite_eq_right (Ne.symm hy), abs_zero, ite_eq_right hy]
  simp [hf]

private theorem shift_mul_diagonal (s : X) (f : X → ℝ) :
    periodicCartesianShift s * diagonal f =
      diagonal (fun x => f (x + s)) * periodicCartesianShift s := by
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, shift_entry]
  split <;> simp_all

/-- Centered first difference in a Cartesian direction. -/
def periodicCartesianDifference (h : ℝ) (i : Fin 2) : Mat :=
  let s : X := periodicCartesianAxis i
  (2 * h)⁻¹ • (periodicCartesianShift s - periodicCartesianShift (-s))

/-- The negative five-point Laplacian uses periodic neighbors on both axes. -/
def periodicCartesianLaplacian (h : ℝ) : Mat :=
  ∑ i : Fin 2, let s : X := periodicCartesianAxis i
    (h ^ 2)⁻¹ • ((2 : ℝ) • 1 - periodicCartesianShift s - periodicCartesianShift (-s))

/-- The first difference is the existing three-point stencil applied
to the integer sequence along the periodic grid line. -/
theorem periodicCartesianDifference_stencil (h : ℝ) (i : Fin 2) (q : X → ℝ) (x : X) :
    (periodicCartesianDifference h i *ᵥ q) x =
      (FiniteDifference.Stencil.threePoint (-(2 * h)⁻¹) 0 (2 * h)⁻¹).apply
        (fun k : ℤ => q (x + k • (periodicCartesianAxis i : X))) 0 := by
  simp only [periodicCartesianDifference, smul_mulVec, sub_mulVec, Pi.smul_apply, Pi.sub_apply,
    periodicCartesianShift_mulVec, FiniteDifference.Stencil.threePoint_apply, zero_sub,
    neg_one_zsmul, zero_add, one_zsmul, add_zero, zero_smul, smul_eq_mul, zero_mul]
  rw [mul_sub, neg_mul, sub_eq_add_neg, add_comm]

private theorem shift_commute_difference (h : ℝ) (s : X) (i : Fin 2) :
    Commute (periodicCartesianShift s) (periodicCartesianDifference h i) :=
  ((shift_commute s _).sub_right (shift_commute s _)).smul_right _

private theorem difference_commute (h : ℝ) (i j : Fin 2) :
    Commute (periodicCartesianDifference (N := N) h i) (periodicCartesianDifference h j) :=
  ((shift_commute_difference h _ j).sub_left (shift_commute_difference h _ j)).smul_left _

private theorem laplacian_commute (h : ℝ) (i : Fin 2) :
    Commute (periodicCartesianLaplacian (N := N) h) (periodicCartesianDifference h i) := by
  unfold periodicCartesianLaplacian
  apply Commute.sum_left
  intro j _
  exact ((((Commute.one_left _).smul_left (2 : ℝ)).sub_left
    (shift_commute_difference h _ i)).sub_left (shift_commute_difference h _ i)).smul_left _

/-- The common-grid scalar Oseen operator uses the advective wind form. -/
def periodicCartesianOseen (h ν : ℝ) (w : Fin 2 → X → ℝ) : Mat :=
  ν • periodicCartesianLaplacian h +
    ∑ j : Fin 2, diagonal (w j) * periodicCartesianDifference h j

/-- The centered gradient on the common pressure and velocity grid. -/
def periodicCartesianGradient (h : ℝ) : Matrix V X ℝ :=
  fun a y => periodicCartesianDifference h a.2 a.1 y

/-- Identical scalar convection-diffusion operators act on the two velocity components. -/
def periodicCartesianMomentum (h ν : ℝ) (w : Fin 2 → X → ℝ) : Matrix V V ℝ :=
  blockDiagonal (fun _ : Fin 2 => periodicCartesianOseen h ν w)

/-- The signed divergence is the transpose of the chosen discrete gradient. -/
def periodicCartesianDivergence (h : ℝ) : Matrix X V ℝ :=
  (periodicCartesianGradient h)ᵀ

/-- The upper-right matrix block of the actual product in (9.79). -/
def periodicDistributiveUpper (h ν : ℝ) (w : Fin 2 → X → ℝ) : Matrix V X ℝ :=
  (navierStokesSystemMatrix (periodicCartesianMomentum h ν w) (periodicCartesianDivergence h) 0 *
    distributiveRelaxationTransform (periodicCartesianDivergence h)
      (periodicCartesianOseen h ν w)).toBlocks₁₂

/-- The upper-right block is the momentum–gradient commutator in (9.79). -/
theorem periodicDistributiveUpper_eq (h ν : ℝ) (w : Fin 2 → X → ℝ) :
    periodicDistributiveUpper h ν w =
      periodicCartesianMomentum h ν w * periodicCartesianGradient h -
        periodicCartesianGradient h * periodicCartesianOseen h ν w := by
  unfold periodicDistributiveUpper
  rw [distributiveRelaxationTransform_mul, periodicCartesianDivergence, transpose_transpose]
  rfl

private theorem component_commutator (h ν : ℝ) (w : Fin 2 → X → ℝ) (i : Fin 2) :
    periodicCartesianOseen h ν w * periodicCartesianDifference h i -
      periodicCartesianDifference h i * periodicCartesianOseen h ν w =
      ∑ j : Fin 2,
        (diagonal (w j) * periodicCartesianDifference h i -
          periodicCartesianDifference h i * diagonal (w j)) * periodicCartesianDifference h j := by
  simp only [periodicCartesianOseen, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, (laplacian_commute h i).eq,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.sub_mul, Matrix.mul_assoc (diagonal (w j)), (difference_commute h j i).eq,
    ← Matrix.mul_assoc (diagonal (w j)), Matrix.mul_assoc (periodicCartesianDifference h i)]

/-- The upper-right block consists exactly of the two scalar coefficient
commutators applied to the centered pressure differences. -/
theorem periodicDistributiveUpper_component (h ν : ℝ) (w : Fin 2 → X → ℝ)
    (i : Fin 2) (x y : X) :
    periodicDistributiveUpper h ν w (x, i) y =
      (∑ j : Fin 2,
        (diagonal (w j) * periodicCartesianDifference h i -
          periodicCartesianDifference h i * diagonal (w j)) *
          periodicCartesianDifference h j : Mat) x y :=
  calc
    _ = (periodicCartesianOseen h ν w * periodicCartesianDifference h i -
        periodicCartesianDifference h i * periodicCartesianOseen h ν w : Mat) x y := by
      rw [periodicDistributiveUpper_eq]
      simp [periodicCartesianMomentum, periodicCartesianGradient, blockDiagonal_apply,
        Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type_right, ite_mul]
    _ = _ := congrFun (congrFun (component_commutator h ν w i) x) y

private theorem coefficient_commutator_eq (h : ℝ) (s : X) (f : X → ℝ) :
    diagonal f * ((2 * h)⁻¹ • (periodicCartesianShift s - periodicCartesianShift (-s))) -
      ((2 * h)⁻¹ • (periodicCartesianShift s - periodicCartesianShift (-s))) * diagonal f =
      (2 * h)⁻¹ •
        (diagonal (fun x => f x - f (x + s)) * periodicCartesianShift s -
          diagonal (fun x => f x - f (x + -s)) * periodicCartesianShift (-s)) := by
  have hdiag (t : X) : diagonal (fun x => f x - f (x + t)) =
      diagonal f - diagonal (fun x => f (x + t)) := by
    rw [diagonal_sub]
  simp only [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    shift_mul_diagonal, ← smul_sub]
  congr 1
  abel

/-- For the periodic closure, every positive nearest-neighbor increment
is bounded by the same Lipschitz constant times the physical step.
This includes the two seams of the square. -/
def PeriodicCartesianWindLipschitz (h L : ℝ) (w : Fin 2 → X → ℝ) : Prop :=
  ∀ i j (x : X), |w j (x + periodicCartesianAxis i) - w j x| ≤ L * h

private theorem difference_norm {h : ℝ} (hh : 0 < h) (i : Fin 2) :
    ‖periodicCartesianDifference (N := N) h i‖ ≤ h⁻¹ := by
  let s : X := periodicCartesianAxis i
  have hr : 0 ≤ (2 * h)⁻¹ := by positivity
  change ‖(2 * h)⁻¹ • (periodicCartesianShift s - periodicCartesianShift (-s))‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hr]
  calc
    _ ≤ (2 * h)⁻¹ * (‖periodicCartesianShift s‖ + ‖periodicCartesianShift (-s)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr
    _ ≤ (2 * h)⁻¹ * (1 + 1) := mul_le_mul_of_nonneg_left
      (add_le_add (shift_norm s) (shift_norm (-s))) hr
    _ = _ := by field_simp; norm_num

private theorem norm_diag_le {f : X → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ x, |f x| ≤ R) : ‖diagonal f‖ ≤ R := by
  rw [linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hR).mpr fun x => by
    rw [Real.norm_eq_abs]
    exact hf x

private theorem coefficient_commutator_norm {h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (w : Fin 2 → X → ℝ) (hw : PeriodicCartesianWindLipschitz h L w) (i j : Fin 2) :
    ‖diagonal (w j) * periodicCartesianDifference h i -
      periodicCartesianDifference h i * diagonal (w j)‖ ≤ L := by
  let s : X := periodicCartesianAxis i
  let C (t : X) := diagonal (fun x => w j x - w j (x + t)) * periodicCartesianShift t
  have hc (t : X) (ht : ∀ x, |w j x - w j (x + t)| ≤ L * h) : ‖C t‖ ≤ L * h := by
    calc
      _ ≤ ‖diagonal (fun x => w j x - w j (x + t))‖ * ‖periodicCartesianShift t‖ :=
        linfty_opNorm_mul _ _
      _ ≤ (L * h) * 1 := mul_le_mul (norm_diag_le (mul_nonneg hL hh.le) ht) (shift_norm t)
        (norm_nonneg _) (mul_nonneg hL hh.le)
      _ = _ := mul_one _
  have hp : ‖C s‖ ≤ L * h := hc s fun x => by
    rw [abs_sub_comm]
    exact hw i j x
  have hm : ‖C (-s)‖ ≤ L * h := hc (-s) fun x => by
    have hx := hw i j (x + -s)
    change |w j (x + -s + s) - w j (x + -s)| ≤ L * h at hx
    simpa only [add_assoc, neg_add_cancel, add_zero] using hx
  have hr : 0 ≤ (2 * h)⁻¹ := by positivity
  change ‖diagonal (w j) * ((2 * h)⁻¹ • _) - ((2 * h)⁻¹ • _) * diagonal (w j)‖ ≤ L
  rw [coefficient_commutator_eq, norm_smul, Real.norm_of_nonneg hr]
  change (2 * h)⁻¹ * ‖C s - C (-s)‖ ≤ L
  calc
    _ ≤ (2 * h)⁻¹ * (‖C s‖ + ‖C (-s)‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr
    _ ≤ (2 * h)⁻¹ * (L * h + L * h) := mul_le_mul_of_nonneg_left (add_le_add hp hm) hr
    _ = _ := by field_simp; ring

/-- A constant sampled wind gives exact cancellation of the upper-right
block, for every constant viscosity. -/
theorem periodicDistributiveUpper_eq_zero_of_const (h ν : ℝ) (c : Fin 2 → ℝ) :
    periodicDistributiveUpper (N := N) h ν (fun j _ => c j) = 0 := by
  ext ⟨x, i⟩ y
  rw [periodicDistributiveUpper_component]
  have he (j : Fin 2) :
      diagonal (fun _ : X => c j) * periodicCartesianDifference h i -
        periodicCartesianDifference h i * diagonal (fun _ : X => c j) = 0 := by
    unfold periodicCartesianDifference
    rw [coefficient_commutator_eq]
    simp
  simp [he]

/-- In the unscaled maximum norm, the coefficient variations multiply a
single pressure difference. The bound is uniform in the viscosity. -/
theorem periodicDistributiveUpper_norm_le {h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (ν : ℝ) (w : Fin 2 → X → ℝ) (hw : PeriodicCartesianWindLipschitz h L w) :
    ‖periodicDistributiveUpper h ν w‖ ≤ 2 * L / h := by
  apply linfty_opNorm_le_of_forall_sum_le (by positivity)
  rintro ⟨x, i⟩
  let C (j : Fin 2) : Mat :=
    (diagonal (w j) * periodicCartesianDifference h i -
      periodicCartesianDifference h i * diagonal (w j)) * periodicCartesianDifference h j
  have he (y : X) : periodicDistributiveUpper h ν w (x, i) y = (∑ j, C j) x y :=
    periodicDistributiveUpper_component h ν w i x y
  simp only [he]
  calc
    _ ≤ ‖∑ j, C j‖ := sum_abs_apply_le_linfty_opNorm _ _
    _ ≤ ∑ j, ‖C j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 2, L * h⁻¹ := by
      refine Finset.sum_le_sum fun j _ => (linfty_opNorm_mul _ _).trans ?_
      exact mul_le_mul (coefficient_commutator_norm hh hL w hw i j) (difference_norm hh j)
        (norm_nonneg _) hL
    _ = _ := by rw [Fin.sum_univ_two, div_eq_mul_inv]; ring

/-- **Equation (9.79)** of [elman2014finite]. On a common periodic
Cartesian grid the upper-right block of the $h^2$-scaled distributive
product is bounded by $2 L h$ in the induced maximum norm. -/
theorem distributiveRelaxation_small_commutator {h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (ν : ℝ) (w : Fin 2 → X → ℝ) (hw : PeriodicCartesianWindLipschitz h L w) :
    ‖h ^ 2 • periodicDistributiveUpper h ν w‖ ≤ 2 * L * h := by
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg h)]
  calc
    _ ≤ h ^ 2 * (2 * L / h) :=
      mul_le_mul_of_nonneg_left (periodicDistributiveUpper_norm_le hh hL ν w hw) (sq_nonneg h)
    _ = _ := by field_simp


omit [NeZero N] in
private theorem shift_transpose (s : X) :
    (periodicCartesianShift s)ᵀ = periodicCartesianShift (-s) := by
  ext x y
  rw [transpose_apply, shift_entry, shift_entry]
  have he : y + s = x ↔ x + -s = y := by
    constructor
    · intro hx
      rw [← hx, add_assoc, add_neg_cancel, add_zero]
    · intro hy
      rw [← hy, add_assoc, neg_add_cancel, add_zero]
  simp only [he]

omit [NeZero N] in
private theorem difference_transpose (h : ℝ) (i : Fin 2) :
    (periodicCartesianDifference (N := N) h i)ᵀ = -periodicCartesianDifference h i := by
  simp only [periodicCartesianDifference, transpose_smul, transpose_sub, shift_transpose, neg_neg]
  rw [← neg_sub, smul_neg]

/-- The sign of the divergence in the saddle matrix is minus the sum of
the two centered component derivatives in the common grid coordinates. -/
theorem periodicCartesianDivergence_mulVec (h : ℝ) (v : V → ℝ) (x : X) :
    (periodicCartesianDivergence h *ᵥ v) x =
      -∑ i : Fin 2, (periodicCartesianDifference h i *ᵥ fun y => v (y, i)) x := by
  have he (i : Fin 2) (y : X) :
      periodicCartesianDifference h i y x = -periodicCartesianDifference h i x y := by
    exact congrFun (congrFun (difference_transpose h i) x) y
  simp only [periodicCartesianDivergence, periodicCartesianGradient, Matrix.mulVec, dotProduct,
    transpose_apply, Fintype.sum_prod_type_right, he, neg_mul, Finset.sum_neg_distrib]

/-- The lower-right block of (9.79) is the centered gradient Gram matrix. -/
theorem periodicCartesianPressureGram_eq (h : ℝ) :
    periodicCartesianDivergence (N := N) h * (periodicCartesianDivergence h)ᵀ =
      ∑ i : Fin 2, (periodicCartesianDifference h i)ᵀ * periodicCartesianDifference h i := by
  ext x y
  simp only [periodicCartesianDivergence, transpose_transpose, periodicCartesianGradient,
    transpose_apply, Matrix.mul_apply, Fintype.sum_prod_type_right, Matrix.sum_apply]

/-- The periodic gradient leaves constant pressure in its kernel. -/
theorem periodicCartesianGradient_mulVec_one (h : ℝ) :
    periodicCartesianGradient (N := N) h *ᵥ (1 : X → ℝ) = 0 := by
  funext a
  rcases a with ⟨x, i⟩
  change (periodicCartesianDifference h i *ᵥ (1 : X → ℝ)) x = 0
  simp [periodicCartesianDifference, smul_mulVec, sub_mulVec]

private theorem laplacian_norm {h : ℝ} (hh : 0 < h) :
    ‖periodicCartesianLaplacian (N := N) h‖ ≤ 8 / h ^ 2 := by
  let A (i : Fin 2) : Mat :=
    let s : X := periodicCartesianAxis i
    (h ^ 2)⁻¹ • ((2 : ℝ) • 1 - periodicCartesianShift s - periodicCartesianShift (-s))
  have hr : 0 ≤ (h ^ 2)⁻¹ := by positivity
  have hA (i : Fin 2) : ‖A i‖ ≤ 4 / h ^ 2 := by
    let s : X := periodicCartesianAxis i
    have h1 : ‖(2 : ℝ) • (1 : Mat)‖ ≤ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_one, mul_one]
    have hnorm :
        ‖(2 : ℝ) • (1 : Mat) - periodicCartesianShift s - periodicCartesianShift (-s)‖ ≤ 4 :=
      (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 (shift_norm s)))
        (shift_norm (-s))) |>.trans (by norm_num)
    change ‖(h ^ 2)⁻¹ • _‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hr, div_eq_mul_inv, mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left hnorm hr
  change ‖∑ i, A i‖ ≤ _
  calc
    _ ≤ ∑ i, ‖A i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 2, (4 : ℝ) / h ^ 2 := Finset.sum_le_sum fun i _ => hA i
    _ = _ := by rw [Fin.sum_univ_two]; ring

/-- Bounded physical wind gives the expected scale for the scalar
and component convection-diffusion stencil. -/
theorem periodicCartesianOseen_scaled_norm_le {h W : ℝ} (hh : 0 < h) (hW : 0 ≤ W)
    (ν : ℝ) (w : Fin 2 → X → ℝ) (hw : ∀ j x, |w j x| ≤ W) :
    ‖h ^ 2 • periodicCartesianOseen h ν w‖ ≤ 8 * |ν| + 2 * W * h := by
  have hc (j : Fin 2) : ‖diagonal (w j) * periodicCartesianDifference h j‖ ≤ W * h⁻¹ :=
    (linfty_opNorm_mul _ _).trans (mul_le_mul (norm_diag_le hW (hw j)) (difference_norm hh j)
      (norm_nonneg _) hW)
  have hsum : ‖∑ j : Fin 2, diagonal (w j) * periodicCartesianDifference h j‖ ≤ 2 * W / h := by
    calc
      _ ≤ ∑ j : Fin 2, ‖diagonal (w j) * periodicCartesianDifference h j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 2, W * h⁻¹ := Finset.sum_le_sum fun j _ => hc j
      _ = _ := by rw [Fin.sum_univ_two, div_eq_mul_inv]; ring
  have hd : ‖ν • periodicCartesianLaplacian (N := N) h‖ ≤ |ν| * (8 / h ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (laplacian_norm hh) (abs_nonneg _)
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg h), periodicCartesianOseen]
  calc
    _ ≤ h ^ 2 * (‖ν • periodicCartesianLaplacian h‖ +
        ‖∑ j : Fin 2, diagonal (w j) * periodicCartesianDifference h j‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg h)
    _ ≤ h ^ 2 * (|ν| * (8 / h ^ 2) + 2 * W / h) :=
      mul_le_mul_of_nonneg_left (add_le_add hd hsum) (sq_nonneg h)
    _ = _ := by field_simp

/-- The two-component velocity block has the same maximum norm bound. -/
theorem periodicCartesianMomentum_scaled_norm_le {h W : ℝ} (hh : 0 < h) (hW : 0 ≤ W)
    (ν : ℝ) (w : Fin 2 → X → ℝ) (hw : ∀ j x, |w j x| ≤ W) :
    ‖h ^ 2 • periodicCartesianMomentum h ν w‖ ≤ 8 * |ν| + 2 * W * h := by
  rw [periodicCartesianMomentum, ← blockDiagonal_smul, linfty_opNorm_blockDiagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ => ?_
  exact periodicCartesianOseen_scaled_norm_le hh hW ν w hw

/-- The other diagonal block of the transformed system is also bounded
under the same $h^2$ scaling. -/
theorem periodicCartesianPressureGram_scaled_norm_le {h : ℝ} (hh : 0 < h) :
    ‖h ^ 2 • (periodicCartesianDivergence (N := N) h * (periodicCartesianDivergence h)ᵀ)‖ ≤ 2 := by
  have hD (i : Fin 2) : ‖(periodicCartesianDifference (N := N) h i)ᵀ *
        periodicCartesianDifference h i‖ ≤ h⁻¹ * h⁻¹ := by
    refine (linfty_opNorm_mul _ _).trans ?_
    rw [difference_transpose, norm_neg]
    exact mul_le_mul (difference_norm hh i) (difference_norm hh i)
      (norm_nonneg _) (inv_nonneg.mpr hh.le)
  rw [periodicCartesianPressureGram_eq, norm_smul, Real.norm_of_nonneg (sq_nonneg h)]
  calc
    _ ≤ h ^ 2 * ∑ i : Fin 2, ‖(periodicCartesianDifference (N := N) h i)ᵀ *
        periodicCartesianDifference h i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg h)
    _ ≤ h ^ 2 * ∑ _i : Fin 2, h⁻¹ * h⁻¹ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hD i) (sq_nonneg h)
    _ = _ := by rw [Fin.sum_univ_two]; field_simp; ring

/-- The entire scaled transformed matrix differs from its block triangular
part by at most the same upper-right estimate in the maximum norm. -/
theorem periodicDistributive_blockTriangular_defect {h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (ν : ℝ) (w : Fin 2 → X → ℝ) (hw : PeriodicCartesianWindLipschitz h L w) :
    let F := periodicCartesianMomentum h ν w
    let B := periodicCartesianDivergence h
    let Fp := periodicCartesianOseen h ν w
    ‖h ^ 2 • (navierStokesSystemMatrix F B 0 * distributiveRelaxationTransform B Fp -
      fromBlocks F 0 B (B * Bᵀ))‖ ≤ 2 * L * h := by
  intro F B Fp
  let E := periodicDistributiveUpper h ν w
  have hE : E = F * Bᵀ - Bᵀ * Fp := by
    rw [show E = periodicDistributiveUpper h ν w from rfl, periodicDistributiveUpper_eq]
    change _ = F * (periodicCartesianGradient h)ᵀᵀ -
      (periodicCartesianGradient h)ᵀᵀ * Fp
    rw [transpose_transpose]
  rw [distributiveRelaxationTransform_mul, ← hE]
  have hblocks : h ^ 2 • (fromBlocks F E B (B * Bᵀ) - fromBlocks F 0 B (B * Bᵀ)) =
      fromBlocks 0 (h ^ 2 • E) 0 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
  rw [hblocks]
  apply linfty_opNorm_le_of_forall_sum_le (by positivity)
  intro i
  rcases i with i | i
  · simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂]
    have hz : ∑ j : V, |(0 : Matrix V V ℝ) i j| = 0 := by simp
    rw [hz, zero_add]
    exact (sum_abs_apply_le_linfty_opNorm _ i).trans
      (distributiveRelaxation_small_commutator hh hL ν w hw)
  · simp [Fintype.sum_sum_type, hL, hh.le, mul_nonneg]

/-- Cell width for a unit periodic square with $N$ nodes along each axis. -/
def periodicCartesianWidth (N : ℕ) : ℝ := (N : ℝ)⁻¹

/-- Sampling a two-coordinate wind at the actual physical grid locations. -/
def periodicCartesianSampleWind (w : Fin 2 → ℝ → ℝ → ℝ) (j : Fin 2) (x : X) : ℝ :=
  w j (periodicCartesianWidth N * x.1.val) (periodicCartesianWidth N * x.2.val)

private theorem unit_periodic_edge {L : ℝ≥0} (hN : 1 < N) (f : ℝ → ℝ)
    (hf : Function.Periodic f 1) (hLip : LipschitzWith L f) (x : ZMod N) :
    |f (periodicCartesianWidth N * (x + 1).val) -
      f (periodicCartesianWidth N * x.val)| ≤ (L : ℝ) * periodicCartesianWidth N := by
  let h := periodicCartesianWidth N
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hh : 0 ≤ h := inv_nonneg.mpr hNpos.le
  have hsv : (x + 1).val = (x.val + 1) % N := by
    rw [ZMod.val_add, ZMod.val_one'' (by omega)]
  have he : f (h * (x + 1).val) = f (h * x.val + h) := by
    rw [hsv]
    by_cases hx : x.val + 1 < N
    · rw [Nat.mod_eq_of_lt hx, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    · have hx' : x.val + 1 = N := by have := ZMod.val_lt x; omega
      have hxR : (x.val : ℝ) + 1 = N := by exact_mod_cast hx'
      have h₁ : h * (x.val : ℝ) + h = 1 := by
        calc
          _ = h * ((x.val : ℝ) + 1) := by ring
          _ = 1 := by
            rw [hxR]
            exact inv_mul_cancel₀ hNpos.ne'
      rw [hx', Nat.mod_self, Nat.cast_zero, mul_zero, h₁, hf.eq]
  change |f (h * (x + 1).val) - f (h * x.val)| ≤ (L : ℝ) * h
  rw [he, ← Real.dist_eq]
  have hdist : dist (h * (x.val : ℝ) + h) (h * x.val) = h := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hh]
  simpa only [hdist] using hLip.dist_le_mul (h * (x.val : ℝ) + h) (h * x.val)

/-- Coordinatewise Lipschitz, one-periodic physical winds satisfy the
wrapped grid-edge condition, including edges crossing the periodic seam. -/
theorem periodicCartesianSampleWind_lipschitz {L : ℝ≥0} (hN : 1 < N)
    (w : Fin 2 → ℝ → ℝ → ℝ)
    (hperx : ∀ j z, Function.Periodic (fun x => w j x z) 1)
    (hpery : ∀ j z, Function.Periodic (w j z) 1)
    (hlipx : ∀ j z, LipschitzWith L (fun x => w j x z))
    (hlipy : ∀ j z, LipschitzWith L (w j z)) :
    PeriodicCartesianWindLipschitz (N := N) (periodicCartesianWidth N) L
      (periodicCartesianSampleWind w) := by
  intro i j x
  let h := periodicCartesianWidth N
  rcases x with ⟨x, y⟩
  fin_cases i
  · simpa [periodicCartesianSampleWind, periodicCartesianAxis] using
      unit_periodic_edge hN (fun z => w j z (h * y.val)) (hperx j _) (hlipx j _) x
  · simpa [periodicCartesianSampleWind, periodicCartesianAxis] using
      unit_periodic_edge hN (w j (h * x.val)) (hpery j _) (hlipy j _) y

/-- On the unit square, sampled genuinely variable periodic winds give
a defect bounded by $2L/N$ after scaling the transformed matrix by $h^2$. -/
theorem periodicDistributiveUpper_sample_norm_le {L : ℝ≥0} (hN : 1 < N)
    (ν : ℝ) (w : Fin 2 → ℝ → ℝ → ℝ)
    (hperx : ∀ j z, Function.Periodic (fun x => w j x z) 1)
    (hpery : ∀ j z, Function.Periodic (w j z) 1)
    (hlipx : ∀ j z, LipschitzWith L (fun x => w j x z))
    (hlipy : ∀ j z, LipschitzWith L (w j z)) :
    let h := periodicCartesianWidth N
    ‖h ^ 2 • periodicDistributiveUpper h ν (periodicCartesianSampleWind (N := N) w)‖ ≤
      2 * (L : ℝ) / N := by
  intro h
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hh : 0 < h := inv_pos.mpr hNpos
  have hw := periodicCartesianSampleWind_lipschitz hN w hperx hpery hlipx hlipy
  rw [div_eq_mul_inv]
  exact distributiveRelaxation_small_commutator hh L.coe_nonneg ν _ hw


end

end ElmanSilvesterWathen.Chapter09
