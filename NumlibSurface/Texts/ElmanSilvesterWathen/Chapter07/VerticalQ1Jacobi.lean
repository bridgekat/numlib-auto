/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Special.ComplexTridiagonalToeplitz
import Mathlib.LinearAlgebra.Matrix.Kronecker
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section05

/-!
# Elman, Silvester and Wathen, Chapter 7: The vertical Galerkin line-Jacobi spectrum

This module accompanies Chapter 7 of [elman2014finite]. The positive real root on the nonnegative
real axis, and the positive imaginary root on the negative real axis.
-/

open Matrix
open scoped Matrix Real Kronecker

namespace ElmanSilvesterWathen.Chapter07

noncomputable section

local notation "Grid[" n "]" => Fin n × Fin n
local notation "Line[" n "]" => Matrix (Fin n) (Fin n) ℂ
local notation "Mat[" n "]" => Matrix (Grid[n]) (Grid[n]) ℂ

/-- The positive real root on the nonnegative real axis, and the
positive imaginary root on the negative real axis. -/
def realComplexSquareRoot (x : ℝ) : ℂ :=
  if 0 ≤ x then (Real.sqrt x : ℂ) else Complex.I * (Real.sqrt (-x) : ℂ)

/-- The complex square root of a nonnegative real number squares to that real number. -/
theorem realComplexSquareRoot_sq (x : ℝ) : realComplexSquareRoot x ^ 2 = (x : ℂ) := by
  unfold realComplexSquareRoot
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt h]
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (neg_nonneg.mpr (le_of_not_ge h))]
    push_cast
    ring

/-- A nine-point stencil with symmetric tridiagonal blocks along each
vertical line. The line rows have independent center and neighbor coefficients. -/
structure VerticalLineStencil where
  diagonalNeighbor : ℝ
  diagonalCenter : ℝ
  lowerNeighbor : ℝ
  lowerCenter : ℝ
  upperNeighbor : ℝ
  upperCenter : ℝ

private def lowerShift (n : ℕ) : Line[n] :=
  Matrix.of fun i j => if (j : ℕ) + 1 = i then 1 else 0

private def upperShift (n : ℕ) : Line[n] :=
  Matrix.of fun i j => if (i : ℕ) + 1 = j then 1 else 0

/-- Main line blocks, with line number first and node on the line second. -/
def VerticalLineStencil.diagonal (a : VerticalLineStencil) (n : ℕ) : Mat[n] :=
  (1 : Line[n]) ⊗ₖ complexify
    (symmTridiagonalToeplitz n a.diagonalNeighbor a.diagonalCenter)

/-- Negative of the off-line blocks. -/
def VerticalLineStencil.remainder (a : VerticalLineStencil) (n : ℕ) : Mat[n] :=
  lowerShift n ⊗ₖ complexify (symmTridiagonalToeplitz n a.lowerNeighbor a.lowerCenter) +
  upperShift n ⊗ₖ complexify (symmTridiagonalToeplitz n a.upperNeighbor a.upperCenter)

/-- The entries of the constant stencil in physical line coordinates. -/
theorem VerticalLineStencil.matrix_apply (a : VerticalLineStencil) {n : ℕ} (i j : Grid[n]) :
    (a.diagonal n - a.remainder n) i j =
      (if i.1 = j.1 then 1 else 0) *
        (symmTridiagonalToeplitz n a.diagonalNeighbor a.diagonalCenter i.2 j.2 : ℂ) -
      ((if j.1.val + 1 = i.1.val then 1 else 0) *
        (symmTridiagonalToeplitz n a.lowerNeighbor a.lowerCenter i.2 j.2 : ℂ) +
      (if i.1.val + 1 = j.1.val then 1 else 0) *
        (symmTridiagonalToeplitz n a.upperNeighbor a.upperCenter i.2 j.2 : ℂ)) := rfl

private def verticalGalerkinLineStencil (p : ℝ) : VerticalLineStencil :=
  ⟨-1, 8, 1 + p / 2, 1 + 2 * p, 1 - p / 2, 1 - 2 * p⟩

/-- The main line block of the scaled Q1 stencil in (7.20). -/
def verticalQ1JacobiD (n : ℕ) : Mat[n] :=
  (verticalGalerkinLineStencil 0).diagonal n

/-- The negative of the off-line part of (7.20). -/
def verticalQ1JacobiR (n : ℕ) (p : ℝ) : Mat[n] :=
  (verticalGalerkinLineStencil p).remainder n

private theorem verticalQ1Jacobi_apply {n : ℕ} (p : ℝ) (i j : Grid[n]) :
    (verticalQ1JacobiD n - verticalQ1JacobiR n p) i j =
      (if i.1 = j.1 then 1 else 0) * (symmTridiagonalToeplitz n (-1) 8 i.2 j.2 : ℂ) -
        ((if j.1.val + 1 = i.1.val then 1 else 0) *
          (symmTridiagonalToeplitz n (1 + p / 2) (1 + 2 * p) i.2 j.2 : ℂ) +
        (if i.1.val + 1 = j.1.val then 1 else 0) *
          (symmTridiagonalToeplitz n (1 - p / 2) (1 - 2 * p) i.2 j.2 : ℂ)) :=
  (verticalGalerkinLineStencil p).matrix_apply i j

/-- The split matrix $D-R$ is the assembled Galerkin molecule (7.20)
scaled by $3/ε$, with the vertical Péclet number $h/(2ε)$.
The offsets are in increasing coordinate order, with index one centered. -/
theorem verticalQ1Jacobi_matrix_apply {n : ℕ} {h ε : ℝ} (hh : h ≠ 0) (hε : ε ≠ 0)
    (i j : Grid[n]) (x y : Fin 3)
    (hx : (j.2.val : ℤ) = i.2.val + x.val - 1)
    (hy : (j.1.val : ℤ) = i.1.val + y.val - 1) :
    (verticalQ1JacobiD n - verticalQ1JacobiR n (h / (2 * ε))) i j =
      ((3 / ε * Chapter06.convectionDiffusionMolecule h ε 0 1 0 x y : ℝ) : ℂ) := by
  have hy0 : j.1.val + 1 = i.1.val ↔ y.val = 0 := by omega
  have hy1 : i.1 = j.1 ↔ y.val = 1 := by rw [Fin.ext_iff]; omega
  have hy2 : i.1.val + 1 = j.1.val ↔ y.val = 2 := by omega
  have hx1 : i.2.val = j.2.val ↔ x.val = 1 := by omega
  have hx02 : i.2.val + 1 = j.2.val ∨ j.2.val + 1 = i.2.val ↔ x.val ≠ 1 := by omega
  rw [Chapter06.diffusionConvectionTensorStencil hh, verticalQ1Jacobi_apply]
  simp only [symmTridiagonalToeplitz_apply', hy0, hy1, hy2, hx1, hx02]
  fin_cases x <;> fin_cases y <;> norm_num <;>
    field_simp [Complex.ofReal_ne_zero.mpr hε] <;> ring

/-- The finite line matrix has no entries outside the nine-point molecule. -/
theorem VerticalLineStencil.matrix_apply_zero_of_offset (a : VerticalLineStencil) {n : ℕ}
    (i j : Grid[n])
    (h : |(j.2.val : ℤ) - i.2.val| > 1 ∨ |(j.1.val : ℤ) - i.1.val| > 1) :
    (a.diagonal n - a.remainder n) i j = 0 := by
  rw [a.matrix_apply]
  rcases h with hx | hy
  · have hdist : 1 < (j.2.val : ℤ) - i.2.val ∨ 1 < (i.2.val : ℤ) - j.2.val := by
      by_contra! hn
      exact (not_lt_of_ge (abs_le.mpr ⟨by omega, hn.1⟩)) (by assumption)
    have hx1 : i.2.val ≠ j.2.val := by omega
    have hx02 : ¬ (i.2.val + 1 = j.2.val ∨ j.2.val + 1 = i.2.val) := by omega
    simp [symmTridiagonalToeplitz_apply', hx1, hx02]
  · have hdist : 1 < (j.1.val : ℤ) - i.1.val ∨ 1 < (i.1.val : ℤ) - j.1.val := by
      by_contra! hn
      exact (not_lt_of_ge (abs_le.mpr ⟨by omega, hn.1⟩)) (by assumption)
    have hy0 : j.1.val + 1 ≠ i.1.val := by omega
    have hy1 : i.1 ≠ j.1 := by intro he; have := congrArg Fin.val he; omega
    have hy2 : i.1.val + 1 ≠ j.1.val := by omega
    simp [hy0, hy1, hy2]

/-- The finite line matrix has no entries outside the nine-point molecule. -/
theorem verticalQ1Jacobi_matrix_apply_zero_of_offset {n : ℕ} (p : ℝ) (i j : Grid[n])
    (h : |(j.2.val : ℤ) - i.2.val| > 1 ∨ |(j.1.val : ℤ) - i.1.val| > 1) :
    (verticalQ1JacobiD n - verticalQ1JacobiR n p) i j = 0 :=
  (verticalGalerkinLineStencil p).matrix_apply_zero_of_offset i j h

private def lineEigenvalue {n : ℕ} (j : Fin n) : ℝ := 8 - 2 * dirichletModeCosine n j

/-- The line diagonal coefficient after a sine transform. -/
def VerticalLineStencil.diagonalMode (a : VerticalLineStencil) (c : ℝ) : ℝ :=
  a.diagonalCenter + 2 * a.diagonalNeighbor * c

/-- The negative lower coefficient after a sine transform. -/
def VerticalLineStencil.lowerMode (a : VerticalLineStencil) (c : ℝ) : ℝ :=
  a.lowerCenter + 2 * a.lowerNeighbor * c

/-- The negative upper coefficient after a sine transform. -/
def VerticalLineStencil.upperMode (a : VerticalLineStencil) (c : ℝ) : ℝ :=
  a.upperCenter + 2 * a.upperNeighbor * c

private theorem lineEigenvalue_pos {n : ℕ} (j : Fin n) : 0 < lineEigenvalue j := by
  unfold lineEigenvalue
  have h : dirichletModeCosine n j ≤ 1 := Real.cos_le_one _
  linarith

private def lineDstUnit (n : ℕ) : Mat[n]ˣ where
  val := (1 : Line[n]) ⊗ₖ (complexDst1Unit n : Line[n])
  inv := (1 : Line[n]) ⊗ₖ (↑(complexDst1Unit n)⁻¹ : Line[n])
  val_inv := by rw [← mul_kronecker_mul, one_mul, Units.mul_inv, one_kronecker_one]
  inv_val := by rw [← mul_kronecker_mul, one_mul, Units.inv_mul, one_kronecker_one]

private theorem complexify_symmTridiagonalToeplitz_mul_dst (n : ℕ) (a b : ℝ) :
    complexify (symmTridiagonalToeplitz n a b) * complexify (dst1 n) =
      complexify (dst1 n) *
        diagonal (fun j : Fin n => (↑(b + 2 * a * dirichletModeCosine n j) : ℂ)) := by
  rw [← complexify_mul, symmTridiagonalToeplitz_mul_dst1, complexify_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [complexify_apply, h, Matrix.diagonal]

private theorem kronecker_diagonal_eq_blockDiagonal {n : ℕ}
    (L : Line[n]) (g : Fin n → ℂ) :
    L ⊗ₖ diagonal g = blockDiagonal fun j => g j • L := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [kronecker_apply, blockDiagonal_apply']
  by_cases h : j = l <;> simp [h, diagonal, mul_comm]

private theorem VerticalLineStencil.diagonal_mul_lineDst (a : VerticalLineStencil) (n : ℕ) :
    a.diagonal n * (lineDstUnit n : Mat[n]) =
      (lineDstUnit n : Mat[n]) *
        blockDiagonal fun j => (a.diagonalMode (dirichletModeCosine n j) : ℂ) • (1 : Line[n]) := by
  change ((1 : Line[n]) ⊗ₖ complexify
    (symmTridiagonalToeplitz n a.diagonalNeighbor a.diagonalCenter)) *
    ((1 : Line[n]) ⊗ₖ complexify (dst1 n)) =
      ((1 : Line[n]) ⊗ₖ complexify (dst1 n)) * _
  rw [← kronecker_diagonal_eq_blockDiagonal, ← mul_kronecker_mul, ← mul_kronecker_mul,
    complexify_symmTridiagonalToeplitz_mul_dst]
  rfl

private theorem VerticalLineStencil.remainder_mul_lineDst (a : VerticalLineStencil) (n : ℕ) :
    a.remainder n * (lineDstUnit n : Mat[n]) =
      (lineDstUnit n : Mat[n]) * blockDiagonal (fun j =>
        (a.lowerMode (dirichletModeCosine n j) : ℂ) • lowerShift n +
          (a.upperMode (dirichletModeCosine n j) : ℂ) • upperShift n) := by
  change a.remainder n * ((1 : Line[n]) ⊗ₖ complexify (dst1 n)) =
      ((1 : Line[n]) ⊗ₖ complexify (dst1 n)) *
      blockDiagonal ((fun j => (a.lowerMode (dirichletModeCosine n j) : ℂ) • lowerShift n) +
        (fun j => (a.upperMode (dirichletModeCosine n j) : ℂ) • upperShift n))
  rw [VerticalLineStencil.remainder, blockDiagonal_add, ← kronecker_diagonal_eq_blockDiagonal,
    ← kronecker_diagonal_eq_blockDiagonal, add_mul, mul_add]
  simp only [← mul_kronecker_mul, mul_one, one_mul, complexify_symmTridiagonalToeplitz_mul_dst,
    VerticalLineStencil.lowerMode, VerticalLineStencil.upperMode]

private theorem mem_spectrum_blockDiagonal_complex {n : ℕ} (A : Fin n → Line[n]) (z : ℂ) :
    z ∈ spectrum ℂ (blockDiagonal A) ↔ ∃ j, z ∈ spectrum ℂ (A j) := by
  let F := fun j => algebraMap ℂ Line[n] z - A j
  have h : algebraMap ℂ Mat[n] z - blockDiagonal A = blockDiagonal F := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.sub_apply, blockDiagonal_apply', F, algebraMap_matrix_apply, Prod.mk.injEq]
    by_cases he : j = l <;> by_cases h' : i = k <;> simp [he, h']
  simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  rw [h, det_blockDiagonal, Finset.prod_eq_zero_iff]
  simp [F]

/-- The real radicand in the vertical line Jacobi eigenvalues (7.21). -/
def verticalJacobiRadicand (p c : ℝ) : ℝ :=
  (1 - 4 * p ^ 2) + 4 * (1 - p ^ 2) * c + (4 - p ^ 2) * c ^ 2

/-- Block Jacobi's characteristic eigenvalue from (7.21). The first
index is the sine mode along each line and the second is the mode
of the off-line tridiagonal block. -/
def verticalQ1JacobiEigenvalue {n : ℕ} (p : ℝ) (j m : Fin n) : ℂ :=
  2 * realComplexSquareRoot (verticalJacobiRadicand p (dirichletModeCosine n j)) *
    (dirichletModeCosine n m : ℂ) /
      (lineEigenvalue j : ℂ)

/-- The characteristic eigenvalue of a constant line stencil at two sine modes. -/
def VerticalLineStencil.eigenvalue {n : ℕ} (a : VerticalLineStencil) (j m : Fin n) : ℂ :=
  let c := dirichletModeCosine n j
  2 * realComplexSquareRoot (a.lowerMode c * a.upperMode c) *
    (dirichletModeCosine n m : ℂ) / (a.diagonalMode c : ℂ)

set_option maxHeartbeats 5500000 in
-- The two coordinate directions are kept separate in the block and Kronecker calculations.
/-- The sine transform along each line reduces the Jacobi splitting
to constant tridiagonal matrices, including a vanishing off-line coefficient. -/
theorem VerticalLineStencil.mem_spectrum (a : VerticalLineStencil) (n : ℕ)
    (hd : ∀ j : Fin n, a.diagonalMode (dirichletModeCosine n j) ≠ 0) (z : ℂ) :
    z ∈ spectrum ℂ ((a.diagonal n)⁻¹ * a.remainder n) ↔
      ∃ j m : Fin n, z = a.eigenvalue j m := by
  let S := lineDstUnit n
  let D := a.diagonal n
  let R := a.remainder n
  let lineDiag := fun j : Fin n => (a.diagonalMode (dirichletModeCosine n j) : ℂ)
  let low := fun j : Fin n => a.lowerMode (dirichletModeCosine n j)
  let up := fun j : Fin n => a.upperMode (dirichletModeCosine n j)
  let Dhat := blockDiagonal fun j => lineDiag j • (1 : Line[n])
  let DhatInv := blockDiagonal fun j => (lineDiag j)⁻¹ • (1 : Line[n])
  let T (j : Fin n) := tridiagonalOfNat (fun _ => 0)
    (fun _ => (low j : ℂ) / lineDiag j) (fun _ => (up j : ℂ) / lineDiag j) n
  let Rhat : Mat[n] := blockDiagonal (fun j =>
    (low j : ℂ) • lowerShift n + (up j : ℂ) • upperShift n)
  have hLineDiag (j : Fin n) : lineDiag j ≠ 0 := Complex.ofReal_ne_zero.mpr (hd j)
  have h1 : Dhat * DhatInv = 1 := by
    rw [show Dhat * DhatInv = blockDiagonal (fun j => (lineDiag j • (1 : Line[n])) *
      ((lineDiag j)⁻¹ • (1 : Line[n]))) from (blockDiagonal_mul _ _).symm]
    conv_rhs => rw [← blockDiagonal_one]
    congr 1
    funext j
    change (lineDiag j • (1 : Line[n])) * ((lineDiag j)⁻¹ • (1 : Line[n])) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
      mul_inv_cancel₀ (hLineDiag j), one_smul]
  have hD : D * (S : Mat[n]) = (S : Mat[n]) * Dhat := a.diagonal_mul_lineDst n
  have hR : R * (S : Mat[n]) = (S : Mat[n]) * Rhat := a.remainder_mul_lineDst n
  have hDRight : D * ((S : Mat[n]) * DhatInv * (↑S⁻¹ : Mat[n])) = 1 := by
    rw [← mul_assoc, ← mul_assoc, hD, mul_assoc (S : Mat[n]) Dhat, h1, mul_one, Units.mul_inv]
  have hdet : IsUnit D.det := by
    have h := congrArg Matrix.det hDRight
    rw [det_mul, det_one] at h
    exact IsUnit.of_mul_eq_one _ h
  have hDT : Dhat * blockDiagonal T = Rhat := by
    rw [show Dhat * blockDiagonal T = blockDiagonal (fun j => (lineDiag j • (1 : Line[n])) * T j)
      from (blockDiagonal_mul _ _).symm]
    congr 1
    funext j
    rw [smul_mul_assoc, one_mul]
    ext i k
    simp only [T, tridiagonalOfNat, of_apply, Matrix.smul_apply, smul_eq_mul, lowerShift,
      upperShift,
      Matrix.add_apply]
    by_cases he : (i : ℕ) = k
    · have hl : (k : ℕ) + 1 ≠ i := by omega
      have hu : (i : ℕ) + 1 ≠ k := by omega
      simp [he]
    · by_cases hl : (k : ℕ) + 1 = i
      · have hu : (i : ℕ) + 1 ≠ k := by omega
        simp only [he, hl, hu, ite_true, ite_false, mul_zero, mul_one, add_zero]
        field_simp [hLineDiag j]
      · by_cases hu : (i : ℕ) + 1 = k
        · simp only [he, hl, hu, ite_true, ite_false, mul_zero, mul_one, zero_add]
          field_simp [hLineDiag j]
        · simp [he, hl, hu]
  have hrow : (D⁻¹ * R) * (S : Mat[n]) = (S : Mat[n]) * blockDiagonal T := by
    calc
      _ = D⁻¹ * ((S : Mat[n]) * (Dhat * blockDiagonal T)) := by
        rw [mul_assoc, hR, hDT]
      _ = D⁻¹ * ((D * (S : Mat[n])) * blockDiagonal T) := by
        rw [← mul_assoc (S : Mat[n]) Dhat, hD]
      _ = _ := by
        rw [← mul_assoc D⁻¹ (D * (S : Mat[n])), ← mul_assoc D⁻¹ D,
          nonsing_inv_mul _ hdet, one_mul]
  have hsimilar : (S : Mat[n]) * blockDiagonal T * (↑S⁻¹ : Mat[n]) = D⁻¹ * R := by
    rw [← hrow, mul_assoc, Units.mul_inv, mul_one]
  change z ∈ spectrum ℂ (D⁻¹ * R) ↔ _
  rw [← hsimilar, spectrum.units_conjugate, mem_spectrum_blockDiagonal_complex]
  apply exists_congr
  intro j
  let l := (low j : ℂ) / lineDiag j
  let c := (up j : ℂ) / lineDiag j
  let q := low j * up j
  let s := realComplexSquareRoot q / lineDiag j
  have hroot : s ^ 2 = l * c := by
    dsimp only [s, l, c, q]
    rw [div_pow, realComplexSquareRoot_sq, Complex.ofReal_mul]
    ring
  change z ∈ spectrum ℂ (tridiagonalOfNat (fun _ => 0) (fun _ => l) (fun _ => c) n) ↔ _
  rw [spectrum_tridiagonalOfNat_const_complex _ _ _ _ _ hroot]
  simp only [Set.mem_range, zero_add]
  apply exists_congr
  intro m
  rw [eq_comm]
  rw [show 2 * s * (dirichletModeCosine n m : ℂ) = a.eigenvalue j m by
    dsimp only [VerticalLineStencil.eigenvalue, s, q, lineDiag, low, up]
    ring]

/-- **Equation (7.21)** of [elman2014finite]. The scaled Galerkin
stencil (7.20) has the displayed exact complex block Jacobi spectrum. -/
theorem verticalQ1JacobiEigenvalues (n : ℕ) (p : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ ((verticalQ1JacobiD n)⁻¹ * verticalQ1JacobiR n p) ↔
      ∃ j m : Fin n, z = verticalQ1JacobiEigenvalue p j m := by
  let A := verticalGalerkinLineStencil p
  have hDiag (j : Fin n) : A.diagonalMode (dirichletModeCosine n j) = lineEigenvalue j := by
    dsimp only [A, verticalGalerkinLineStencil, VerticalLineStencil.diagonalMode, lineEigenvalue]
    ring
  have hProd (j : Fin n) :
      A.lowerMode (dirichletModeCosine n j) * A.upperMode (dirichletModeCosine n j) =
        verticalJacobiRadicand p (dirichletModeCosine n j) := by
    dsimp only [A, verticalGalerkinLineStencil, VerticalLineStencil.lowerMode,
      VerticalLineStencil.upperMode, verticalJacobiRadicand]
    ring
  change z ∈ spectrum ℂ ((A.diagonal n)⁻¹ * A.remainder n) ↔ _
  rw [A.mem_spectrum n (fun j => by rw [hDiag]; exact (lineEigenvalue_pos j).ne') z]
  refine exists_congr fun j => exists_congr fun m => ?_
  rw [VerticalLineStencil.eigenvalue]
  dsimp only
  rw [hDiag, hProd]
  rfl

end
end ElmanSilvesterWathen.Chapter07
