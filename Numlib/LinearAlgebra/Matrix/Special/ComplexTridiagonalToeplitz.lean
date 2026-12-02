/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Fourier.Transform.SineCosine
import Numlib.LinearAlgebra.Matrix.Complexify
import Numlib.LinearAlgebra.Matrix.Special.Triangular
import Numlib.LinearAlgebra.Matrix.LU

/-!
# Complex spectra of constant tridiagonal matrices
-/

open scoped Matrix Real

namespace Matrix

noncomputable section

/-- A cosine belonging to the discrete Dirichlet sine basis. -/
def dirichletModeCosine (n : ℕ) (j : Fin n) : ℝ :=
  Real.cos ((((j : ℕ) : ℝ) + 1) * π / ((n : ℝ) + 1))

/-- The DST-I simultaneously diagonalizes symmetric real tridiagonal
Toeplitz matrices. -/
theorem symmTridiagonalToeplitz_mul_dst1 (n : ℕ) (a b : ℝ) :
    symmTridiagonalToeplitz n a b * dst1 n =
      dst1 n * diagonal (fun j => b + 2 * a * dirichletModeCosine n j) := by
  ext i j
  rw [mul_diagonal]
  have h := congrFun (symmTridiagonalToeplitz_mulVec_sineVec (n := n) (a := a) (b := b) j) i
  simpa only [Matrix.mul_apply, dst1_apply_eq_sineVec, mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul,
    dirichletModeCosine, mul_comm] using h

/-- The DST-I, viewed as a complex matrix, is invertible. -/
def complexDst1Unit (n : ℕ) : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  let s : ℂ := ((n : ℂ) + 1) / 2
  let T := complexify (dst1 n)
  have hs : s ≠ 0 := by
    have h : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
    have he : s = ((((n : ℝ) + 1) / 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    exact he.symm ▸ Complex.ofReal_ne_zero.mpr h.ne'
  have hT : T * T = s • 1 := by
    change complexify (dst1 n) * complexify (dst1 n) = _
    rw [← complexify_mul, dst1_mul_self, complexify_smul]
    simp [s]
  { val := T
    inv := s⁻¹ • T
    val_inv := by rw [Matrix.mul_smul, hT, smul_smul, inv_mul_cancel₀ hs, one_smul]
    inv_val := by rw [smul_mul_assoc, hT, smul_smul, inv_mul_cancel₀ hs, one_smul] }

private def constantTridiagonal (n : ℕ) (a b c : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  tridiagonalOfNat (fun _ => b) (fun _ => a) (fun _ => c) n

private theorem symm_constantTridiagonal (n : ℕ) (a b : ℂ) :
    constantTridiagonal n a b a = b • 1 + a • complexify (symmTridiagonalToeplitz n 1 0) := by
  ext i j
  simp only [constantTridiagonal, tridiagonalOfNat, of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul,
    complexify_apply, symmTridiagonalToeplitz_apply', Matrix.one_apply]
  by_cases h : i = j
  · subst j
    norm_num
  have h' : (i : ℕ) ≠ j := fun t => h (Fin.ext t)
  simp only [h, h', ite_false, mul_zero, zero_add]
  by_cases h₂ : (j : ℕ) + 1 = i
  · simp [h₂]
  by_cases h₃ : (i : ℕ) + 1 = j
  · simp [h₂, h₃]
  · simp [h₂, h₃]

private theorem constantTridiagonal_symm_mul_dst1 (n : ℕ) (a b : ℂ) :
    constantTridiagonal n a b a * complexify (dst1 n) =
      complexify (dst1 n) * diagonal (fun j => b + 2 * a * dirichletModeCosine n j) := by
  rw [symm_constantTridiagonal, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc,
    ← complexify_mul, symmTridiagonalToeplitz_mul_dst1, complexify_mul]
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, mul_diagonal]
  have h : complexify (diagonal (fun j => (0 : ℝ) + 2 * 1 * dirichletModeCosine n j)) =
      diagonal (fun j => ((2 : ℂ) * (dirichletModeCosine n j : ℂ))) := by
    ext r s
    by_cases hs : r = s <;> simp [hs, complexify_apply, Matrix.diagonal]
  rw [h, mul_diagonal, smul_eq_mul, smul_eq_mul]
  ring

private theorem spectrum_constantTridiagonal_symm (n : ℕ) (a b : ℂ) :
    spectrum ℂ (constantTridiagonal n a b a) =
      Set.range (fun j : Fin n => b + 2 * a * dirichletModeCosine n j) := by
  let U := complexDst1Unit n
  have hU : (U : Matrix (Fin n) (Fin n) ℂ) = complexify (dst1 n) := rfl
  let D := diagonal (fun j : Fin n => b + 2 * a * dirichletModeCosine n j)
  have hsim : (U : Matrix (Fin n) (Fin n) ℂ) * D * (↑U⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
      constantTridiagonal n a b a := by
    rw [hU]
    change complexify (dst1 n) * diagonal _ * _ = _
    rw [← constantTridiagonal_symm_mul_dst1, mul_assoc, ← hU, U.mul_inv, mul_one]
  rw [← hsim, spectrum.units_conjugate]
  exact spectrum_diagonal _

private def complexDiagonalPowerUnit (n : ℕ) {d : ℂ} (hd : d ≠ 0) :
    (Matrix (Fin n) (Fin n) ℂ)ˣ where
  val := diagonal fun j : Fin n => d ^ (j : ℕ)
  inv := diagonal fun j : Fin n => (d ^ (j : ℕ))⁻¹
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    exact mul_inv_cancel₀ (pow_ne_zero _ hd)
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    exact inv_mul_cancel₀ (pow_ne_zero _ hd)

private theorem constantTridiagonal_diagonalPower (n : ℕ) (a b c d s : ℂ)
    (hs : c * d = s) (ha : s * d = a) :
    constantTridiagonal n a b c * diagonal (fun j : Fin n => d ^ (j : ℕ)) =
      diagonal (fun j : Fin n => d ^ (j : ℕ)) * constantTridiagonal n s b s := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  simp only [constantTridiagonal, tridiagonalOfNat, of_apply]
  by_cases hi : (i : ℕ) = j
  · simp only [hi, ite_true]; ring
  by_cases hl : (j : ℕ) + 1 = i
  · rw [ite_eq_right hi, ite_eq_left hl, ite_eq_right hi, ite_eq_left hl, ← hl, pow_succ, ← ha]
    ring
  by_cases hu : (i : ℕ) + 1 = j
  · rw [ite_eq_right hi, ite_eq_right hl, ite_eq_left hu, ite_eq_right hi, ite_eq_right hl,
      ite_eq_left hu, ← hu, pow_succ, ← hs]
    ring
  · simp [hi, hl, hu]

/-- The spectrum of a constant tridiagonal matrix over the complex
numbers. Either square root of the product of the off-diagonals gives
the same spectrum. A zero off-diagonal is allowed. -/
theorem spectrum_tridiagonalOfNat_const_complex (n : ℕ) (a b c s : ℂ) (hs : s ^ 2 = a * c) :
    spectrum ℂ (tridiagonalOfNat (fun _ => b) (fun _ => a) (fun _ => c) n) =
      Set.range (fun j : Fin n => b + 2 * s * dirichletModeCosine n j) := by
  change spectrum ℂ (constantTridiagonal n a b c) = _
  by_cases ha : a = 0
  · subst a
    have hz : s = 0 := by simpa using hs
    have hT : (constantTridiagonal n 0 b c).IsUpperTriangular := by
      intro i j hij
      have h : (j : ℕ) < i := hij
      simp [constantTridiagonal, tridiagonalOfNat, ne_of_gt h, show (i : ℕ) + 1 ≠ j by omega]
    rw [hT.spectrum_eq]
    simp [constantTridiagonal, tridiagonalOfNat, hz]
  by_cases hc : c = 0
  · subst c
    have hz : s = 0 := by simpa using hs
    have hT : (constantTridiagonal n a b 0).IsLowerTriangular := by
      intro i j hij
      have h : (i : ℕ) < j := hij
      simp [constantTridiagonal, tridiagonalOfNat, ne_of_lt h, show (j : ℕ) + 1 ≠ i by omega]
    rw [hT.spectrum_eq]
    simp [constantTridiagonal, tridiagonalOfNat, hz]
  have hs₀ : s ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at hs
    exact (mul_ne_zero ha hc) hs.symm
  let d := s / c
  have hd : d ≠ 0 := div_ne_zero hs₀ hc
  have hcd : c * d = s := by dsimp only [d]; field_simp
  have hsd : s * d = a := calc
    _ = s ^ 2 / c := by dsimp only [d]; ring
    _ = _ := by rw [hs, mul_div_cancel_right₀ _ hc]
  let U := complexDiagonalPowerUnit n hd
  have hU : (U : Matrix (Fin n) (Fin n) ℂ) = diagonal (fun j : Fin n => d ^ (j : ℕ)) := rfl
  have hsim : (U : Matrix (Fin n) (Fin n) ℂ) * constantTridiagonal n s b s *
      (↑U⁻¹ : Matrix (Fin n) (Fin n) ℂ) = constantTridiagonal n a b c := by
    rw [hU, ← constantTridiagonal_diagonalPower n a b c d s hcd hsd,
      mul_assoc, ← hU, U.mul_inv, mul_one]
  rw [← hsim, spectrum.units_conjugate, spectrum_constantTridiagonal_symm]

end
end Matrix
