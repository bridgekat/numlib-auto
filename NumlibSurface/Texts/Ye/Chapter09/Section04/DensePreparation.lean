/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Decomposition.QR.DenseHouseholder
import NumlibSurface.Texts.Ye.Chapter09.Section04.BallStep

/-!
# Ye, Sections 9.4.1 and 9.4.3: Counted formation of the reduced ball problem

A dense QR factorization of the scaled transpose gives the orthonormal
kernel frame. Two dense matrix products and one matrix-vector product
then form the reduced model.
-/

open Matrix

namespace Ye

private theorem denseKernelFrame_of_QR {m n : ℕ} (hm : m ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin m) ℝ} (hQ : IsQR Aᵀ Q R) (hA : Function.Surjective A.mulVec) :
    indefiniteQpKernelFrame A (lastColumns Q (Nat.sub_le n m)) := by
  let N := lastColumns Q (Nat.sub_le n m)
  have hQQ : Qᴴ * Q = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hQ.mem_unitaryGroup
  have hNN : Nᵀ * N = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      conjTranspose_lastColumns_mul_lastColumns hQQ (Nat.sub_le n m)
  have hNF : Nᵀ * firstColumns Q hm = 0 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      conjTranspose_lastColumns_mul_firstColumns hQQ hm (Nat.sub_le n m)
        (show m + (n - m) ≤ n by omega)
  have hNAt : Nᵀ * Aᵀ = 0 := by
    rw [← hQ.firstColumns_mul_firstRows hm, ← Matrix.mul_assoc, hNF]
    exact Matrix.zero_mul _
  have hAN : A * N = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using
      congrArg Matrix.transpose hNAt
  have hNinj : Function.Injective N.mulVecLin := by
    intro u v h
    change N *ᵥ u = N *ᵥ v at h
    have hh := congrArg (fun z ↦ Nᵀ *ᵥ z) h
    simpa only [mulVec_mulVec, hNN, one_mulVec] using hh
  have hsub : LinearMap.range N.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul, hAN]
    ext
    simp
  have hrange : Module.finrank ℝ (LinearMap.range N.mulVecLin) = n - m := by
    rw [LinearMap.finrank_range_of_inj hNinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hker : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = n - m := by
    have hd := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hr : LinearMap.range A.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hA
    rw [hr, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, Fintype.card_fin] at hd
    omega
  have he : LinearMap.range N.mulVecLin = LinearMap.ker A.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le hsub (by rw [hker, hrange])
  refine ⟨hNN, hAN, fun d hd ↦ ?_⟩
  have hh : d ∈ LinearMap.ker A.mulVecLin := LinearMap.mem_ker.mpr hd
  exact LinearMap.mem_range.mp (he.symm ▸ hh)

/-- **§9.4.1** of [ye1997interior]. The counted QR of the transpose
supplies its last columns as an orthonormal constraint kernel frame. -/
noncomputable def indefiniteQpDenseKernelFrame {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin (n - m)) ℝ × ℕ :=
  let out := denseHouseholderTriangularize Aᵀ m
  (lastColumns (star out.1.1) (Nat.sub_le n m), out.2)

/-- **§9.4.1** of [ye1997interior]. A full-row-rank constraint matrix
gets the required orthonormal kernel matrix from the counted QR. -/
theorem indefiniteQpDenseKernelFrame_spec {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : Function.Surjective A.mulVec) :
    indefiniteQpKernelFrame A (indefiniteQpDenseKernelFrame A).1 :=
  denseKernelFrame_of_QR hm (denseHouseholderTriangularize_isQR Aᵀ) hA

private noncomputable def denseScaledRows {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j ↦ A i j * x j

private theorem denseScaledRows_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : denseScaledRows A x = A * diagonal x := by
  ext i j
  simp [denseScaledRows]

/-- **§9.4.1** of [ye1997interior]. Form the reduced quadratic data
using the counted orthonormal null frame of the scaled constraints. -/
noncomputable def indefiniteQpDensePrepare {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c x : Fin n → ℝ) (Δ ν : ℝ) :
    (Matrix (Fin n) (Fin (n - m)) ℝ × Matrix (Fin (n - m)) (Fin (n - m)) ℝ ×
      (Fin (n - m) → ℝ)) × ℕ :=
  let out := indefiniteQpDenseKernelFrame (denseScaledRows A x)
  let N := out.1
  let H : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ x i * Q i j * x j
  let qx := Q *ᵥ x
  let shift := Δ / ν
  let g : Fin n → ℝ := fun i ↦ x i * (qx i + c i) - shift
  ((N, Nᵀ * H * N, Nᵀ *ᵥ g), out.2 + 4 * n ^ 3 + 7 * n ^ 2 + 8 * n + 2)

/-- **§9.4.1** of [ye1997interior]. The formed matrix and vector
are exactly the reduced coefficients and the frame satisfies (BHP). -/
theorem indefiniteQpDensePrepare_spec {m n : ℕ} (hm : m ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c x : Fin n → ℝ) (Δ ν : ℝ) (hA : Function.Surjective A.mulVec)
    (hx : ∀ i, 0 < x i) :
    let out := (indefiniteQpDensePrepare Q A c x Δ ν).1
    indefiniteQpKernelFrame (A * diagonal x) out.1 ∧
      out.2.1 = out.1ᵀ * indefiniteQpScaledHessian Q x * out.1 ∧
      out.2.2 = out.1ᵀ *ᵥ indefiniteQpScaledGradient Q c x Δ ν := by
  have hscale : Function.Surjective (A * diagonal x).mulVec := by
    intro b
    obtain ⟨v, hv⟩ := hA b
    let u : Fin n → ℝ := fun i ↦ v i / x i
    have hu : diagonal x *ᵥ u = v := by
      funext i
      simp only [mulVec_diagonal, u]
      field_simp [(hx i).ne']
    exact ⟨u, by rw [← mulVec_mulVec, hu, hv]⟩
  let B := denseScaledRows A x
  have hB : Function.Surjective B.mulVec := by
    rw [show B = _ from denseScaledRows_eq A x]
    exact hscale
  have hf := indefiniteQpDenseKernelFrame_spec hm B hB
  have hH : (fun i j ↦ x i * Q i j * x j) = indefiniteQpScaledHessian Q x := by
    funext i j
    simp [indefiniteQpScaledHessian]
  have hg : (fun i ↦ x i * ((Q *ᵥ x) i + c i) - Δ / ν) =
      indefiniteQpScaledGradient Q c x Δ ν := by
    funext i
    simp [indefiniteQpScaledGradient, mulVec_diagonal]
  change indefiniteQpKernelFrame (A * diagonal x) (indefiniteQpDenseKernelFrame B).1 ∧
    _ = _ ∧ _ = _
  rw [show A * diagonal x = B from (denseScaledRows_eq A x).symm]
  let N := (indefiniteQpDenseKernelFrame B).1
  exact ⟨hf, congrArg (fun H ↦ Nᵀ * H * N) hH, congrArg (fun g ↦ Nᵀ *ᵥ g) hg⟩

/-- **§9.4.3** of [ye1997interior]. The counted frame and reduced
coefficient formation together use at most forty-eight cubic units. -/
theorem indefiniteQpDensePrepare_operations_le {m n : ℕ} (hm : m ≤ n) (hn : 1 ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c x : Fin n → ℝ) (Δ ν : ℝ) :
    (indefiniteQpDensePrepare Q A c x Δ ν).2 ≤ 48 * n ^ 3 := by
  have hQR := denseHouseholderTriangularize_operations_le hm hn (denseScaledRows A x)ᵀ
  have hn₂ : n ≤ n ^ 2 := by simpa only [mul_one, pow_two] using Nat.mul_le_mul_left n hn
  have hn₃ : n ^ 2 ≤ n ^ 3 := calc
    _ = n ^ 2 * 1 := (mul_one _).symm
    _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
    _ = _ := by ring
  change (denseHouseholderTriangularize (denseScaledRows A x)ᵀ m).2 +
    4 * n ^ 3 + 7 * n ^ 2 + 8 * n + 2 ≤ _
  linarith only [hQR, hn, hn₂, hn₃]

end Ye
