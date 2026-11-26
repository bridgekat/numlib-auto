/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.PosDef
import Numlib.LinearAlgebra.Matrix.Charpoly
import Numlib.LinearAlgebra.Matrix.SchurComplement
import Numlib.Stationary.Block
import NumlibSurface.ElmanSilvesterWathen.Chapter07.ReuskenTwoGrid

/-! # The tensor-grid semicoarsening approximation estimate -/

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace ElmanSilvesterWathen.Chapter07

noncomputable section

section ModalTransport

variable {y r s t : Type*} [DecidableEq y]

private def transverseBlocks (B : y → Matrix r s ℝ) : Matrix (y × r) (y × s) ℝ :=
  (blockDiagonal' B).submatrix (Equiv.sigmaEquivProd y r).symm (Equiv.sigmaEquivProd y s).symm

private theorem transverseBlocks_reindex (B : y → Matrix r s ℝ) :
    transverseBlocks B = reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) (blockDiagonal B) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rfl

private theorem transverseBlocks_const (B : Matrix r s ℝ) :
    transverseBlocks (fun _ : y => B) = (1 : Matrix y y ℝ) ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  change blockDiagonal' (fun _ : y => B) ⟨i, j⟩ ⟨k, l⟩ = _
  by_cases h : i = k
  · subst k
    simp [blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply]
  · rw [blockDiagonal'_apply_ne _ _ _ h]
    simp [Matrix.kroneckerMap_apply, h]

private theorem transverseBlocks_mul [Fintype y] [Fintype s]
    (B : y → Matrix r s ℝ) (C : y → Matrix s t ℝ) :
    transverseBlocks B * transverseBlocks C = transverseBlocks (fun i => B i * C i) := by
  unfold transverseBlocks
  rw [submatrix_mul_equiv, ← blockDiagonal'_mul]

private theorem transverseBlocks_sub (B C : y → Matrix r s ℝ) :
    transverseBlocks B - transverseBlocks C = transverseBlocks (fun i => B i - C i) := by
  have h := congrArg (fun M : Matrix (Σ _ : y, r) (Σ _ : y, s) ℝ =>
    M.submatrix (Equiv.sigmaEquivProd y r).symm (Equiv.sigmaEquivProd y s).symm)
    (blockDiagonal'_sub B C)
  exact h.symm

variable [Fintype y] [Fintype r] [DecidableEq r]

omit [Fintype y] [Fintype r] in
private theorem transverseBlocks_one :
    transverseBlocks (fun _ : y => (1 : Matrix r r ℝ)) = 1 := by
  rw [transverseBlocks_const, Matrix.one_kronecker_one]

omit [Fintype y] [Fintype r] [DecidableEq r] in
private theorem transverseBlocks_smul (a : ℝ) (B : y → Matrix r r ℝ) :
    a • transverseBlocks B = transverseBlocks (fun i => a • B i) := by
  have h := congrArg (fun M : Matrix (Σ _ : y, r) (Σ _ : y, r) ℝ =>
    M.submatrix (Equiv.sigmaEquivProd y r).symm (Equiv.sigmaEquivProd y r).symm)
    (blockDiagonal'_smul a B)
  exact h.symm

private theorem transverseBlocks_pow (B : y → Matrix r r ℝ) (k : ℕ) :
    transverseBlocks B ^ k = transverseBlocks (fun i => B i ^ k) := by
  induction k with
  | zero => simp only [pow_zero, transverseBlocks_one]
  | succ k ih => simp only [pow_succ, ih, transverseBlocks_mul]

private theorem transverseBlocks_isUnit (B : y → Matrix r r ℝ) (h : ∀ i, IsUnit (B i)) :
    IsUnit (transverseBlocks B) :=
  (isUnit_submatrix_equiv _ _).2 (isUnit_blockDiagonal' B h)

private theorem transverseBlocks_inv (B : y → Matrix r r ℝ) (h : ∀ i, IsUnit (B i)) :
    (transverseBlocks B)⁻¹ = transverseBlocks (fun i => (B i)⁻¹) := by
  unfold transverseBlocks
  rw [inv_submatrix_equiv, inv_blockDiagonal' B h]

private theorem transverseBlocks_norm_le (B : y → Matrix r r ℝ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, ‖B i‖ ≤ C) : ‖transverseBlocks B‖ ≤ C := by
  have hn := lpOpNorm_submatrix_le 2 (blockDiagonal' B)
    (Equiv.sigmaEquivProd y r).symm.injective (Equiv.sigmaEquivProd y r).symm.injective
  rw [lpOpNorm_two, lpOpNorm_two, l2_opNorm_blockDiagonal'] at hn
  exact hn.trans (Real.iSup_le h hC)

end ModalTransport

section OrthogonalTransport

variable {f c : Type*} [Fintype f] [Fintype c] [DecidableEq f] [DecidableEq c]

private theorem orthogonal_mem_unitary (U : Matrix f f ℝ) (hU : Uᵀ * U = 1) :
    U ∈ unitaryGroup f ℝ := by
  apply mem_unitaryGroup_iff'.2
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

private theorem orthogonal_conjugate_isUnit (U A : Matrix f f ℝ) (hU : Uᵀ * U = 1)
    (h : IsUnit (Uᵀ * A * U)) : IsUnit A := by
  have hdet : (Uᵀ * A * U).det = A.det := by
    calc
      _ = A.det * (Uᵀ * U).det := by simp only [det_mul]; ring
      _ = _ := by rw [hU, det_one, mul_one]
  rw [Matrix.isUnit_iff_isUnit_det, hdet] at h
  exact (isUnit_iff_isUnit_det _).2 h

private theorem orthogonal_conjugate_inverse (U A : Matrix f f ℝ) (hU : Uᵀ * U = 1) :
    (Uᵀ * A * U)⁻¹ = Uᵀ * A⁻¹ * U := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv hU, inv_eq_right_inv hU,
    Matrix.mul_assoc]

private theorem orthogonal_inverseDefect (U A : Matrix f f ℝ) (V Ac : Matrix c c ℝ)
    (R : Matrix c f ℝ) (P : Matrix f c ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    Uᵀ * (A⁻¹ - P * Ac⁻¹ * R) * U =
      (Uᵀ * A * U)⁻¹ - (Uᵀ * P * V) * (Vᵀ * Ac * V)⁻¹ * (Vᵀ * R * U) := by
  have hV' : V * Vᵀ = 1 := by
    have h := mem_unitaryGroup_iff.1 (orthogonal_mem_unitary V hV)
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  have hcancel (Z : Matrix c f ℝ) : V * (Vᵀ * Z) = Z := by
    rw [← Matrix.mul_assoc, hV', Matrix.one_mul]
  rw [orthogonal_conjugate_inverse U A hU, orthogonal_conjugate_inverse V Ac hV]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hcancel]

end OrthogonalTransport

section TensorEstimate

variable {y : Type*} [Fintype y] [DecidableEq y]

private theorem orthogonalTensorIdentity (x : Type*) [Fintype x] [DecidableEq x]
    (Q : Matrix y y ℝ) (hQ : Qᵀ * Q = 1) :
    let U := Q ⊗ₖ (1 : Matrix x x ℝ)
    Uᵀ * U = 1 := by
  intro U
  simp only [U, ← kroneckerMap_transpose, transpose_one, ← Matrix.mul_kronecker_mul,
    hQ, Matrix.one_mul, Matrix.one_kronecker_one]

private theorem reuskenTensor_modal_defect (n : ℕ) {γ α β : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hα : 0 < α)
    (Ay Q : Matrix y y ℝ) (μ : y → ℝ)
    (hQ : Qᵀ * Q = 1) (hA : Qᵀ * Ay * Q = diagonal μ) (hμ : ∀ i, 0 < β * μ i) :
    let J := semicoarseningHorizontalInjection n
    let T := reuskenTridiagonal γ (2 * n + 1)
    let H := 2 • (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) - T
    let rx := (1 / 2 : ℝ) • (J * H)
    let px := H * Jᵀ
    let A := α • ((1 : Matrix y y ℝ) ⊗ₖ T) + β • (Ay ⊗ₖ 1)
    let Ac := semicoarseningCoarseOperator n γ α β Ay
    let (R, P) := semicoarseningConvectionDiffusion (y := y) n γ
    let If := (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    let Ic := (1 : Matrix (Fin n) (Fin n) ℝ)
    let Uf := Q ⊗ₖ If
    let AF (i : y) := α • T + (β * μ i) • If
    let AC (i : y) := α • (rx * T * px) + (β * μ i) • Ic
    IsUnit A ∧ IsUnit Ac ∧ Ufᵀ * A * Uf = transverseBlocks AF ∧
      Ufᵀ * (A⁻¹ - P * Ac⁻¹ * R) * Uf =
        transverseBlocks (fun i => (AF i)⁻¹ - px * (AC i)⁻¹ * rx) := by
  intro J T H rx px A Ac
  let R := (semicoarseningConvectionDiffusion (y := y) n γ).1
  let P := (semicoarseningConvectionDiffusion (y := y) n γ).2
  let If := (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
  let Ic := (1 : Matrix (Fin n) (Fin n) ℝ)
  let Uf := Q ⊗ₖ If
  let Uc := Q ⊗ₖ Ic
  let AF (i : y) := α • T + (β * μ i) • If
  let AC (i : y) := α • (rx * T * px) + (β * μ i) • Ic
  change IsUnit A ∧ IsUnit Ac ∧ Ufᵀ * A * Uf = transverseBlocks AF ∧
    Ufᵀ * (A⁻¹ - P * Ac⁻¹ * R) * Uf =
      transverseBlocks (fun i => (AF i)⁻¹ - px * (AC i)⁻¹ * rx)
  have hUf : Ufᵀ * Uf = 1 := orthogonalTensorIdentity _ Q hQ
  have hUc : Ucᵀ * Uc = 1 := orthogonalTensorIdentity _ Q hQ
  obtain ⟨hF, hC'⟩ := semicoarseningConvectionDiffusion_modes n γ α β Ay Q μ hQ hA
  have hf : Ufᵀ * A * Uf = transverseBlocks AF := by
    rw [transverseBlocks_reindex]
    simpa only [Uf, If, ← kroneckerMap_transpose, transpose_one] using hF
  have hc : Ucᵀ * Ac * Uc = transverseBlocks AC := by
    rw [transverseBlocks_reindex]
    simpa only [Uc, Ic, ← kroneckerMap_transpose, transpose_one] using hC'
  obtain ⟨hR, hP⟩ := semicoarseningConvectionDiffusion_transfer_modes n γ Q hQ
  have hr : Ucᵀ * R * Uf = transverseBlocks (fun _ : y => rx) := by
    simpa only [Uf, If, Uc, Ic, ← kroneckerMap_transpose, transpose_one] using
      hR.trans (transverseBlocks_const rx).symm
  have hp : Ufᵀ * P * Uc = transverseBlocks (fun _ : y => px) := by
    simpa only [Uf, If, Uc, Ic, ← kroneckerMap_transpose, transpose_one] using
      hP.trans (transverseBlocks_const px).symm
  have hn (i : y) : IsUnit (AF i) ∧ IsUnit (AC i) ∧
      ‖(AF i)⁻¹ - px * (AC i)⁻¹ * rx‖ ≤ (2 / α) * min 1 (2 * α / (β * μ i)) :=
    reusken_scaledMode_bound n hγ₀ hγ₁ hα (hμ i)
  have hAF (i : y) := (hn i).1
  have hAC (i : y) := (hn i).2.1
  have huF : IsUnit (Ufᵀ * A * Uf) := hf ▸ transverseBlocks_isUnit AF hAF
  have huC : IsUnit (Ucᵀ * Ac * Uc) := hc ▸ transverseBlocks_isUnit AC hAC
  refine ⟨orthogonal_conjugate_isUnit _ _ hUf huF,
    orthogonal_conjugate_isUnit _ _ hUc huC, hf, ?_⟩
  rw [orthogonal_inverseDefect Uf A Uc Ac R P hUf hUc, hf, hc, hr, hp,
    transverseBlocks_inv AF hAF, transverseBlocks_inv AC hAC, transverseBlocks_mul,
    transverseBlocks_mul, transverseBlocks_sub]

/-- The transverse mode estimate for the assembled tensor pair. Each
positive modal reaction shift is divided by the horizontal scale before
applying the one-dimensional inverse defect bound. -/
theorem semicoarseningConvectionDiffusion_modal_bound (n : ℕ) {γ α β C : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hα : 0 < α) (hC : 0 ≤ C)
    (Ay Q : Matrix y y ℝ) (μ : y → ℝ)
    (hQ : Qᵀ * Q = 1) (hA : Qᵀ * Ay * Q = diagonal μ)
    (hμ : ∀ i, 0 < β * μ i) (hbound : ∀ i, (2 / α) * min 1 (2 * α / (β * μ i)) ≤ C) :
    let T := reuskenTridiagonal γ (2 * n + 1)
    let A := α • ((1 : Matrix y y ℝ) ⊗ₖ T) + β • (Ay ⊗ₖ 1)
    let Ac := semicoarseningCoarseOperator n γ α β Ay
    let (R, P) := semicoarseningConvectionDiffusion (y := y) n γ
    IsUnit A ∧ IsUnit Ac ∧ ‖A⁻¹ - P * Ac⁻¹ * R‖ ≤ C := by
  intro T A Ac
  let R := (semicoarseningConvectionDiffusion (y := y) n γ).1
  let P := (semicoarseningConvectionDiffusion (y := y) n γ).2
  change IsUnit A ∧ IsUnit Ac ∧ ‖A⁻¹ - P * Ac⁻¹ * R‖ ≤ C
  let Uf := Q ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
  have hUf : Ufᵀ * Uf = 1 := orthogonalTensorIdentity _ Q hQ
  have hunit := orthogonal_mem_unitary Uf hUf
  have hunit' : Ufᵀ ∈ unitaryGroup _ ℝ := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.star_mem hunit)
  obtain ⟨hF, hC', _, hD⟩ := reuskenTensor_modal_defect n hγ₀ hγ₁ hα Ay Q μ hQ hA hμ
  refine ⟨hF, hC', ?_⟩
  change Ufᵀ * (A⁻¹ - P * Ac⁻¹ * R) * Uf = _ at hD
  rw [← l2_opNorm_unitary_mul_mul_unitary hunit' _ hunit, hD]
  apply transverseBlocks_norm_le _ hC
  exact fun i => (reusken_scaledMode_bound n hγ₀ hγ₁ hα (hμ i)).2.2.trans (hbound i)

private theorem posDef_real_transverse_basis (Ay : Matrix y y ℝ) (hAy : Ay.PosDef) :
    ∃ (Q : Matrix y y ℝ) (μ : y → ℝ),
      Qᵀ * Q = 1 ∧ Qᵀ * Ay * Q = diagonal μ ∧ ∀ i, 0 < μ i := by
  let Q : Matrix y y ℝ := hAy.isHermitian.eigenvectorUnitary
  let μ := hAy.isHermitian.eigenvalues
  have hQ : Qᵀ * Q = 1 := by
    have h := Unitary.coe_star_mul_self hAy.isHermitian.eigenvectorUnitary
    simpa only [Q, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  have hdiag : Qᵀ * Ay * Q = diagonal μ := by
    have hre : (RCLike.ofReal ∘ μ : y → ℝ) = μ := by
      funext i
      change algebraMap ℝ ℝ (μ i) = μ i
      simp
    have he : Qᵀ * Ay * Q = diagonal (RCLike.ofReal ∘ μ) := by
      simpa only [Q, μ, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        hAy.isHermitian.star_eigenvectorUnitary_mul_mul
    rw [he, hre]
  exact ⟨Q, μ, hQ, hdiag, hAy.eigenvalues_pos⟩

/-- The physical tensor stencil of Reusken's grid-aligned problem has
a semicoarsening inverse error bounded uniformly in both grid dimensions.
The dimensional estimate is $2/alpha$, where $alpha$ is the horizontal
stencil scale. The coarse transverse operator is the original one. -/
theorem semicoarseningConvectionDiffusion_approximation (n : ℕ) {γ α β : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hα : 0 < α) (hβ : 0 < β)
    (Ay : Matrix y y ℝ) (hAy : Ay.PosDef) :
    let T := reuskenTridiagonal γ (2 * n + 1)
    let A := α • ((1 : Matrix y y ℝ) ⊗ₖ T) + β • (Ay ⊗ₖ 1)
    let Ac := semicoarseningCoarseOperator n γ α β Ay
    let (R, P) := semicoarseningConvectionDiffusion (y := y) n γ
    IsUnit A ∧ IsUnit Ac ∧ ‖A⁻¹ - P * Ac⁻¹ * R‖ ≤ 2 / α := by
  obtain ⟨Q, μ, hQ, hdiag, hμ⟩ := posDef_real_transverse_basis Ay hAy
  have hC : 0 ≤ 2 / α := by positivity
  refine semicoarseningConvectionDiffusion_modal_bound n hγ₀ hγ₁ hα hC Ay Q μ
    hQ hdiag (fun i => mul_pos hβ (hμ i)) (fun i => ?_)
  calc
    _ ≤ (2 / α) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hC
    _ = _ := mul_one _

omit [Fintype y] in
/-- The Jacobi diagonal consists of the full transverse line blocks.
Each line holds the horizontal coordinate fixed. -/
theorem semicoarseningConvectionDiffusion_blockJacobi_matrix (n : ℕ) (γ α β : ℝ)
    (Ay : Matrix y y ℝ) :
    let T := reuskenTridiagonal γ (2 * n + 1)
    let A := α • ((1 : Matrix y y ℝ) ⊗ₖ T) + β • (Ay ⊗ₖ 1)
    blockDiagPart Prod.snd A =
      α • (1 : Matrix (y × Fin (2 * n + 1)) (y × Fin (2 * n + 1)) ℝ) +
        β • (Ay ⊗ₖ 1) := by
  intro T A
  ext ⟨i, p⟩ ⟨j, q⟩
  by_cases h : p = q
  · subst q
    simp [A, T, blockDiagPart_apply, reuskenTridiagonal, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
  · simp [A, blockDiagPart_apply, Matrix.kroneckerMap_apply, h]

/-- The physical tensor two-grid matrix of Reusken's (2.18), with the
half-damped block Jacobi smoother (2.16). Its Euclidean norm is at most
$12/\sqrt{k+1}$ for all grid sizes and positive horizontal and transverse
scales. The coarse solve preserves the full transverse operator. -/
theorem semicoarseningConvectionDiffusion_twoGrid (n k : ℕ) {γ α β : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hα : 0 < α) (hβ : 0 < β)
    (Ay : Matrix y y ℝ) (hAy : Ay.PosDef) :
    let T := reuskenTridiagonal γ (2 * n + 1)
    let A := α • ((1 : Matrix y y ℝ) ⊗ₖ T) + β • (Ay ⊗ₖ 1)
    let Ac := semicoarseningCoarseOperator n γ α β Ay
    let W := α • (1 : Matrix (y × Fin (2 * n + 1)) (y × Fin (2 * n + 1)) ℝ) +
      β • (Ay ⊗ₖ 1)
    let S := 1 - (1 / 2 : ℝ) • (W⁻¹ * A)
    let (R, P) := semicoarseningConvectionDiffusion (y := y) n γ
    IsUnit W ∧ ‖(1 - P * Ac⁻¹ * R * A) * S ^ k‖ ≤ 12 / Real.sqrt (k + 1) := by
  intro T A Ac W S
  let R := (semicoarseningConvectionDiffusion (y := y) n γ).1
  let P := (semicoarseningConvectionDiffusion (y := y) n γ).2
  change IsUnit W ∧ ‖(1 - P * Ac⁻¹ * R * A) * S ^ k‖ ≤ _
  obtain ⟨Q, μ, hQ, hdiag, hμ⟩ := posDef_real_transverse_basis Ay hAy
  let If := (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
  let Ic := (1 : Matrix (Fin n) (Fin n) ℝ)
  let J := semicoarseningHorizontalInjection n
  let H := 2 • If - T
  let rx := (1 / 2 : ℝ) • (J * H)
  let px := H * Jᵀ
  let Uf := Q ⊗ₖ If
  let b (i : y) := β * μ i
  let AF (i : y) := α • T + b i • If
  let AC (i : y) := α • (rx * T * px) + b i • Ic
  let WF (i : y) := (α + b i) • If
  let SF (i : y) := 1 - (1 / (2 * (α + b i))) • AF i
  let DF (i : y) := (AF i)⁻¹ - px * (AC i)⁻¹ * rx
  let D := A⁻¹ - P * Ac⁻¹ * R
  have hb (i : y) : 0 < b i := mul_pos hβ (hμ i)
  have hUf : Ufᵀ * Uf = 1 := orthogonalTensorIdentity _ Q hQ
  have huu := orthogonal_mem_unitary Uf hUf
  let U : unitaryGroup (y × Fin (2 * n + 1)) ℝ := ⟨Uf, huu⟩
  let L := Unitary.conjStarAlgAut ℝ _ (star U)
  have hL (M : Matrix (y × Fin (2 * n + 1)) (y × Fin (2 * n + 1)) ℝ) :
      L M = Ufᵀ * M * Uf := by
    simp only [L, U, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  obtain ⟨hA, _, hF, hD⟩ := reuskenTensor_modal_defect n hγ₀ hγ₁ hα Ay Q μ hQ hdiag hb
  have hA' : L A = transverseBlocks AF := (hL A).trans hF
  have hD' : L D = transverseBlocks DF := (hL D).trans hD
  have hW0 : L W = α • 1 + β • (diagonal μ ⊗ₖ If) := by
    have he : L (Ay ⊗ₖ If) = diagonal μ ⊗ₖ If := by
      rw [hL]
      simp only [Uf, If, ← kroneckerMap_transpose, transpose_one, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, hdiag]
    change L (α • 1 + β • (Ay ⊗ₖ If)) = _
    rw [map_add, map_smul, map_smul, map_one, he]
  have hW : L W = transverseBlocks WF := by
    rw [hW0]
    ext ⟨i, j⟩ ⟨l, t⟩
    change (α • (1 : Matrix (y × Fin (2 * n + 1)) (y × Fin (2 * n + 1)) ℝ) +
      β • (diagonal μ ⊗ₖ If)) (i, j) (l, t) = blockDiagonal' WF ⟨i, j⟩ ⟨l, t⟩
    by_cases h : i = l
    · subst l
      by_cases hj : j = t <;> simp [WF, b, If, Matrix.kroneckerMap_apply, hj]
    · rw [blockDiagonal'_apply_ne _ _ _ h]
      simp [If, Matrix.kroneckerMap_apply, Matrix.one_apply, h]
  have hWF (i : y) : IsUnit (WF i) :=
    (reusken_scaledInverse If (add_pos hα (hb i)).ne' isUnit_one).1
  have hWunit : IsUnit W :=
    orthogonal_conjugate_isUnit _ _ hUf ((hL W).symm ▸ hW ▸ transverseBlocks_isUnit WF hWF)
  have hWi : L W⁻¹ = transverseBlocks (fun i => (WF i)⁻¹) := by
    rw [hL, ← orthogonal_conjugate_inverse _ _ hUf, ← hL W, hW, transverseBlocks_inv WF hWF]
  have hm (i : y) : (1 - (1 / 2 : ℝ) • ((WF i)⁻¹ * AF i)) = SF i := by
    have hp := (reusken_scaledInverse If (add_pos hα (hb i)).ne' isUnit_one).2
    change (1 - (1 / 2 : ℝ) • (((α + b i) • If)⁻¹ * AF i)) = SF i
    rw [hp, show If⁻¹ = (1 : Matrix _ _ ℝ) by simp [If], Matrix.smul_mul,
      Matrix.one_mul, smul_smul]
    have h : (1 / 2 : ℝ) * (α + b i)⁻¹ = 1 / (2 * (α + b i)) := by
      field_simp [(add_pos hα (hb i)).ne']
    rw [h]
  have hS : L S = transverseBlocks SF := by
    change L (1 - (1 / 2 : ℝ) • (W⁻¹ * A)) = _
    rw [map_sub, map_one, map_smul, map_mul, hWi, hA', transverseBlocks_mul,
      transverseBlocks_smul]
    rw [← transverseBlocks_one (r := Fin (2 * n + 1)) (y := y), transverseBlocks_sub]
    exact congrArg transverseBlocks (funext hm)
  have he : D * A = 1 - P * Ac⁻¹ * R * A := by
    rw [show D = _ from rfl, Matrix.sub_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hA)]
  have huT : Ufᵀ ∈ unitaryGroup _ ℝ := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.star_mem huu)
  have hnorm (M : Matrix (y × Fin (2 * n + 1)) (y × Fin (2 * n + 1)) ℝ) :
      ‖M‖ = ‖L M‖ := by
    rw [hL, l2_opNorm_unitary_mul_mul_unitary huT _ huu]
  refine ⟨hWunit, ?_⟩
  rw [← he, hnorm, map_mul, map_mul, map_pow, hD', hA', hS,
    transverseBlocks_pow, transverseBlocks_mul, transverseBlocks_mul]
  refine transverseBlocks_norm_le _ (by positivity) fun i => ?_
  have hFi : IsUnit (AF i) := (reusken_scaledMode_bound n hγ₀ hγ₁ hα (hb i)).1
  have he' : DF i * AF i = 1 - px * (AC i)⁻¹ * rx * AF i := by
    change ((AF i)⁻¹ - px * (AC i)⁻¹ * rx) * AF i = _
    rw [Matrix.sub_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hFi)]
  rw [he']
  exact semicoarseningConvectionDiffusion_twoGrid_1d n k hγ₀ hγ₁ hα (hb i)

end TensorEstimate

end

end ElmanSilvesterWathen.Chapter07
