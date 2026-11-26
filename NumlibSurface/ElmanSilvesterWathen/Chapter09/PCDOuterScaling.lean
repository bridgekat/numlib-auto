/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section05
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section01

/-!
# Energy scaling of the right triangular Stokes preconditioner
-/

namespace ElmanSilvesterWathen.Chapter09

open Matrix
open scoped Matrix MatrixOrder

noncomputable section

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
/-- The positive definite inverse square root is a symmetric unit and
transports the weighted quadratic form to the Euclidean one. -/
theorem pcdOuterInverseSqrt_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    let W := (CFC.sqrt M)⁻¹
    IsUnit W ∧ Wᵀ = W ∧ W * M * W = 1 ∧ W * W = M⁻¹ := by
  let R := CFC.sqrt M
  have hR₂ : R * R = M := CFC.sqrt_mul_sqrt_self M
    (nonneg_iff_posSemidef.mpr hM.posSemidef)
  have hR : IsUnit R := isUnit_of_mul_isUnit_left (hR₂ ▸ hM.isUnit)
  have hRt : Rᵀ = R := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isSymm.eq
  have hd := (isUnit_iff_isUnit_det R).mp hR
  change IsUnit R⁻¹ ∧ (R⁻¹)ᵀ = R⁻¹ ∧ R⁻¹ * M * R⁻¹ = 1 ∧ R⁻¹ * R⁻¹ = M⁻¹
  refine ⟨Matrix.isUnit_nonsing_inv_iff.mpr hR, ?_, ?_, ?_⟩
  · rw [transpose_nonsing_inv, hRt]
  · rw [← hR₂, ← Matrix.mul_assoc R⁻¹ R R, nonsing_inv_mul _ hd, Matrix.one_mul,
      mul_nonsing_inv _ hd]
  · rw [← hR₂, Matrix.mul_inv_rev]

/-- The right-preconditioned residual is measured after applying the
inverse square roots of the viscous stiffness and pressure factor. -/
def pcdOuterResidualScaling (F : Matrix n n ℝ) (P : Matrix m m ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks (CFC.sqrt F)⁻¹ 0 0 (CFC.sqrt P)⁻¹

/-- The Euclidean norm after scaling is a norm on the full right residual. -/
theorem pcdOuterResidualScaling_isUnit {F : Matrix n n ℝ} {P : Matrix m m ℝ}
    (hF : F.PosDef) (hP : P.PosDef) : IsUnit (pcdOuterResidualScaling F P) :=
  isUnit_fromBlocks_zero₂₁.mpr ⟨(pcdOuterInverseSqrt_spec hF).1, (pcdOuterInverseSqrt_spec hP).1⟩

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
/-- The exact right coordinate change sends the algebraic residual to
the scaled physical residual at the corresponding iterate. -/
theorem pcdOuterScaledRightResidual
    {l : Type*} [Fintype l] [DecidableEq l] {K M W : Matrix l l ℝ}
    (hM : IsUnit M) (hW : IsUnit W) (b x : EuclideanSpace ℝ l) :
    let L := (W * (K * M⁻¹) * W⁻¹).toEuclideanLin
    W.toEuclideanLin b - L ((W * M).toEuclideanLin x) =
      W.toEuclideanLin (b - K.toEuclideanLin x) := by
  intro L
  have hMd := (isUnit_iff_isUnit_det _).mp hM
  have hWd := (isUnit_iff_isUnit_det _).mp hW
  have he : W * (K * M⁻¹) * W⁻¹ * (W * M) = W * K := by
    simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left W M hWd,
      nonsing_inv_mul M hMd, Matrix.mul_one]
  rw [map_sub]
  change W.toEuclideanLin b -
      (W * (K * M⁻¹) * W⁻¹).toEuclideanLin ((W * M).toEuclideanLin x) =
    W.toEuclideanLin b - W.toEuclideanLin (K.toEuclideanLin x)
  rw [← toEuclideanLin_mul_apply, he, toEuclideanLin_mul_apply]

omit [DecidableEq m] in
/-- Viscous scaling of the velocity and pressure weights preserves the
same mass-relative Schur interval. -/
theorem pcdOuter_viscousRayleighBounds {A : Matrix n n ℝ} {Q : Matrix m m ℝ}
    (hA : A.PosDef) (B : Matrix m n ℝ) {ν a : ℝ} (hν : 0 < ν)
    (hB : ∀ p : m → ℝ,
      a * (p ⬝ᵥ (Q *ᵥ p)) ≤ p ⬝ᵥ (Chapter03.stokesPressureSchur A B *ᵥ p) ∧
      p ⬝ᵥ (Chapter03.stokesPressureSchur A B *ᵥ p) ≤ 2 * (p ⬝ᵥ (Q *ᵥ p))) :
    ∀ p : m → ℝ,
      a * (p ⬝ᵥ ((ν⁻¹ • Q) *ᵥ p)) ≤ p ⬝ᵥ (Chapter03.stokesPressureSchur (ν • A) B *ᵥ p) ∧
      p ⬝ᵥ (Chapter03.stokesPressureSchur (ν • A) B *ᵥ p) ≤ 2 * (p ⬝ᵥ ((ν⁻¹ • Q) *ᵥ p)) := by
  have hνi : 0 < ν⁻¹ := inv_pos.mpr hν
  have hFinv : (ν • A)⁻¹ = ν⁻¹ • A⁻¹ :=
    Matrix.inv_smul' A (Units.mk0 ν hν.ne') ((isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hS : Chapter03.stokesPressureSchur (ν • A) B = ν⁻¹ • Chapter03.stokesPressureSchur A B := by
    simp only [Chapter03.stokesPressureSchur, hFinv, Matrix.mul_smul, Matrix.smul_mul]
  intro p
  rw [hS]
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
  obtain ⟨hlo, hhi⟩ := hB p
  exact ⟨by rw [← mul_assoc, mul_comm a ν⁻¹, mul_assoc]
            exact mul_le_mul_of_nonneg_left hlo hνi.le,
          by rw [← mul_assoc, mul_comm 2 ν⁻¹, mul_assoc]
             exact mul_le_mul_of_nonneg_left hhi hνi.le⟩

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
private theorem inverse_mul_invSqrt_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M W : Matrix ι ι ℝ} (hW : IsUnit W) (h : W * W = M⁻¹) : M⁻¹ * W⁻¹ = W := by
  rw [← h, Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW), Matrix.mul_one]

set_option maxHeartbeats 3200000 in
-- Track the same inverse square roots in the two right-preconditioned blocks.
/-- The exact right-preconditioned Stokes matrix, in its scaled residual
coordinates, has identity velocity block and pressure block $DD^T$.
Here $D$ is the stiffness- and pressure-normalized physical divergence. -/
theorem pcdOuter_rightTriangular_scaled {F : Matrix n n ℝ} {P : Matrix m m ℝ}
    (hF : F.PosDef) (hP : P.PosDef) (B : Matrix m n ℝ) :
    let K := navierStokesSystemMatrix F B 0
    let M := navierStokesBlockTriangular F B P
    let W := pcdOuterResidualScaling F P
    let D := Chapter03.stokesWhitenedDivergence F B P
    W * (K * M⁻¹) * W⁻¹ = fromBlocks 1 0 D (D * Dᵀ) := by
  intro K M W D
  let V := (CFC.sqrt F)⁻¹
  let Q := (CFC.sqrt P)⁻¹
  obtain ⟨hV, _, _, hV₂⟩ := pcdOuterInverseSqrt_spec hF
  obtain ⟨hQ, _, _, hQ₂⟩ := pcdOuterInverseSqrt_spec hP
  have hFv : F⁻¹ * V⁻¹ = V := inverse_mul_invSqrt_inv hV hV₂
  have hPq : P⁻¹ * Q⁻¹ = Q := inverse_mul_invSqrt_inv hQ hQ₂
  have hV1 := mul_nonsing_inv V ((isUnit_iff_isUnit_det _).mp hV)
  have hD := Chapter03.stokesPressureSchur_whitened hF hP B
  have hR := navierStokes_rightPreconditioned_blockTriangular (C := (0 : Matrix m m ℝ))
    (B := B) hF.isUnit hP.isUnit
  change W * (K * M⁻¹) * W⁻¹ = _
  rw [show K * M⁻¹ = _ from hR]
  change fromBlocks V 0 0 Q *
      fromBlocks 1 0 (B * F⁻¹) (navierStokesSchurComplement F B 0 * P⁻¹) *
      (fromBlocks V 0 0 Q)⁻¹ = _
  rw [inv_fromBlocks_diag_of_isUnit hV hQ]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    Matrix.mul_one]
  rw [hV1]
  change fromBlocks (1 : Matrix n n ℝ) 0 (Q * (B * F⁻¹) * V⁻¹)
    (Q * (navierStokesSchurComplement F B 0 * P⁻¹) * Q⁻¹) = _
  simp only [Matrix.mul_assoc]
  rw [hFv, hPq]
  simp only [navierStokesSchurComplement, add_zero]
  have hl : Q * (B * V) = D := (Matrix.mul_assoc Q B V).symm
  have hr : Q * (Chapter03.stokesPressureSchur F B * Q) = D * Dᵀ :=
    (Matrix.mul_assoc Q (Chapter03.stokesPressureSchur F B) Q).symm.trans hD
  change Q * (B * F⁻¹ * Bᵀ * Q) = D * Dᵀ at hr
  rw [hl, hr]

set_option maxHeartbeats 2500000 in
-- Transfer the physical pressure mass bounds through the same congruence.
/-- A mass-relative Schur interval becomes an ordinary quadratic interval
for the pressure block of the scaled right system. -/
theorem pcdOuter_normalizedSchurBounds {F : Matrix n n ℝ} {P : Matrix m m ℝ}
    (hF : F.PosDef) (hP : P.PosDef) (B : Matrix m n ℝ) {a b : ℝ}
    (hS : ∀ p : m → ℝ,
      a * (p ⬝ᵥ (P *ᵥ p)) ≤ p ⬝ᵥ (Chapter03.stokesPressureSchur F B *ᵥ p) ∧
      p ⬝ᵥ (Chapter03.stokesPressureSchur F B *ᵥ p) ≤ b * (p ⬝ᵥ (P *ᵥ p))) :
    let D := Chapter03.stokesWhitenedDivergence F B P
    ∀ q : m → ℝ, a * (q ⬝ᵥ q) ≤ q ⬝ᵥ ((D * Dᵀ) *ᵥ q) ∧
      q ⬝ᵥ ((D * Dᵀ) *ᵥ q) ≤ b * (q ⬝ᵥ q) := by
  intro D q
  let Q := (CFC.sqrt P)⁻¹
  obtain ⟨_, hQt, hQQ, _⟩ := pcdOuterInverseSqrt_spec hP
  let p := Q *ᵥ q
  have hprod (S : Matrix m m ℝ) : q ⬝ᵥ ((Q * S * Q) *ᵥ q) = p ⬝ᵥ (S *ᵥ p) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, hQt]
  have hmass : p ⬝ᵥ (P *ᵥ p) = q ⬝ᵥ q := by
    rw [← hprod P, hQQ, one_mulVec]
  have hschur : q ⬝ᵥ ((D * Dᵀ) *ᵥ q) = p ⬝ᵥ (Chapter03.stokesPressureSchur F B *ᵥ p) := by
    rw [← Chapter03.stokesPressureSchur_whitened hF hP B]
    exact hprod _
  rw [hschur, ← hmass]
  exact hS p

end
end ElmanSilvesterWathen.Chapter09
