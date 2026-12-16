/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import NumlibSurface.Texts.Ye.Chapter09.Section02
import Numlib.Analysis.Normed.Lp.PiLp

/-!
# Ye, Section 9.2.3: The P-matrix number and least symmetric eigenvalue

A compact unit sphere gives a positive uniform coordinate margin for
the P-matrix sign property. The least eigenvalue gives the separate
lower bound on the quadratic form.
-/

open Matrix WithLp Set Metric
open scoped RealInnerProductSpace

namespace Ye

variable {n : Type*} [Fintype n]

/-- **§9.2.3** of [ye1997interior]. The largest coordinate product with
the transposed matrix image. -/
noncomputable def pMatrixCoordinateMaximum [Nonempty n] (M : Matrix n n ℝ)
    (x : EuclideanSpace ℝ n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i * (Mᵀ *ᵥ ofLp x) i)

/-- **Proposition 9.17** of [ye1997interior]. The P-matrix number of the
transpose, obtained by normalizing vectors onto the Euclidean unit sphere. -/
noncomputable def pMatrixNumber [Nonempty n] (M : Matrix n n ℝ) : ℝ :=
  sInf (pMatrixCoordinateMaximum M '' sphere (0 : EuclideanSpace ℝ n) 1)

private theorem pMatrixNumber_isMinOn [Nonempty n] (M : Matrix n n ℝ) :
    ∃ x ∈ sphere (0 : EuclideanSpace ℝ n) 1,
      pMatrixCoordinateMaximum M x = pMatrixNumber M ∧
      IsMinOn (pMatrixCoordinateMaximum M) (sphere (0 : EuclideanSpace ℝ n) 1) x := by
  let S := sphere (0 : EuclideanSpace ℝ n) 1
  let F := pMatrixCoordinateMaximum M
  have hS : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hcompact : IsCompact S := isCompact_sphere _ _
  have hF : Continuous F := by
    apply Continuous.finset_sup'_apply Finset.univ_nonempty
    intro i _
    change Continuous (fun v : EuclideanSpace ℝ n ↦ v i * (Mᵀ *ᵥ ofLp v) i)
    have h₁ : Continuous (fun v : EuclideanSpace ℝ n ↦ v i) := PiLp.continuous_apply 2 _ i
    have hf (v : EuclideanSpace ℝ n) : (Mᵀ *ᵥ ofLp v) i = ∑ j, M j i * v j := rfl
    simp_rw [hf]
    exact h₁.mul (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
      (PiLp.continuous_apply 2 _ j))
  obtain ⟨x, hx, hmin⟩ := hcompact.exists_isMinOn hS hF.continuousOn
  refine ⟨x, hx, le_antisymm ?_ ?_, hmin⟩
  · exact le_csInf (hS.image _) fun _ ⟨y, hy, he⟩ ↦ he ▸ hmin hy
  · have hb : BddBelow (F '' S) := ⟨F x, fun _ ⟨y, hy, he⟩ ↦ he ▸ hmin hy⟩
    exact csInf_le hb ⟨x, hx, rfl⟩

/-- **Proposition 9.17** of [ye1997interior]. The number is strictly
positive for every P-matrix. -/
theorem pMatrixNumber_pos [Nonempty n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsPMatrix M) : 0 < pMatrixNumber M := by
  have hMt : IsPMatrix Mᵀ := by
    intro S
    rw [← transpose_submatrix, det_transpose]
    exact hM S
  obtain ⟨x, hx, he, _⟩ := pMatrixNumber_isMinOn M
  have hx' : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx
  have hx₀ : ofLp x ≠ 0 := by
    intro h
    have hzero : x = 0 := by
      rw [← toLp_ofLp 2 x, h, toLp_zero]
    simp [hzero] at hx'
  obtain ⟨i, hi⟩ := (hasPositivePrincipalMinors_iff_mulVec_sign Mᵀ).mp hMt _ hx₀
  rw [← he]
  exact hi.trans_le (Finset.le_sup' (fun j ↦ ofLp x j * (Mᵀ *ᵥ ofLp x) j) (Finset.mem_univ i))

/-- **Lemma 9.19** of [ye1997interior]. At least one coordinate product
has the uniform lower bound given by the P-matrix number. -/
theorem pMatrixNumber_coordinate_bound [Nonempty n] (M : Matrix n n ℝ) (v : n → ℝ) :
    ∃ i, pMatrixNumber M * ‖(toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 ≤ v i * (Mᵀ *ᵥ v) i := by
  by_cases hv : v = 0
  · obtain ⟨i⟩ := ‹Nonempty n›
    exact ⟨i, by simp [hv]⟩
  let V : EuclideanSpace ℝ n := toLp 2 v
  let r := ‖V‖
  have hr : 0 < r := norm_pos_iff.mpr (by simpa [V] using hv)
  let x := r⁻¹ • V
  have hx : x ∈ sphere (0 : EuclideanSpace ℝ n) 1 := by
    rw [mem_sphere, dist_zero_right, show x = r⁻¹ • V from rfl, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_cancel₀ hr.ne']
  obtain ⟨y, _, hy, hmin⟩ := pMatrixNumber_isMinOn M
  have hbound : pMatrixNumber M ≤ pMatrixCoordinateMaximum M x := hy ▸ hmin hx
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset n))
    Finset.univ_nonempty (fun i ↦ x i * (Mᵀ *ᵥ ofLp x) i)
  have hcoord : pMatrixNumber M ≤ x i * (Mᵀ *ᵥ ofLp x) i := hbound.trans_eq hi
  have he : ofLp x = r⁻¹ • v := by rfl
  change pMatrixNumber M ≤ ofLp x i * (Mᵀ *ᵥ ofLp x) i at hcoord
  rw [he, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hcoord
  refine ⟨i, ?_⟩
  change pMatrixNumber M * r ^ 2 ≤ _
  rcases mul_le_mul_of_nonneg_right hcoord (sq_nonneg r) with h
  have hcancel : (r⁻¹ * v i * (r⁻¹ * (Mᵀ *ᵥ v) i)) * r ^ 2 = v i * (Mᵀ *ᵥ v) i := by
    field_simp [hr.ne']
  rwa [hcancel] at h

/-- **Proposition 9.17** of [ye1997interior]. The real symmetric part of
the LCP coefficient matrix. -/
noncomputable def lcpSymmetricPart (M : Matrix n n ℝ) : Matrix n n ℝ := (1 / 2 : ℝ) • (M + Mᵀ)

omit [Fintype n] in
/-- The matrix used for the least eigenvalue in Proposition 9.17 is real Hermitian. -/
theorem lcpSymmetricPart_isHermitian (M : Matrix n n ℝ) : (lcpSymmetricPart M).IsHermitian := by
  unfold IsHermitian lcpSymmetricPart
  rw [conjTranspose_eq_transpose_of_trivial, transpose_smul, transpose_add,
    transpose_transpose, add_comm Mᵀ M]

/-- **Proposition 9.17** of [ye1997interior]. The least eigenvalue of
the real symmetric part. -/
noncomputable def lcpLeastSymmetricEigenvalue [Nonempty n] [DecidableEq n] (M : Matrix n n ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (lcpSymmetricPart_isHermitian M).eigenvalues

/-- **Lemma 9.19** of [ye1997interior]. The least symmetric eigenvalue
bounds the transposed quadratic form from below. -/
theorem lcpLeastSymmetricEigenvalue_mul_norm_sq_le [Nonempty n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : n → ℝ) :
    lcpLeastSymmetricEigenvalue M * ‖(toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 ≤
      v ⬝ᵥ (Mᵀ *ᵥ v) := by
  let A := lcpSymmetricPart M
  let eig := (lcpSymmetricPart_isHermitian M).eigenvalues
  let lmin := lcpLeastSymmetricEigenvalue M
  let lmax := Finset.univ.sup' Finset.univ_nonempty eig
  have heig (i : n) : eig i ∈ Icc lmin lmax :=
    ⟨Finset.inf'_le _ (Finset.mem_univ i), Finset.le_sup' _ (Finset.mem_univ i)⟩
  have hbound := (lcpSymmetricPart_isHermitian M).isSymmetricBoundedBy_toEuclideanLin heig
  have h := hbound.le_re_inner (toLp 2 v)
  rw [toEuclideanLin_toLp, EuclideanSpace.inner_toLp_toLp, star_trivial, RCLike.re_to_real] at h
  have hquad : v ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ *ᵥ v) := by
    calc
      _ = (Mᵀ *ᵥ v) ⬝ᵥ v := by rw [dotProduct_mulVec, mulVec_transpose]
      _ = _ := dotProduct_comm _ _
  have hA : v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (Mᵀ *ᵥ v) := by
    simp only [A, lcpSymmetricPart, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add,
      hquad, smul_eq_mul]
    ring
  change lmin * ‖(toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 ≤ v ⬝ᵥ (A *ᵥ v) at h
  rwa [hA] at h

end Ye
