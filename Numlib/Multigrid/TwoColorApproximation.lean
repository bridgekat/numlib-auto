/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.OperatorNorm

/-! # Inverse approximation with matrix-dependent two-color transfer -/

open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

noncomputable section

variable {f c : Type*} [Fintype f] [Fintype c] [DecidableEq f] [DecidableEq c]

private theorem shiftedContraction_inverse (K : Matrix f f ℝ) {a δ : ℝ}
    (ha : 0 ≤ a) (hδ : 0 < δ) (hK : ‖K‖ ≤ a) :
    let A := (a + δ) • (1 : Matrix f f ℝ) - K
    IsUnit A ∧ ‖A⁻¹‖ ≤ δ⁻¹ := by
  intro A
  have hbound (x : EuclideanSpace ℝ f) : δ * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
    have hKx := (norm_toEuclideanLin_apply_le K x).trans
      (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
    have hsum : A.toEuclideanLin x + K.toEuclideanLin x = (a + δ) • x := by
      simp only [A, map_sub, LinearMap.sub_apply, toEuclideanLin_smul_apply,
        toEuclideanLin_one_apply, sub_add_cancel]
    have htri := norm_add_le (A.toEuclideanLin x) (K.toEuclideanLin x)
    rw [hsum, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a + δ)] at htri
    nlinarith
  have hu : IsUnit A := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨x, hx, hAx⟩ := exists_mulVec_eq_zero_iff.2 hdet
    have hb := hbound (WithLp.toLp 2 x)
    rw [toEuclideanLin_toLp, hAx, WithLp.toLp_zero, norm_zero] at hb
    exact (not_lt_of_ge hb) (mul_pos hδ (norm_pos_iff.mpr (fun h => hx
      ((WithLp.equiv 2 (f → ℝ)).symm.injective h))))
  refine ⟨hu, l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ (inv_nonneg.mpr hδ.le) ?_⟩
  intro x
  have h := hbound (A⁻¹.toEuclideanLin x)
  rw [toEuclideanLin_mul_nonsing_inv_apply hu] at h
  exact (le_inv_mul_iff₀ hδ).2 h

private theorem unshifted_mul_shiftedInverse_norm (K : Matrix f f ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hK : ‖K‖ ≤ 1) :
    let T := 1 - K
    let A := T + δ • (1 : Matrix f f ℝ)
    ‖T * A⁻¹‖ ≤ min 1 (2 / δ) := by
  intro T A
  have hA : A = (1 + δ) • (1 : Matrix f f ℝ) - K := by
    simp only [A, T, add_smul, one_smul]
    abel
  obtain ⟨hu, hi⟩ := shiftedContraction_inverse K zero_le_one hδ hK
  rw [← hA] at hu hi
  refine le_min ?_ ?_
  · refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ zero_le_one fun x => ?_
    let y := A⁻¹.toEuclideanLin x
    have hKy := (norm_toEuclideanLin_apply_le K y).trans
      (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
    have hacc : 0 ≤ ⟪T.toEuclideanLin y, y⟫_ℝ := by
      rw [show T = 1 - K from rfl, map_sub, LinearMap.sub_apply,
        toEuclideanLin_one_apply, inner_sub_left, real_inner_self_eq_norm_sq]
      have hinner := (real_inner_le_norm (K.toEuclideanLin y) y).trans
        (mul_le_mul_of_nonneg_right hKy (norm_nonneg _))
      simpa only [one_mul, ← sq, sub_nonneg] using hinner
    have hcross : 0 ≤ ⟪T.toEuclideanLin y, δ • y⟫_ℝ := by
      rw [real_inner_smul_right]
      exact mul_nonneg hδ.le hacc
    have hy : T.toEuclideanLin y + δ • y = x := by
      have h := toEuclideanLin_mul_nonsing_inv_apply hu x
      simpa only [A, map_add, LinearMap.add_apply, toEuclideanLin_smul_apply,
        toEuclideanLin_one_apply] using h
    rw [toEuclideanLin_mul_apply, one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    change ‖T.toEuclideanLin y‖ ^ 2 ≤ ‖x‖ ^ 2
    rw [← hy, norm_add_sq_real]
    nlinarith [sq_nonneg ‖δ • y‖]
  · have h1 : ‖(1 : Matrix f f ℝ)‖ ≤ 1 :=
      l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one (by simp)
    have hT : ‖T‖ ≤ 2 := by
      change ‖1 - K‖ ≤ 2
      linarith [norm_sub_le (1 : Matrix f f ℝ) K]
    calc
      ‖T * A⁻¹‖ ≤ ‖T‖ * ‖A⁻¹‖ := l2_opNorm_mul _ _
      _ ≤ 2 * δ⁻¹ := mul_le_mul hT hi (norm_nonneg _) (by norm_num)
      _ = 2 / δ := by rw [div_eq_mul_inv]

private theorem twoColor_transfer_identities (J : Matrix c f ℝ) (K : Matrix f f ℝ)
    (hJ : J * Jᵀ = 1) (hcross : (Jᵀ * J) * K = K * (1 - Jᵀ * J)) :
    let E := Jᵀ * J
    let T := 1 - K
    let P := (1 + K) * Jᵀ
    let R := (1 / 2 : ℝ) • (J * (1 + K))
    let Tc := R * T * P
    Tc = (1 / 2 : ℝ) • (1 - J * (K * K) * Jᵀ) ∧
      Tc * J = R * T ∧ 1 - P * J = (1 - E) * T ∧
      J - R = (1 / 2 : ℝ) • (J * T) := by
  intro E T P R Tc
  change E * K = K * (1 - E) at hcross
  have hJt : E * Jᵀ = Jᵀ := by
    rw [show E = Jᵀ * J from rfl, Matrix.mul_assoc, hJ, Matrix.mul_one]
  have hJE : J * E = J := by
    rw [show E = Jᵀ * J from rfl, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have hflip : (1 - E) * K = K * E := by
    rw [Matrix.sub_mul, Matrix.one_mul, hcross, Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel]
  have hcomm : E * (K * K) = (K * K) * E := by
    rw [← Matrix.mul_assoc, hcross, Matrix.mul_assoc, hflip, Matrix.mul_assoc]
  have hJodd : J * K * Jᵀ = 0 := by
    calc
      _ = (J * E) * K * Jᵀ := by rw [hJE]
      _ = J * (K * (1 - E)) * Jᵀ := by rw [Matrix.mul_assoc J, hcross]
      _ = 0 := by
        rw [Matrix.mul_assoc J (K * (1 - E)), Matrix.mul_assoc K, Matrix.sub_mul,
          Matrix.one_mul, hJt, sub_self, Matrix.mul_zero, Matrix.mul_zero]
  have hJP : J * P = 1 := by
    simp only [P, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
      hJ, hJodd, add_zero]
  have hRT : R * T = (1 / 2 : ℝ) • (J * (1 - K * K)) := by
    have h : (1 + K) * (1 - K) = 1 - K * K := by noncomm_ring
    change ((1 / 2 : ℝ) • (J * (1 + K))) * (1 - K) = _
    rw [Matrix.smul_mul, Matrix.mul_assoc, h]
  have hRTE : R * T * E = R * T := by
    have h : (1 - K * K) * E = E * (1 - K * K) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hcomm]
    rw [hRT, Matrix.smul_mul, Matrix.mul_assoc, h, ← Matrix.mul_assoc, hJE]
  have hTc : Tc = (R * T) * Jᵀ := by
    change (R * T) * P = (R * T) * Jᵀ
    have hEP : E * P = Jᵀ := by
      rw [show E = Jᵀ * J from rfl, Matrix.mul_assoc, hJP, Matrix.mul_one]
    calc
      _ = (R * T * E) * P := by rw [hRTE]
      _ = (R * T) * Jᵀ := by rw [Matrix.mul_assoc, hEP]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hTc, hRT, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hJ]
  · rw [hTc, Matrix.mul_assoc]
    exact hRTE
  · change 1 - ((1 + K) * Jᵀ) * J = (1 - E) * (1 - K)
    rw [Matrix.mul_assoc, show Jᵀ * J = E from rfl, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hflip]
    abel
  · change J - (1 / 2 : ℝ) • (J * (1 + K)) = (1 / 2 : ℝ) • (J * (1 - K))
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, smul_add, smul_sub]
    module

/-- For a contractive off-diagonal stencil between two complementary
colors, the matrix-dependent two-grid inverse defect factors through
the unshifted stencil applied to the fine solution. The reaction shift is
kept unchanged on the coarse level. -/
theorem twoColor_inverseDefect_factor (J : Matrix c f ℝ) (K : Matrix f f ℝ) (δ : ℝ)
    (hJ : J * Jᵀ = 1) (hcross : (Jᵀ * J) * K = K * (1 - Jᵀ * J)) :
    let T := 1 - K
    let P := (1 + K) * Jᵀ
    let R := (1 / 2 : ℝ) • (J * (1 + K))
    let A := T + δ • (1 : Matrix f f ℝ)
    let Ac := R * T * P + δ • (1 : Matrix c c ℝ)
    IsUnit A → IsUnit Ac →
      A⁻¹ - P * Ac⁻¹ * R =
        ((1 - Jᵀ * J) + (δ / 2) • (P * Ac⁻¹ * J)) * (T * A⁻¹) := by
  intro T P R A Ac hA hAc
  obtain ⟨_, hTc, hPJ, hJR⟩ := twoColor_transfer_identities J K hJ hcross
  change R * T * P * J = R * T at hTc
  change 1 - P * J = (1 - Jᵀ * J) * T at hPJ
  change J - R = (1 / 2 : ℝ) • (J * T) at hJR
  have hcoarse : Ac * J - R * A = (δ / 2) • (J * T) := by
    change (R * T * P + δ • (1 : Matrix c c ℝ)) * J -
      R * (T + δ • (1 : Matrix f f ℝ)) = _
    have h₁ : (δ • (1 : Matrix c c ℝ)) * J = δ • J := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    have h₂ : R * (δ • (1 : Matrix f f ℝ)) = δ • R := by
      rw [Matrix.mul_smul, Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.mul_add R, h₁, h₂, hTc]
    rw [add_sub_add_left_eq_sub, ← smul_sub, hJR, smul_smul]
    congr 1
    ring
  have hc := nonsing_inv_mul Ac ((isUnit_iff_isUnit_det _).1 hAc)
  have hf := mul_nonsing_inv A ((isUnit_iff_isUnit_det _).1 hA)
  have hgroup : 1 - P * Ac⁻¹ * R * A =
      (1 - P * J) + (P * Ac⁻¹) * (Ac * J - R * A) := by
    have hp : (P * Ac⁻¹) * (Ac * J) = P * J := by
      rw [Matrix.mul_assoc P, ← Matrix.mul_assoc Ac⁻¹ Ac J, hc, Matrix.one_mul]
    rw [Matrix.mul_sub, hp, ← Matrix.mul_assoc _ R A]
    abel
  calc
    _ = (1 - P * Ac⁻¹ * R * A) * A⁻¹ := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc _ A, hf, Matrix.mul_one]
    _ = _ := by
      rw [hgroup, hPJ, hcoarse]
      simp only [Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- The two-color approximation bound is at most $2min(1,2/delta)$ in
Euclidean operator norm. It holds for every size, with a positive fine
and coarse reaction shift and a contractive off-diagonal stencil. -/
theorem twoColor_inverseDefect_bound (J : Matrix c f ℝ) (K : Matrix f f ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hJ : J * Jᵀ = 1) (hK : ‖K‖ ≤ 1)
    (hcross : (Jᵀ * J) * K = K * (1 - Jᵀ * J)) :
    let T := 1 - K
    let P := (1 + K) * Jᵀ
    let R := (1 / 2 : ℝ) • (J * (1 + K))
    let A := T + δ • (1 : Matrix f f ℝ)
    let Ac := R * T * P + δ • (1 : Matrix c c ℝ)
    IsUnit A ∧ IsUnit Ac ∧ ‖A⁻¹ - P * Ac⁻¹ * R‖ ≤ 2 * min 1 (2 / δ) := by
  intro T P R A Ac
  have hJt : ‖Jᵀ‖ ≤ 1 := by
    apply l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, hJ]
  have hJn : ‖J‖ ≤ 1 := by
    rwa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] at hJt
  have hI : ‖(1 : Matrix f f ℝ)‖ ≤ 1 :=
    l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one (by simp)
  have hP : ‖P‖ ≤ 2 := by
    apply (l2_opNorm_mul _ _).trans
    calc
      ‖(1 : Matrix f f ℝ) + K‖ * ‖Jᵀ‖ ≤ 2 * 1 := by
        exact mul_le_mul (by linarith [norm_add_le (1 : Matrix f f ℝ) K])
          hJt (norm_nonneg _) (by norm_num)
      _ = 2 := mul_one _
  have hproj : IsStarProjection (Jᵀ * J) := by
    rw [isStarProjection_iff']
    constructor
    · rw [← Matrix.mul_assoc _ Jᵀ J, Matrix.mul_assoc Jᵀ J Jᵀ, hJ, Matrix.mul_one]
    · change (Jᵀ * J)ᴴ = Jᵀ * J
      rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  have hQ : ‖(1 : Matrix f f ℝ) - Jᵀ * J‖ ≤ 1 :=
    IsStarProjection.norm_le _ hproj.one_sub
  have hkc : ‖(1 / 2 : ℝ) • (J * (K * K) * Jᵀ)‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    have h1 : ‖K * K‖ ≤ 1 :=
      (l2_opNorm_mul _ _).trans (by
        simpa only [one_mul] using mul_le_mul hK hK (norm_nonneg _) zero_le_one)
    have h2 : ‖J * (K * K)‖ ≤ 1 :=
      (l2_opNorm_mul _ _).trans (by
        simpa only [one_mul] using mul_le_mul hJn h1 (norm_nonneg _) zero_le_one)
    have h3 : ‖J * (K * K) * Jᵀ‖ ≤ 1 :=
      (l2_opNorm_mul _ _).trans (by
        simpa only [one_mul] using mul_le_mul h2 hJt (norm_nonneg _) zero_le_one)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  obtain ⟨hA, _⟩ := shiftedContraction_inverse K zero_le_one hδ hK
  have hA' : IsUnit A := by
    convert hA using 1
    simp only [A, T, add_smul, one_smul]
    abel
  have hAc' : Ac = (1 / 2 + δ) • (1 : Matrix c c ℝ) -
      (1 / 2 : ℝ) • (J * (K * K) * Jᵀ) := by
    have he := (twoColor_transfer_identities J K hJ hcross).1
    change R * T * P = _ at he
    rw [show Ac = R * T * P + δ • 1 from rfl, he, smul_sub, add_smul]
    abel
  obtain ⟨hAc, hAi⟩ := shiftedContraction_inverse _ (by norm_num : 0 ≤ (1 / 2 : ℝ)) hδ hkc
  rw [← hAc'] at hAc hAi
  refine ⟨hA', hAc, ?_⟩
  rw [twoColor_inverseDefect_factor J K δ hJ hcross hA' hAc]
  apply (l2_opNorm_mul _ _).trans
  have hterm : ‖(δ / 2) • (P * Ac⁻¹ * J)‖ ≤ 1 := by
    have hprod : ‖P * Ac⁻¹‖ ≤ 2 * δ⁻¹ :=
      (l2_opNorm_mul _ _).trans (mul_le_mul hP hAi (norm_nonneg _) (by norm_num))
    have hprod' : ‖P * Ac⁻¹ * J‖ ≤ 2 * δ⁻¹ := by
      simpa only [mul_one] using (l2_opNorm_mul _ _).trans
        (mul_le_mul hprod hJn (norm_nonneg _) (by positivity : 0 ≤ 2 * δ⁻¹))
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ δ / 2)]
    calc
      _ ≤ (δ / 2) * (2 * δ⁻¹) := mul_le_mul_of_nonneg_left hprod' (by positivity)
      _ = 1 := by field_simp
  have hsum : ‖(1 - Jᵀ * J) + (δ / 2) • (P * Ac⁻¹ * J)‖ ≤ 2 := by
    linarith [norm_add_le (1 - Jᵀ * J) ((δ / 2) • (P * Ac⁻¹ * J))]
  exact mul_le_mul hsum (unshifted_mul_shiftedInverse_norm K hδ hK) (norm_nonneg _) (by norm_num)

end

end Matrix
