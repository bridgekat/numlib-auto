/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.OperatorNorm
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterScaling

/-!
# Energy and mass operator norms in the scaled outer coordinates
-/

namespace ElmanSilvesterWathen.Chapter09

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "E" => EuclideanSpace ℝ n
local macro "enorm" ppSpace A:term:max ppSpace x:term:max : term =>
  `(Real.sqrt ($x ⬝ᵥ ($A *ᵥ $x)))

/-- The positive square root is a symmetric unit and its square is the
weight matrix. -/
theorem pcdOuterSqrt_spec {A : Matrix n n ℝ} (hA : A.PosDef) :
    let R := CFC.sqrt A
    IsUnit R ∧ Rᵀ = R ∧ R * R = A := by
  have hr := CFC.sqrt_mul_sqrt_self A (nonneg_iff_posSemidef.mpr hA.posSemidef)
  exact ⟨isUnit_of_mul_isUnit_left (hr ▸ hA.isUnit),
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isSymm.eq, hr⟩

set_option linter.unusedDecidableInType false in
-- The square root uses the finite matrix order and its decidable indices.
/-- Its action carries the coefficient energy norm to the Euclidean norm. -/
theorem pcdOuterSqrt_norm_mulVec {A : Matrix n n ℝ} (hA : A.PosDef) (x : n → ℝ) :
    ‖WithLp.toLp 2 (CFC.sqrt A *ᵥ x)‖ = enorm A x := by
  let R := CFC.sqrt A
  obtain ⟨_, hRt, hR⟩ := pcdOuterSqrt_spec hA
  have hp : (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
    have h : x ⬝ᵥ (Rᵀ *ᵥ (R *ᵥ x)) = (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := by
      exact dotProduct_transpose_mulVec R x (R *ᵥ x)
    rw [← h, mulVec_mulVec, hRt, hR]
  change ‖WithLp.toLp 2 (R *ᵥ x)‖ = _
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (R *ᵥ x))),
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial, hp]

omit [DecidableEq n] in
/-- Scaling the weight matrix scales its coefficient norm by the square
root of the scalar. -/
theorem pcdOuterEnergyNorm_smul (A : Matrix n n ℝ) (x : n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    enorm (r • A) x = Real.sqrt r * enorm A x := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Real.sqrt_mul hr]

/-- Conjugating transport by the mass square root gives exactly the
operator bound in the original coefficient mass norm. -/
theorem pcdOuterNormalizedTransport_norm_le {A : Matrix n n ℝ} (hA : A.PosDef)
    (T : Matrix n n ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : n → ℝ, enorm A (T *ᵥ x) ≤ c * enorm A x) :
    ‖CFC.sqrt A * T * (CFC.sqrt A)⁻¹‖ ≤ c := by
  let R := CFC.sqrt A
  obtain ⟨hu, _, _⟩ := pcdOuterSqrt_spec hA
  apply l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ hc
  intro x
  let y := R⁻¹ *ᵥ WithLp.ofLp x
  have hy : R *ᵥ y = WithLp.ofLp x := mulVec_nonsing_inv_mulVec hu _
  have he : enorm A y = ‖x‖ := by
    rw [← pcdOuterSqrt_norm_mulVec hA y, hy, WithLp.toLp_ofLp]
  change ‖(R * T * R⁻¹).toEuclideanLin x‖ ≤ _
  rw [toEuclideanLin_apply, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  change ‖WithLp.toLp 2 (R *ᵥ (T *ᵥ y))‖ ≤ _
  calc
    _ = enorm A (T *ᵥ y) := pcdOuterSqrt_norm_mulVec hA _
    _ ≤ c * enorm A y := h y
    _ = _ := by rw [he]

set_option maxHeartbeats 1500000 in
-- The bilinear form acts between two vectors scaled by the same inverse square root.
/-- The operator norm of a normalized bilinear form is bounded by its
original energy continuity constant. -/
theorem pcdOuterNormalizedForm_norm_le {A : Matrix n n ℝ} (hA : A.PosDef)
    (N : Matrix n n ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y : n → ℝ, |y ⬝ᵥ (N *ᵥ x)| ≤ c * enorm A x * enorm A y) :
    ‖(CFC.sqrt A)⁻¹ * N * (CFC.sqrt A)⁻¹‖ ≤ c := by
  let R := CFC.sqrt A
  let W := R⁻¹
  obtain ⟨hR, _, _⟩ := pcdOuterSqrt_spec hA
  have hWt : Wᵀ = W := (pcdOuterInverseSqrt_spec hA).2.1
  let L := W * N * W
  have hE (p : E) : enorm A (W *ᵥ WithLp.ofLp p) = ‖p‖ := by
    rw [← pcdOuterSqrt_norm_mulVec hA, mulVec_nonsing_inv_mulVec hR, WithLp.toLp_ofLp]
  have hpair (p q : E) : |⟪L.toEuclideanLin p, q⟫_ℝ| ≤ c * ‖p‖ * ‖q‖ := by
    have hq : |WithLp.ofLp q ⬝ᵥ (L *ᵥ WithLp.ofLp p)| =
        |(W *ᵥ WithLp.ofLp q) ⬝ᵥ (N *ᵥ (W *ᵥ WithLp.ofLp p))| := by
      congr 1
      dsimp only [L]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      let z := N *ᵥ (W *ᵥ WithLp.ofLp p)
      calc
        WithLp.ofLp q ⬝ᵥ (W *ᵥ z) = WithLp.ofLp q ⬝ᵥ (Wᵀ *ᵥ z) := by rw [hWt]
        _ = (W *ᵥ WithLp.ofLp q) ⬝ᵥ z :=
          (dotProduct_transpose_mulVec W _ z).trans (dotProduct_comm _ _)
    rw [toEuclideanLin_apply, ← WithLp.toLp_ofLp 2 q, EuclideanSpace.inner_toLp_toLp, star_trivial,
      WithLp.ofLp_toLp, hq]
    exact (h _ _).trans_eq (by rw [hE p, hE q])
  apply l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ hc
  intro p
  change ‖L.toEuclideanLin p‖ ≤ c * ‖p‖
  by_cases hp : L.toEuclideanLin p = 0
  · rw [hp, norm_zero]
    exact mul_nonneg hc (norm_nonneg _)
  have hh := hpair p (L.toEuclideanLin p)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), pow_two] at hh
  exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hp)

end
end ElmanSilvesterWathen.Chapter09
