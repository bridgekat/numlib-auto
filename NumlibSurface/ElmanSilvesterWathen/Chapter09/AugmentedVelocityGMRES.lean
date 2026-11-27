/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.SchurComplement
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterEnergyNorms
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterInexact

/-! # Energy-preconditioned solves of the augmented Oseen velocity block -/

namespace ElmanSilvesterWathen.Chapter09

open Matrix Polynomial Krylov
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

section GradDiv

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- A pressure Schur upper bound transfers to the discrete grad–div
quadratic form with the same constant. -/
theorem augmentedVelocity_gradDiv_bound {A : Matrix n n ℝ} {T : Matrix m m ℝ}
    (hA : A.PosDef) (hT : T.PosDef) (B : Matrix m n ℝ) {c : ℝ} (hc : 0 < c)
    (hSchur : ∀ p : m → ℝ,
      p ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ p) ≤ c * (p ⬝ᵥ (T *ᵥ p))) :
    let G := Bᵀ * T⁻¹ * B
    G.PosSemidef ∧ ∀ x : n → ℝ, x ⬝ᵥ (G *ᵥ x) ≤ c * (x ⬝ᵥ (A *ᵥ x)) := by
  let _ := hT.isUnit.invertible
  have hAc : (c • A).PosDef := hA.smul hc
  let _ := hAc.isUnit.invertible
  have hInv : (c • A)⁻¹ = c⁻¹ • A⁻¹ :=
    Matrix.inv_smul' A (Units.mk0 c hc.ne') ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  let S := B * (c • A)⁻¹ * Bᵀ
  have hSpos : S.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hAc.inv.posSemidef.mul_mul_conjTranspose_same B
  have hSdiff : (T - S).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg (hT.isHermitian.sub hSpos.isHermitian)
    intro p
    simp only [star_trivial, S, hInv, Matrix.mul_smul, Matrix.smul_mul, sub_mulVec, smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    apply sub_nonneg.mpr
    rw [inv_mul_le_iff₀ hc]
    exact hSchur p
  have hblock : (fromBlocks (c • A) Bᵀ B T).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      (PosDef.fromBlocks₁₁ Bᵀ T hAc).mpr (by
        simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using hSdiff)
  have hG := (PosDef.fromBlocks₂₂ (c • A) Bᵀ hT).mp (by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using hblock)
  refine ⟨?_, fun x => ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using
      hT.inv.posSemidef.conjTranspose_mul_mul_same B
  · have hx := hG.dotProduct_mulVec_nonneg x
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, star_trivial,
      sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using hx

end GradDiv

section Convergence

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "E" => EuclideanSpace ℝ n

omit [DecidableEq n] in
private theorem dotProduct_self_norm_sq (x : n → ℝ) :
    x ⬝ᵥ x = ‖(WithLp.toLp 2 x : E)‖ ^ 2 := by
  simpa only [EuclideanSpace.inner_toLp_toLp_real] using
    real_inner_self_eq_norm_sq (WithLp.toLp 2 x : E)

private theorem augmentedVelocity_gmres_of_step (L : Matrix n n ℝ) {s q : ℝ} (hq : 0 ≤ q)
    (hs : ∀ x : E, ‖x - s • L.toEuclideanLin x‖ ≤ q * ‖x‖)
    {b x₀ x : E} {j : ℕ} (hx : IsMinResidualIterate L.toEuclideanLin b x₀ j x) :
    ‖b - L.toEuclideanLin x‖ ≤ q ^ j * ‖b - L.toEuclideanLin x₀‖ := by
  let p : ℝ[X] := 1 - C s * X
  have hd : p.natDegree ≤ 1 := by dsimp only [p]; compute_degree
  have hdj : (p ^ j).degree ≤ j := degree_le_of_natDegree_le
    (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left j hd))
  refine (hx.norm_residual_le_norm_aeval (p ^ j) hdj (by simp [p])).trans ?_
  generalize b - L.toEuclideanLin x₀ = r
  clear x₀ x b hx hdj
  have hp (v : E) : aeval L.toEuclideanLin p v = v - s • L.toEuclideanLin v := by
    simp [p, Algebra.algebraMap_eq_smul_one]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, hp, pow_succ']
    exact (hs _).trans
      ((mul_le_mul_of_nonneg_left ih hq).trans_eq (mul_assoc _ _ _).symm)

set_option maxHeartbeats 4600000 in
-- Combine the two normalized form estimates with the polynomial residual bound.
/-- An SPD response spectrally equivalent to the viscous stiffness
preconditions the full augmented Oseen velocity block. The rate depends
on the equivalence constants, viscosity, grad–div bound and wind
continuity constant. The weighted residual is that of the original
velocity system. -/
theorem augmentedVelocity_gmres_of_spectralEquivalence {A P G N : Matrix n n ℝ}
    (hA : A.PosDef) (hP : P.PosDef) (hG : G.PosSemidef) (hN : Nᵀ = -N)
    {a b c k ν γ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hν : 0 < ν) (hγ : 0 ≤ γ)
    (hAP : ∀ x : n → ℝ, a * (x ⬝ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ x) ∧
      x ⬝ᵥ (A *ᵥ x) ≤ b * (x ⬝ᵥ (P *ᵥ x)))
    (hGA : ∀ x : n → ℝ, x ⬝ᵥ (G *ᵥ x) ≤ c * (x ⬝ᵥ (A *ᵥ x)))
    (hNA : ∀ x y : n → ℝ, |y ⬝ᵥ (N *ᵥ x)| ≤
      k * √(x ⬝ᵥ (A *ᵥ x)) * √(y ⬝ᵥ (A *ᵥ y))) :
    let K := ν • A + N + γ • G
    let W := (CFC.sqrt P)⁻¹
    PCDInexactOuterGMRESBound K W P⁻¹
      (√(1 - ((ν * a) / ((ν + γ * c + k) * b)) ^ 2)) := by
  let K := ν • A + N + γ • G
  let W := (CFC.sqrt P)⁻¹
  let S := ν • A + γ • G
  let L := W * K * W
  let M := (ν + γ * c + k) * b
  let lower := ν * a
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hlower : 0 < lower := mul_pos hν ha
  have hLM : lower ≤ M := by dsimp [lower, M]; gcongr; linarith [mul_nonneg hγ hc]
  have hM : 0 < M := hlower.trans_le hLM
  obtain ⟨hW, hWt, hWP, hWW⟩ := pcdOuterInverseSqrt_spec hP
  change IsUnit W at hW
  change Wᵀ = W at hWt
  change W * P * W = 1 at hWP
  change W * W = P⁻¹ at hWW
  have hpull (X : Matrix n n ℝ) (x : n → ℝ) :
      x ⬝ᵥ ((W * X * W) *ᵥ x) = (W *ᵥ x) ⬝ᵥ (X *ᵥ (W *ᵥ x)) := by
    have hp := dotProduct_transpose_mulVec W x (X *ᵥ (W *ᵥ x))
    rw [hWt, dotProduct_comm (X *ᵥ (W *ᵥ x)) (W *ᵥ x)] at hp
    simpa only [mulVec_mulVec, Matrix.mul_assoc] using hp
  have hid (x : n → ℝ) : (W *ᵥ x) ⬝ᵥ (P *ᵥ (W *ᵥ x)) = x ⬝ᵥ x := by
    rw [← hpull, hWP, one_mulVec]
  have hskew (x : n → ℝ) : x ⬝ᵥ (N *ᵥ x) = 0 := by
    have hh := dotProduct_transpose_mulVec N x x
    rw [hN, neg_mulVec, dotProduct_neg] at hh
    linarith
  have hS : S.PosSemidef := (hA.posSemidef.smul hν.le).add (hG.smul hγ)
  have hSq (x : n → ℝ) : x ⬝ᵥ (S *ᵥ x) =
      ν * (x ⬝ᵥ (A *ᵥ x)) + γ * (x ⬝ᵥ (G *ᵥ x)) := by
    simp only [S, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hUp (x : n → ℝ) :
      x ⬝ᵥ (S *ᵥ x) ≤ ((ν + γ * c) * b) * (x ⬝ᵥ (P *ᵥ x)) := by
    rw [hSq]
    calc
      _ ≤ (ν + γ * c) * (x ⬝ᵥ (A *ᵥ x)) := by
        nlinarith only [mul_le_mul_of_nonneg_left (hGA x) hγ]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hAP x).2 (by positivity)
  have hSn : (W * S * W).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hWt] using
      hS.conjTranspose_mul_mul_same W
  have hdiff : (((ν + γ * c) * b) • (1 : Matrix n n ℝ) - W * S * W).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
      (((PosSemidef.one (n := n) (R := ℝ)).smul
        (show 0 ≤ (ν + γ * c) * b by positivity)).isHermitian.sub hSn.isHermitian)
    intro x
    simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hpull, sub_nonneg] using (hUp (W *ᵥ x)).trans_eq
        (congrArg (((ν + γ * c) * b) * ·) (hid x))
  have hOne : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
    apply l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ zero_le_one
    simp
  have hSo : ‖W * S * W‖ ≤ (ν + γ * c) * b := by
    refine (l2_opNorm_le_of_posSemidef_of_posSemidef_sub hSn hdiff).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hOne (by positivity : 0 ≤ (ν + γ * c) * b)
  have hNo : ‖W * N * W‖ ≤ k * b := by
    apply pcdOuterNormalizedForm_norm_le hP N (mul_nonneg hk hb.le)
    intro x y
    have hs (u : n → ℝ) :
        √(u ⬝ᵥ (A *ᵥ u)) ≤ √b * √(u ⬝ᵥ (P *ᵥ u)) := by
      rw [← Real.sqrt_mul hb.le]
      exact Real.sqrt_le_sqrt (hAP u).2
    exact (hNA x y).trans (by
      calc
        _ ≤ k * (√b * √(x ⬝ᵥ (P *ᵥ x))) * (√b * √(y ⬝ᵥ (P *ᵥ y))) := by
          gcongr <;> apply hs
        _ = _ := by
          rw [show k * (√b * √(x ⬝ᵥ (P *ᵥ x))) * (√b * √(y ⬝ᵥ (P *ᵥ y))) =
              k * (√b) ^ 2 * √(x ⬝ᵥ (P *ᵥ x)) * √(y ⬝ᵥ (P *ᵥ y)) by ring,
            Real.sq_sqrt hb.le])
  have hL : ‖L‖ ≤ M := by
    dsimp only [L]
    rw [show K = S + N by dsimp only [K, S]; abel]
    simp only [Matrix.mul_add, Matrix.add_mul]
    exact (norm_add_le _ _).trans ((add_le_add hSo hNo).trans_eq (by dsimp [M]; ring))
  have hquad (x : n → ℝ) : lower * (x ⬝ᵥ x) ≤ x ⬝ᵥ (L *ᵥ x) := by
    rw [show L = W * K * W from rfl, hpull, show K = S + N by dsimp only [K, S]; abel,
      add_mulVec, dotProduct_add, hskew, add_zero, hSq, ← hid x]
    have hg : 0 ≤ (W *ᵥ x) ⬝ᵥ (G *ᵥ (W *ᵥ x)) := by
      simpa only [star_trivial] using hG.dotProduct_mulVec_nonneg (W *ᵥ x)
    nlinarith only [mul_le_mul_of_nonneg_left (hAP (W *ᵥ x)).1 hν.le, mul_nonneg hγ hg]
  let q := √(1 - (lower / M) ^ 2)
  have hratio : 0 < lower / M := div_pos hlower hM
  have hratio₁ : lower / M ≤ 1 := (div_le_one hM).mpr hLM
  have hq0 : 0 ≤ 1 - (lower / M) ^ 2 := by
    nlinarith only [hratio.le, hratio₁, mul_nonneg hratio.le (sub_nonneg.mpr hratio₁)]
  have hq : q < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith only [sq_pos_of_pos hratio])
  let θ := lower / M ^ 2
  have hstep (x : E) : ‖x - θ • L.toEuclideanLin x‖ ≤ q * ‖x‖ := by
    have hn := (norm_toEuclideanLin_apply_le L x).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg x))
    have hn₂ := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hx := hquad (WithLp.ofLp x)
    rw [dotProduct_self_norm_sq, WithLp.toLp_ofLp,
      dotProduct_comm _ (L *ᵥ WithLp.ofLp x), ← EuclideanSpace.inner_toLp_toLp_real,
      ← toEuclideanLin_toLp, WithLp.toLp_ofLp] at hx
    rw [real_inner_comm] at hx
    have hθ : 0 ≤ θ := div_nonneg hlower.le (sq_nonneg M)
    have h₁ := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * θ by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hn₂ (sq_nonneg θ)
    have ht : 1 - 2 * θ * lower + θ ^ 2 * M ^ 2 = 1 - (lower / M) ^ 2 := by
      dsimp only [θ]
      field_simp [hM.ne']
      ring
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hθ,
      mul_pow, mul_pow, show q ^ 2 = 1 - (lower / M) ^ 2 from Real.sq_sqrt hq0, ← ht]
    nlinarith only [h₁, h₂]
  have hR : W * (K * P⁻¹) * W⁻¹ = L := by
    rw [← hWW]
    simp only [L, Matrix.mul_assoc, mul_nonsing_inv W ((isUnit_iff_isUnit_det _).mp hW),
      Matrix.mul_one]
  refine ⟨hW, hP.inv.isUnit, Real.sqrt_nonneg _, hq, ?_⟩
  intro f y₀ y j hy
  change IsMinResidualIterate ((W * (K * P⁻¹) * W⁻¹).toEuclideanLin)
    (W.toEuclideanLin f) y₀ j y at hy
  rw [hR] at hy
  have hbound := augmentedVelocity_gmres_of_step L (Real.sqrt_nonneg _) hstep hy
  have hr (z : E) : W.toEuclideanLin (f - K.toEuclideanLin ((P⁻¹ * W⁻¹).toEuclideanLin z)) =
      W.toEuclideanLin f - L.toEuclideanLin z := by
    rw [map_sub, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, ← hR]
    simp only [Matrix.mul_assoc]
  change ‖W.toEuclideanLin (f - K.toEuclideanLin ((P⁻¹ * W⁻¹).toEuclideanLin y))‖ ≤
    q ^ j * ‖W.toEuclideanLin (f - K.toEuclideanLin ((P⁻¹ * W⁻¹).toEuclideanLin y₀))‖
  rw [hr, hr]
  exact hbound

end Convergence

end

end ElmanSilvesterWathen.Chapter09
