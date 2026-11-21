/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section04
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Implicit-diffusion fractional steps on the spatial grid -/

open Matrix WithLp
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace ElmanSilvesterWathen.Chapter09

noncomputable section

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- The implicit diffusion block after (9.81) for a time step of length $k$. -/
def navierStokesImplicitDiffusionBlock (Q A : Matrix n n ℝ) (ν k : ℝ) : Matrix n n ℝ :=
  k⁻¹ • Q + ν • A

/-- The old velocity supplies the mass load and the explicit convection load. -/
def navierStokesExplicitConvectionLoad (Q N : Matrix n n ℝ) (k : ℝ)
    (uold force : n → ℝ) : n → ℝ := k⁻¹ • (Q *ᵥ uold) + force - N *ᵥ uold

private theorem implicitDiffusion_mul_scaledMassInverse (Q A : Matrix n n ℝ)
    (ν k : ℝ) (hk : k ≠ 0) (hQ : IsUnit Q) :
    navierStokesImplicitDiffusionBlock Q A ν k * (k • Q⁻¹) =
      1 + (k * ν) • (A * Q⁻¹) := by
  simp only [navierStokesImplicitDiffusionBlock, Matrix.mul_smul, Matrix.add_mul,
    Matrix.smul_mul, smul_add, smul_smul]
  rw [mul_inv_cancel₀ hk, one_smul,
    Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).1 hQ)]

/-- The two triangular factors in (9.81) introduce precisely the displayed
upper-right perturbation when both approximate inverses are the scaled
inverse mass matrix. -/
theorem navierStokesImplicitDiffusionFactorization [DecidableEq m]
    (Q A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (ν k : ℝ) (hk : k ≠ 0) (hQ : IsUnit Q) :
    let F := navierStokesImplicitDiffusionBlock Q A ν k
    let H := k • Q⁻¹
    let factors := navierStokesTimeStepBlockFactorization F H H B
    factors.1 * factors.2 = fromBlocks F (Bᵀ + (k * ν) • (A * Q⁻¹ * Bᵀ)) B 0 := by
  intro F H factors
  have hF : F * H = 1 + (k * ν) • (A * Q⁻¹) :=
    implicitDiffusion_mul_scaledMassInverse Q A ν k hk hQ
  rw [navierStokesTimeStepBlockFactorization_mul]
  rw [sub_self, Matrix.mul_zero, Matrix.zero_mul, hF, Matrix.add_mul, Matrix.one_mul,
    Matrix.smul_mul]

/-- The pressure solve and the mass correction enforce the specified
discrete divergence data. The remaining momentum residual is the
diffusion of the pressure correction. -/
theorem navierStokesFractionalStep_implicitDiffusion (Q A : Matrix n n ℝ)
    (B : Matrix m n ℝ) (ν k : ℝ) (hk : k ≠ 0) (hQ : IsUnit Q)
    (N : Matrix n n ℝ) (uold force v : n → ℝ) (g p : m → ℝ)
    (hv : navierStokesImplicitDiffusionBlock Q A ν k *ᵥ v =
      navierStokesExplicitConvectionLoad Q N k uold force)
    (hp : (k • (B * Q⁻¹ * Bᵀ)) *ᵥ p = B *ᵥ v - g) :
    let F := navierStokesImplicitDiffusionBlock Q A ν k
    let u := v - (k • Q⁻¹) *ᵥ (Bᵀ *ᵥ p)
    B *ᵥ u = g ∧ F *ᵥ u + Bᵀ *ᵥ p =
      navierStokesExplicitConvectionLoad Q N k uold force -
        (k * ν) • ((A * Q⁻¹ * Bᵀ) *ᵥ p) := by
  intro F u
  have hF : F * (k • Q⁻¹) = 1 + (k * ν) • (A * Q⁻¹) :=
    implicitDiffusion_mul_scaledMassInverse Q A ν k hk hQ
  constructor
  · change B *ᵥ (v - (k • Q⁻¹) *ᵥ (Bᵀ *ᵥ p)) = g
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, Matrix.mul_smul, Matrix.smul_mul, hp]
    abel
  · change F *ᵥ (v - (k • Q⁻¹) *ᵥ (Bᵀ *ᵥ p)) + Bᵀ *ᵥ p = _
    rw [mulVec_sub, mulVec_mulVec, hF, add_mulVec, one_mulVec, smul_mulVec, mulVec_mulVec]
    change F *ᵥ v - (Bᵀ *ᵥ p + (k * ν) • ((A * Q⁻¹ * Bᵀ) *ᵥ p)) + Bᵀ *ᵥ p = _
    rw [show F *ᵥ v = _ from hv]
    abel

omit [DecidableEq n] in
private theorem real_dotProduct_toLp (x y : n → ℝ) :
    x ⬝ᵥ y = ⟪toLp 2 x, toLp 2 y⟫_ℝ := by
  rw [EuclideanSpace.real_inner_eq_sum]
  rfl

set_option maxHeartbeats 1000000 in
-- The two momentum equations are paired with the same feasible velocity error.
/-- On a fixed spatial discretization with positive mass coercivity, the
velocity discrepancy from one split implicit-diffusion step is at most
quadratic in the time-step length times the pressure contribution. -/
theorem navierStokesFractionalStep_velocity_error_le
    (Q A : Matrix n n ℝ) (B : Matrix m n ℝ) {ν k q₀ : ℝ}
    (hν : 0 ≤ ν) (hk : 0 < k) (hq₀ : 0 < q₀)
    (hQ : ∀ x : n → ℝ, q₀ * ‖toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ (Q *ᵥ x))
    (hA : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x))
    (f us ue : n → ℝ) (g ps pe : m → ℝ)
    (hs : navierStokesImplicitDiffusionBlock Q A ν k *ᵥ us + Bᵀ *ᵥ ps =
      f - (k * ν) • ((A * Q⁻¹ * Bᵀ) *ᵥ ps))
    (he : navierStokesImplicitDiffusionBlock Q A ν k *ᵥ ue + Bᵀ *ᵥ pe = f)
    (hBs : B *ᵥ us = g) (hBe : B *ᵥ ue = g) :
    ‖toLp 2 (us - ue)‖ ≤ k ^ 2 * ν / q₀ * ‖toLp 2 ((A * Q⁻¹ * Bᵀ) *ᵥ ps)‖ := by
  let e := us - ue
  let r := (A * Q⁻¹ * Bᵀ) *ᵥ ps
  let F := navierStokesImplicitDiffusionBlock Q A ν k
  have hB : B *ᵥ e = 0 := by rw [show e = us - ue from rfl, mulVec_sub, hBs, hBe, sub_self]
  have hdiff : F *ᵥ e + Bᵀ *ᵥ (ps - pe) = -(k * ν) • r := by
    change F *ᵥ (us - ue) + Bᵀ *ᵥ (ps - pe) = _
    rw [mulVec_sub, mulVec_sub,
      show F *ᵥ us - F *ᵥ ue + (Bᵀ *ᵥ ps - Bᵀ *ᵥ pe) =
        (F *ᵥ us + Bᵀ *ᵥ ps) - (F *ᵥ ue + Bᵀ *ᵥ pe) by abel]
    rw [show F *ᵥ us + Bᵀ *ᵥ ps = f - (k * ν) • r from hs,
      show F *ᵥ ue + Bᵀ *ᵥ pe = f from he, neg_smul]
    abel
  have hpair := congrArg (fun x : n → ℝ => e ⬝ᵥ x) hdiff
  simp only [dotProduct_add, dotProduct_transpose_mulVec, hB, dotProduct_zero, add_zero,
    dotProduct_smul, smul_eq_mul] at hpair
  have henergy : k⁻¹ * (e ⬝ᵥ (Q *ᵥ e)) + ν * (e ⬝ᵥ (A *ᵥ e)) =
      -(k * ν) * (e ⬝ᵥ r) := by
    simpa only [F, navierStokesImplicitDiffusionBlock, add_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul] using hpair
  have hneq : k⁻¹ * (q₀ * ‖toLp 2 e‖ ^ 2) ≤ k * ν * (‖toLp 2 e‖ * ‖toLp 2 r‖) := by
    calc
      _ ≤ k⁻¹ * (e ⬝ᵥ (Q *ᵥ e)) := mul_le_mul_of_nonneg_left (hQ e) (inv_nonneg.mpr hk.le)
      _ ≤ k⁻¹ * (e ⬝ᵥ (Q *ᵥ e)) + ν * (e ⬝ᵥ (A *ᵥ e)) :=
        le_add_of_nonneg_right (mul_nonneg hν (hA e))
      _ = (k * ν) * (-(e ⬝ᵥ r)) := by rw [henergy]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hk.le hν)
        rw [real_dotProduct_toLp]
        exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  change ‖toLp 2 e‖ ≤ _ * ‖toLp 2 r‖
  rcases (norm_nonneg (toLp 2 e)).eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀' hq₀).2
    apply le_of_mul_le_mul_right _ (mul_pos (inv_pos.mpr hk) hpos)
    convert hneq using 1 <;> field_simp

set_option maxHeartbeats 1100000 in
-- The pressure estimate uses the fixed mass and Schur matrices in Euclidean norm.
/-- For a fixed spatial discretization and compatible divergence data, the
split-step pressure is bounded uniformly with respect to the positive time step. -/
theorem navierStokesFractionalStep_pressure_le [DecidableEq m]
    (Q A N : Matrix n n ℝ) (B : Matrix m n ℝ) {ν k q₀ : ℝ}
    (hν : 0 ≤ ν) (hk : 0 < k) (hq₀ : 0 < q₀)
    (hQ : ∀ x : n → ℝ, q₀ * ‖toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ (Q *ᵥ x))
    (hA : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x))
    (hS : IsUnit (B * Q⁻¹ * Bᵀ))
    (uold force v : n → ℝ) (g p : m → ℝ) (hcompat : B *ᵥ uold = g)
    (hv : navierStokesImplicitDiffusionBlock Q A ν k *ᵥ v =
      navierStokesExplicitConvectionLoad Q N k uold force)
    (hp : (k • (B * Q⁻¹ * Bᵀ)) *ᵥ p = B *ᵥ v - g) :
    ‖toLp 2 p‖ ≤ ‖(B * Q⁻¹ * Bᵀ)⁻¹ * B‖ / q₀ *
      ‖toLp 2 (force - N *ᵥ uold - ν • (A *ᵥ uold))‖ := by
  let F := navierStokesImplicitDiffusionBlock Q A ν k
  let e := v - uold
  let r := force - N *ᵥ uold - ν • (A *ᵥ uold)
  let S := B * Q⁻¹ * Bᵀ
  have hFe : F *ᵥ e = r := by
    change F *ᵥ (v - uold) = _
    rw [mulVec_sub, show F *ᵥ v = _ from hv]
    simp only [F, navierStokesImplicitDiffusionBlock, navierStokesExplicitConvectionLoad,
      add_mulVec, smul_mulVec, r]
    abel
  have hprod : k⁻¹ * (q₀ * ‖toLp 2 e‖ ^ 2) ≤ ‖toLp 2 e‖ * ‖toLp 2 r‖ := by
    calc
      _ ≤ k⁻¹ * (e ⬝ᵥ (Q *ᵥ e)) := mul_le_mul_of_nonneg_left (hQ e) (inv_nonneg.mpr hk.le)
      _ ≤ k⁻¹ * (e ⬝ᵥ (Q *ᵥ e)) + ν * (e ⬝ᵥ (A *ᵥ e)) :=
        le_add_of_nonneg_right (mul_nonneg hν (hA e))
      _ = e ⬝ᵥ (F *ᵥ e) := by
        simp only [F, navierStokesImplicitDiffusionBlock, add_mulVec, smul_mulVec,
          dotProduct_add, dotProduct_smul, smul_eq_mul]
      _ ≤ _ := by
        rw [hFe, real_dotProduct_toLp]
        exact real_inner_le_norm _ _
  have he : ‖toLp 2 e‖ ≤ (k / q₀) * ‖toLp 2 r‖ := by
    rcases (norm_nonneg (toLp 2 e)).eq_or_lt with hz | hpos
    · rw [← hz]
      positivity
    · rw [div_mul_eq_mul_div]
      apply (le_div_iff₀' hq₀).2
      apply le_of_mul_le_mul_right _ (mul_pos (inv_pos.mpr hk) hpos)
      convert hprod using 1 <;> field_simp
  have hpress : S *ᵥ (k • p) = B *ᵥ e := by
    rw [mulVec_smul, show e = v - uold from rfl, mulVec_sub, hcompat]
    simpa only [smul_mulVec, S] using hp
  have hp' : k • p = (S⁻¹ * B) *ᵥ e := by
    have hh := nonsing_inv_mulVec_eq hS hpress
    rw [mulVec_mulVec] at hh
    exact hh.symm
  have hpresBound : k * ‖toLp 2 p‖ ≤ ‖S⁻¹ * B‖ * ‖toLp 2 e‖ := by
    have hh := l2_opNorm_mulVec (S⁻¹ * B) (toLp 2 e)
    change ‖toLp 2 ((S⁻¹ * B) *ᵥ e)‖ ≤ ‖S⁻¹ * B‖ * ‖toLp 2 e‖ at hh
    rw [← hp'] at hh
    change ‖k • (toLp 2 p : EuclideanSpace ℝ m)‖ ≤ _ at hh
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hk] using hh
  change ‖toLp 2 p‖ ≤ ‖S⁻¹ * B‖ / q₀ * ‖toLp 2 r‖
  apply le_of_mul_le_mul_left _ hk
  calc
    _ ≤ ‖S⁻¹ * B‖ * ‖toLp 2 e‖ := hpresBound
    _ ≤ ‖S⁻¹ * B‖ * ((k / q₀) * ‖toLp 2 r‖) :=
      mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 1300000 in
-- The spatial norms give one constant for every positive time step.
/-- The split velocity differs from the corresponding coupled step by at most
a mesh-dependent constant times the square of the time step. This bound
uses compatible prescribed divergence and the explicit old-velocity load. -/
theorem navierStokesFractionalStep_fixedGrid_quadratic [DecidableEq m]
    (Q A N : Matrix n n ℝ) (B : Matrix m n ℝ) {ν q₀ : ℝ}
    (hν : 0 ≤ ν) (hq₀ : 0 < q₀) (hQu : IsUnit Q)
    (hQ : ∀ x : n → ℝ, q₀ * ‖toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ (Q *ᵥ x))
    (hA : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x))
    (hS : IsUnit (B * Q⁻¹ * Bᵀ))
    (uold force : n → ℝ) (g : m → ℝ) (hcompat : B *ᵥ uold = g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℝ}, 0 < k → ∀ (v ue : n → ℝ) (ps pe : m → ℝ),
      navierStokesImplicitDiffusionBlock Q A ν k *ᵥ v =
        navierStokesExplicitConvectionLoad Q N k uold force →
      (k • (B * Q⁻¹ * Bᵀ)) *ᵥ ps = B *ᵥ v - g →
      navierStokesImplicitDiffusionBlock Q A ν k *ᵥ ue + Bᵀ *ᵥ pe =
        navierStokesExplicitConvectionLoad Q N k uold force →
      B *ᵥ ue = g →
      ‖toLp 2 ((v - (k • Q⁻¹) *ᵥ (Bᵀ *ᵥ ps)) - ue)‖ ≤ C * k ^ 2 := by
  let L := (‖(B * Q⁻¹ * Bᵀ)⁻¹ * B‖ / q₀) *
    ‖toLp 2 (force - N *ᵥ uold - ν • (A *ᵥ uold))‖
  let R := A * Q⁻¹ * Bᵀ
  let C := (ν / q₀) * ‖R‖ * L
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun {k} hk v ue ps pe hv hp he hBe => ?_⟩
  have hb := navierStokesFractionalStep_pressure_le Q A N B hν hk hq₀ hQ hA hS
    uold force v g ps hcompat hv hp
  have hu := navierStokesFractionalStep_implicitDiffusion Q A B ν k hk.ne' hQu
    N uold force v g ps hv hp
  have herr := navierStokesFractionalStep_velocity_error_le Q A B hν hk hq₀ hQ hA
    (navierStokesExplicitConvectionLoad Q N k uold force)
    (v - (k • Q⁻¹) *ᵥ (Bᵀ *ᵥ ps)) ue g ps pe hu.2 he hu.1 hBe
  have hR : ‖toLp 2 (R *ᵥ ps)‖ ≤ ‖R‖ * ‖toLp 2 ps‖ :=
    l2_opNorm_mulVec R (toLp 2 ps)
  exact herr.trans (calc
    _ ≤ (k ^ 2 * ν / q₀) * (‖R‖ * ‖toLp 2 ps‖) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    _ ≤ (k ^ 2 * ν / q₀) * (‖R‖ * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) (by positivity)
    _ = _ := by dsimp [C]; ring)

end
end ElmanSilvesterWathen.Chapter09
