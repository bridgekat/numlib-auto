/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Stationary.Splitting
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section04

/-! # Distributive relaxation for the velocity–pressure system -/

open Matrix

namespace ElmanSilvesterWathen.Chapter09

noncomputable section

variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Section 9.4** of [elman2014finite], following (9.79).
Apply the two subsidiary inverse responses to the residual in transformed
coordinates, then distribute the resulting correction to velocity and pressure.
The pressure residual uses the velocity correction from the first response. -/
def distributiveRelaxationSmoother (B : Matrix m n ℝ) (Fp : Matrix m m ℝ)
    (SF : Matrix n n ℝ) (SG : Matrix m m ℝ) (ru : n → ℝ) (rp : m → ℝ) :
    n ⊕ m → ℝ :=
  let du := SF *ᵥ ru
  let dp := SG *ᵥ (rp - B *ᵥ du)
  Sum.elim (du + Bᵀ *ᵥ dp) (-(Fp *ᵥ dp))

/-- The physical correction is the distributive transformation of the
two transformed updates. -/
theorem distributiveRelaxationSmoother_eq_transform [DecidableEq n]
    (B : Matrix m n ℝ) (Fp : Matrix m m ℝ) (SF : Matrix n n ℝ) (SG : Matrix m m ℝ)
    (ru : n → ℝ) (rp : m → ℝ) :
    let du := SF *ᵥ ru
    let dp := SG *ᵥ (rp - B *ᵥ du)
    distributiveRelaxationSmoother B Fp SF SG ru rp =
      distributiveRelaxationTransform B Fp *ᵥ Sum.elim du dp := by
  simp only [distributiveRelaxationSmoother, distributiveRelaxationTransform,
    fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec,
    zero_mulVec, zero_add, neg_mulVec]

/-- After one correction, dropping the upper-right block changes the
velocity residual by precisely the commutator applied to the pressure update.
Both residuals have the same pressure component. -/
theorem distributiveRelaxationSmoother_residual [DecidableEq n]
    (F : Matrix n n ℝ) (B : Matrix m n ℝ) (Fp : Matrix m m ℝ)
    (SF : Matrix n n ℝ) (SG : Matrix m m ℝ) (ru : n → ℝ) (rp : m → ℝ) :
    let du := SF *ᵥ ru
    let dp := SG *ᵥ (rp - B *ᵥ du)
    let K := navierStokesSystemMatrix F B 0
    Sum.elim ru rp - K *ᵥ distributiveRelaxationSmoother B Fp SF SG ru rp =
      Sum.elim (ru - F *ᵥ du - (F * Bᵀ - Bᵀ * Fp) *ᵥ dp)
        (rp - (B *ᵥ du + (B * Bᵀ) *ᵥ dp)) := by
  simp only [distributiveRelaxationSmoother_eq_transform, mulVec_mulVec,
    distributiveRelaxationTransform_mul, fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  funext i
  cases i with
  | inl i => simp only [Pi.sub_apply, Sum.elim_inl, Pi.add_apply, sub_add_eq_sub_sub]
  | inr i => rfl

/-- With Gauss–Seidel subsidiary responses, the transformed updates solve
the lower-triangular velocity and pressure equations for the current
residual. The same distributive rule takes approximate inverse responses
from incomplete factorization. -/
theorem distributiveRelaxationGaussSeidel [LinearOrder n] [LinearOrder m]
    (F : Matrix n n ℝ) (B : Matrix m n ℝ) (Fp : Matrix m m ℝ)
    (hF : IsUnit (Matrix.diagPart F)) (hG : IsUnit (Matrix.diagPart (B * Bᵀ)))
    (ru : n → ℝ) (rp : m → ℝ) :
    let MF := (Matrix.gaussSeidelSplitting F hF).m
    let MG := (Matrix.gaussSeidelSplitting (B * Bᵀ) hG).m
    ∃ du : n → ℝ, ∃ dp : m → ℝ,
      MF *ᵥ du = ru ∧ MG *ᵥ dp = rp - B *ᵥ du ∧
      distributiveRelaxationSmoother B Fp MF⁻¹ MG⁻¹ ru rp =
        distributiveRelaxationTransform B Fp *ᵥ Sum.elim du dp := by
  dsimp only
  let sF := Matrix.gaussSeidelSplitting F hF
  let sG := Matrix.gaussSeidelSplitting (B * Bᵀ) hG
  let du := sF.m⁻¹ *ᵥ ru
  let dp := sG.m⁻¹ *ᵥ (rp - B *ᵥ du)
  refine ⟨du, dp, ?_, ?_, distributiveRelaxationSmoother_eq_transform B Fp _ _ ru rp⟩
  · change sF.m *ᵥ (sF.m⁻¹ *ᵥ ru) = ru
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det sF.m).mp sF.isUnit), one_mulVec]
  · change sG.m *ᵥ (sG.m⁻¹ *ᵥ (rp - B *ᵥ du)) = _
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det sG.m).mp sG.isUnit), one_mulVec]

end
end ElmanSilvesterWathen.Chapter09
