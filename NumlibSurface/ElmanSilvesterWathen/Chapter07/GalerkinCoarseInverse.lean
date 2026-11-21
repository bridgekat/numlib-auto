/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.MultigridFEReconstruction
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section04

/-! # Galerkin comparison of the coarse and fine inverse responses -/

open Matrix MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

noncomputable section

section Forms

variable {d : ℕ} {n : Type*} [Fintype n] (Ω : Opens (FlowSpace d))

local notation "H" => SobolevEuclidean d 1 2 Ω
local notation "L₂" =>
  fnL ℝ (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin d) ℝ)) 1 2 Ω volume

/-- The mass matrix is the Gram matrix of the physical $L^2$ shape functions. -/
def convectionDiffusionMassMatrix (φ : n → H) : Matrix n n ℝ :=
  fun i j => ⟪L₂ (φ j), L₂ (φ i)⟫_ℝ

/-- The mass-matrix quadratic form is exactly the squared function norm. -/
theorem convectionDiffusionMassMatrix_quadratic (φ : n → H) (x : n → ℝ) :
    x ⬝ᵥ (convectionDiffusionMassMatrix Ω φ *ᵥ x) =
      ‖L₂ (convectionDiffusionReconstruct φ x)‖ ^ 2 := by
  let ψ i := L₂ (φ i)
  have hx : L₂ (convectionDiffusionReconstruct φ x) = ∑ i, x i • ψ i := by
    simp [convectionDiffusionReconstruct, ψ, map_sum, map_smul]
  rw [hx, ← real_inner_self_eq_norm_sq]
  simp only [convectionDiffusionMassMatrix, dotProduct, mulVec, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Finset.mul_sum, ψ]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable {m : Type*} [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **Section 7.3.4** of [elman2014finite]. The difference of coarse and
fine inverse responses is controlled by the two Galerkin gradient errors.
The mass lower bound is the fine-grid least eigenvalue bound in the source.
Poincaré is applied to the difference with the common boundary lift removed. -/
theorem coarseFineInverseDifference_bound
    (φ : n → H) (ψ : m → H) (F : Matrix n n ℝ) (Fc : Matrix m m ℝ)
    (P : Matrix n m ℝ)
    (hP : ∀ j, ψ j = convectionDiffusionReconstruct φ (fun i => P i j))
    {massLower L : ℝ} (hMassPos : 0 < massLower) (hL : 0 ≤ L)
    (hMass : ∀ x : n → ℝ, massLower * ‖WithLp.toLp 2 x‖ ^ 2 ≤
      x ⬝ᵥ (convectionDiffusionMassMatrix Ω φ *ᵥ x))
    (u lift : H) (y : n → ℝ) :
    let uf := lift + convectionDiffusionReconstruct φ (F⁻¹ *ᵥ y)
    let uc := lift + convectionDiffusionReconstruct ψ (Fc⁻¹ *ᵥ (Pᵀ *ᵥ y))
    ‖L₂ (uf - uc)‖ ≤ L * gradNorm (uf - uc) →
    ‖WithLp.toLp 2 ((F⁻¹ - P * Fc⁻¹ * Pᵀ) *ᵥ y)‖ ≤
      L * (Real.sqrt massLower)⁻¹ * (gradNorm (uf - u) + gradNorm (uc - u)) := by
  intro uf uc hPoincare
  let x := (F⁻¹ - P * Fc⁻¹ * Pᵀ) *ᵥ y
  have hx : convectionDiffusionReconstruct φ x = uf - uc := by
    simp only [x, uf, uc, sub_mulVec, ← mulVec_mulVec, map_sub,
      convectionDiffusionReconstruct_prolongation φ ψ P hP, add_sub_add_left_eq_sub]
  have hsq : (Real.sqrt massLower * ‖WithLp.toLp 2 x‖) ^ 2 ≤ ‖L₂ (uf - uc)‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hMassPos.le, ← hx, ← convectionDiffusionMassMatrix_quadratic]
    exact hMass x
  have hcoeff := (sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt massLower * ‖WithLp.toLp 2 x‖)
    (norm_nonneg (L₂ (uf - uc)))).mp hsq
  have hgrad : gradNorm (uf - uc) ≤ gradNorm (uf - u) + gradNorm (uc - u) := by
    have hsplit : uf - uc = (uf - u) + (-(uc - u)) := by abel
    rw [hsplit]
    have hneg : gradNorm (-(uc - u)) = gradNorm (uc - u) := by
      simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using
        (gradNorm_smul (-1 : ℝ) (uc - u))
    exact (gradNorm_add_le _ _).trans_eq (by rw [hneg])
  have hall := hcoeff.trans (hPoincare.trans (mul_le_mul_of_nonneg_left hgrad hL))
  have hres : ‖WithLp.toLp 2 x‖ ≤
      (L * (gradNorm (uf - u) + gradNorm (uc - u))) / Real.sqrt massLower :=
    (le_div_iff₀ (Real.sqrt_pos.2 hMassPos)).mpr ((mul_comm _ _).trans_le hall)
  change ‖WithLp.toLp 2 x‖ ≤ _
  exact hres.trans_eq (by
    rw [div_eq_mul_inv]
    ring)

end Forms

set_option maxHeartbeats 1100000 in
-- The mass and mesh powers are compared before canceling the positive fine spacing.
/-- With the two first-order gradient estimates of Theorem 6.4 and the
two-dimensional mass scaling $m_0 h^2$, the fine and coarse response
difference has the factor $1+2h\|w\|_\infty/\epsilon$. -/
theorem coarseFineInverseDifference_gradientRate
    {r eFine eCoarse h hCoarse wind ε K L H m₀ massLower : ℝ}
    (hh : 0 < h) (hc₀ : 0 ≤ hCoarse) (hc : hCoarse ≤ 2 * h)
    (hw : 0 ≤ wind) (hε : 0 < ε) (hK : 0 ≤ K) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (h₀ : 0 < m₀) (hMass : m₀ * h ^ 2 ≤ massLower)
    (hf : eFine ≤ K * (1 + h * wind / ε) * h * H)
    (hcf : eCoarse ≤ K * (1 + hCoarse * wind / ε) * hCoarse * H)
    (hr : r ≤ L * (Real.sqrt massLower)⁻¹ * (eFine + eCoarse)) :
    r ≤ (3 * L * K / Real.sqrt m₀) * (1 + 2 * h * wind / ε) * H := by
  have hMassPos : 0 < massLower := (by positivity : 0 < m₀ * h ^ 2).trans_le hMass
  have hs : Real.sqrt m₀ * h ≤ Real.sqrt massLower := calc
    _ = Real.sqrt (m₀ * h ^ 2) := by rw [Real.sqrt_mul h₀.le, Real.sqrt_sq hh.le]
    _ ≤ _ := Real.sqrt_le_sqrt hMass
  let α := 1 + 2 * h * wind / ε
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hP (s : ℝ) (hs : s ≤ 2 * h) : 1 + s * wind / ε ≤ α := by
    exact add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs hw) hε.le) _
  have hf' : eFine ≤ K * α * h * H := hf.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hP h (by linarith)) hK) hh.le) hH)
  have hcf' : eCoarse ≤ K * α * (2 * h) * H := hcf.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left (hP hCoarse hc) hK)
      hc hc₀ (mul_nonneg hK hα)) hH)
  have hsum : eFine + eCoarse ≤ 3 * K * α * h * H := by
    calc
      _ ≤ K * α * h * H + K * α * (2 * h) * H := add_le_add hf' hcf'
      _ = _ := by ring
  have h₁ := hr.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hinv := inv_anti₀ (show 0 < Real.sqrt m₀ * h by positivity) hs
  refine h₁.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hinv hL) (by positivity)).trans_eq ?_)
  change L * (Real.sqrt m₀ * h)⁻¹ * (3 * K * α * h * H) =
    (3 * L * K / Real.sqrt m₀) * α * H
  field_simp [hh.ne', (Real.sqrt_pos.2 h₀).ne']


/-- In the convection-dominated range, an $H^2$ regularity estimate
with exponent $\alpha$ yields the source's diffusion dependence for
the inverse response difference. -/
theorem coarseFineInverseDifference_convectionDominated
    {r h wind ε C K H fNorm α : ℝ}
    (hε : 0 < ε) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hdom : 1 ≤ h * wind / ε)
    (hregularity : H ≤ K * fNorm / ε ^ α)
    (hresponse : r ≤ C * (1 + 2 * h * wind / ε) * H) :
    r ≤ (3 * C * K * wind) * h / ε ^ (1 + α) * fNorm := by
  have hP : 0 ≤ h * wind / ε := zero_le_one.trans hdom
  have hfactor : 1 + 2 * h * wind / ε ≤ 3 * (h * wind / ε) := by
    rw [show 2 * h * wind / ε = 2 * (h * wind / ε) by ring]
    linarith only [hdom]
  calc
    r ≤ C * (1 + 2 * h * wind / ε) * H := hresponse
    _ ≤ C * (3 * (h * wind / ε)) * H :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor hC) hH
    _ ≤ C * (3 * (h * wind / ε)) * (K * fNorm / ε ^ α) :=
      mul_le_mul_of_nonneg_left hregularity (by positivity)
    _ = _ := by
      rw [Real.rpow_add hε, Real.rpow_one]
      ring

end
end ElmanSilvesterWathen.Chapter07
