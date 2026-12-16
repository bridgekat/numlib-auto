/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section03.Newton

/-!
# Ye, Section 8.3.2: Reduction by the coupled Newton step

The step length in (8.20) bounds both relative semidefinite perturbations
in terms of the Frobenius norm of the balanced Newton residual
[ye1997interior]. The logarithmic determinant inequalities control the two
barrier terms and guarantee strict feasibility of the new pair.

## Main definitions

* `Ye.semidefiniteNewtonBalancedResidual` is the residual in the coordinates
  of the common positive definite factor.
* `Ye.semidefiniteNewtonStepSize` is the normalized step of (8.20).

## Main results

* Lemma 8.16, `Ye.lemma_8_16`, gives strict feasibility and the source's
  quantitative potential decrease.
* `Ye.semidefiniteNewtonBalancedResidual_eq_zero_iff` characterizes the
  zero denominator in (8.20).
* `Ye.semidefiniteNewtonStep_decreases` gives a fixed sufficient-decrease
  trial for the line search of Algorithm 8.3.

## Deviations from the source

* **Equation (8.20) and Lemma 8.16** (reading). The step size (8.20) is undefined at a zero
  balanced residual; it is taken to be zero there. See `Ye.lemma_8_16`.
-/

open Matrix Unitary
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Ye

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- In the coordinates of (8.19), the residual for $\gamma=n/(n+\rho)$ is
$R'=aW^{-1}-W$, where $W=V^{1/2}$ and $a=(S\bullet X)/(n+\rho)$. -/
noncomputable def semidefiniteNewtonBalancedResidual (X S : Matrix n n ℝ) (ρ : ℝ) :
    Matrix n n ℝ :=
  let W := semidefiniteBalancedFactor X S
  (matrixInner S X / (Fintype.card n + ρ)) • W⁻¹ - W

/-- **Equation (8.20)** of [ye1997interior]. Use the step length
$\alpha/(\|W^{-1}\|_2\|R'\|_F)$, with the Euclidean operator norm for the
inverse factor. A zero residual gives step length zero. -/
noncomputable def semidefiniteNewtonStepSize (X S : Matrix n n ℝ) (ρ α : ℝ) : ℝ :=
  α / (lpOpNorm 2 (semidefiniteBalancedFactor X S)⁻¹ *
    ‖semidefiniteNewtonBalancedResidual X S ρ‖)

omit [DecidableEq n] in
private theorem sdp_reduction_γ_mul_μ [Nonempty n] (g ρ : ℝ) (hρ : 0 ≤ ρ) :
    ((Fintype.card n : ℝ) / (Fintype.card n + ρ)) * (g / Fintype.card n) =
      g / (Fintype.card n + ρ) := by
  have hn : (0 : ℝ) < (Fintype.card n : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := n)
  have hk : 0 < (Fintype.card n : ℝ) + ρ := add_pos_of_pos_of_nonneg hn hρ
  rw [div_mul_div_comm, mul_comm ((Fintype.card n : ℝ) + ρ) (Fintype.card n),
    mul_div_mul_left _ _ hn.ne']

/-- For positive $\rho$, the balanced Newton residual is nonzero at a
positive definite pair. In that case the denominator of (8.20) is positive. -/
theorem semidefiniteNewtonBalancedResidual_ne_zero [Nonempty n] {X S : Matrix n n ℝ}
    (hX : X.PosDef) (hS : S.PosDef) {ρ : ℝ} (hρ : 0 < ρ) :
    semidefiniteNewtonBalancedResidual X S ρ ≠ 0 := by
  let W := semidefiniteBalancedFactor X S
  let g := matrixInner S X
  let N : ℝ := Fintype.card n
  obtain ⟨hW, _, ht⟩ := semidefiniteBalancedFactor_properties hX hS
  change (W * W).trace = g at ht
  have hn : 0 < N := by
    change (0 : ℝ) < (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hk : 0 < N + ρ := by linarith
  have hg : 0 < g := by
    change 0 < matrixInner S X
    rw [matrixInner, hS.isHermitian.isSymm.eq]
    exact hS.posSemidef.trace_mul_pos_of_posDef hS.isUnit.ne_zero hX
  have hWd : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  intro he
  have h := congrArg (fun T : Matrix n n ℝ => (W * T).trace) he
  change (W * ((g / (N + ρ)) • W⁻¹ - W)).trace = (W * 0).trace at h
  rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul,
    Matrix.mul_nonsing_inv W hWd, trace_one, ht, Matrix.mul_zero, trace_zero] at h
  have hlt : g / (N + ρ) * N < g := by
    rw [mul_comm, ← mul_div_assoc]
    apply (div_lt_iff₀ hk).mpr
    nlinarith only [mul_pos hg hρ]
  exact hlt.ne (sub_eq_zero.mp h)

open scoped Matrix.Norms.L2Operator in
private theorem sdp_lpOpNorm_two_pos {B : Matrix n n ℝ} (hB : B ≠ 0) :
    0 < lpOpNorm 2 B := by
  rw [lpOpNorm_two]
  exact norm_pos_iff.mpr hB

private theorem sdp_perturbation_spectrum {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    ‖hB.eigenvalues‖ ≤ ‖B‖ ∧ ∑ i, hB.eigenvalues i ^ 2 = ‖B‖ ^ 2 := by
  let U := hB.eigenvectorUnitary
  have hdiag : B = conjStarAlgAut ℝ _ U (diagonal hB.eigenvalues) := by
    simpa only [U, RCLike.ofReal_real_eq_id, Function.id_comp] using hB.spectral_theorem
  have hn : ‖B‖ = ‖(WithLp.toLp 2 hB.eigenvalues : EuclideanSpace ℝ n)‖ := by
    conv_lhs => rw [hdiag]
    rw [conjStarAlgAut_apply, Matrix.frobenius_norm_unitary_mul_mul_unitary
      U.property _ (Unitary.star_mem U.property), Matrix.frobenius_norm_diagonal]
  constructor
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg B)).mpr
    intro i
    rw [hn]
    exact PiLp.norm_apply_le (WithLp.toLp 2 hB.eigenvalues : EuclideanSpace ℝ n) i
  · rw [hn, ← Matrix.dotProduct_self_eq_norm_sq]
    simp only [dotProduct, pow_two]

private theorem sdp_coupled_log_det_step {W E : Matrix n n ℝ}
    (hW : W.PosDef) (hE : E.IsHermitian) {θ α : ℝ} (hθ : 0 ≤ θ) (hα : α < 1)
    (hbound : θ * lpOpNorm 2 W⁻¹ * ‖E‖ ≤ α) :
    (W + θ • E).PosDef ∧
      θ * (W⁻¹ * E).trace - (θ * lpOpNorm 2 W⁻¹ * ‖E‖) ^ 2 / (2 * (1 - α)) ≤
        Real.log (W + θ • E).det - Real.log W.det := by
  let T := CFC.sqrt W
  let B := T⁻¹
  let Y := W + θ • E
  let K := B * (Y - W) * B
  let c := lpOpNorm 2 W⁻¹
  have hT : T.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian
  have hT₂ : T * T = W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hY : Y.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (hW.isHermitian.isSymm.add (hE.isSymm.smul θ))
  have hYsub : Y - W = θ • E := by
    change W + θ • E - W = _
    abel
  have hK : K.IsHermitian := hT.scaledPerturbation hY hW.isHermitian
  have hBn : (lpOpNorm 2 B) ^ 2 = c := by
    rw [← Matrix.lpOpNorm_two_mul_conjTranspose_self, hT.inv.eq]
    change lpOpNorm 2 (T⁻¹ * T⁻¹) = lpOpNorm 2 W⁻¹
    rw [← Matrix.mul_inv_rev, hT₂]
  have hcn : 0 ≤ c := lpOpNorm_nonneg _ _
  have hKnorm : ‖K‖ ≤ θ * c * ‖E‖ := by
    have hcong : ‖B * E * B‖ ≤ c * ‖E‖ := calc
      _ ≤ ‖B * E‖ * lpOpNorm 2 B := Matrix.frobenius_norm_mul_le_mul_lpOpNorm_two _ _
      _ ≤ (lpOpNorm 2 B * ‖E‖) * lpOpNorm 2 B :=
        mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul_le_lpOpNorm_two_mul B E)
          (lpOpNorm_nonneg _ _)
      _ = c * ‖E‖ := by rw [← hBn]; ring
    have he : K = θ • (B * E * B) := by
      change B * (Y - W) * B = _
      rw [hYsub, Matrix.mul_smul, Matrix.smul_mul]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ, mul_assoc θ c]
    exact mul_le_mul_of_nonneg_left hcong hθ
  let r := ‖hK.eigenvalues‖
  obtain ⟨hrK, hsum⟩ := sdp_perturbation_spectrum hK
  have hrα : r ≤ α := hrK.trans (hKnorm.trans hbound)
  have hr : r < 1 := hrα.trans_lt hα
  obtain ⟨hpos, hl⟩ := Matrix.log_det_scaledPerturbation_lower hW hT hT₂ hY hr
  change (W⁻¹ * (Y - W)).trace - (∑ i, hK.eigenvalues i ^ 2) / (2 * (1 - r)) ≤
    Real.log Y.det - Real.log W.det at hl
  rw [hYsub, Matrix.mul_smul, trace_smul, smul_eq_mul, hsum] at hl
  have hden : 0 < 2 * (1 - r) := by linarith
  have hdenα : 0 < 2 * (1 - α) := by linarith
  have hrem : ‖K‖ ^ 2 / (2 * (1 - r)) ≤
      (θ * c * ‖E‖) ^ 2 / (2 * (1 - α)) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg K) hKnorm 2) hden.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hdenα (by linarith))
  refine ⟨hpos, ?_⟩
  exact (sub_le_sub_left hrem _).trans hl

private theorem sdp_newton_potential_invariant {U B : Matrix n n ℝ}
    (hUB : U * B = 1) (hBU : B * U = 1) (X S : Matrix n n ℝ) (ρ : ℝ) :
    semidefinitePrimalDualPotential (B * X * B) (U * S * U) ρ =
      semidefinitePrimalDualPotential X S ρ := by
  have hSX : (U * S * U) * (B * X * B) = U * (S * X) * B := by
    calc
      _ = U * S * (U * B) * X * B := by noncomm_ring
      _ = _ := by rw [hUB, Matrix.mul_one, Matrix.mul_assoc U S X]
  have hXS : (B * X * B) * (U * S * U) = B * (X * S) * U := by
    calc
      _ = B * X * (B * U) * S * U := by noncomm_ring
      _ = _ := by rw [hBU, Matrix.mul_one, Matrix.mul_assoc B X S]
  have hdet : (B * (X * S) * U).det = (X * S).det := by
    have h := congrArg Matrix.det hBU
    rw [Matrix.det_mul, Matrix.det_one] at h
    simp only [Matrix.det_mul]
    calc
      _ = (B.det * U.det) * (X.det * S.det) := by ring
      _ = _ := by rw [h, one_mul]
  unfold semidefinitePrimalDualPotential
  rw [hSX, hXS, trace_mul_cycle, hBU, Matrix.one_mul, hdet]



variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
/-- **Lemma 8.16** of [ye1997interior]. A direction satisfying (8.18) with
$\gamma=n/(n+\rho)$ and the step size (8.20) preserve strict feasibility.
The increase in potential is at most
$$-\alpha\frac{\|W^{-1}-(n+\rho)W/(S\bullet X)\|_F}{\|W^{-1}\|_2}
  +\frac{\alpha^2}{2(1-\alpha)},$$
where $W=V^{1/2}$ is the balanced positive definite factor.

**Reading.** At a zero balanced residual the printed step length divides
by zero. The step is defined there to be zero, which preserves feasibility
and satisfies the bound. Positive $\rho$ excludes the zero residual. -/
theorem lemma_8_16 [Nonempty n] {P : SemidefiniteProgram m n}
    {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior)
    {ρ α : ℝ} (hρ : 0 ≤ ρ) (hα : 0 < α) (hα₁ : α < 1)
    {d : SemidefiniteNewtonDirection m n}
    (hd : semidefiniteNewtonSystem P X ys.2 ((Fintype.card n : ℝ) / (Fintype.card n + ρ)) d) :
    let θ := semidefiniteNewtonStepSize X ys.2 ρ α
    let X' := X + θ • d.primal
    let ys' := (ys.1 + θ • d.multiplier, ys.2 + θ • d.slack)
    let W := semidefiniteBalancedFactor X ys.2
    let g := matrixInner ys.2 X
    X' ∈ P.primalInterior ∧ ys' ∈ P.dualInterior ∧
      semidefinitePrimalDualPotential X' ys'.2 ρ - semidefinitePrimalDualPotential X ys.2 ρ ≤
        -α * ‖W⁻¹ - ((Fintype.card n + ρ) / g) • W‖ / lpOpNorm 2 W⁻¹ +
          α ^ 2 / (2 * (1 - α)) := by
  let N : ℝ := Fintype.card n
  let S := ys.2
  let g := matrixInner S X
  let γ := N / (N + ρ)
  let a := g / (N + ρ)
  let b := (N + ρ) / g
  let D := semidefiniteScaling X S
  let U := CFC.sqrt D
  let B := U⁻¹
  let W := semidefiniteBalancedFactor X S
  let c := lpOpNorm 2 W⁻¹
  let R' := semidefiniteNewtonBalancedResidual X S ρ
  let θ := semidefiniteNewtonStepSize X S ρ α
  let X' := X + θ • d.primal
  let S' := S + θ • d.slack
  let y' := ys.1 + θ • d.multiplier
  let e := semidefiniteNewtonDirectionScale D d
  have hX : X.PosDef := hx.1
  have hS : S.PosDef := hy.1
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hNg : 0 < N + ρ := add_pos_of_pos_of_nonneg hN hρ
  have hg : 0 < g := by
    change 0 < matrixInner S X
    rw [matrixInner, hS.isHermitian.isSymm.eq]
    exact hS.posSemidef.trace_mul_pos_of_posDef hS.isUnit.ne_zero hX
  have hb : 0 < b := div_pos hNg hg
  have hba : b * a = 1 := by
    change (N + ρ) / g * (g / (N + ρ)) = 1
    rw [div_mul_div_comm, mul_comm g (N + ρ), div_self (mul_ne_zero hNg.ne' hg.ne')]
  have hbg : b * g = N + ρ := div_mul_cancel₀ _ hg.ne'
  have hγμ : γ * (g / N) = a := sdp_reduction_γ_mul_μ g ρ hρ
  have hγ : (N + ρ) * (γ - 1) = -ρ := by
    change (N + ρ) * (N / (N + ρ) - 1) = _
    rw [mul_sub, mul_div_cancel₀ _ hNg.ne', mul_one]
    ring
  have hnorm : ‖W⁻¹ - b • W‖ = b * ‖R'‖ := by
    have heR : W⁻¹ - b • W = b • R' := by
      change _ = b • (a • W⁻¹ - W)
      rw [smul_sub, smul_smul, hba, one_smul]
    rw [heR, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
  change X' ∈ P.primalInterior ∧ (y', S') ∈ P.dualInterior ∧
    semidefinitePrimalDualPotential X' S' ρ - semidefinitePrimalDualPotential X S ρ ≤
      -α * ‖W⁻¹ - b • W‖ / c + α ^ 2 / (2 * (1 - α))
  by_cases hRzero : R' = 0
  · have hθ : θ = 0 := by
      change α / (c * ‖R'‖) = 0
      simp [hRzero]
    have hNorm : ‖W⁻¹ - b • W‖ = 0 := by rw [hnorm, hRzero, norm_zero, mul_zero]
    have hXX : X' = X := by simp [X', hθ]
    have hSS : S' = S := by simp [S', hθ]
    have hyy : y' = ys.1 := by simp [y', hθ]
    rw [hXX, hSS, hyy, hNorm]
    have hyS : (ys.1, S) ∈ P.dualInterior := hy
    refine ⟨hx, hyS, ?_⟩
    simp only [sub_self, mul_zero, zero_div, zero_add]
    positivity
  have hd' : semidefiniteScaledNewtonSystem P X S γ e :=
    (semidefiniteNewtonSystem_scale_iff P hX hS γ d).mp hd
  obtain ⟨hW, hBalX, htrace⟩ := semidefiniteBalancedFactor_properties hX hS
  change (W * W).trace = g at htrace
  have hWsym : Wᵀ = W := hW.isHermitian.isSymm.eq
  have hWd : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  have hInvL : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hWd
  have hInvR : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hWd
  have hc : 0 < c := sdp_lpOpNorm_two_pos hW.inv.isUnit.ne_zero
  have hden : 0 < c * ‖R'‖ := mul_pos hc (norm_pos_iff.mpr hRzero)
  have hθ : 0 ≤ θ := div_nonneg hα.le hden.le
  have hθα : θ * c * ‖R'‖ = α := by
    change α / (c * ‖R'‖) * c * ‖R'‖ = α
    rw [mul_assoc, div_mul_cancel₀ _ hden.ne']
  have hsum : e.primal + e.slack = R' := by
    calc
      _ = U * semidefiniteNewtonResidual X S γ * U := hd'.2.2.1
      _ = (γ * (g / N)) • W⁻¹ - W := semidefiniteNewtonResidual_scaled hX hS γ
      _ = R' := by rw [hγμ]; rfl
  have horth := semidefiniteScaledNewtonSystem_orthogonal hd'
  have hPyth : ‖R'‖ ^ 2 = ‖e.slack‖ ^ 2 + ‖e.primal‖ ^ 2 := by
    rw [← hsum, add_comm e.primal e.slack]
    exact Matrix.frobenius_norm_add_sq_of_trace_eq_zero (by
      simpa only [matrixInner, conjTranspose_eq_transpose_of_trivial] using horth)
  have hpnorm : ‖e.primal‖ ≤ ‖R'‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hPyth]
    linarith only [sq_nonneg ‖e.slack‖]
  have hsnorm : ‖e.slack‖ ≤ ‖R'‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hPyth]
    linarith only [sq_nonneg ‖e.primal‖]
  have hpbound : θ * c * ‖e.primal‖ ≤ α :=
    (mul_le_mul_of_nonneg_left hpnorm (mul_nonneg hθ hc.le)).trans_eq hθα
  have hsbound : θ * c * ‖e.slack‖ ≤ α :=
    (mul_le_mul_of_nonneg_left hsnorm (mul_nonneg hθ hc.le)).trans_eq hθα
  let Wp := W + θ • e.primal
  let Ws := W + θ • e.slack
  obtain ⟨hp, hplog⟩ := sdp_coupled_log_det_step hW hd'.1 hθ hα₁ hpbound
  obtain ⟨hs, hslog⟩ := sdp_coupled_log_det_step hW hd'.2.1 hθ hα₁ hsbound
  have hD : D.PosDef := (semidefiniteScaling_posDef_and_congruence hX hS).1
  have hU : U.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian
  have hU₂ : U * U = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hUu : IsUnit U := isUnit_mul_self_iff.mp (hU₂.symm ▸ hD.isUnit)
  have hUd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hUu
  have hBU : B * U = 1 := Matrix.nonsing_inv_mul U hUd
  have hUB : U * B = 1 := Matrix.mul_nonsing_inv U hUd
  have hUX : B * X * B = W := hBalX
  have hUS : U * S * U = W := rfl
  have hPX : B * X' * B = Wp := by
    have h := (show B * d.primal * B = e.primal from rfl)
    change B * (X + θ • d.primal) * B = W + θ • e.primal
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hUX, h]
  have hSS : U * S' * U = Ws := by
    have h := (show U * d.slack * U = e.slack from rfl)
    change U * (S + θ • d.slack) * U = W + θ • e.slack
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hUS, h]
  have hXu : X'.PosDef := by
    have h := Matrix.IsUnit.posDef_star_right_conjugate_iff (x := X')
      (Matrix.isUnit_nonsing_inv_iff.mpr hUu)
    apply h.mp
    have hBstar : star B = B := by rw [star_eq_conjTranspose, hU.inv.eq]
    rw [hBstar, hPX]
    exact hp
  have hSu : S'.PosDef := by
    apply (Matrix.IsUnit.posDef_star_right_conjugate_iff (x := S') hUu).mp
    have hUstar : star U = U := by rw [star_eq_conjTranspose, hU.eq]
    rw [hUstar, hSS]
    exact hs
  obtain ⟨_, _, hPXeq, hSyeq⟩ := semidefiniteNewtonSystem_affine_step hx hy hd θ
  refine ⟨⟨hXu, hPXeq⟩, ⟨hSu, hSyeq⟩, ?_⟩
  have hpot₀ : semidefinitePrimalDualPotential W W ρ =
      semidefinitePrimalDualPotential X S ρ := by
    simpa only [hUX, hUS] using sdp_newton_potential_invariant hUB hBU X S ρ
  have hpot₁ : semidefinitePrimalDualPotential Wp Ws ρ =
      semidefinitePrimalDualPotential X' S' ρ := by
    simpa only [hPX, hSS] using sdp_newton_potential_invariant hUB hBU X' S' ρ
  let g' := (Ws * Wp).trace
  have hg' : 0 < g' := hs.posSemidef.trace_mul_pos_of_posDef hs.isUnit.ne_zero hp
  have hgapStep : g' = (1 + θ * (γ - 1)) * g := by
    have h := semidefiniteScaledNewtonSystem_step_gap hX hS hd' θ
    change (Wsᵀ * Wp).trace = _ at h
    have hWst : Wsᵀ = Ws := hs.isHermitian.isSymm.eq
    rw [hWst] at h
    exact h
  have hlogGap : Real.log g' - Real.log g ≤ θ * (γ - 1) := by
    calc
      _ = Real.log (g' / g) := (Real.log_div hg'.ne' hg.ne').symm
      _ ≤ g' / g - 1 := Real.log_le_sub_one_of_pos (div_pos hg' hg)
      _ = _ := by rw [hgapStep, mul_div_cancel_right₀ _ hg.ne']; ring
  have hgapTerm := mul_le_mul_of_nonneg_left hlogGap hNg.le
  have htraceLin :
      (W⁻¹ * e.primal).trace + (W⁻¹ * e.slack).trace = (W⁻¹ * R').trace := by
    rw [← hsum, Matrix.mul_add, trace_add]
  have hPsum :
      (θ * c * ‖e.primal‖) ^ 2 / (2 * (1 - α)) +
        (θ * c * ‖e.slack‖) ^ 2 / (2 * (1 - α)) = α ^ 2 / (2 * (1 - α)) := by
    rw [← add_div]
    congr 1
    calc
      _ = (θ * c) ^ 2 * (‖e.slack‖ ^ 2 + ‖e.primal‖ ^ 2) := by ring
      _ = α ^ 2 := by rw [← hPyth, ← mul_pow, hθα]
  have htraceR : (W⁻¹ * R').trace = a * (W⁻¹ * W⁻¹).trace - N := by
    change (W⁻¹ * (a • W⁻¹ - W)).trace = _
    rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul, hInvL, trace_one]
  have hRherm : R'.IsHermitian := hsum ▸ hd'.1.add hd'.2.1
  have hRnorm : ‖R'‖ ^ 2 = a ^ 2 * (W⁻¹ * W⁻¹).trace - 2 * a * N + g := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose, hRherm.isSymm.eq]
    change ((a • W⁻¹ - W) * (a • W⁻¹ - W)).trace = _
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, trace_sub,
      trace_smul, smul_eq_mul, hInvL, hInvR, trace_one, htrace]
    ring
  have hLinear : (N + ρ) * (γ - 1) - (W⁻¹ * R').trace = -(b * ‖R'‖ ^ 2) := by
    rw [hγ, htraceR, hRnorm]
    calc
      _ = -((b * a) * a * (W⁻¹ * W⁻¹).trace - 2 * (b * a) * N + b * g) := by
        rw [hba, hbg]
        ring
      _ = _ := by ring
  have hθratio : θ * (b * ‖R'‖ ^ 2) = α * ‖W⁻¹ - b • W‖ / c := by
    apply (eq_div_iff hc.ne').mpr
    rw [hnorm]
    calc
      _ = (θ * c * ‖R'‖) * (b * ‖R'‖) := by ring
      _ = _ := by rw [hθα]
  have hDiff : semidefinitePrimalDualPotential Wp Ws ρ - semidefinitePrimalDualPotential W W ρ =
      (N + ρ) * (Real.log g' - Real.log g) -
        ((Real.log Wp.det - Real.log W.det) + (Real.log Ws.det - Real.log W.det)) := by
    unfold semidefinitePrimalDualPotential
    change (N + ρ) * Real.log g' - Real.log (Wp * Ws).det -
        ((N + ρ) * Real.log (W * W).trace - Real.log (W * W).det) = _
    rw [htrace, Matrix.det_mul, Matrix.det_mul, Real.log_mul hp.det_pos.ne' hs.det_pos.ne',
      Real.log_mul hW.det_pos.ne' hW.det_pos.ne']
    ring
  rw [← hpot₁, ← hpot₀, hDiff]
  calc
    _ ≤ (N + ρ) * (θ * (γ - 1)) -
        ((θ * (W⁻¹ * e.primal).trace - (θ * c * ‖e.primal‖) ^ 2 / (2 * (1 - α))) +
         (θ * (W⁻¹ * e.slack).trace - (θ * c * ‖e.slack‖) ^ 2 / (2 * (1 - α)))) := by
      linarith only [hgapTerm, hplog, hslog]
    _ = θ * ((N + ρ) * (γ - 1) - (W⁻¹ * R').trace) + α ^ 2 / (2 * (1 - α)) := by
      rw [← htraceLin, ← hPsum]
      ring
    _ = _ := by rw [hLinear, mul_neg, hθratio]; ring



/-- For nonnegative $\rho$, a zero balanced residual occurs exactly at
$\rho=0$ with $V$ a scalar multiple of the identity at the mean gap. -/
theorem semidefiniteNewtonBalancedResidual_eq_zero_iff [Nonempty n]
    {X S : Matrix n n ℝ} (hX : X.PosDef) (hS : S.PosDef)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    semidefiniteNewtonBalancedResidual X S ρ = 0 ↔
      ρ = 0 ∧ semidefiniteBalancedProduct X S =
        (matrixInner S X / (Fintype.card n : ℝ)) • 1 := by
  let W := semidefiniteBalancedFactor X S
  let g := matrixInner S X
  let N : ℝ := Fintype.card n
  have hW : W.PosDef := (semidefiniteBalancedFactor_properties hX hS).1
  have hWd : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  have hleft : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hWd
  have hright : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hWd
  constructor
  · intro h
    have hρ₀ : ρ = 0 :=
      le_antisymm (le_of_not_gt fun hp => semidefiniteNewtonBalancedResidual_ne_zero hX hS hp h) hρ
    change (g / (N + ρ)) • W⁻¹ - W = 0 at h
    rw [hρ₀, add_zero] at h
    have hW' : W = (g / N) • W⁻¹ := (sub_eq_zero.mp h).symm
    refine ⟨hρ₀, ?_⟩
    change W * W = (g / N) • 1
    calc
      _ = W * ((g / N) • W⁻¹) := congrArg (W * ·) hW'
      _ = _ := by rw [Matrix.mul_smul, hright]
  · rintro ⟨rfl, hV⟩
    change W * W = (g / N) • 1 at hV
    change (g / (N + 0)) • W⁻¹ - W = 0
    rw [add_zero]
    apply sub_eq_zero.mpr
    calc
      _ = W⁻¹ * ((g / N) • 1) := by rw [Matrix.mul_smul, Matrix.mul_one]
      _ = W⁻¹ * (W * W) := by rw [← hV]
      _ = W := by rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]

/-- Positive $\rho$ and positive radius give a strictly positive, finite
step length in (8.20) on a positive definite pair. -/
theorem semidefiniteNewtonStepSize_pos [Nonempty n] {X S : Matrix n n ℝ}
    (hX : X.PosDef) (hS : S.PosDef) {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α) :
    0 < semidefiniteNewtonStepSize X S ρ α := by
  have hW := (semidefiniteBalancedFactor_properties hX hS).1
  unfold semidefiniteNewtonStepSize
  exact div_pos hα (mul_pos (sdp_lpOpNorm_two_pos hW.inv.isUnit.ne_zero)
    (norm_pos_iff.mpr (semidefiniteNewtonBalancedResidual_ne_zero hX hS hρ)))

/-- At the source's parameter $\rho=\sqrt n$, the trial with $\alpha=1/3$
is strictly feasible and decreases the potential by at least $1/6$.
This is a fixed sufficient-decrease trial for the line search of Algorithm 8.3. -/
theorem semidefiniteNewtonStep_decreases [Nonempty n] (P : SemidefiniteProgram m n)
    {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior)
    (hG : IsUnit (semidefiniteScaledGram P (semidefiniteScaling X ys.2))) :
    let ρ := Real.sqrt (Fintype.card n : ℝ)
    let γ := (Fintype.card n : ℝ) / (Fintype.card n + ρ)
    let d := semidefiniteNewtonDirection P X ys.2 γ
    let θ := semidefiniteNewtonStepSize X ys.2 ρ (1 / 3)
    let X' := X + θ • d.primal
    let ys' := (ys.1 + θ • d.multiplier, ys.2 + θ • d.slack)
    0 < θ ∧ X' ∈ P.primalInterior ∧ ys' ∈ P.dualInterior ∧
      semidefinitePrimalDualPotential X' ys'.2 ρ ≤
        semidefinitePrimalDualPotential X ys.2 ρ - 1 / 6 := by
  let N : ℝ := Fintype.card n
  let ρ := Real.sqrt N
  let γ := N / (N + ρ)
  let V := semidefiniteBalancedProduct X ys.2
  let W := semidefiniteBalancedFactor X ys.2
  let g := matrixInner ys.2 X
  let d := semidefiniteNewtonDirection P X ys.2 γ
  let θ := semidefiniteNewtonStepSize X ys.2 ρ (1 / 3)
  let X' := X + θ • d.primal
  let ys' := (ys.1 + θ • d.multiplier, ys.2 + θ • d.slack)
  have hρ : 0 < ρ := by
    apply Real.sqrt_pos.mpr
    change (0 : ℝ) < (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hX : X.PosDef := hx.1
  have hS : ys.2.PosDef := hy.1
  have hd : semidefiniteNewtonSystem P X ys.2 γ d :=
    semidefiniteNewtonDirection_solves P hX hS γ hG
  obtain ⟨hXp, hysp, hdec⟩ := lemma_8_16 hx hy hρ.le (α := (1 / 3 : ℝ))
    (by norm_num) (by norm_num) hd
  obtain ⟨hV, hroot, htrace⟩ := semidefiniteBalancedProduct_properties hX hS
  have hbar := lemma_8_17 hV (ρ := ρ) le_rfl
  change CFC.sqrt V = W at hroot
  change V.trace = g at htrace
  rw [hroot, htrace, ← Matrix.l2_opNorm_eq_norm_toEuclideanLin, ← Matrix.lpOpNorm_two] at hbar
  have hnum : (3 / 4 : ℝ) ≤ Real.sqrt (3 / 4) := by
    have he : (3 / 4 : ℝ) ^ 2 ≤ 3 / 4 := by norm_num
    simpa only [Real.sqrt_sq (by norm_num : 0 ≤ (3 / 4 : ℝ))] using Real.sqrt_le_sqrt he
  have hratio : (3 / 4 : ℝ) ≤ ‖W⁻¹ - ((N + ρ) / g) • W‖ / lpOpNorm 2 W⁻¹ :=
    hnum.trans hbar
  change semidefinitePrimalDualPotential X' ys'.2 ρ - semidefinitePrimalDualPotential X ys.2 ρ ≤
    -(1 / 3 : ℝ) * ‖W⁻¹ - ((N + ρ) / g) • W‖ / lpOpNorm 2 W⁻¹ +
      (1 / 3 : ℝ) ^ 2 / (2 * (1 - 1 / 3)) at hdec
  rw [mul_div_assoc] at hdec
  refine ⟨semidefiniteNewtonStepSize_pos hX hS hρ (by norm_num), hXp, hysp, ?_⟩
  change semidefinitePrimalDualPotential X' ys'.2 ρ ≤
    semidefinitePrimalDualPotential X ys.2 ρ - 1 / 6
  linarith only [hdec, hratio]


end Ye
