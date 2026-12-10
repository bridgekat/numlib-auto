/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.SquareConditionAsymptotics
import Numlib.NumericalLinearAlgebra.Krylov.Convergence.CG.IterationLimit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Elman, Silvester and Wathen, Chapter 2: Conjugate-gradient iteration budgets for Poisson problems

Section 2.1.2 of [elman2014finite] relates a logarithmic Chebyshev threshold to energy accuracy and
to a computable residual test. The normalized threshold has an explicit limit. A mesh-dependent
budget certifies both tolerances under the spectral condition estimate, and has order
$O(h^{-1}|\log h|)$.

For the side-two square stencil, the condition-number expansion gives a valid spectral constant of
one once there are at least nine cells along each side.
-/

open Filter
open scoped Topology

namespace ElmanSilvesterWathen.Chapter02

private theorem tendsto_sqrt_mul_log_cgRatio :
    Tendsto (fun κ : ℝ => Real.sqrt κ *
      Real.log ((Real.sqrt κ + 1) / (Real.sqrt κ - 1))) atTop (𝓝 2) := by
  let g (t : ℝ) := Real.log (1 + t) - Real.log (1 - t)
  have hplus : HasDerivAt (fun t : ℝ => Real.log (1 + t)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
  have hminus : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by norm_num)
  have hg : HasDerivAt g 2 0 := by
    convert hplus.sub hminus using 1
    norm_num
  have h0 : g 0 = 0 := by simp [g]
  have ht : Tendsto (fun κ : ℝ => (Real.sqrt κ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp Real.tendsto_sqrt_atTop
  have h := hg.tendsto_slope_zero_right.comp ht
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at h
  refine h.congr' ?_
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop 1)] with κ hs
  have h₁ : 0 < 1 + (Real.sqrt κ)⁻¹ := by positivity
  have h₂ : 0 < 1 - (Real.sqrt κ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hs)
  have he : (1 + (Real.sqrt κ)⁻¹) / (1 - (Real.sqrt κ)⁻¹) =
      (Real.sqrt κ + 1) / (Real.sqrt κ - 1) := by
    field_simp [(zero_lt_one.trans hs).ne', (sub_pos.2 hs).ne']
  simp only [Function.comp_apply, inv_inv, g, ← Real.log_div h₁.ne' h₂.ne', he]

/-- **Equation (2.18)** of [elman2014finite]. The exact logarithmic Chebyshev budget,
divided by the square root of the condition number, tends to one half of
$\log(2/\varepsilon)$ as the condition number tends to infinity. -/
theorem cg_logBudget_div_sqrt_tendsto (ε : ℝ) :
    Tendsto (fun κ : ℝ => (Real.log (2 / ε) /
      Real.log ((Real.sqrt κ + 1) / (Real.sqrt κ - 1))) / Real.sqrt κ)
      atTop (𝓝 (Real.log (2 / ε) / 2)) := by
  have h := tendsto_const_nhds.div tendsto_sqrt_mul_log_cgRatio (by norm_num : (2 : ℝ) ≠ 0)
    (a := Real.log (2 / ε))
  refine h.congr' (Eventually.of_forall fun κ => ?_)
  change _ / (Real.sqrt κ * _) = _ / _ / Real.sqrt κ
  rw [div_mul_eq_div_div_swap]

variable {n : ℕ}

local notation "Vec" => EuclideanSpace ℝ (Fin n)

/-- **Section 2.1.2, Problem 2.6** of [elman2014finite]. The converse relative norm
comparison to (2.20) bounds the relative Euclidean residual by $\sqrt{b/a}$ times
the relative energy error. Zero initial error is covered by total division. -/
theorem cg_relativeResidual_le_relativeError {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {a b : ℝ} (hmin : a ∈ spectrum ℝ A)
    (hIcc : spectrum ℝ A ⊆ Set.Icc a b) (e₀ e : Vec) :
    ‖Matrix.toEuclideanLin A e‖ / ‖Matrix.toEuclideanLin A e₀‖ ≤
      Real.sqrt (b / a) * (poissonEnergyNorm A e / poissonEnergyNorm A e₀) := by
  by_cases he₀ : e₀ = 0
  · simp [he₀, poissonEnergyNorm, energyNorm]
  let B := Matrix.toEuclideanLin A
  have h := (Matrix.posDef_iff_isSymmetricCoercive A).mp hA
  have ha : 0 < a := open scoped MatrixOrder in hA.isStrictlyPositive.spectrum_pos hmin
  have hb : 0 < b := ha.trans_le (hIcc hmin).2
  have hB : B.IsSymmetricBoundedBy a b :=
    hA.1.isSymmetricBoundedBy_toEuclideanLin fun i => hIcc (by
      rw [hA.1.spectrum_real_eq_range_eigenvalues]
      exact ⟨i, rfl⟩)
  have hlo := Real.sqrt_le_sqrt (hB.le_norm_apply_sq ha.le e₀)
  have hhi := Real.sqrt_le_sqrt (hB.norm_apply_sq_le ha.le e)
  rw [Real.sqrt_mul ha.le, Real.sqrt_sq (norm_nonneg _)] at hlo
  rw [Real.sqrt_mul hb.le, Real.sqrt_sq (norm_nonneg _)] at hhi
  change Real.sqrt a * energyNorm B e₀ ≤ ‖B e₀‖ at hlo
  change ‖B e‖ ≤ Real.sqrt b * energyNorm B e at hhi
  have hep := h.energyNorm_pos he₀
  have hrp : 0 < ‖B e₀‖ := norm_pos_iff.mpr fun hz =>
    he₀ (h.isCoercive.injective (hz.trans (map_zero B).symm))
  change ‖B e‖ / ‖B e₀‖ ≤ Real.sqrt (b / a) * (energyNorm B e / energyNorm B e₀)
  rw [Real.sqrt_div hb.le, ← mul_div_assoc, div_le_div_iff₀ hrp hep]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr ha)]
  calc
    ‖B e‖ * energyNorm B e₀ * Real.sqrt a =
        ‖B e‖ * (Real.sqrt a * energyNorm B e₀) := by ring
    _ ≤ (Real.sqrt b * energyNorm B e) * ‖B e₀‖ :=
      mul_le_mul hhi hlo
        (mul_nonneg (Real.sqrt_nonneg _) (energyNorm_nonneg _ _))
        (mul_nonneg (Real.sqrt_nonneg _) (energyNorm_nonneg _ _))
    _ = _ := by ring

/-- **Equations (2.18)–(2.21)** of [elman2014finite]. A sufficient number of CG
steps for the mesh-dependent relative residual test when $\kappa\le C/h^2$.
The natural ceiling returns zero for negative arguments. -/
noncomputable def cgMeshIterationBudget (C τ h : ℝ) : ℕ :=
  ⌈(1 / 2 : ℝ) * Real.log (2 / (τ * h ^ 3 / C)) * (Real.sqrt C / h)⌉₊

/-- **Equations (2.18)–(2.21)** of [elman2014finite]. Under the mesh spectral bound
$\kappa\le C/h^2$, the budget achieves relative energy accuracy $\tau h$ and also
certifies the relative Euclidean residual test $\tau h^2/\sqrt C$. The result
extends to a nonzero initial iterate, using its own initial error and residual. -/
theorem cg_meshIterationBudget {A : Matrix (Fin n) (Fin n) ℝ}
    {f u₀ u : Vec} (hA : A.PosDef) (hu : Matrix.toEuclideanLin A u = f)
    {a b C h τ : ℝ} (hmin : a ∈ spectrum ℝ A)
    (hIcc : spectrum ℝ A ⊆ Set.Icc a b)
    (hC : 0 < C) (hh : 0 < h) (hτ : 0 < τ) (hκ : b / a ≤ C / h ^ 2) :
    let k := cgMeshIterationBudget C τ h
    poissonEnergyNorm A (u - (algorithm_2_1 A f u₀ k).x) / poissonEnergyNorm A (u - u₀) ≤
        τ * h ∧ ‖(algorithm_2_1 A f u₀ k).r‖ / ‖(algorithm_2_1 A f u₀ 0).r‖ ≤
        τ * h ^ 2 / Real.sqrt C := by
  let B := Matrix.toEuclideanLin A
  let c := C / h ^ 2 * a
  let δ := τ * h ^ 3 / C
  let k := cgMeshIterationBudget C τ h
  let e := u - (algorithm_2_1 A f u₀ k).x
  let e₀ := u - u₀
  have hB : B.IsSymmetricCoercive := (Matrix.posDef_iff_isSymmetricCoercive A).mp hA
  have ha : 0 < a := open scoped MatrixOrder in hA.isStrictlyPositive.spectrum_pos hmin
  have hab : a ≤ b := (hIcc hmin).2
  have hbc : b ≤ c := (div_le_iff₀ ha).1 hκ
  have hdim : Module.finrank ℝ Vec = n := finrank_euclideanSpace_fin
  have heig (i : Fin n) : hB.isSymmetric.eigenvalues hdim i ∈ Set.Icc a c := by
    have hv := hIcc ((Matrix.hasEigenvalue_toEuclideanLin_iff A _).mp
      (hB.isSymmetric.hasEigenvalue_eigenvalues hdim i))
    exact ⟨hv.1, hv.2.trans hbc⟩
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hc : c / a = C / h ^ 2 := mul_div_cancel_right₀ _ ha.ne'
  have hs : Real.sqrt (c / a) = Real.sqrt C / h := by
    rw [hc, Real.sqrt_div hC.le, Real.sqrt_sq hh.le]
  have henergy : poissonEnergyNorm A e / poissonEnergyNorm A e₀ ≤ δ := by
    have hbound := CG.energyNorm_error_le_of_iteration_limit hdim hB hu ha (hab.trans hbc)
      (∅ : Finset (Fin n)) (by simp) (fun i _ => heig i) hδ (x₀ := u₀)
    rw [hs, Finset.card_empty, zero_add] at hbound
    exact hbound
  have hsκ : Real.sqrt (b / a) ≤ Real.sqrt C / h := hs ▸ Real.sqrt_le_sqrt
    (hc.symm ▸ hκ)
  have hresidual : ‖B e‖ / ‖B e₀‖ ≤ τ * h ^ 2 / Real.sqrt C := calc
    _ ≤ Real.sqrt (b / a) * (poissonEnergyNorm A e / poissonEnergyNorm A e₀) :=
      cg_relativeResidual_le_relativeError hA hmin hIcc e₀ e
    _ ≤ (Real.sqrt C / h) * δ := mul_le_mul hsκ henergy
      (div_nonneg (energyNorm_nonneg _ _) (energyNorm_nonneg _ _)) (by positivity)
    _ = τ * h ^ 2 / Real.sqrt C := by
      dsimp [δ]
      field_simp [hh.ne', hC.ne', (Real.sqrt_pos.2 hC).ne']
      rw [Real.sq_sqrt hC.le]
  have hres (j : ℕ) : (algorithm_2_1 A f u₀ j).r =
      B (u - (algorithm_2_1 A f u₀ j).x) := by
    rw [map_sub, hu, algorithm_2_1_residual]
  have hres₀ : (algorithm_2_1 A f u₀ 0).r = B e₀ := by
    rw [hres, algorithm_2_1_zero]
  change poissonEnergyNorm A e / poissonEnergyNorm A e₀ ≤ τ * h ∧
    ‖(algorithm_2_1 A f u₀ k).r‖ / ‖(algorithm_2_1 A f u₀ 0).r‖ ≤ _
  rw [hres₀, hres]
  refine ⟨?_, hresidual⟩
  by_cases he₀ : e₀ = 0
  · simpa [he₀, poissonEnergyNorm, energyNorm] using mul_nonneg hτ.le hh.le
  · exact cg_poisson_stopping hA hmin hIcc hC hh hκ e₀ e he₀ hresidual

/-- **Section 2.1.2** of [elman2014finite]. At fixed positive $C$ and $\tau$, the
sufficient iteration count for (2.21) grows at most as $h^{-1}|\log h|$. -/
theorem cgMeshIterationBudget_isBigO {C τ : ℝ} (hC : 0 < C) (hτ : 0 < τ) :
    (fun h : ℝ => (cgMeshIterationBudget C τ h : ℝ)) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ => h⁻¹ * |Real.log h|) := by
  let L := Real.log (2 * C / τ)
  apply Asymptotics.IsBigO.of_bound (2 * Real.sqrt C + 1)
  filter_upwards [self_mem_nhdsWithin,
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-max 1 |L|))]
    with h hh hlog
  have hh₀ : 0 < h := hh
  have hlarge : max 1 |L| ≤ -Real.log h := by linarith
  have hone : 1 ≤ -Real.log h := (le_max_left _ _).trans hlarge
  have hL : |L| ≤ -Real.log h := (le_max_right _ _).trans hlarge
  have hh₁ : h ≤ 1 := (Real.log_nonpos_iff hh₀.le).mp (by linarith)
  have hlogEq : Real.log (2 / (τ * h ^ 3 / C)) = L - 3 * Real.log h := by
    have he : 2 / (τ * h ^ 3 / C) = (2 * C / τ) / h ^ 3 := by
      field_simp [hh₀.ne', hC.ne', hτ.ne']
    rw [he, Real.log_div (by positivity) (by positivity), Real.log_pow]
    norm_num [L]
  have hlow : 0 ≤ Real.log (2 / (τ * h ^ 3 / C)) := by
    rw [hlogEq]
    linarith [neg_abs_le L]
  have hhigh : Real.log (2 / (τ * h ^ 3 / C)) ≤ 4 * |Real.log h| := by
    rw [hlogEq, abs_of_nonpos (by linarith)]
    linarith [le_abs_self L]
  let z := (1 / 2 : ℝ) * Real.log (2 / (τ * h ^ 3 / C)) * (Real.sqrt C / h)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hceil : (cgMeshIterationBudget C τ h : ℝ) ≤ z + 1 := (Nat.ceil_lt_add_one hz).le
  have hz_le : z ≤ 2 * Real.sqrt C * (h⁻¹ * |Real.log h|) := calc
    _ ≤ (1 / 2 : ℝ) * (4 * |Real.log h|) * (Real.sqrt C / h) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhigh (by norm_num)) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring
  have habs : 1 ≤ |Real.log h| := by rwa [abs_of_nonpos (by linarith)]
  have hinv : 1 ≤ h⁻¹ := (one_le_inv₀ hh₀).2 hh₁
  have hprod : 1 ≤ h⁻¹ * |Real.log h| := one_le_mul_of_one_le_of_one_le hinv habs
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  linarith only [hceil, hz_le, hprod, add_mul (2 * Real.sqrt C) 1 (h⁻¹ * |Real.log h|)]

/-- **Section 2.1.2, Example 1.1.1** of [elman2014finite]. For the square Dirichlet
$Q_1$ stencil on the side-two square and at least nine cells per axis, the bound
$\kappa\le h^{-2}$ is valid. Thus the spectral constant in the residual stopping
test can be taken to be one. -/
theorem uniformSquareQ1_conditionNumber_le_inv_mesh_sq (n : ℕ) (hn : 7 ≤ n) :
    let h := (2 : ℝ) / ((n : ℝ) + 2)
    Chapter01.poissonMatrixConditionNumber (poissonSquareQ1Stencil (n + 1)) ≤ 1 / h ^ 2 := by
  let N := (n : ℝ) + 2
  let x := Real.pi / N
  have hn₀ : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN : 9 ≤ N := by dsimp [N]; linarith only [hn₀]
  have hNp : 0 < N := by linarith
  have hx : 0 < x := div_pos Real.pi_pos hNp
  have hx₁ : x ≤ 1 := (div_le_one hNp).2 (by linarith [Real.pi_lt_four])
  have hxSq : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx₁)]
  have hbound := (le_abs_self _).trans (uniformSquareQ1_conditionNumber_error_le n hx₁)
  change Chapter01.poissonMatrixConditionNumber (poissonSquareQ1Stencil (n + 1)) -
    (2 / x ^ 2 - 1 / 6) ≤ 2 * x ^ 2 at hbound
  have hπ : (9 : ℝ) ≤ Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_three, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr Real.pi_gt_three.le)]
  have hrat : (2 : ℝ) / Real.pi ^ 2 ≤ 2 / 9 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hπ
  have hNN : (81 : ℝ) ≤ N ^ 2 := by nlinarith [mul_nonneg hNp.le (sub_nonneg.mpr hN)]
  change _ ≤ 1 / (2 / N) ^ 2
  calc
    _ ≤ 2 / x ^ 2 + 2 := by linarith only [hbound, hxSq]
    _ = (2 / Real.pi ^ 2) * N ^ 2 + 2 := by
      dsimp [x]
      field_simp [hNp.ne', Real.pi_ne_zero]
    _ ≤ (2 / 9) * N ^ 2 + 2 :=
      add_le_add_left (mul_le_mul_of_nonneg_right hrat (sq_nonneg N)) _
    _ ≤ N ^ 2 / 4 := by linarith only [hNN]
    _ = _ := by
      field_simp [hNp.ne']
      norm_num

end ElmanSilvesterWathen.Chapter02
