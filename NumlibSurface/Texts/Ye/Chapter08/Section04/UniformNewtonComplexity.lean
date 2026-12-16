/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section04.NewtonIteration

/-!
# Ye, Section 8.4.4: Uniform iteration complexity

The corrected global homogeneous modulus at the radius used by the Newton
method depends only on the original modulus at $2/3$. A dimension-independent
bound at the source's larger radius $2/(1+\sqrt{2})$ therefore gives a
dimension-independent coefficient in the relative iteration count
[ye1997interior].
-/

open Set Complementarity Complementarity.InteriorPoint
open scoped RealInnerProductSpace

namespace Ye

variable {n : Type*} [Fintype n]

local notation "V" => EuclideanSpace ℝ n
local notation "W" => EuclideanSpace ℝ (n ⊕ Unit)
local notation "N" => (Fintype.card (n ⊕ Unit) : ℝ)
local notation "e" => homogeneousMcpOnes
local notation "a" => (Real.sqrt 2 / 2)

/-- A bound on the original modulus at $2/3$ bounds the corrected
homogeneous modulus at every admissible radius. -/
theorem globalHomogeneousMcpModulus_le_of_bound {v : ℝ → ℝ} {K α : ℝ}
    (h₀ : 0 ≤ v (2 / 3)) (hK : v (2 / 3) ≤ K) (hα : α ∈ Ioo (0 : ℝ) 1) :
    globalHomogeneousMcpModulus v α ≤ globalHomogeneousMcpModulus (fun _ => K) α := by
  let B := localHomogeneousMcpModulus v (1 / 4)
  let C := localHomogeneousMcpModulus (fun _ => K) (1 / 4)
  have hB : 0 ≤ B := by
    dsimp only [B, localHomogeneousMcpModulus]
    norm_num
    linarith only [h₀]
  have hBC : B ≤ C := by
    dsimp only [B, C, localHomogeneousMcpModulus]
    norm_num
    linarith only [hK]
  have hα₁ : 0 ≤ 1 - α := sub_nonneg.mpr hα.2.le
  have hcount : scaledLipschitzSubdivisionCount B α ≤ scaledLipschitzSubdivisionCount C α := by
    apply Nat.succ_le_succ
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ hα₁
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBC (by norm_num)) hα.1.le
  change scaledLipschitzSubdivisionModulus B α ≤ scaledLipschitzSubdivisionModulus C α
  unfold scaledLipschitzSubdivisionModulus
  refine div_le_div_of_nonneg_right ?_ hα₁
  exact mul_le_mul hBC (pow_le_pow_right₀ (by norm_num) hcount)
    (by positivity) (hB.trans hBC)

/-- The dimension-independent coefficient in the relative rate bound
when the original modulus at the source's radius is bounded by $K$. -/
noncomputable def homogeneousMcpUniformComplexityCoefficient (K : ℝ) : ℝ :=
  3 + 4 * globalHomogeneousMcpModulus (fun _ => K) a

/-- The source's dimension-independent modulus assumption gives a
relative stopping count of order $\sqrt{n+1}\log(1/\epsilon)$ with the
corrected homogeneous modulus. -/
theorem IsHomogeneousMcpRun.relative_complexity_of_modulus_bound
    {f : V → V} {v : ℝ → ℝ} {p : ℕ → W × W}
    (hr : IsHomogeneousMcpRun f (globalHomogeneousMcpModulus v) p)
    (hv : IsScaledLipschitz f v)
    (hmono : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫)
    {K : ℝ} (hK : v (2 / (1 + Real.sqrt 2)) ≤ K) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    ∃ k ≤ ⌈homogeneousMcpUniformComplexityCoefficient K *
        Real.sqrt N * Real.log (1 / ε)⌉₊,
      ⟪(p k).1, (p k).2⟫ ≤ ε * N ∧
        ‖homogeneousMcpResidual f (p k)‖ ≤ ε * ‖homogeneousMcpResidual f (e, e)‖ := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs₁ : 1 < Real.sqrt 2 := (sq_lt_sq₀ zero_le_one hs₀).1 (by rw [hsq]; norm_num)
  have hs₂ : Real.sqrt 2 < 2 := (sq_lt_sq₀ hs₀ (by norm_num)).1 (by rw [hsq]; norm_num)
  have ha : a ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith only [hs₂]⟩
  let b := 2 / (1 + Real.sqrt 2)
  have hbden : 0 < 1 + Real.sqrt 2 := by positivity
  have hb : b ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp only [b]; positivity, (div_lt_iff₀ hbden).2 (by linarith only [hs₁])⟩
  have h₂₃ : (2 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have h₂₃b : (2 / 3 : ℝ) ≤ b :=
    (le_div_iff₀ hbden).2 (by linarith only [hs₂])
  have hbase := (hv.2.1 h₂₃ hb h₂₃b).trans hK
  have hpos := (hv.2.2 (2 / 3) h₂₃).1
  have hmod := globalHomogeneousMcpModulus_le_of_bound
    (zero_le_one.trans hpos.le) hbase ha
  have hc : 3 + 4 * globalHomogeneousMcpModulus v a ≤
      homogeneousMcpUniformComplexityCoefficient K := by
    unfold homogeneousMcpUniformComplexityCoefficient
    linarith only [hmod]
  obtain ⟨k, hk, herrors⟩ :=
    hr.relative_complexity hv.1 (theorem_8_25_iii_global hv) hmono hε.1
  refine ⟨k, hk.trans (Nat.ceil_mono ?_), herrors⟩
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε.1).2 hε.2)
  calc
    _ = (3 + 4 * globalHomogeneousMcpModulus v a) * Real.sqrt N * Real.log (1 / ε) := by
      simp only [homogeneousMcpRunForcing, homogeneousMcpNeighborhoodRadius,
        div_eq_mul_inv, one_mul, mul_inv_rev, inv_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) hlog

end Ye
