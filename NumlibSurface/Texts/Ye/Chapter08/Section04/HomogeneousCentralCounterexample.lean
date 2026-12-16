/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section05.NonlinearCentralPathCounterexample
import NumlibSurface.Texts.Ye.Chapter08.Section04.CentralPath

/-!
# Ye, Section 8.4.3: A homogeneous central path without a limit

This module refutes the convergence asserted in Theorem 8.26(iv) of [ye1997interior].
A positive diagonal rescaling makes the all-ones pair central for
a monotone complementarity problem whose central path oscillates.
The all-ones homogeneous residual then vanishes in the original
coordinates, and the original central path embeds with $\tau=1$.
-/

open Filter Matrix Set Topology Complementarity Complementarity.InteriorPoint
open scoped Matrix Topology RealInnerProductSpace

namespace Ye

variable {n : Type*} [Fintype n]

local notation "V" => EuclideanSpace ℝ n
local notation "W" => EuclideanSpace ℝ (n ⊕ Unit)

private def mcpBaseOnes : V := WithLp.toLp 2 (fun _ : n ↦ 1)

private theorem homogeneousMcpCentralPath_of_unit_start {f : V → V}
    (hstart : f mcpBaseOnes = mcpBaseOnes) {θ : ℝ} (hθ : 0 < θ)
    {x s : V} (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hf : s = f x) (hp : ∀ i, x i * s i = θ) :
    (homogeneousMcpBlocks.symm (x, 1), homogeneousMcpBlocks.symm (s, θ)) ∈
      homogeneousMcpCentralPath f θ := by
  let p : W := homogeneousMcpBlocks.symm (x, 1)
  let q : W := homogeneousMcpBlocks.symm (s, θ)
  have hpB : homogeneousMcpBlocks p = (x, 1) := homogeneousMcpBlocks.apply_symm_apply _
  have hqB : homogeneousMcpBlocks q = (s, θ) := homogeneousMcpBlocks.apply_symm_apply _
  have heB : homogeneousMcpBlocks (homogeneousMcpOnes : W) = (mcpBaseOnes, 1) := by
    apply Prod.ext
    · apply PiLp.ext
      intro i
      rfl
    · rfl
  have hnorm {w : W} {v : V} (hw : homogeneousMcpBlocks w = (v, 1)) :
      homogeneousMcpNormalize w = v := by
    change (homogeneousMcpBlocks w).2⁻¹ • (homogeneousMcpBlocks w).1 = v
    rw [hw]
    simp only [inv_one, one_smul]
  have hin : ⟪x, s⟫ = (Fintype.card n : ℝ) * θ := by
    simp only [inner_eq_sum_coordProduct, hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have he : ⟪(mcpBaseOnes : V), mcpBaseOnes⟫ = (Fintype.card n : ℝ) := by
    rw [inner_eq_sum_coordProduct]
    change (∑ i : n, (1 : ℝ) * 1) = Fintype.card n
    simp
  have hres : homogeneousMcpResidual f (p, q) =
      θ • homogeneousMcpResidual f (homogeneousMcpOnes, homogeneousMcpOnes) := by
    apply homogeneousMcpBlocks.injective
    simp only [homogeneousMcpResidual, map_sub, map_smul,
      homogeneousMcpBlocks_field, hpB, hqB, heB, hnorm hpB, hnorm heB, ← hf, hstart, one_smul,
      Prod.mk_sub_mk, Prod.smul_mk, sub_self, smul_zero, hin, he, smul_eq_mul]
    congr 1
    ring
  refine mem_homogeneousMcpCentralPath.mpr ⟨⟨?_, ?_⟩, ?_, hres⟩
  · rw [mem_positiveOrthant_homogeneousMcpBlocks, hpB]
    exact ⟨mem_interior_nonnegOrthant_iff.mpr hx, zero_lt_one⟩
  · rw [mem_positiveOrthant_homogeneousMcpBlocks, hqB]
    exact ⟨mem_interior_nonnegOrthant_iff.mpr hs, hθ⟩
  · apply PiLp.ext
    rintro (i | u)
    · simpa only [coordProduct, p, q, homogeneousMcpBlocks_symm_apply_inl,
        PiLp.smul_apply, homogeneousMcpOnes_apply, smul_eq_mul, mul_one] using hp i
    · cases u
      simp only [coordProduct, homogeneousMcpBlocks_symm_apply_inr,
        PiLp.smul_apply, homogeneousMcpOnes_apply, smul_eq_mul, mul_one, one_mul]

private theorem homogeneousMcp_counterexample_transfer
    {f : (n → ℝ) → n → ℝ}
    (hc : ContinuousOn f {x | 0 ≤ x})
    (hm : ∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (x - z) ⬝ᵥ (f x - f z))
    {p : ℝ → (n → ℝ) × (n → ℝ)}
    (hp : ∀ μ > 0, IsNCPCentralPoint f μ (p μ).1 (p μ).2)
    (hno : ¬ ∃ a, Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 a)) :
    ∃ g : V → V, ContinuousOn g (interior (nonnegOrthant n)) ∧
      (∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
        0 ≤ ⟪x - y, g x - g y⟫) ∧
      ∃ q : ℝ → W × W,
        (∀ θ > 0, q θ ∈ homogeneousMcpCentralPath g θ) ∧
        ¬ ∃ a, Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := n)
  let d := (p 1).1
  have h₁ := hp 1 zero_lt_one
  have hd (i : n) : 0 < d i := h₁.2.1 i
  let D (x : V) : n → ℝ := fun i ↦ d i * e x i
  let g (x : V) : V := e.symm (fun i ↦ d i * f (D x) i)
  have hD : Continuous D := by
    apply continuous_pi
    intro i
    exact continuous_const.mul ((continuous_apply i).comp e.continuous)
  have hDle {x : V} (hx : x ∈ interior (nonnegOrthant n)) : 0 ≤ D x :=
    fun i ↦ mul_nonneg (hd i).le (interior_subset hx i)
  have hg : ContinuousOn g (interior (nonnegOrthant n)) := by
    apply e.symm.continuous.comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    exact continuousOn_const.mul
      ((continuous_apply i).comp_continuousOn (hc.comp hD.continuousOn fun _ hx ↦ hDle hx))
  have hgm (x : V) (hx : x ∈ interior (nonnegOrthant n))
      (y : V) (hy : y ∈ interior (nonnegOrthant n)) :
      0 ≤ ⟪x - y, g x - g y⟫ := by
    have h := hm (D x) (D y) (hDle hx) (hDle hy)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    unfold dotProduct at h ⊢
    convert h using 2
    rename_i i _
    change (e x i - e y i) * (d i * f (D x) i - d i * f (D y) i) =
      (d i * e x i - d i * e y i) * (f (D x) i - f (D y) i)
    ring
  have hstart : g mcpBaseOnes = mcpBaseOnes := by
    have hD₁ : D mcpBaseOnes = d := by
      funext i
      change d i * 1 = d i
      rw [mul_one]
    apply PiLp.ext
    intro i
    change d i * f (D mcpBaseOnes) i = 1
    rw [hD₁, ← h₁.1.1]
    exact h₁.2.2.2.2 i
  let X (θ : ℝ) : V := e.symm (fun i ↦ (p θ).1 i / d i)
  let S (θ : ℝ) : V := e.symm (fun i ↦ d i * (p θ).2 i)
  let q (θ : ℝ) : W × W :=
    (homogeneousMcpBlocks.symm (X θ, 1), homogeneousMcpBlocks.symm (S θ, θ))
  have hcq (θ : ℝ) (hθ : 0 < θ) : q θ ∈ homogeneousMcpCentralPath g θ := by
    have h := hp θ hθ
    have hDx : D (X θ) = (p θ).1 := by
      funext i
      change d i * ((p θ).1 i / d i) = (p θ).1 i
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hd i).ne']
    apply homogeneousMcpCentralPath_of_unit_start hstart hθ
    · exact fun i ↦ div_pos (h.2.1 i) (hd i)
    · exact fun i ↦ mul_pos (hd i) (h.2.2.1 i)
    · change e.symm (fun i ↦ d i * (p θ).2 i) =
        e.symm (fun i ↦ d i * f (D (X θ)) i)
      rw [hDx, h.1.1]
    · intro i
      change (p θ).1 i / d i * (d i * (p θ).2 i) = θ
      rw [← mul_assoc, div_mul_cancel₀ _ (hd i).ne']
      exact h.2.2.2.2 i
  let recover (a : W × W) : (n → ℝ) × (n → ℝ) :=
    (D (homogeneousMcpBlocks a.1).1, fun i ↦ e (homogeneousMcpBlocks a.2).1 i / d i)
  have hrecover : Continuous recover := by
    refine (hD.comp (continuous_fst.comp
      (homogeneousMcpBlocks.continuous.comp continuous_fst))).prodMk ?_
    apply continuous_pi
    intro i
    exact (((continuous_apply i).comp e.continuous).comp (continuous_fst.comp
      (homogeneousMcpBlocks.continuous.comp continuous_snd))).div_const _
  have heq (θ : ℝ) : recover (q θ) = p θ := by
    apply Prod.ext
    · funext i
      change d i * e (homogeneousMcpBlocks (q θ).1).1 i = (p θ).1 i
      simp only [q, homogeneousMcpBlocks.apply_symm_apply, X, e.apply_symm_apply]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hd i).ne']
    · funext i
      change e (homogeneousMcpBlocks (q θ).2).1 i / d i = (p θ).2 i
      simp only [q, homogeneousMcpBlocks.apply_symm_apply, S, e.apply_symm_apply]
      rw [mul_comm, mul_div_cancel_right₀ _ (hd i).ne']
  refine ⟨g, hg, hgm, q, hcq, ?_⟩
  rintro ⟨a, ha⟩
  exact hno ⟨recover a, (hrecover.continuousAt.tendsto.comp ha).congr' (Eventually.of_forall heq)⟩

/-- **Theorem 8.26(iv)** of [ye1997interior], counterexample to convergence. There is a field
$f$ on $\mathbb R^3$, continuous and monotone on the positive orthant, and a choice $p(\theta)$ of
points on its homogeneous central path for all $\theta>0$, such that $p(\theta)$ has no limit as
$\theta\to0^+$.

A diagonal rescaling makes the all-ones pair central for a nonlinear complementarity problem
whose central path oscillates. The corrected statement is `Ye.theorem_8_26_iv`. -/
theorem exists_homogeneousMcpCentralPath_without_limit :
    ∃ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContinuousOn f (interior (nonnegOrthant (Fin 3))) ∧
      (∀ x ∈ interior (nonnegOrthant (Fin 3)), ∀ y ∈ interior (nonnegOrthant (Fin 3)),
        0 ≤ ⟪x - y, f x - f y⟫) ∧
      ∃ p : ℝ → EuclideanSpace ℝ (Fin 3 ⊕ Unit) × EuclideanSpace ℝ (Fin 3 ⊕ Unit),
        (∀ θ > 0, p θ ∈ homogeneousMcpCentralPath f θ) ∧
        ¬ ∃ a, Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  obtain ⟨f, hc, hm, _, p, hp, hno⟩ := exists_ncpCentralPath_without_limit
  exact homogeneousMcp_counterexample_transfer hc hm hp hno

end Ye
