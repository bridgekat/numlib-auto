/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Ye, Section 6.2.2: Gaussian mass under dilation

This module proves estimates for the proof of Theorem 6.15 of [ye1997interior]. Dilating a vector
of $m$ independent standard Gaussian coordinates by $t^{-1}$, $0 < t \le 1$, dominates $t^m$ times
the original law. Consequently the Gaussian mass of the shell between a convex set and its
contraction by $t$ is at most a bound depending only on $m$ and $t$.
-/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise

namespace Ye

private theorem finiteProduct_smul_le {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a : ℝ≥0∞} (h : a • μ ≤ ν) (k : ℕ) :
    a ^ k • (Measure.pi fun _ : Fin k ↦ μ) ≤ Measure.pi (fun _ : Fin k ↦ ν) := by
  induction k with
  | zero =>
    rw [pow_zero, one_smul]
    apply le_of_eq
    apply Measure.pi_eq
    intro s hs
    rw [Measure.pi_pi]
    simp
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α) 0
    let μ' := Measure.pi (fun _ : Fin k ↦ μ)
    let ν' := Measure.pi (fun _ : Fin k ↦ ν)
    have hμ : MeasurePreserving e (Measure.pi (fun _ : Fin (k + 1) ↦ μ)) (μ.prod μ') :=
      measurePreserving_piFinSuccAbove _ _
    have hν : MeasurePreserving e (Measure.pi (fun _ : Fin (k + 1) ↦ ν)) (ν.prod ν') :=
      measurePreserving_piFinSuccAbove _ _
    have hprod : a ^ (k + 1) • μ.prod μ' ≤ ν.prod ν' := by
      have h' : (a • μ).prod (a ^ k • μ') ≤ ν.prod ν' := Measure.prod_mono h ih
      rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← pow_succ'] at h'
      exact h'
    apply Measure.le_iff.2
    intro S hS
    have hsm : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS
    have hμS := (hμ.symm e).measure_preimage hS.nullMeasurableSet
    have hνS := (hν.symm e).measure_preimage hS.nullMeasurableSet
    rw [Measure.smul_apply, ← hμS, ← hνS]
    exact hprod (e.symm ⁻¹' S)

private theorem scalarGaussian_smul_le_dilation {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    ENNReal.ofReal t • gaussianReal 0 1 ≤
      (gaussianReal 0 1).map (fun x : ℝ ↦ t⁻¹ * x) := by
  let c := t⁻¹
  let v : ℝ≥0 := ⟨c ^ 2, sq_nonneg _⟩
  have hc : 0 < c := inv_pos.mpr ht
  have hc₁ : 1 ≤ c := one_le_inv₀ ht |>.mpr ht₁
  have hv : v ≠ 0 := by
    intro he
    have hf := congrArg NNReal.toReal he
    change c ^ 2 = 0 at hf
    exact (sq_pos_of_pos hc).ne' hf
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ t⁻¹ * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    rfl
  rw [hmap, gaussianReal_of_var_ne_zero 0 hv, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  change ENNReal.ofReal t • (volume.withDensity (gaussianPDF 0 1)) ≤
    volume.withDensity (gaussianPDF 0 v)
  rw [← withDensity_smul _ (measurable_gaussianPDF 0 1)]
  apply withDensity_mono
  filter_upwards with x
  change ENNReal.ofReal t * gaussianPDF 0 1 x ≤ gaussianPDF 0 v x
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul ht.le]
  apply ENNReal.ofReal_le_ofReal
  have hfac : (Real.sqrt (2 * Real.pi * c ^ 2))⁻¹ = t * (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le, mul_inv]
    change _ * (t⁻¹)⁻¹ = _
    rw [inv_inv, mul_comm]
  have hsq : 1 ≤ c ^ 2 := by nlinarith [sq_nonneg (c - 1)]
  have he : -(x ^ 2 / 2) ≤ -(x ^ 2 / (2 * c ^ 2)) := by
    apply neg_le_neg
    exact div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) (by linarith)
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, neg_div]
  change t * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) ≤
    (Real.sqrt (2 * Real.pi * c ^ 2))⁻¹ * Real.exp (-(x ^ 2 / (2 * c ^ 2)))
  rw [hfac, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)) ht.le

/-- Dilation of an independent standard Gaussian vector by `t⁻¹` dominates
`t^m` times the original Gaussian law, for `0<t≤1`. -/
theorem gaussianScalarProduct_dilate_lower (m : ℕ) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    (ENNReal.ofReal t) ^ m • Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1) ≤
      (Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)).map (fun v : Fin m → ℝ ↦ t⁻¹ • v) := by
  let μ := gaussianReal 0 1
  let ν := μ.map (fun x : ℝ ↦ t⁻¹ * x)
  have hsm : Measurable (fun x : ℝ ↦ t⁻¹ * x) := measurable_const.mul measurable_id
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hsm.aemeasurable).2 inferInstance
  have he : (Measure.pi (fun _ : Fin m ↦ μ)).map (fun v : Fin m → ℝ ↦ t⁻¹ • v) =
      Measure.pi (fun _ : Fin m ↦ ν) := by
    change (Measure.pi (fun _ : Fin m ↦ μ)).map (fun v : Fin m → ℝ ↦ fun i ↦ t⁻¹ * v i) = _
    exact Measure.pi_map_pi (fun _ ↦ hsm.aemeasurable)
  rw [he]
  exact finiteProduct_smul_le (scalarGaussian_smul_le_dilation ht ht₁) m

/-- The common scaling of a vector of independent standard Gaussian coordinates. -/
noncomputable def scaledScalarGaussianLaw (m : ℕ) (c : ℝ) : Measure (Fin m → ℝ) :=
  (Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)).map (fun v ↦ c • v)

/-- The centered Gaussian dilation bound also holds after any common
scale change of the vector. -/
theorem scaledScalarGaussianLaw_dilate_lower (m : ℕ) (c : ℝ) {t : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) :
    (ENNReal.ofReal t) ^ m • scaledScalarGaussianLaw m c ≤
      (scaledScalarGaussianLaw m c).map (fun v : Fin m → ℝ ↦ t⁻¹ • v) := by
  let μ := Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)
  let f : (Fin m → ℝ) → (Fin m → ℝ) := fun v ↦ c • v
  let g : (Fin m → ℝ) → (Fin m → ℝ) := fun v ↦ t⁻¹ • v
  have hf : Measurable f := measurable_const_smul _
  have hg : Measurable g := measurable_const_smul _
  have h : ((ENNReal.ofReal t) ^ m • μ).map f ≤ (μ.map g).map f :=
    Measure.map_mono (f := f) (gaussianScalarProduct_dilate_lower m ht ht₁) hf
  rw [Measure.map_smul _ hf.aemeasurable] at h
  change (ENNReal.ofReal t) ^ m • μ.map f ≤ (μ.map g).map f at h
  change (ENNReal.ofReal t) ^ m • μ.map f ≤ (μ.map f).map g
  rw [Measure.map_map hf hg] at h
  rw [Measure.map_map hg hf]
  have he : g ∘ f = f ∘ g := by
    funext v
    simp only [Function.comp_apply, f, g, smul_smul]
    rw [mul_comm]
  rwa [he]

/-- A scaled product of standard Gaussians is a probability measure. -/
instance scaledScalarGaussianLaw_probability (m : ℕ) (c : ℝ) :
    IsProbabilityMeasure (scaledScalarGaussianLaw m c) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_const_smul c).aemeasurable).2 inferInstance

private theorem inv_smul_preimage_eq {m : ℕ} {t : ℝ} (ht : t ≠ 0) (S : Set (Fin m → ℝ)) :
    (fun x : Fin m → ℝ ↦ t⁻¹ • x) ⁻¹' S = t • S := by
  ext x
  constructor
  · intro hx
    exact ⟨t⁻¹ • x, hx, smul_inv_smul₀ ht x⟩
  · rintro ⟨y, hy, rfl⟩
    change t⁻¹ • t • y ∈ S
    rwa [inv_smul_smul₀ ht]

/-- The Gaussian probability of the region between a contracted and an
expanded convex set is bounded uniformly in the shape and scale of the set. -/
theorem scaledScalarGaussianLaw_shell_le {m : ℕ} (c : ℝ) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    {K : Set (Fin m → ℝ)} (hK : Convex ℝ K) (hK₀ : (0 : Fin m → ℝ) ∈ K)
    (hKc : IsCompact K) :
    (scaledScalarGaussianLaw m c).real ((t⁻¹ • K) \ (t • K)) ≤ (2 * (m : ℝ)) * (1 - t) := by
  let μ := scaledScalarGaussianLaw m c
  let S := t⁻¹ • K
  let T := t • K
  have ht₂ : 0 < t ^ 2 := sq_pos_of_pos ht
  have ht₂₁ : t ^ 2 ≤ 1 := by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht₁), ht₁]
  have hTS : T ⊆ S := by
    rintro x ⟨y, hy, rfl⟩
    refine ⟨(t ^ 2) • y, hK.smul_mem_of_zero_mem hK₀ hy ⟨ht₂.le, ht₂₁⟩, ?_⟩
    change t⁻¹ • ((t ^ 2) • y) = t • y
    rw [smul_smul, pow_two, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  have hS : MeasurableSet S := (hKc.smul _).isClosed.measurableSet
  have hT : MeasurableSet T := (hKc.smul _).isClosed.measurableSet
  have heq : (fun x : Fin m → ℝ ↦ (t ^ 2)⁻¹ • x) ⁻¹' S = T := by
    rw [inv_smul_preimage_eq ht₂.ne']
    change t ^ 2 • (t⁻¹ • K) = t • K
    rw [smul_smul, pow_two, mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]
  have hbound : t ^ (2 * m) * μ.real S ≤ μ.real T := by
    have h := (scaledScalarGaussianLaw_dilate_lower m c ht₂ ht₂₁) S
    rw [Measure.smul_apply, Measure.map_apply (measurable_const_smul _) hS, heq] at h
    have hr := ENNReal.toReal_mono (measure_ne_top μ _) h
    change (((ENNReal.ofReal (t ^ 2)) ^ m) * μ S).toReal ≤ (μ T).toReal at hr
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht₂.le, ← pow_mul] at hr
    exact hr
  have hpow : t ^ (2 * m) ≤ 1 := pow_le_one₀ ht.le ht₁
  have hbern : 1 - t ^ (2 * m) ≤ (2 * (m : ℝ)) * (1 - t) := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ t - 1 by linarith) (2 * m)
    rw [show (1 : ℝ) + (t - 1) = t by ring] at h
    push_cast at h
    linarith only [h]
  change μ.real (S \ T) ≤ _
  rw [measureReal_sdiff hTS hT]
  calc
    _ ≤ (1 - t ^ (2 * m)) * μ.real S := by linarith only [hbound]
    _ ≤ 1 - t ^ (2 * m) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (show μ.real S ≤ 1 by simp) (sub_nonneg.mpr hpow)
    _ ≤ _ := hbern

end Ye
