/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Local pseudo-arclength continuation

Appending a transverse scalar constraint makes the augmented derivative
invertible at a simple kernel with a complementary parameter derivative.
The implicit function theorem then gives the local solution chart.
-/

open Filter
open scoped Topology ContDiff

namespace NonlinearContinuation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Extend the physical derivative by a scalar equation transverse to the
tangent of the solution branch. -/
noncomputable def pseudoArclengthDerivative (A : X →L[ℝ] Y) (b : Y)
    (ℓ : (ℝ × X) →L[ℝ] ℝ) : (ℝ × X) →L[ℝ] (Y × ℝ) :=
  (((ContinuousLinearMap.fst ℝ ℝ X).smulRight b) +
    A.comp (ContinuousLinearMap.snd ℝ ℝ X)).prod ℓ

/-- The augmented derivative is invertible at a simple-kernel fold with a
transverse parameter derivative. The scalar equation must act nontrivially
on the kernel direction. -/
theorem pseudoArclengthDerivative_isInvertible [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℝ] Y) (b : Y) (v : X) (ℓ : (ℝ × X) →L[ℝ] ℝ)
    (hker : LinearMap.ker (A : X →ₗ[ℝ] Y) = ℝ ∙ v)
    (hb : b ≠ 0) (htrans : IsCompl (ℝ ∙ b) (LinearMap.range (A : X →ₗ[ℝ] Y)))
    (hℓ : ℓ (0, v) ≠ 0) :
    (pseudoArclengthDerivative A b ℓ).IsInvertible := by
  let D := ((ContinuousLinearMap.fst ℝ ℝ X).smulRight b) +
    A.comp (ContinuousLinearMap.snd ℝ ℝ X)
  let G := D.prod ℓ
  have hD (t : ℝ) (x : X) : D (t, x) = t • b + A x := rfl
  have hDker (z : ℝ × X) (hz : D z = 0) : ∃ s : ℝ, z = s • (0, v) := by
    rcases z with ⟨t, x⟩
    rw [hD] at hz
    have hs₁ : t • b ∈ (ℝ ∙ b) := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)
    have hs₂ : t • b ∈ LinearMap.range (A : X →ₗ[ℝ] Y) :=
      ⟨-x, (A.map_neg x).trans ((eq_neg_iff_add_eq_zero.mpr hz).symm)⟩
    have hs := (Submodule.disjoint_def.mp htrans.disjoint) _ hs₁ hs₂
    have ht := (smul_eq_zero.mp hs).resolve_right hb
    subst t
    simp only [zero_smul, zero_add] at hz
    have hspan : x ∈ (ℝ ∙ v) := by
      rw [← hker]
      exact hz
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hspan
    refine ⟨s, Prod.ext ?_ hs.symm⟩
    simp
  have hDsurj : Function.Surjective D := by
    intro y
    have hy : y ∈ (ℝ ∙ b) ⊔ LinearMap.range (A : X →ₗ[ℝ] Y) := by
      rw [htrans.sup_eq_top]
      trivial
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hy
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨x, rfl⟩ := hw
    exact ⟨(t, x), (hD t x).trans huw⟩
  have hGinj : Function.Injective G := by
    apply (injective_iff_map_eq_zero G).2
    intro z hz
    have hd : D z = 0 := congrArg Prod.fst hz
    have hl : ℓ z = 0 := congrArg Prod.snd hz
    obtain ⟨s, rfl⟩ := hDker z hd
    rw [map_smul, smul_eq_mul] at hl
    have hs := (mul_eq_zero.mp hl).resolve_right hℓ
    simp [hs]
  have hGsurj : Function.Surjective G := by
    rintro ⟨y, a⟩
    obtain ⟨z, hdz⟩ := hDsurj y
    let k : ℝ × X := (0, v)
    have hkv : A v = 0 := by
      have hm : v ∈ LinearMap.ker (A : X →ₗ[ℝ] Y) := by
        rw [hker]
        exact Submodule.mem_span_singleton_self v
      exact hm
    have hk : D k = 0 := by rw [hD, zero_smul, zero_add, hkv]
    let t := (a - ℓ z) / ℓ k
    refine ⟨z + t • k, Prod.ext ?_ ?_⟩
    · change D (z + t • k) = y
      rw [map_add, map_smul, hdz, hk, smul_zero, add_zero]
    · change ℓ (z + t • k) = a
      rw [map_add, map_smul, smul_eq_mul, show t = (a - ℓ z) / ℓ k from rfl,
        div_mul_cancel₀ _ hℓ]
      ring
  exact ⟨ContinuousLinearEquiv.ofBijective G (LinearMap.ker_eq_bot.mpr hGinj)
    (LinearMap.range_eq_top.mpr hGsurj), rfl⟩

/-- The augmented equation prescribes a scalar displacement along a
chosen transverse tangent coordinate. -/
def pseudoArclengthResidual (F : (ℝ × X) → Y) (z₀ : ℝ × X)
    (ℓ : (ℝ × X) →L[ℝ] ℝ) (s : ℝ) (z : ℝ × X) : Y × ℝ :=
  (F z, ℓ (z - z₀) - s)

/-- The transverse scalar constraint gives a locally differentiable
parameterization near a simple-kernel fold. Solutions are locally unique
near the base pair at each prescribed tangent displacement. -/
theorem pseudoArclength_exists_contDiff [CompleteSpace X] [CompleteSpace Y]
    {F : (ℝ × X) → Y} {z₀ : ℝ × X} (hzero : F z₀ = 0)
    (hreg : ContDiffAt ℝ 1 F z₀) (A : X →L[ℝ] Y) (b : Y) (v : X)
    (hderiv : HasFDerivAt F (((ContinuousLinearMap.fst ℝ ℝ X).smulRight b) +
      A.comp (ContinuousLinearMap.snd ℝ ℝ X)) z₀)
    (hker : LinearMap.ker (A : X →ₗ[ℝ] Y) = ℝ ∙ v)
    (hb : b ≠ 0) (htrans : IsCompl (ℝ ∙ b) (LinearMap.range (A : X →ₗ[ℝ] Y)))
    (ℓ : (ℝ × X) →L[ℝ] ℝ) (hℓ : ℓ (0, v) ≠ 0) :
    ∃ ψ : ℝ → ℝ × X, ψ 0 = z₀ ∧ ContDiffAt ℝ 1 ψ 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), F (ψ s) = 0 ∧ ℓ (ψ s - z₀) = s) ∧
      ∀ᶠ q : ℝ × (ℝ × X) in 𝓝 (0, z₀),
        pseudoArclengthResidual F z₀ ℓ q.1 q.2 = 0 ↔ ψ q.1 = q.2 := by
  let H (q : ℝ × (ℝ × X)) := pseudoArclengthResidual F z₀ ℓ q.1 q.2
  have hC : ContDiffAt ℝ 1 H (0, z₀) := by
    have hF : ContDiffAt ℝ 1 (fun q : ℝ × (ℝ × X) => F q.2) (0, z₀) :=
      hreg.comp _ contDiffAt_snd
    have hArc : ContDiffAt ℝ 1 (fun q : ℝ × (ℝ × X) => ℓ (q.2 - z₀) - q.1) (0, z₀) :=
      ((ℓ.contDiff.contDiffAt).comp _ (contDiffAt_snd.sub contDiffAt_const)).sub contDiffAt_fst
    exact hF.prodMk hArc
  have hvert : HasFDerivAt (fun z => H (0, z)) (pseudoArclengthDerivative A b ℓ) z₀ := by
    have hlin := ℓ.hasFDerivAt.comp z₀ ((hasFDerivAt_id z₀).sub_const z₀)
    simpa only [H, pseudoArclengthResidual, sub_zero, pseudoArclengthDerivative,
      Function.comp_apply, id_eq, ContinuousLinearMap.comp_id] using hderiv.prodMk hlin
  let inr := ContinuousLinearMap.inr ℝ ℝ (ℝ × X)
  have hD := (hC.differentiableAt (show (1 : ℕ∞ω) ≠ 0 from one_ne_zero)).hasFDerivAt
  have hh : HasFDerivAt (fun z => H (0, z))
      ((fderiv ℝ H (0, z₀)).comp inr) z₀ :=
    hD.comp z₀ (hasFDerivAt_prodMk_right (0 : ℝ) z₀)
  have hi : ((fderiv ℝ H (0, z₀)).comp inr).IsInvertible := by
    rw [hh.unique hvert]
    exact pseudoArclengthDerivative_isInvertible A b v ℓ hker hb htrans hℓ
  have hn : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  let ψ := hC.implicitFunction hn hi
  have hbase : H (0, z₀) = 0 := by simp [H, pseudoArclengthResidual, hzero]
  refine ⟨ψ, hC.implicitFunction_apply_self hn hi, hC.contDiffAt_implicitFunction hn hi, ?_, ?_⟩
  · filter_upwards [hC.eventually_apply_implicitFunction hn hi] with s hs
    have he : H (s, ψ s) = 0 := hs.trans hbase
    exact ⟨congrArg Prod.fst he, sub_eq_zero.mp (congrArg Prod.snd he)⟩
  · simpa only [H, ψ, hbase] using hC.eventually_apply_eq_iff_implicitFunction hn hi

end NonlinearContinuation
