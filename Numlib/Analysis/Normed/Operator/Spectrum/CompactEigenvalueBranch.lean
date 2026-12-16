/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Persistence of a simple real eigenvalue of a compact operator
-/

open ContinuousLinearMap Filter Module.End Set
open scoped Topology

namespace IsCompactOperator

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

set_option maxHeartbeats 2000000 in
-- Invert the derivative on the eigenvector and the invariant kernel of its dual functional.
/-- A simple nonzero real eigenvalue of a compact operator has a continuous
real eigenpair branch under operator-norm perturbations. The dual functional
normalizes the eigenvectors and is nonzero on the initial eigenvector. -/
theorem exists_continuous_eigenpair_of_simple {A : X →L[ℝ] X} (hA : IsCompactOperator A)
    {l : ℝ} (hl : l ≠ 0) {u : X} (hu : A u = l • u)
    (φ : X →L[ℝ] ℝ) (hφu : φ u = 1) (hφ : ∀ x, φ (A x) = l * φ x)
    (hsimple : ∀ x, A x = l • x → ∃ c : ℝ, x = c • u) :
    ∃ (mu : (X →L[ℝ] X) → ℝ) (v : (X →L[ℝ] X) → X),
      ContinuousAt mu A ∧ ContinuousAt v A ∧ mu A = l ∧ v A = u ∧
        ∀ᶠ B in 𝓝 A, v B ≠ 0 ∧ B (v B) = mu B • v B := by
  let K := φ.ker
  let : CompleteSpace K := φ.isClosed_ker.completeSpace_coe
  have hmaps : Set.MapsTo A K K := by
    intro x hx
    change φ (A x) = 0
    rw [hφ, show φ x = 0 from hx, mul_zero]
  let A₀ : K →L[ℝ] K := A.restrict hmaps
  have hA₀ : IsCompactOperator A₀ := hA.restrict hmaps φ.isClosed_ker
  have hno : ¬ HasEigenvalue (A₀ : K →ₗ[ℝ] K) l := by
    intro h
    obtain ⟨z, hz⟩ := h.exists_hasEigenvector
    have hAz : A z.val = l • z.val := by
      have h₁ := (hasEigenvector_iff.mp hz).1
      exact congrArg Subtype.val (by simpa only [mem_genEigenspace_one] using h₁)
    obtain ⟨c, hc⟩ := hsimple z.val hAz
    have hzφ : φ z.val = 0 := z.property
    rw [hc, map_smul, hφu, smul_eq_mul, mul_one] at hzφ
    exact (hasEigenvector_iff.mp hz).2 (Subtype.ext (by rw [hc, hzφ, zero_smul]; rfl))
  have hres := (hA₀.hasEigenvalue_or_mem_resolventSet hl).resolve_left hno
  have hunit : IsUnit (A₀ - l • (1 : K →L[ℝ] K)) := by
    rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one] at hres
    rw [← IsUnit.neg_iff, neg_sub]
    exact hres
  have hsur := (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).2
  let Op := X →L[ℝ] X
  let Y := Op × ℝ × X
  let p : Y := (A, l, u)
  let p₁ : Y →L[ℝ] Op := ContinuousLinearMap.fst ℝ Op (ℝ × X)
  let p₂ : Y →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ X).comp
    (ContinuousLinearMap.snd ℝ Op (ℝ × X))
  let p₃ : Y →L[ℝ] X := (ContinuousLinearMap.snd ℝ ℝ X).comp
    (ContinuousLinearMap.snd ℝ Op (ℝ × X))
  let F (y : Y) : Y := (y.1, φ y.2.2, y.1 y.2.2 - y.2.1 • y.2.2)
  let D : Y →L[ℝ] Y := p₁.prod ((φ.comp p₃).prod
    (A.comp p₃ + p₁.flip u - (l • p₃ + p₂.smulRight u)))
  have happly (B : Op) (s : ℝ) (z : X) :
      D (B, s, z) = (B, φ z, (A z - l • z) - s • u + B u) := by
    change (B, φ z, A z + B u - (l • z + s • u)) = _
    congr 2
    abel
  have hFD : HasStrictFDerivAt F D p := by
    have h₁ : HasStrictFDerivAt (fun y : Y => y.1) p₁ p := p₁.hasStrictFDerivAt
    have h₂ : HasStrictFDerivAt (fun y : Y => y.2.1) p₂ p := p₂.hasStrictFDerivAt
    have h₃ : HasStrictFDerivAt (fun y : Y => y.2.2) p₃ p := p₃.hasStrictFDerivAt
    have hφ' : HasStrictFDerivAt (fun y : Y => φ y.2.2) (φ.comp p₃) p :=
      (φ.comp p₃).hasStrictFDerivAt
    exact h₁.prodMk (hφ'.prodMk ((h₁.clm_apply h₃).sub (h₂.smul h₃)))
  have hker : ∀ y : Y, D y = 0 → y = 0 := by
    rintro ⟨B, s, z⟩ h
    rw [happly] at h
    have hB : B = 0 := congrArg Prod.fst h
    have hz : φ z = 0 := congrArg (fun a : Y => a.2.1) h
    have hAz : A z - l • z - s • u = 0 := by
      have he := congrArg (fun a : Y => a.2.2) h
      change A z - l • z - s • u + B u = 0 at he
      simpa only [hB, zero_apply, add_zero] using he
    have hs := congrArg (fun z => φ z) hAz
    rw [map_sub, map_sub, hφ, map_smul, map_smul, hφu, hz, smul_eq_mul, smul_eq_mul,
      mul_zero, sub_zero, mul_one, zero_sub, map_zero, neg_eq_zero] at hs
    have he : A z = l • z := by simpa only [hs, zero_smul, sub_zero, sub_eq_zero] using hAz
    obtain ⟨c, hc⟩ := hsimple z he
    rw [hc, map_smul, hφu, smul_eq_mul, mul_one] at hz
    change (B, s, z) = (0, 0, 0)
    exact Prod.ext hB (Prod.ext hs (by simpa only [hz, zero_smul] using hc))
  have hDinj : Function.Injective D := by
    intro x y he
    exact sub_eq_zero.mp (hker (x - y) (by rw [map_sub, he, sub_self]))
  have hDsur : Function.Surjective D := by
    rintro ⟨B, s, z⟩
    let w := z - B u
    have hw : φ (w - φ w • u) = 0 := by
      rw [map_sub, map_smul, hφu, smul_eq_mul, mul_one, sub_self]
    obtain ⟨x, hx⟩ := hsur ⟨w - φ w • u, hw⟩
    have hx' : A x.val - l • x.val = w - φ w • u := congrArg Subtype.val hx
    refine ⟨(B, -φ w, x.val + s • u), ?_⟩
    rw [happly]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · rw [map_add, map_smul, hφu, smul_eq_mul, mul_one, show φ x.val = 0 from x.property,
        zero_add]
    · change A (x.val + s • u) - l • (x.val + s • u) - (-φ w) • u + B u = z
      rw [map_add, map_smul, hu, smul_add, smul_comm s l u, add_sub_add_right_eq_sub,
        hx', neg_smul, sub_neg_eq_add, sub_add_cancel]
      exact sub_add_cancel z (B u)
  let E := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hDinj)
    (LinearMap.range_eq_top.mpr hDsur)
  have hDE : (E : Y →L[ℝ] Y) = D := rfl
  rw [← hDE] at hFD
  let g := hFD.localInverse F E p
  let k (B : Op) : Y := (B, 1, 0)
  have hk : ContinuousAt k A := continuousAt_id.prodMk continuousAt_const
  have hkA : k A = F p := by simp [k, F, p, hφu, hu]
  have hg : ContinuousAt g (F p) := hFD.to_localInverse.continuousAt
  have hgA : g (k A) = p := hkA ▸ hFD.localInverse_apply_image
  let mu (B : Op) : ℝ := (g (k B)).2.1
  let v (B : Op) : X := (g (k B)).2.2
  have hgk : ContinuousAt (g ∘ k) A := (hkA.symm ▸ hg).comp hk
  refine ⟨mu, v, hgk.snd.fst, hgk.snd.snd, congrArg (fun a : Y => a.2.1) hgA,
    congrArg (fun a : Y => a.2.2) hgA, ?_⟩
  have ht : Tendsto k (𝓝 A) (𝓝 (F p)) := hkA ▸ hk
  filter_upwards [ht.eventually hFD.eventually_right_inverse] with B h
  have hB : (g (k B)).1 = B := congrArg Prod.fst h
  have hv : φ (v B) = 1 := congrArg (fun a : Y => a.2.1) h
  have he : (g (k B)).1 (v B) - mu B • v B = 0 := congrArg (fun a : Y => a.2.2) h
  refine ⟨?_, ?_⟩
  · intro h
    simp only [h, map_zero, zero_ne_one] at hv
  · rw [hB, sub_eq_zero] at he
    exact he

/-- For compact operators converging in norm, the greatest real eigenvalues
converge to the greatest real eigenvalue of the limit if it is positive
and simple. The dual functional specifies its invariant complement. -/
theorem tendsto_greatest_real_eigenvalue_of_simple {A : X →L[ℝ] X} (hA : IsCompactOperator A)
    {l : ℝ} (hl : 0 < l) {u : X} (hu : A u = l • u)
    (φ : X →L[ℝ] ℝ) (hφu : φ u = 1) (hφ : ∀ x, φ (A x) = l * φ x)
    (hsimple : ∀ x, A x = l • x → ∃ c : ℝ, x = c • u)
    (hmax : ∀ r, 0 < r → HasEigenvalue (A : X →ₗ[ℝ] X) r → r ≤ l)
    {Aj : ℕ → (X →L[ℝ] X)} (hAj : ∀ j, IsCompactOperator (Aj j))
    (hAt : Tendsto Aj atTop (𝓝 A)) :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 l) ∧ ∀ᶠ j in atTop,
      0 < s j ∧ IsGreatest {r : ℝ | HasEigenvalue ((Aj j : X →L[ℝ] X) : X →ₗ[ℝ] X) r} (s j) := by
  obtain ⟨mu, v, hmut, _, hmua, _, hbranch⟩ :=
    hA.exists_continuous_eigenpair_of_simple hl.ne' hu φ hφu hφ hsimple
  have hlim : Tendsto (fun j => mu (Aj j)) atTop (𝓝 l) :=
    hmua ▸ hmut.tendsto.comp hAt
  have hspec : ∀ᶠ j in atTop, mu (Aj j) ∈ spectrum ℝ (Aj j) := by
    filter_upwards [hAt.eventually hbranch, hlim.eventually (Ioi_mem_nhds hl)] with j hj hp
    apply ((hAj j).hasEigenvalue_iff_mem_spectrum (show 0 < mu (Aj j) from hp).ne').1
    exact hasEigenvalue_of_hasEigenvector (x := v (Aj j))
      (hasEigenvector_iff.2 ⟨mem_genEigenspace_one.mpr hj.2, hj.1⟩)
  let s (j : ℕ) := sSup (spectrum ℝ (Aj j))
  have hs (j : ℕ) (hj : (spectrum ℝ (Aj j)).Nonempty) : IsGreatest (spectrum ℝ (Aj j)) (s j) :=
    (spectrum.isCompact ℝ (Aj j)).isGreatest_sSup hj
  have hs' : ∀ᶠ j in atTop, IsGreatest (spectrum ℝ (Aj j)) (s j) := by
    filter_upwards [hspec] with j hj
    exact hs j ⟨_, hj⟩
  have hlower (b : ℝ) (hb : b < l) : ∀ᶠ j in atTop, b < s j := by
    filter_upwards [hspec, hs', hlim.eventually (Ioi_mem_nhds hb)] with j hj hsJ hmu
    exact (show b < mu (Aj j) from hmu).trans_le (hsJ.2 hj)
  have hupper (b : ℝ) (hb : l < b) : ∀ᶠ j in atTop, s j < b := by
    by_contra h
    have hfreq : ∃ᶠ j in atTop, b ≤ s j := by
      simpa only [Filter.Frequently, not_le] using h
    have hB : ∀ᶠ j in atTop, ‖Aj j‖ < ‖A‖ + 1 :=
      hAt.norm.eventually (Iio_mem_nhds (lt_add_one _))
    obtain ⟨t, ht, h⟩ :=
      exists_seq_forall_of_frequently ((hfreq.and_eventually hs').and_eventually hB)
    let M := (‖A‖ + 1) * ‖(1 : X →L[ℝ] X)‖
    have hI (j : ℕ) : s (t j) ∈ Icc b M := by
      refine ⟨(h j).1.1, ?_⟩
      exact (le_abs_self _).trans ((spectrum.norm_le_norm_mul_of_mem (h j).1.2.1).trans
        (mul_le_mul_of_nonneg_right (h j).2.le (norm_nonneg _)))
    obtain ⟨z, hzI, ψ, hψ, hz⟩ := isCompact_Icc.tendsto_subseq hI
    let Op := X →L[ℝ] X
    let G (p : Op × ℝ) : Op := algebraMap ℝ Op p.2 - p.1
    have hG : Continuous G := (continuous_algebraMap ℝ Op).comp continuous_snd |>.sub continuous_fst
    have hclosed : IsClosed {p : Op × ℝ | p.2 ∈ spectrum ℝ p.1} := by
      change IsClosed (G ⁻¹' {x : Op | IsUnit x}ᶜ)
      exact Units.isOpen.isClosed_compl.preimage hG
    have hprod : Tendsto (fun j => (Aj (t (ψ j)), s (t (ψ j)))) atTop (𝓝 (A, z)) :=
      ((hAt.comp ht).comp hψ.tendsto_atTop).prodMk_nhds hz
    have hzs : z ∈ spectrum ℝ A := hclosed.mem_of_tendsto hprod
      (Eventually.of_forall fun j => (h (ψ j)).1.2.1)
    have hpos : 0 < z := hl.trans (hb.trans_le hzI.1)
    exact (hb.trans_le hzI.1).not_ge
      (hmax z hpos ((hA.hasEigenvalue_iff_mem_spectrum hpos.ne').2 hzs))
  refine ⟨s, tendsto_order.2 ⟨hlower, hupper⟩, ?_⟩
  filter_upwards [hlower 0 hl, hs'] with j hp hspecJ
  refine ⟨hp, ((hAj j).hasEigenvalue_iff_mem_spectrum hp.ne').2 hspecJ.1, ?_⟩
  intro r hr
  by_cases hzero : r = 0
  · exact hzero ▸ hp.le
  · exact hspecJ.2 (((hAj j).hasEigenvalue_iff_mem_spectrum hzero).1 hr)

end IsCompactOperator
