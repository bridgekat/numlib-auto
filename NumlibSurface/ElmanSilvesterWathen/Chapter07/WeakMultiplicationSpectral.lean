/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Normed.Operator.Spectrum.CompactEigenvalueBranch
import NumlibSurface.ElmanSilvesterWathen.Chapter07.WeakMultiplicationForms

/-!
# Elman, Silvester and Wathen, Chapter 7: Convergence of the least positive real weak multiplication eigenvalue

This module accompanies Chapter 7 of [elman2014finite]. , with the inequality in (7.34) and a simple
positive principal eigenvalue with a left eigenfunction pairing nontrivially with the right one.
Under coercivity, compact volume embedding, and conforming approximation, the least positive real
discrete pencil eigenvalues exist eventually and converge to the continuous one.
-/

open Filter Matrix MeasureTheory Module.End Set TopologicalSpace
open scoped Matrix Topology

namespace ElmanSilvesterWathen.Chapter07

open Chapter01

local notation "X[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "H[" n "," Ω "]" => SobolevEuclidean n 1 2 Ω

set_option maxHeartbeats 4000000 in
-- Pass from positive pencil eigenvalues to reciprocals of compact-operator eigenvalues.
/-- **Theorem 7.8** of [elman2014finite], with the inequality in (7.34) and
a simple positive principal eigenvalue with a left eigenfunction pairing
nontrivially with the right one. Under coercivity, compact volume embedding,
and conforming approximation, the least positive real discrete pencil
eigenvalues exist eventually and converge to the continuous one. -/
theorem theorem_7_8 {n : ℕ} {ind : ℕ → Type*} [∀ j, Fintype (ind j)]
    {Ω : Opens X[n]} {V : Submodule ℝ H[n,Ω]} [CompleteSpace V]
    {h : ℕ → ℝ} {R : ∀ j, Matrix (ind j) (ind j) ℝ} {r : X[n] → ℝ}
    (U : ∀ j, (ind j → ℝ) →ₗ[ℝ] V) (hU : ∀ j, Function.Injective (U j))
    (hw : IsWeakMultiplication Ω h R (fun j => V.subtype.comp (U j)) r)
    (a : SesqForm ℝ V) {c : ℝ} (hc : 0 < c) (ha : a.IsCoerciveWith c)
    (hJ : IsCompactOperator (poissonVolumeValue : H[n,Ω] →L[ℝ] poissonL2 Ω))
    (hDense : ∀ (u : V) (δ : ℝ), 0 < δ → ∀ᶠ j in atTop, ∃ x, ‖u - U j x‖ < δ)
    {μ₀ : ℝ} {u₀ w₀ : V}
    (hu : ∀ v : V, a u₀ v = μ₀ * weakMultiplicationPairing Ω r u₀.val v.val)
    (hmin : IsLeast {m : ℝ | 0 < m ∧ ∃ u : V, u ≠ 0 ∧
      ∀ v : V, a u v = m * weakMultiplicationPairing Ω r u.val v.val} μ₀)
    (hsimple : ∀ u : V, (∀ v : V, a u v = μ₀ * weakMultiplicationPairing Ω r u.val v.val) →
      ∃ k : ℝ, u = k • u₀)
    (hleft : ∀ u : V, a u w₀ = μ₀ * weakMultiplicationPairing Ω r u.val w₀.val)
    (hpair : weakMultiplicationPairing Ω r u₀.val w₀.val ≠ 0) :
    ∃ m : ℕ → ℝ, Tendsto m atTop (𝓝 μ₀) ∧ ∀ᶠ j in atTop,
      IsLeast {p : ℝ | 0 < p ∧ ∃ x : ind j → ℝ, x ≠ 0 ∧
        ∀ y : ind j → ℝ, a (U j x) (U j y) = p * (h j ^ 2 * ((R j *ᵥ x) ⬝ᵥ y))} (m j) := by
  classical
  obtain ⟨T, Tj, hT, hTjc, hT_eq, hTj_mem, hTj_eq, ht⟩ :=
    hw.exists_convergent_solutionOperators U hU a hc ha hJ hDense
  have hμ : 0 < μ₀ := hmin.1.1
  let P (u v : V) := weakMultiplicationPairing Ω r u.val v.val
  have ha_smul (k : ℝ) (u v : V) : a (k • u) v = k * a u v := by
    let L : V →L[ℝ] V →L[ℝ] ℝ := a
    change L (k • u) v = k * L u v
    rw [map_smul, smul_apply, smul_eq_mul]
  have ha_sub (u v w : V) : a (u - v) w = a u w - a v w := by
    let L : V →L[ℝ] V →L[ℝ] ℝ := a
    change L (u - v) w = L u w - L v w
    rw [map_sub, sub_apply]
  have ha_zero (x : V) (hx : a x x = 0) : x = 0 := by
    by_contra hn
    have hh := ha x
    rw [hx, map_zero] at hh
    exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hn))).not_ge hh
  have hspell (u v : V) : a (T u) v = P u v := hT_eq u v
  have hz_cont {s : ℝ} (hs : s ≠ 0) {u : V} (hTu : T u = s • u) :
      ∀ v : V, a u v = s⁻¹ * P u v := by
    intro v
    rw [← hspell, hTu, ha_smul, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  have hTu₀ : T u₀ = μ₀⁻¹ • u₀ := by
    apply sub_eq_zero.mp
    let v := T u₀ - μ₀⁻¹ • u₀
    change v = 0
    apply ha_zero
    change a (T u₀ - μ₀⁻¹ • u₀) v = 0
    rw [ha_sub, hspell, ha_smul, hu, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul,
      sub_self]
  let B := (weakMultiplicationForm hw.1).restrict V
  have hB (u v : V) : B u v = P u v := weakMultiplicationForm_apply hw.1 u.val v.val
  let π : V →L[ℝ] ℝ := (P u₀ w₀)⁻¹ • B.flip w₀
  have hπ (u : V) : π u = (P u₀ w₀)⁻¹ * P u w₀ := by
    change (P u₀ w₀)⁻¹ * B u w₀ = _
    rw [hB]
  have hπu : π u₀ = 1 := by rw [hπ, inv_mul_cancel₀ hpair]
  have hπT (u : V) : π (T u) = μ₀⁻¹ * π u := by
    have he := (hspell u w₀).symm.trans (hleft (T u))
    change P u w₀ = μ₀ * P (T u) w₀ at he
    rw [hπ, hπ, he]
    field_simp
  have hsim (u : V) (huT : T u = μ₀⁻¹ • u) : ∃ k : ℝ, u = k • u₀ := by
    apply hsimple
    simpa only [inv_inv] using hz_cont (inv_ne_zero hμ.ne') huT
  have hmax (s : ℝ) (hs : 0 < s) (hev : HasEigenvalue (T : V →ₗ[ℝ] V) s) : s ≤ μ₀⁻¹ := by
    obtain ⟨u, huT, hnonzero⟩ := hev.exists_hasEigenvector
    have huT' : T u = s • u := mem_genEigenspace_one.mp huT
    have hl := hmin.2 (show s⁻¹ ∈ {m : ℝ | 0 < m ∧ ∃ u : V, u ≠ 0 ∧
        ∀ v : V, a u v = m * weakMultiplicationPairing Ω r u.val v.val} from
      ⟨inv_pos.mpr hs, u, hnonzero, hz_cont hs.ne' huT'⟩)
    exact (le_inv_comm₀ hs hμ).2 hl
  have hdisc (j : ℕ) {s : ℝ} (hs : 0 < s) :
      HasEigenvalue ((Tj j : V →L[ℝ] V) : V →ₗ[ℝ] V) s ↔
        ∃ x : ind j → ℝ, x ≠ 0 ∧ ∀ y,
          a (U j x) (U j y) = s⁻¹ * (h j ^ 2 * ((R j *ᵥ x) ⬝ᵥ y)) := by
    constructor
    · intro hev
      obtain ⟨z, hz, hn⟩ := hev.exists_hasEigenvector
      have htz : Tj j z = s • z := mem_genEigenspace_one.mp hz
      have hmem : z ∈ LinearMap.range (U j) := by
        have he := (LinearMap.range (U j)).smul_mem s⁻¹ (hTj_mem j z)
        rwa [htz, inv_smul_smul₀ hs.ne'] at he
      obtain ⟨x, rfl⟩ := hmem
      refine ⟨x, fun hx => hn (by rw [hx, map_zero]), ?_⟩
      intro y
      rw [← hTj_eq, htz, ha_smul, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    · rintro ⟨x, hn, hx⟩
      apply hasEigenvalue_of_hasEigenvector (x := U j x)
      refine hasEigenvector_iff.2 ⟨mem_genEigenspace_one.2 ?_, ?_⟩
      · change Tj j (U j x) = s • U j x
        apply sub_eq_zero.mp
        let z := Tj j (U j x) - s • U j x
        have hz : z ∈ LinearMap.range (U j) :=
          (LinearMap.range (U j)).sub_mem (hTj_mem j (U j x))
            ((LinearMap.range (U j)).smul_mem s ⟨x, rfl⟩)
        change z = 0
        apply ha_zero
        obtain ⟨y, hy⟩ := hz
        have he : a z (U j y) = 0 := by
          change a (Tj j (U j x) - s • U j x) (U j y) = 0
          rw [ha_sub, hTj_eq, ha_smul, hx, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul,
            sub_self]
        simpa only [hy] using he
      · intro hzero
        exact hn (hU j (hzero.trans (map_zero _).symm))
  obtain ⟨s, hst, hsg⟩ := hT.tendsto_greatest_real_eigenvalue_of_simple (inv_pos.mpr hμ)
    hTu₀ π hπu hπT hsim hmax hTjc ht
  refine ⟨fun j => (s j)⁻¹, by simpa only [inv_inv] using hst.inv₀ (inv_ne_zero hμ.ne'), ?_⟩
  filter_upwards [hsg] with j hj
  refine ⟨⟨inv_pos.mpr hj.1, (hdisc j hj.1).1 hj.2.1⟩, ?_⟩
  rintro p ⟨hp, hpencil⟩
  have he := (hdisc j (inv_pos.mpr hp)).2 (by simpa only [inv_inv] using hpencil)
  exact (inv_le_inv₀ hj.1 (inv_pos.mpr hp)).2 (hj.2.2 he) |>.trans_eq (inv_inv p)

private def quarterTurn : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (-(ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Isolation of the limiting real eigenvalue alone allows the perturbed
pencils to lose all real eigenvalues. The compact two-dimensional model
has a double eigenvalue at the limit and a skew perturbation. -/
theorem weakMultiplication_isolated_eigenvalue_counterexample :
    ∃ A : ℝ → ((ℝ × ℝ) →L[ℝ] ℝ × ℝ), Continuous A ∧
      (∀ s : ℝ, HasEigenvalue (A 0 : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) s ↔ s = 1) ∧
      (∀ t : ℝ, t ≠ 0 → ∀ s : ℝ, ¬ HasEigenvalue (A t : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) s) := by
  let A (t : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := 1 + t • quarterTurn
  have hA (t : ℝ) (v : ℝ × ℝ) : A t v = (v.1 - t * v.2, v.2 + t * v.1) := by
    change (v.1 + t * (-v.2), v.2 + t * v.1) = _
    rw [mul_neg, sub_eq_add_neg]
  have h₁ (t s : ℝ) {v : ℝ × ℝ} (hv : A t v = s • v) :
      (1 - s) * v.1 - t * v.2 = 0 := by
    rw [hA] at hv
    have he := congrArg Prod.fst hv
    change v.1 - t * v.2 = s * v.1 at he
    linarith
  have h₂ (t s : ℝ) {v : ℝ × ℝ} (hv : A t v = s • v) :
      t * v.1 + (1 - s) * v.2 = 0 := by
    rw [hA] at hv
    have he := congrArg Prod.snd hv
    change v.2 + t * v.1 = s * v.2 at he
    linarith
  refine ⟨A, continuous_const.add (continuous_id.smul continuous_const), ?_, ?_⟩
  · intro s
    constructor
    · intro he
      obtain ⟨v, hv, hne⟩ := he.exists_hasEigenvector
      have hv' := mem_genEigenspace_one.mp hv
      by_contra hs
      have hns : 1 - s ≠ 0 := sub_ne_zero.mpr (fun h => hs h.symm)
      have ha : (1 - s) * v.1 = 0 := by simpa using h₁ 0 s hv'
      have hb : (1 - s) * v.2 = 0 := by simpa using h₂ 0 s hv'
      exact hne (Prod.ext ((mul_eq_zero.mp ha).resolve_left hns)
        ((mul_eq_zero.mp hb).resolve_left hns))
    · rintro rfl
      apply hasEigenvalue_of_hasEigenvector (x := ((1, 0) : ℝ × ℝ))
      refine hasEigenvector_iff.2 ⟨mem_genEigenspace_one.2 ?_, by norm_num⟩
      change A 0 (1, 0) = (1 : ℝ) • ((1, 0) : ℝ × ℝ)
      simp [hA]
  · intro t ht s he
    obtain ⟨v, hv, hne⟩ := he.exists_hasEigenvector
    have hv' := mem_genEigenspace_one.mp hv
    have hh : t * (v.1 ^ 2 + v.2 ^ 2) = 0 := by
      linear_combination v.1 * h₂ t s hv' - v.2 * h₁ t s hv'
    have heq := (mul_eq_zero.mp hh).resolve_left ht
    have hfst : v.1 = 0 := by nlinarith only [heq, sq_nonneg v.2]
    have hsnd : v.2 = 0 := by nlinarith only [heq, sq_nonneg v.1]
    exact hne (Prod.ext hfst hsnd)

end ElmanSilvesterWathen.Chapter07
