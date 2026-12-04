/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Sign.Basic
import Numlib.Algebra.Polynomial.RootSignQueries

/-!
# Root sampling of polynomial signs on a bounded interval
-/

open Set SignType

namespace Polynomial

private noncomputable def boundedSignProduct {ι : Type*} [Fintype ι]
    (a b : ℝ) (q : ι → ℝ[X]) : ℝ[X] := by
  classical
  exact (X - C a) * (X - C b) * (∏ i ∈ Finset.univ.filter (fun i => q i ≠ 0), q i)

private theorem boundedSignProduct_degree {ι : Type*} [Fintype ι]
    (a b : ℝ) (q : ι → ℝ[X]) : 2 ≤ (boundedSignProduct a b q).natDegree := by
  classical
  have hn : (∏ i ∈ Finset.univ.filter (fun i => q i ≠ 0), q i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => (Finset.mem_filter.mp hi).2
  rw [boundedSignProduct, natDegree_mul (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)) hn,
    natDegree_mul (X_sub_C_ne_zero a) (X_sub_C_ne_zero b), natDegree_X_sub_C, natDegree_X_sub_C]
  omega

private theorem boundedSignProduct_ne_zero {ι : Type*} [Fintype ι]
    (a b : ℝ) (q : ι → ℝ[X]) : boundedSignProduct a b q ≠ 0 := by
  have hd := boundedSignProduct_degree a b q
  intro h
  simp [h] at hd

/-- A nonzero polynomial whose real roots sample every sign pattern attained
by the test family in the open interval with endpoints `a` and `b`. -/
noncomputable def boundedSignSamplePolynomial {ι : Type*} [Fintype ι]
    (a b : ℝ) (q : ι → ℝ[X]) : ℝ[X] :=
  boundedSignProduct a b q * (boundedSignProduct a b q).derivative

/-- The sampled polynomial is nonzero even when some or all test
polynomials are identically zero. -/
theorem boundedSignSamplePolynomial_ne_zero {ι : Type*} [Fintype ι]
    (a b : ℝ) (q : ι → ℝ[X]) : boundedSignSamplePolynomial a b q ≠ 0 := by
  have hd := boundedSignProduct_degree a b q
  exact mul_ne_zero (boundedSignProduct_ne_zero a b q) (derivative_ne_zero.mpr (by omega))

private theorem exists_Ioo_derivative_zero_between_roots {p : ℝ[X]} (hp : p ≠ 0)
    {a b x : ℝ} (ha : p.eval a = 0) (hb : p.eval b = 0)
    (hx : x ∈ Ioo a b) (hxp : p.eval x ≠ 0) :
    ∃ u v y : ℝ, a ≤ u ∧ v ≤ b ∧ x ∈ Ioo u v ∧ y ∈ Ioo u v ∧
      p.derivative.eval y = 0 ∧ ∀ z ∈ Ioo u v, p.eval z ≠ 0 := by
  classical
  let L := p.roots.toFinset.filter (fun z => z < x)
  let R := p.roots.toFinset.filter (fun z => x < z)
  have hmem (z : ℝ) : z ∈ p.roots.toFinset ↔ p.eval z = 0 := by
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
  have hLa : a ∈ L := Finset.mem_filter.mpr ⟨(hmem a).mpr ha, hx.1⟩
  have hRb : b ∈ R := Finset.mem_filter.mpr ⟨(hmem b).mpr hb, hx.2⟩
  let u := L.max' ⟨a, hLa⟩
  let v := R.min' ⟨b, hRb⟩
  have hu : u ∈ L := Finset.max'_mem _ _
  have hv : v ∈ R := Finset.min'_mem _ _
  obtain ⟨hur, hux⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvr, hxv⟩ := Finset.mem_filter.mp hv
  have hcont : Continuous p.eval :=
    continuous_iff_continuousAt.mpr fun z => (p.hasDerivAt z).continuousAt
  have huv : p.eval u = p.eval v := ((hmem u).mp hur).trans ((hmem v).mp hvr).symm
  obtain ⟨y, hy, hy'⟩ := exists_deriv_eq_zero (hux.trans hxv) hcont.continuousOn huv
  rw [p.deriv] at hy'
  refine ⟨u, v, y, L.le_max' a hLa, R.min'_le b hRb, ⟨hux, hxv⟩, hy, hy', ?_⟩
  intro z hz hzroot
  have hzr := (hmem z).mpr hzroot
  rcases lt_trichotomy z x with hzx | rfl | hxz
  · have hzL : z ∈ L := Finset.mem_filter.mpr ⟨hzr, hzx⟩
    exact (L.le_max' z hzL).not_gt hz.1
  · exact hxp hzroot
  · have hzR : z ∈ R := Finset.mem_filter.mpr ⟨hzr, hxz⟩
    exact (R.min'_le z hzR).not_gt hz.2

private theorem sign_eq_of_ne_zero_on_Ioo {f : ℝ → ℝ} (hf : Continuous f)
    {u v x y : ℝ} (hx : x ∈ Ioo u v) (hy : y ∈ Ioo u v)
    (hn : ∀ z ∈ Ioo u v, f z ≠ 0) : sign (f x) = sign (f y) := by
  have hzero (a b : ℝ) (ha : a ∈ Ioo u v) (hb : b ∈ Ioo u v)
      (han : f a < 0) (hbp : 0 < f b) : False := by
    obtain ⟨z, hz, hfz⟩ := intermediate_value_uIcc hf.continuousOn
      (show 0 ∈ uIcc (f a) (f b) by
        rw [uIcc_of_le (han.le.trans hbp.le)]
        exact ⟨han.le, hbp.le⟩)
    exact hn z ((ordConnected_Ioo.uIcc_subset ha hb) hz) hfz
  rcases lt_or_gt_of_ne (hn x hx) with hx' | hx' <;>
    rcases lt_or_gt_of_ne (hn y hy) with hy' | hy'
  · rw [sign_neg hx', sign_neg hy']
  · exact (hzero x y hx hy hx' hy').elim
  · exact (hzero y x hy hx hy' hx').elim
  · rw [sign_pos hx', sign_pos hy']

/-- Every accepted sign pattern realized inside a bounded open interval is
realized by a real root of the sampling polynomial inside that interval. -/
theorem exists_mem_Ioo_signPattern_iff_exists_sample_root {ι : Type*} [Fintype ι]
    (a b : ℝ) (q : ι → ℝ[X]) (P : (ι → SignType) → Prop) :
    (∃ x ∈ Ioo a b, P (fun i => sign ((q i).eval x))) ↔
      ∃ x ∈ Ioo a b, (boundedSignSamplePolynomial a b q).eval x = 0 ∧
        P (fun i => sign ((q i).eval x)) := by
  classical
  refine ⟨?_, fun ⟨x, hx, _, hPx⟩ => ⟨x, hx, hPx⟩⟩
  rintro ⟨x, hx, hPx⟩
  let p := boundedSignProduct a b q
  change ∃ y ∈ Ioo a b, (p * p.derivative).eval y = 0 ∧ P (fun i => sign ((q i).eval y))
  by_cases hpx : p.eval x = 0
  · exact ⟨x, hx, by simp [eval_mul, hpx], hPx⟩
  have ha : p.eval a = 0 := by simp [p, boundedSignProduct, eval_mul]
  have hb : p.eval b = 0 := by simp [p, boundedSignProduct, eval_mul]
  obtain ⟨u, v, y, hau, hvb, hxu, hyu, hder, hn⟩ :=
    exists_Ioo_derivative_zero_between_roots (boundedSignProduct_ne_zero a b q) ha hb hx hpx
  have he : (fun i => sign ((q i).eval x)) = (fun i => sign ((q i).eval y)) := by
    funext i
    by_cases hqi : q i = 0
    · simp [hqi]
    apply sign_eq_of_ne_zero_on_Ioo
      (continuous_iff_continuousAt.mpr fun z => ((q i).hasDerivAt z).continuousAt) hxu hyu
    intro z hz hqz
    apply hn z hz
    dsimp [p, boundedSignProduct]
    rw [eval_mul, eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqi⟩) hqz)
  exact ⟨y, ⟨hau.trans_lt hyu.1, hyu.2.trans_le hvb⟩,
    by rw [eval_mul]; exact mul_eq_zero_of_right (p.eval y) hder, he ▸ hPx⟩

/-- Extend a family of polynomial tests by the two affine inequalities
defining the open interval. -/
noncomputable def withOpenIntervalGuards {ι : Type*}
    (a b : ℝ) (q : ι → ℝ[X]) : Sum (Fin 2) ι → ℝ[X] :=
  Sum.elim ![X - C a, C b - X] q

/-- Equality of finitely many signed root queries determines every sign
pattern attainable in a bounded open interval. The query polynomials use
only the guarded tests with exponents zero, one, or two. -/
theorem exists_mem_Ioo_signPattern_iff_of_realRootSignQueries_eq {ι : Type*} [Fintype ι]
    (a b c d : ℝ) (q w : ι → ℝ[X])
    (h : ∀ e : Sum (Fin 2) ι → Fin 3,
      realRootSignQuery (boundedSignSamplePolynomial a b q)
        (∏ i, (withOpenIntervalGuards a b q i) ^ (e i).val) =
      realRootSignQuery (boundedSignSamplePolynomial c d w)
        (∏ i, (withOpenIntervalGuards c d w i) ^ (e i).val))
    (P : (ι → SignType) → Prop) :
    (∃ x ∈ Ioo a b, P (fun i => sign ((q i).eval x))) ↔
      ∃ x ∈ Ioo c d, P (fun i => sign ((w i).eval x)) := by
  let P' (s : Sum (Fin 2) ι → SignType) :=
    s (.inl 0) = 1 ∧ s (.inl 1) = 1 ∧ P (fun i => s (.inr i))
  have hguard (l r : ℝ) (v : ι → ℝ[X]) (x : ℝ) :
      P' (fun i => sign ((withOpenIntervalGuards l r v i).eval x)) ↔
        x ∈ Ioo l r ∧ P fun i => sign ((v i).eval x) := by
    simp [P', withOpenIntervalGuards, sign_eq_one_iff, and_assoc]
  have hreduce (l r : ℝ) (v : ι → ℝ[X]) :
      (∃ x ∈ Ioo l r, P (fun i => sign ((v i).eval x))) ↔
        ∃ x, (boundedSignSamplePolynomial l r v).eval x = 0 ∧
          P' (fun i => sign ((withOpenIntervalGuards l r v i).eval x)) := by
    rw [exists_mem_Ioo_signPattern_iff_exists_sample_root]
    simp only [hguard, and_left_comm]
  rw [hreduce, hreduce]
  exact exists_realRoot_signPattern_iff_of_realRootSignQueries_eq _ _
    (boundedSignSamplePolynomial_ne_zero a b q) (boundedSignSamplePolynomial_ne_zero c d w)
    _ _ h P'

end Polynomial
