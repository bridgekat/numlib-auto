/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.FischerBurmeisterMerit

/-!
# The directional gradient of the Fischer–Burmeister KKT merit
-/

open Constrained InnerProductSpace Numlib.Optimization

namespace Complementarity.KKT

variable {n e m : Type*} [Fintype n] [Fintype e] [Fintype m]

local notation "E" => EuclideanSpace ℝ n
local notation "M" => EuclideanSpace ℝ e
local notation "V" => EuclideanSpace ℝ m
local notation "X" => EuclideanSpace ℝ ((n ⊕ e) ⊕ m)

variable {F : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
  {h : e → EuclideanSpace ℝ n → ℝ} {g : m → EuclideanSpace ℝ n → ℝ}

omit [Fintype e] [Fintype m] in
private theorem contDiff_gradient_one {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) := by
  change ContDiff ℝ 1 ((InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ f)
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    (hf.fderiv_right (by norm_num))

private theorem hasDerivAt_lagrangian_line (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (x v : E) (μ p : M) (lam q : V) :
    HasDerivAt (fun t : ℝ ↦ vectorLagrangian F h g (x + t • v)
      (fun j ↦ (μ + t • p) j) (fun i ↦ (lam + t • q) i))
      (fderiv ℝ (fun y ↦ vectorLagrangian F h g y μ lam) x v +
        (∑ j, p j • gradient (h j) x) + ∑ i, q i • gradient (g i) x) 0 := by
  let L := fun y ↦ vectorLagrangian F h g y μ lam
  have hL : ContDiff ℝ 1 L := hF.add (ContDiff.sum fun j _ ↦
    (contDiff_gradient_one (hh j)).const_smul (μ j)) |>.add (ContDiff.sum fun i _ ↦
      (contDiff_gradient_one (hg i)).const_smul (lam i))
  have h₀ : HasDerivAt (fun t : ℝ ↦ L (x + t • v)) (fderiv ℝ L x v) 0 :=
    (hL.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v
  have hterm {f : E → ℝ} (hf : ContDiff ℝ 2 f) (a : ℝ) :
      HasDerivAt (fun t : ℝ ↦ t • (a • gradient f (x + t • v))) (a • gradient f x) 0 := by
    have H : DifferentiableAt ℝ (gradient f) x :=
      (contDiff_gradient_one hf).differentiable one_ne_zero x
    have hd : HasDerivAt (fun t : ℝ ↦ gradient f (x + t • v))
        (fderiv ℝ (gradient f) x v) 0 := H.hasFDerivAt.hasLineDerivAt v
    have hv := (hasDerivAt_id (0 : ℝ)).smul (hd.const_smul a)
    change HasDerivAt (fun t : ℝ ↦ t • (a • gradient f (x + t • v)))
      (0 • (a • fderiv ℝ (gradient f) x v) + 1 • (a • gradient f (x + 0 • v))) 0 at hv
    simpa only [zero_smul, add_zero, one_smul, zero_add] using hv
  have h₁ := HasDerivAt.sum (u := Finset.univ) (fun j _ ↦ hterm (hh j) (p j))
  have h₂ := HasDerivAt.sum (u := Finset.univ) (fun i _ ↦ hterm (hg i) (q i))
  convert (h₀.add h₁).add h₂ using 1
  funext t
  simp only [vectorLagrangian, Pi.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul,
    mul_smul, Finset.sum_add_distrib, Finset.sum_apply, L]
  abel

private theorem fischerBurmeisterMerit_triple_eq_sums (x : E) (μ : M) (lam : V) :
    fischerBurmeisterMerit F h g (triple x μ lam) =
      ‖vectorLagrangian F h g x μ lam‖ ^ 2 / 2 +
      (∑ j, h j x ^ 2 / 2) + ∑ i, fischerBurmeister (lam i) (-g i x) ^ 2 / 2 := by
  unfold fischerBurmeisterMerit mixedFischerBurmeisterMerit
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, add_div, Finset.sum_div]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change (-h j x) ^ 2 / 2 = _
  rw [neg_sq]

/-- The KKT merit derivative in a direction with explicit primal and multiplier
blocks. The Fischer–Burmeister coefficients can be chosen independently. -/
theorem fischerBurmeisterMerit_fderiv_apply (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (x v : E) (μ p : M) (lam q : V) {w : m → ℝ × ℝ}
    (hw : ∀ i, IsFischerBurmeisterWeights (lam i, -g i x) (w i)) :
    let L := fun y ↦ vectorLagrangian F h g y μ lam
    fderiv ℝ (fischerBurmeisterMerit F h g) (triple x μ lam) (triple v p q) =
      inner ℝ (L x) (fderiv ℝ L x v) +
      (∑ j, p j * fderiv ℝ (h j) x (L x)) + (∑ i, q i * fderiv ℝ (g i) x (L x)) +
      (∑ j, h j x * fderiv ℝ (h j) x v) +
      ∑ i, fischerBurmeister (lam i) (-g i x) * ((w i).1 * q i - (w i).2 * fderiv ℝ (g i) x v) := by
  let L := fun y ↦ vectorLagrangian F h g y μ lam
  let u := L x
  let P (t : ℝ) := x + t • v
  let R (t : ℝ) := μ + t • p
  let S (t : ℝ) := lam + t • q
  have h₀ : HasDerivAt (fun t : ℝ ↦ ‖vectorLagrangian F h g (P t) (R t) (S t)‖ ^ 2 / 2)
      (inner ℝ u (fderiv ℝ L x v) +
        (∑ j, p j * fderiv ℝ (h j) x u) + ∑ i, q i * fderiv ℝ (g i) x u) 0 := by
    have hd := ((hasDerivAt_lagrangian_line hF hh hg x v μ p lam q).norm_sq).div_const 2
    simp only [zero_smul, add_zero, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hd
    simpa only [P, R, S, L, u, inner_add_right, inner_sum, inner_smul_right,
      inner_gradient_right, conj_trivial] using hd
  have h₁ (j : e) : HasDerivAt (fun t : ℝ ↦ h j (P t) ^ 2 / 2)
      (h j x * fderiv ℝ (h j) x v) 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ h j (P t)) _ 0 :=
      ((hh j).differentiable (by norm_num) x).hasFDerivAt.hasLineDerivAt v
    convert (hd.pow 2).div_const 2 using 1
    simp only [P, zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have h₂ (i : m) : HasDerivAt (fun t : ℝ ↦ fischerBurmeister (S t i) (-g i (P t)) ^ 2 / 2)
      (fischerBurmeister (lam i) (-g i x) * ((w i).1 * q i - (w i).2 * fderiv ℝ (g i) x v)) 0 := by
    let pᵢ : V →L[ℝ] ℝ := EuclideanSpace.proj i
    have ha : HasDerivAt (fun t : ℝ ↦ S t i) (q i) 0 :=
      (pᵢ.hasFDerivAt (x := lam)).hasLineDerivAt q
    have hb : HasDerivAt (fun t : ℝ ↦ -g i (P t)) (-fderiv ℝ (g i) x v) 0 :=
      (((hg i).differentiable (by norm_num) x).hasFDerivAt.hasLineDerivAt v).neg
    have ht : (S 0 i, -g i (P 0)) = (lam i, -g i x) := by simp [S, P]
    have hd := (ht.symm ▸ (hw i).hasFDerivAt_halfSq).comp_hasDerivAt 0 (ha.prodMk hb)
    convert hd using 1
    · rfl
    · rw [ht]
      simp only [fischerBurmeisterLinear_apply, smul_apply, smul_eq_mul, mul_neg, sub_eq_add_neg]
  have hf := (h₀.add (HasDerivAt.sum (u := Finset.univ) (fun j _ ↦ h₁ j))).add
    (HasDerivAt.sum (u := Finset.univ) (fun i _ ↦ h₂ i))
  have hline := ((contDiff_fischerBurmeisterMerit hF hh hg).differentiable one_ne_zero
    (triple x μ lam)).hasFDerivAt.hasLineDerivAt (triple v p q)
  have he : (fun t : ℝ ↦ fischerBurmeisterMerit F h g (triple x μ lam + t • triple v p q)) =
      fun t ↦ ‖vectorLagrangian F h g (P t) (R t) (S t)‖ ^ 2 / 2 +
        (∑ j, h j (P t) ^ 2 / 2) + ∑ i, fischerBurmeister (S t i) (-g i (P t)) ^ 2 / 2 := by
    funext t
    change fischerBurmeisterMerit F h g (triple (P t) (R t) (S t)) = _
    exact fischerBurmeisterMerit_triple_eq_sums (P t) (R t) (S t)
  change HasDerivAt (fun t : ℝ ↦ fischerBurmeisterMerit F h g (triple x μ lam + t • triple v p q))
    _ 0 at hline
  rw [he] at hline
  have hfun :
      ((fun t ↦ ‖vectorLagrangian F h g (P t) (R t) (S t)‖ ^ 2 / 2) +
        (∑ j, fun t ↦ h j (P t) ^ 2 / 2) +
        ∑ i, fun t ↦ fischerBurmeister (S t i) (-g i (P t)) ^ 2 / 2) =
      (fun t ↦ ‖vectorLagrangian F h g (P t) (R t) (S t)‖ ^ 2 / 2 +
        (∑ j, h j (P t) ^ 2 / 2) + ∑ i, fischerBurmeister (S t i) (-g i (P t)) ^ 2 / 2) := by
    funext t
    simp only [Pi.add_apply, Finset.sum_apply]
  rw [hfun] at hf
  exact hline.deriv.symm.trans hf.deriv

end Complementarity.KKT
