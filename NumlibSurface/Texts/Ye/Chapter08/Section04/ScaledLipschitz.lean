/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section04.Homogeneous
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Ye, Equation (8.21): Scaled Lipschitz estimates

The scale of the derivative remainder is measured in a coordinatewise
relative neighborhood [ye1997interior]. The modulus claimed for the
homogeneous field in Theorem 8.25(iii) fails even for $f(x)=x^{10}$.
The local estimate uses the displacement ratio $2\alpha/(1-\alpha)$
from Equation (8.30), which is below one exactly for $\alpha<1/3$.

## Main definitions

* Equation (8.21), `Ye.IsScaledLipschitz`: the scaled Lipschitz condition with modulus $v$.
* `Ye.printedHomogeneousMcpModulus`: the modulus printed in Theorem 8.25(iii).

## Main results

* `Ye.theorem_8_25_iii_printed_modulus_counterexample`: the printed modulus fails for
  $f(x)=x^{10}$ at radius $1/2$.
* Theorem 8.25(iii), `Ye.theorem_8_25_iii_local`: the homogeneous field is scaled Lipschitz at
  radii $0<\alpha<1/3$ with the modulus from (8.30).

## Deviations from the source

* **Theorem 8.25(iii)** (correction). The printed modulus
  $(1+2v_f(2\alpha/(1+\alpha))/(1-\alpha))/(1-\alpha)$ fails, see
  `Ye.theorem_8_25_iii_printed_modulus_counterexample`. The local estimate uses $2\alpha/(1-\alpha)$
  for $0<\alpha<1/3$. See `Ye.theorem_8_25_iii_local`.
-/

open Set Complementarity Complementarity.InteriorPoint
open scoped RealInnerProductSpace

namespace Ye

variable {n : Type*} [Fintype n]

local notation "V" => EuclideanSpace ℝ n

/-- The weighted ℓ₁ norm $\|Xr\|_1$ for $X=\operatorname{diag}(x)$. -/
def scaledLipschitzRemainderNorm (x r : V) : ℝ :=
  ∑ i, |x i * r i|

/-- The relative remainder estimate in Equation (8.21) at radius $\alpha$
and with bound $B$. The coordinate inequalities express
$\|X^{-1}d\|_\infty\leq\alpha$ on the positive orthant. -/
def ScaledLipschitzAtRadius (f : V → V) (α B : ℝ) : Prop :=
  ∀ x ∈ interior (nonnegOrthant n), ∀ d : V, (∀ i, |d i| ≤ α * x i) →
    scaledLipschitzRemainderNorm x (f (x + d) - f x - fderiv ℝ f x d) ≤
      B * ⟪d, fderiv ℝ f x d⟫

/-- **Equation (8.21)** of [ye1997interior]. A scaled Lipschitz field is
differentiable on the positive orthant and satisfies the weighted remainder
estimate for a monotone modulus greater than one on $(0,1)$. -/
def IsScaledLipschitz (f : V → V) (v : ℝ → ℝ) : Prop :=
  (∀ x ∈ interior (nonnegOrthant n), DifferentiableAt ℝ f x) ∧
    MonotoneOn v (Ioo (0 : ℝ) 1) ∧
      ∀ α ∈ Ioo (0 : ℝ) 1, 1 < v α ∧ ScaledLipschitzAtRadius f α (v α)

/-- The modulus printed in Theorem 8.25(iii). -/
noncomputable def printedHomogeneousMcpModulus (v : ℝ → ℝ) (α : ℝ) : ℝ :=
  (1 + 2 * v (2 * α / (1 + α)) / (1 - α)) / (1 - α)

private def powerRemainderPoly (r : ℝ) : ℝ :=
  45 + 120 * r + 210 * r ^ 2 + 252 * r ^ 3 + 210 * r ^ 4 +
    120 * r ^ 5 + 45 * r ^ 6 + 10 * r ^ 7 + r ^ 8

private noncomputable def powerMcpModulus (r : ℝ) : ℝ :=
  powerRemainderPoly r / 10

private theorem powerRemainderPoly_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    powerRemainderPoly a ≤ powerRemainderPoly b := by
  unfold powerRemainderPoly
  gcongr

private theorem abs_powerRemainderPoly_le (r : ℝ) :
    |powerRemainderPoly r| ≤ powerRemainderPoly |r| := by
  have hpow (k : ℕ) (a : ℝ) (ha : 0 ≤ a) : |a * r ^ k| = a * |r| ^ k := by
    rw [abs_mul, abs_of_nonneg ha, abs_pow]
  have h₀ : |(45 : ℝ)| = 45 := by norm_num
  have h₁ : |120 * r| = 120 * |r| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (120 : ℝ))]
  have h₂ := abs_add_le (45 : ℝ) (120 * r)
  unfold powerRemainderPoly
  calc
    _ ≤ |(45 : ℝ) + 120 * r + 210 * r ^ 2 + 252 * r ^ 3 + 210 * r ^ 4 +
      120 * r ^ 5 + 45 * r ^ 6 + 10 * r ^ 7| + |r ^ 8| := abs_add_le _ _
    _ ≤ |(45 : ℝ)| + |120 * r| + |210 * r ^ 2| + |252 * r ^ 3| +
      |210 * r ^ 4| + |120 * r ^ 5| + |45 * r ^ 6| + |10 * r ^ 7| + |r ^ 8| := by
        have h₃ := abs_add_le (45 + 120 * r) (210 * r ^ 2)
        have h₄ := abs_add_le (45 + 120 * r + 210 * r ^ 2) (252 * r ^ 3)
        have h₅ := abs_add_le
          (45 + 120 * r + 210 * r ^ 2 + 252 * r ^ 3) (210 * r ^ 4)
        have h₆ := abs_add_le
          (45 + 120 * r + 210 * r ^ 2 + 252 * r ^ 3 + 210 * r ^ 4) (120 * r ^ 5)
        have h₇ := abs_add_le
          (45 + 120 * r + 210 * r ^ 2 + 252 * r ^ 3 + 210 * r ^ 4 + 120 * r ^ 5) (45 * r ^ 6)
        have h₈ := abs_add_le
          (45 + 120 * r + 210 * r ^ 2 + 252 * r ^ 3 + 210 * r ^ 4 +
            120 * r ^ 5 + 45 * r ^ 6) (10 * r ^ 7)
        linarith only [h₂, h₃, h₄, h₅, h₆, h₇, h₈]
    _ = _ := by
      rw [h₀, h₁, hpow 2 210 (by norm_num), hpow 3 252 (by norm_num),
        hpow 4 210 (by norm_num), hpow 5 120 (by norm_num), hpow 6 45 (by norm_num),
        hpow 7 10 (by norm_num), abs_pow]

private theorem scalar_power_scaledLipschitz {x d α : ℝ}
    (hx : 0 < x) (hd : |d| ≤ α * x) :
    |x * ((x + d) ^ 10 - x ^ 10 - (10 * x ^ 9 * d))| ≤
      powerMcpModulus α * (d * (10 * x ^ 9 * d)) := by
  let r := d / x
  have hr : |r| ≤ α := by
    rw [show |r| = |d| / x by dsimp [r]; rw [abs_div, abs_of_pos hx]]
    exact (div_le_iff₀ hx).mpr hd
  have hdx : d = x * r := by dsimp [r]; field_simp
  have hR : x * ((x + d) ^ 10 - x ^ 10 - 10 * x ^ 9 * d) =
      (x ^ 9 * d ^ 2) * powerRemainderPoly r := by
    rw [hdx]
    unfold powerRemainderPoly
    ring
  have hN : 0 ≤ x ^ 9 * d ^ 2 := by positivity
  rw [hR, abs_mul, abs_of_nonneg hN]
  calc
    _ ≤ (x ^ 9 * d ^ 2) * powerRemainderPoly α :=
      mul_le_mul_of_nonneg_left
        ((abs_powerRemainderPoly_le r).trans (powerRemainderPoly_mono (abs_nonneg r) hr)) hN
    _ = _ := by unfold powerMcpModulus; ring

local notation "R₁" => EuclideanSpace ℝ Unit

private noncomputable def scalarMcpCoord : R₁ ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ (fun _ : Unit => ℝ)

@[simp]
private theorem scalarMcpCoord_apply (x : R₁) : scalarMcpCoord x = x () := rfl

@[simp]
private theorem scalarMcpCoord_symm_apply (x : ℝ) : scalarMcpCoord.symm x () = x := rfl

private noncomputable def powerMcpField (x : R₁) : R₁ :=
  scalarMcpCoord.symm ((scalarMcpCoord x) ^ 10)

private noncomputable def powerMcpDerivative (x : R₁) : R₁ →L[ℝ] R₁ :=
  (10 * (scalarMcpCoord x) ^ 9) • ContinuousLinearMap.id ℝ R₁

private theorem hasFDerivAt_powerMcpField (x : R₁) :
    HasFDerivAt powerMcpField (powerMcpDerivative x) x := by
  have h := scalarMcpCoord.symm.toContinuousLinearMap.hasFDerivAt.comp x
    (scalarMcpCoord.toContinuousLinearMap.hasFDerivAt.pow 10)
  change HasFDerivAt powerMcpField _ x at h
  convert h using 1
  ext d : 1
  apply scalarMcpCoord.injective
  simp [powerMcpDerivative, smul_eq_mul]

private theorem powerMcpField_scaledLipschitz :
    IsScaledLipschitz powerMcpField powerMcpModulus := by
  refine ⟨fun x _ => (hasFDerivAt_powerMcpField x).differentiableAt, ?_, ?_⟩
  · intro a ha b _ hab
    exact div_le_div_of_nonneg_right (powerRemainderPoly_mono ha.1.le hab) (by norm_num)
  · intro a ha
    refine ⟨?_, fun x hx d hd => ?_⟩
    · have h := powerRemainderPoly_mono (le_refl (0 : ℝ)) (show (0 : ℝ) ≤ a from ha.1.le)
      norm_num [powerMcpModulus, powerRemainderPoly] at h ⊢
      linarith only [h]
    · rw [(hasFDerivAt_powerMcpField x).fderiv, inner_eq_sum_coordProduct]
      simpa [scaledLipschitzRemainderNorm, powerMcpField, powerMcpDerivative, smul_eq_mul] using
        scalar_power_scaledLipschitz (mem_interior_nonnegOrthant_iff.mp hx ()) (hd ())

/-- **Theorem 8.25(iii)** of [ye1997interior], counterexample to the printed modulus. There is a
scalar scaled Lipschitz field, $f(x)=x^{10}$ with a suitable modulus $v$, whose homogeneous
field violates the scaled Lipschitz estimate at radius $1/2$ with the printed modulus
$v_\psi(1/2)$. -/
theorem theorem_8_25_iii_printed_modulus_counterexample :
    ∃ (f : R₁ → R₁) (v : ℝ → ℝ), IsScaledLipschitz f v ∧
      ¬ ScaledLipschitzAtRadius (homogeneousMcpField f) (1 / 2)
        (printedHomogeneousMcpModulus v (1 / 2)) := by
  refine ⟨powerMcpField, powerMcpModulus, powerMcpField_scaledLipschitz, ?_⟩
  intro h
  let p : EuclideanSpace ℝ (Unit ⊕ Unit) :=
    homogeneousMcpBlocks.symm (scalarMcpCoord.symm 1, 1)
  let d : EuclideanSpace ℝ (Unit ⊕ Unit) :=
    homogeneousMcpBlocks.symm (scalarMcpCoord.symm (1 / 2), -(1 / 2))
  have hp : p ∈ interior (nonnegOrthant (Unit ⊕ Unit)) := by
    refine mem_positiveOrthant_homogeneousMcpBlocks.mpr ?_
    simp only [p, ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨mem_interior_nonnegOrthant_iff.mpr fun ⟨⟩ => one_pos, one_pos⟩
  have hd (i : Unit ⊕ Unit) : |d i| ≤ (1 / 2 : ℝ) * p i := by
    rcases i with (i | i)
    · simp [Subsingleton.elim i (), d, p]
    · simp [Subsingleton.elim i (), d, p]
  have hle := h p hp d hd
  have hp' : (homogeneousMcpBlocks p).2 ≠ 0 := by simp [p]
  rw [(hasFDerivAt_homogeneousMcpField hp'
    (hasFDerivAt_powerMcpField (homogeneousMcpNormalize p))).fderiv] at hle
  have hquad : ⟪d, homogeneousMcpDerivative powerMcpField p
      (powerMcpDerivative (homogeneousMcpNormalize p)) d⟫ = 10 := by
    rw [homogeneousMcpDerivative_quadratic, inner_eq_sum_coordProduct]
    norm_num [powerMcpDerivative, homogeneousMcpDirection, homogeneousMcpNormalize,
      homogeneousMcpFirstBlock, homogeneousMcpLastCoordinate, p, d, smul_eq_mul]
  rw [hquad] at hle
  have hfirst :
      |p (Sum.inl ()) *
        (homogeneousMcpField powerMcpField (p + d) - homogeneousMcpField powerMcpField p -
          homogeneousMcpDerivative powerMcpField p
            (powerMcpDerivative (homogeneousMcpNormalize p)) d)
          (Sum.inl ())| = 29514 := by
    norm_num [homogeneousMcpField, homogeneousMcpDerivative, homogeneousMcpDirection,
      homogeneousMcpNormalize, powerMcpField, powerMcpDerivative, homogeneousMcpFirstBlock,
      homogeneousMcpLastCoordinate, p, d, smul_eq_mul]
  have hsum := (Finset.single_le_sum (s := Finset.univ)
    (f := fun i => |p i * (homogeneousMcpField powerMcpField (p + d) -
      homogeneousMcpField powerMcpField p -
      homogeneousMcpDerivative powerMcpField p (powerMcpDerivative (homogeneousMcpNormalize p)) d)
      i|) (fun i _ => abs_nonneg _) (Finset.mem_univ (Sum.inl ())))
  rw [hfirst] at hsum
  have hfinal := hsum.trans hle
  norm_num [printedHomogeneousMcpModulus, powerMcpModulus, powerRemainderPoly] at hfinal


local notation "W" => EuclideanSpace ℝ (n ⊕ Unit)
local notation "X" => homogeneousMcpFirstBlock
local notation "T" => homogeneousMcpLastCoordinate
local notation "Y" => homogeneousMcpNormalize
local notation "C" => homogeneousMcpDirection

/-- The corrected modulus on the admissible range $0<\alpha<1/3$.
Equation (8.30) controls the normalized displacement by
$2\alpha/(1-\alpha)$. -/
noncomputable def localHomogeneousMcpModulus (v : ℝ → ℝ) (α : ℝ) : ℝ :=
  (1 + 2 * v (2 * α / (1 - α)) / (1 - α)) / (1 - α)

private theorem homogeneousMcp_normalize_step {p d : W} (ht : T p ≠ 0)
    (ha : T (p + d) ≠ 0) (a : ℝ) (ha' : a = T (p + d)) :
    Y (p + d) = Y p + a⁻¹ • C p d := by
  have hty : T p • Y p = X p := by
    simp [homogeneousMcpNormalize, smul_smul, ht]
  have hay : a • Y (p + d) = X (p + d) := by
    rw [ha']
    change T (p + d) • ((T (p + d))⁻¹ • X (p + d)) = X (p + d)
    rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
  have hane : a ≠ 0 := by rwa [ha']
  apply smul_right_injective V hane
  change a • Y (p + d) = a • (Y p + a⁻¹ • C p d)
  rw [hay, smul_add, smul_smul, mul_inv_cancel₀ hane, one_smul, map_add]
  have hc : C p d = X d - T d • Y p := rfl
  rw [hc, ha', map_add, add_smul, hty]
  abel

private theorem homogeneousMcp_scaledRemainder_blocks (f : V → V) {p d : W}
    (ht : T p ≠ 0) (ha : T (p + d) ≠ 0) (A : V →L[ℝ] V) :
    let a := T (p + d)
    let u := a⁻¹ • C p d
    let R := f (Y p + u) - f (Y p) - A u
    homogeneousMcpBlocks
        (homogeneousMcpField f (p + d) - homogeneousMcpField f p -
          homogeneousMcpDerivative f p A d) =
      (a • R, -⟪X (p + d), R⟫ - a * ⟪u, A u⟫) := by
  let a := T (p + d)
  let u := a⁻¹ • C p d
  let R := f (Y p + u) - f (Y p) - A u
  change _ = (a • R, -⟪X (p + d), R⟫ - a * ⟪u, A u⟫)
  have hnorm : Y (p + d) = Y p + u := homogeneousMcp_normalize_step ht ha a rfl
  have hdt : a = T p + T d := map_add _ _ _
  have had : a • u = C p d := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
  have hty : T p • Y p = X p := by simp [homogeneousMcpNormalize, smul_smul, ht]
  have hcor : X (p + d) = a • Y p + a • u := by
    rw [map_add, had, hdt, add_smul, hty]
    change _ = X p + T d • Y p + (X d - T d • Y p)
    abel
  simp only [map_sub, homogeneousMcpBlocks_field, homogeneousMcpDerivative_blocks]
  apply Prod.ext
  · change a • f (Y (p + d)) - T p • f (Y p) - (T d • f (Y p) + A (C p d)) =
      a • R
    rw [hnorm, ← had, map_smul]
    dsimp only [R]
    rw [smul_sub, smul_sub, hdt, add_smul (T p) (T d) (f (Y p))]
    abel
  · change -⟪X (p + d), f (Y (p + d))⟫ - (-⟪X p, f (Y p)⟫) -
      (-⟪X d, f (Y p)⟫ - ⟪Y p, A (C p d)⟫) =
      -⟪X (p + d), R⟫ - a * ⟪u, A u⟫
    rw [hnorm, ← had, map_smul]
    dsimp only [R]
    have hAU : ⟪X (p + d), A u⟫ = a * ⟪Y p, A u⟫ + a * ⟪u, A u⟫ := by
      rw [hcor, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [inner_sub_right, real_inner_smul_right]
    rw [hAU, map_add, inner_add_left, inner_add_left]
    ring

private theorem scaledLipschitzRemainderNorm_homogeneous (p r : W) :
    scaledLipschitzRemainderNorm p r =
      scaledLipschitzRemainderNorm (X p) (X r) + |T p * T r| := by
  simp [scaledLipschitzRemainderNorm, Fintype.sum_sum_type,
    homogeneousMcpFirstBlock, homogeneousMcpLastCoordinate]

private theorem scaledLipschitzRemainderNorm_smul (x r : V) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    scaledLipschitzRemainderNorm (a • x) (b • r) =
      (a * b) * scaledLipschitzRemainderNorm x r := by
  rw [scaledLipschitzRemainderNorm, scaledLipschitzRemainderNorm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change |(a * x i) * (b * r i)| = _
  rw [show (a * x i) * (b * r i) = (a * b) * (x i * r i) by ring,
    abs_mul, abs_of_nonneg (mul_nonneg ha hb)]

private theorem abs_inner_bounded_by_scaledLipschitzRemainderNorm {x y r : V} {c : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, |y i| ≤ c * x i) :
    |⟪y, r⟫| ≤ c * scaledLipschitzRemainderNorm x r := by
  rw [inner_eq_sum_coordProduct, scaledLipschitzRemainderNorm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (hx i), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hy i) (abs_nonneg _)

/-- The radius used in the original field bounds the normalized step, even
when the last homogeneous coordinate decreases. -/
private theorem homogeneousMcp_normalized_radius {p d : W} {α : ℝ}
    (hp : p ∈ interior (nonnegOrthant (n ⊕ Unit)))
    (hα : 0 < α) (hα₁ : α < 1)
    (hd : ∀ i, |d i| ≤ α * p i) :
    (1 - α) * T p ≤ T (p + d) ∧
      ∀ i, |((T (p + d))⁻¹ • C p d) i| ≤ (2 * α / (1 - α)) * (Y p) i := by
  have ht : 0 < T p := (mem_positiveOrthant_homogeneousMcpBlocks.mp hp).2
  have htail : |T d| ≤ α * T p := hd (Sum.inr ())
  have hlow : (1 - α) * T p ≤ T (p + d) := by
    rw [map_add]
    linarith only [(abs_le.mp htail).1]
  have ha : 0 < T (p + d) := (mul_pos (sub_pos.mpr hα₁) ht).trans_le hlow
  have hy : Y p ∈ interior (nonnegOrthant n) := normalize_mem_positiveOrthant hp
  have heq : X p = T p • Y p := by
    simp [homogeneousMcpNormalize, smul_smul, ht.ne']
  refine ⟨hlow, fun i => ?_⟩
  have hyi : 0 < (Y p) i := mem_interior_nonnegOrthant_iff.mp hy i
  have hxi : X p i = T p * (Y p) i := congrArg (fun q : V => q i) heq
  have hdi : |X d i| ≤ α * X p i := hd (Sum.inl i)
  have hs : |(C p d) i| ≤ (2 * α) * (T p * (Y p) i) := by
    change |X d i - T d * (Y p) i| ≤ _
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos hyi, ← hxi]
    calc
      _ ≤ α * X p i + (α * T p) * (Y p) i :=
        add_le_add hdi (mul_le_mul_of_nonneg_right htail hyi.le)
      _ = _ := by rw [hxi]; ring
  change |(T (p + d))⁻¹ * (C p d) i| ≤ _
  rw [abs_mul, abs_of_pos (inv_pos.mpr ha), ← div_eq_inv_mul]
  apply (div_le_iff₀ ha).2
  refine hs.trans ?_
  calc
    _ = (2 * α / (1 - α) * (Y p) i) * ((1 - α) * T p) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- **Theorem 8.25(iii)** of [ye1997interior], corrected on $0<\alpha<1/3$. If $f$ is scaled
Lipschitz with modulus $v$, then the homogeneous field $\psi$ satisfies (8.21) at every radius
$0<\alpha<1/3$ with the modulus `Ye.localHomogeneousMcpModulus`, built from
$v(2\alpha/(1-\alpha))$.

**Correction.** The source prints the modulus
$v_\psi(\alpha)=(1+2v_f(2\alpha/(1+\alpha))/(1-\alpha))/(1-\alpha)$ for all $0<\alpha<1$. It
fails for $f(x)=x^{10}$ at $\alpha=1/2$, see
`Ye.theorem_8_25_iii_printed_modulus_counterexample`. Equation (8.30) of the proof bounds the
normalized displacement by $2\alpha/(1-\alpha)$, which lies in the domain $(0,1)$ of $v_f$ only for
$\alpha<1/3$. A modulus for all radii is `Ye.theorem_8_25_iii_global`. -/
theorem theorem_8_25_iii_local {f : V → V} {v : ℝ → ℝ} (hf : IsScaledLipschitz f v)
    {α : ℝ} (hα : 0 < α) (hα₃ : α < 1 / 3) :
    ScaledLipschitzAtRadius (homogeneousMcpField f) α (localHomogeneousMcpModulus v α) := by
  intro p hp d hd
  have hα₁ : α < 1 := by linarith
  have hω : 0 < 1 - α := sub_pos.mpr hα₁
  let β := 2 * α / (1 - α)
  let B := v β
  have hβ : β ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [β]; positivity, (div_lt_iff₀ hω).mpr (by linarith)⟩
  have ht : 0 < T p := (mem_positiveOrthant_homogeneousMcpBlocks.mp hp).2
  obtain ⟨hlo, hrel⟩ := homogeneousMcp_normalized_radius hp hα hα₁ hd
  let a := T (p + d)
  have ha : 0 < a := (mul_pos hω ht).trans_le hlo
  let u := a⁻¹ • C p d
  let A := fderiv ℝ f (Y p)
  let S := homogeneousMcpDerivative f p A
  let R := f (Y p + u) - f (Y p) - A u
  let L := scaledLipschitzRemainderNorm (Y p) R
  let Q := ⟪u, A u⟫
  have hy := normalize_mem_positiveOrthant hp
  obtain ⟨hB, hLip⟩ := hf.2.2 β hβ
  have hB₀ : 0 < B := zero_lt_one.trans hB
  have hL : L ≤ B * Q := hLip (Y p) hy u hrel
  have hL₀ : 0 ≤ L := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hQ : 0 ≤ Q := nonneg_of_mul_nonneg_right (hL₀.trans hL) hB₀
  have hdψ : HasFDerivAt (homogeneousMcpField f) S p :=
    hasFDerivAt_homogeneousMcpField ht.ne' (hf.1 _ hy).hasFDerivAt
  rw [hdψ.fderiv]
  have hU : a • u = C p d := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hquad : ⟪d, S d⟫ = a ^ 2 * Q := by
    rw [homogeneousMcpDerivative_quadratic, ← hU, map_smul,
      real_inner_smul_left, real_inner_smul_right]
    dsimp only [Q]
    ring
  have hx : X p = T p • Y p := by simp [homogeneousMcpNormalize, smul_smul, ht.ne']
  have hyi (i : n) : 0 < (Y p) i := mem_interior_nonnegOrthant_iff.mp hy i
  have hxi (i : n) : 0 < X p i := mem_interior_nonnegOrthant_iff.mp
    (mem_positiveOrthant_homogeneousMcpBlocks.mp hp).1 i
  have hcross : |⟪X (p + d), R⟫| ≤ (T p * (1 + α)) * L := by
    refine abs_inner_bounded_by_scaledLipschitzRemainderNorm (fun i => (hyi i).le) fun i => ?_
    have hdi : |X d i| ≤ α * X p i := hd (Sum.inl i)
    rw [map_add]
    change |X p i + X d i| ≤ _
    calc
      _ ≤ X p i + |X d i| := by simpa [abs_of_pos (hxi i)] using abs_add_le (X p i) (X d i)
      _ ≤ _ := by
        have he := congrArg (fun z : V => z i) hx
        change X p i = T p * (Y p) i at he
        rw [he] at hdi ⊢
        linarith only [hdi]
  have hblocks := homogeneousMcp_scaledRemainder_blocks f ht.ne' ha.ne' A
  change homogeneousMcpBlocks
    (homogeneousMcpField f (p + d) - homogeneousMcpField f p - S d) =
      (a • R, -⟪X (p + d), R⟫ - a * Q) at hblocks
  have hfirst : X (homogeneousMcpField f (p + d) - homogeneousMcpField f p - S d) = a • R :=
    congrArg Prod.fst hblocks
  have hlast : T (homogeneousMcpField f (p + d) - homogeneousMcpField f p - S d) =
      -⟪X (p + d), R⟫ - a * Q := congrArg Prod.snd hblocks
  let r := T p / a
  let rMax := (1 - α)⁻¹
  have hr₀ : 0 ≤ r := div_nonneg ht.le ha.le
  have hrMax : r ≤ rMax := by
    apply (div_le_iff₀ ha).mpr
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hω).mpr
    rw [mul_comm]
    exact hlo
  rw [scaledLipschitzRemainderNorm_homogeneous, hfirst, hlast, hx,
    scaledLipschitzRemainderNorm_smul _ _ ht.le ha.le, abs_mul, abs_of_pos ht, hquad]
  change T p * a * L + T p * |-⟪X (p + d), R⟫ - a * Q| ≤
    localHomogeneousMcpModulus v α * (a ^ 2 * Q)
  calc
    _ ≤ T p * a * L + T p * (T p * (1 + α) * L + a * Q) := by
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ht.le)
      rw [sub_eq_add_neg, ← neg_add, abs_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg ha.le hQ)]
      exact add_le_add hcross le_rfl
    _ ≤ T p * a * (B * Q) + T p * (T p * (1 + α) * (B * Q) + a * Q) := by
      gcongr
    _ = (r * B + (1 + α) * r ^ 2 * B + r) * (a ^ 2 * Q) := by
      dsimp [r]
      field_simp
      ring
    _ ≤ (rMax * B + (1 + α) * rMax ^ 2 * B + rMax) * (a ^ 2 * Q) := by
      gcongr
    _ = _ := by
      change _ = ((1 + 2 * B / (1 - α)) / (1 - α)) * (a ^ 2 * Q)
      dsimp [rMax]
      field_simp
      ring

end Ye
