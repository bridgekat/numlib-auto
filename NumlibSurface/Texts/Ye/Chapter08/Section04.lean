/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.ResidualRange

/-!
# Ye, Section 8.4: Monotone complementarity problem

The positive residual fibers of a monotone complementarity problem consist of strictly
positive pairs with a prescribed residual [ye1997interior]. Monotonicity compares any
two such pairs and gives bounded sublevels of the complementarity gap along residual
segments.

## Main definitions

* `Ye.positiveResidualFiber`: positive pairs with residual $s-f(x)$ prescribed.
* `Ye.positiveResidualRange`: the residuals of positive pairs.
* Equation (8.22), `Ye.residualSectionTarget`: the affine line of product–residual targets.

## Main results

* Theorem 8.19, `Ye.theorem_8_19`: homeomorphism onto the positive products and residuals.
* Lemma 8.20, `Ye.lemma_8_20`: a monotonicity inequality on two positive residual fibers.
* Lemma 8.21, `Ye.lemma_8_21`: boundedness along a residual segment at a fixed gap tolerance.
* Lemma 8.22, `Ye.lemma_8_22`: openness and continuous dependence for the line of targets.
* Theorem 8.23, `Ye.theorem_8_23`: the positive residual range is open and convex.

## Deviations from the source

* **Theorem 8.19** (typo). The source prints the map as $(Xy,s-f(x))$ with garbled ranges; the
  map is $(x\circ s,s-f(x))$ onto $\mathbb R^n_{++}\times R_{++}$. See `Ye.theorem_8_19`.
* **Lemma 8.22** (generalization). The endpoint products $w_0,w_1$ in (8.22) are arbitrary
  vectors, not only the products of two given pairs. See `Ye.lemma_8_22`.
-/

open Set Bornology Topology
open Complementarity Complementarity.InteriorPoint
open scoped RealInnerProductSpace

namespace Ye

variable {n : Type*}

local notation "V" => EuclideanSpace ℝ n

/-- **Section 8.4.1** of [ye1997interior]. The **positive residual fiber** $S_{++}(r)$
is the set of pairs $x,s>0$ satisfying $s=f(x)+r$, for a field $f$ and residual $r$. -/
def positiveResidualFiber (f : V → V) (r : V) : Set (V × V) :=
  {p | (∀ i, 0 < p.1 i) ∧ (∀ i, 0 < p.2 i) ∧ p.2 = f p.1 + r}

/-- Membership in a residual fiber is strict positivity and the prescribed slack equation. -/
@[simp]
theorem mem_positiveResidualFiber {f : V → V} {r x s : V} :
    (x, s) ∈ positiveResidualFiber f r ↔
      (∀ i, 0 < x i) ∧ (∀ i, 0 < s i) ∧ s = f x + r :=
  Iff.rfl

/-- **Section 8.4.1** of [ye1997interior]. The **positive residual range** $R_{++}$
consists of the residuals $r$ whose positive residual fiber is nonempty. -/
def positiveResidualRange (f : V → V) : Set V :=
  {r | (positiveResidualFiber f r).Nonempty}

variable [Fintype n]

/-- Every positive residual is the residual of a positive pair. -/
theorem positiveResidualRange_eq_image (f : V → V) :
    positiveResidualRange f = (fun p : V × V => p.2 - f p.1) '' positivePairs n := by
  ext r
  constructor
  · rintro ⟨⟨x, s⟩, hp⟩
    obtain ⟨hx, hs, he⟩ := mem_positiveResidualFiber.mp hp
    exact ⟨(x, s), ⟨mem_interior_nonnegOrthant_iff.mpr hx,
      mem_interior_nonnegOrthant_iff.mpr hs⟩, by
        change s - f x = r
        rw [he, add_sub_cancel_left]⟩
  · rintro ⟨⟨x, s⟩, hp, hr⟩
    exact ⟨(x, s), mem_positiveResidualFiber.mpr ⟨mem_interior_nonnegOrthant_iff.mp hp.1,
      mem_interior_nonnegOrthant_iff.mp hp.2, by
        change s - f x = r at hr
        rw [← hr, add_sub_cancel]⟩⟩

/-- **Theorem 8.19** of [ye1997interior]. For a continuous monotone field $f$ on
the strictly positive orthant, the map $(x, s)\mapsto(x\circ s,s-f(x))$ is
a homeomorphism from positive pairs to the product of the positive orthant and
the positive residual range. Here $x\circ s$ is the coordinatewise product.

**Typo.** The source prints the map as $F=(Xy,s-f(x))$ and its range as
$\mathcal R^{n^2}_+\times R_{++}$. The surrounding equations use $Xs=x\circ s$, and the range is
the product of the positive orthant with $R_{++}$. -/
theorem theorem_8_19 {f : V → V}
    (hc : ContinuousOn f (interior (nonnegOrthant n)))
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) :
    ∃ e : positivePairs n ≃ₜ
        (interior (nonnegOrthant n) ×ˢ positiveResidualRange f),
      ∀ p, (e p : V × V) = (coordProduct p.val.1 p.val.2, p.val.2 - f p.val.1) := by
  let emb := (isOpenEmbedding_residualMap hc hf).isEmbedding
  have heq : range ((positivePairs n).domRestrict (residualMap f)) =
      interior (nonnegOrthant n) ×ˢ positiveResidualRange f := by
    rw [range_domRestrict, positiveResidualRange_eq_image, image_residualMap_eq hc hf]
  exact ⟨emb.toHomeomorph.trans (Homeomorph.setCongr heq), fun _ => rfl⟩

/-- **Lemma 8.20** of [ye1997interior]. For $f$ monotone on the positive orthant,
let $(x_1,s_1)$ and $(x_2,s_2)$ belong to the positive fibers at $\theta_1r$ and
$\theta_2r$. Then
$$(\theta_2-\theta_1)r^T(x_2-x_1)\leq (x_2-x_1)^T(s_2-s_1).$$ -/
theorem lemma_8_20 {f : V → V}
    (hf : ∀ x, (∀ i, 0 < x i) → ∀ y, (∀ i, 0 < y i) → 0 ≤ ⟪x - y, f x - f y⟫)
    {r x₁ s₁ x₂ s₂ : V} {θ₁ θ₂ : ℝ}
    (h₁ : (x₁, s₁) ∈ positiveResidualFiber f (θ₁ • r))
    (h₂ : (x₂, s₂) ∈ positiveResidualFiber f (θ₂ • r)) :
    (θ₂ - θ₁) * ⟪r, x₂ - x₁⟫ ≤ ⟪x₂ - x₁, s₂ - s₁⟫ := by
  have hc := inner_sub_residual_le (U := {v | ∀ i, 0 < v i}) hf
    (mem_positiveResidualFiber.mp h₂).1 (mem_positiveResidualFiber.mp h₁).1 (s := s₂) (t := s₁)
  rw [(mem_positiveResidualFiber.mp h₂).2.2, (mem_positiveResidualFiber.mp h₁).2.2,
    add_sub_cancel_left, add_sub_cancel_left, ← sub_smul, real_inner_smul_right] at hc
  rw [real_inner_comm (x₂ - x₁) r]
  simpa only [(mem_positiveResidualFiber.mp h₂).2.2,
    (mem_positiveResidualFiber.mp h₁).2.2] using hc

/-- **Lemma 8.21** of [ye1997interior]. Suppose $f$ is monotone on the positive
orthant and its positive fibers at $\theta_0r$ and $\theta_1r$ are nonempty,
with $\theta_0\leq\theta_1$. For each $\delta>0$, the union, over
$\theta\in[\theta_0,\theta_1]$, of the positive fibers at $\theta r$
restricted to $x^Ts\leq\delta$ is bounded. -/
theorem lemma_8_21 {f : V → V}
    (hf : ∀ x, (∀ i, 0 < x i) → ∀ y, (∀ i, 0 < y i) → 0 ≤ ⟪x - y, f x - f y⟫)
    {r : V} {θ₀ θ₁ δ : ℝ} (_hθ : θ₀ ≤ θ₁) (_hδ : 0 < δ)
    (h₀ : (positiveResidualFiber f (θ₀ • r)).Nonempty)
    (h₁ : (positiveResidualFiber f (θ₁ • r)).Nonempty) :
    IsBounded {p : V × V | ∃ θ ∈ Icc θ₀ θ₁,
      p ∈ positiveResidualFiber f (θ • r) ∧ ⟪p.1, p.2⟫ ≤ δ} := by
  obtain ⟨⟨x₀, s₀⟩, hp₀⟩ := h₀
  obtain ⟨⟨x₁, s₁⟩, hp₁⟩ := h₁
  obtain ⟨hx₀, hs₀, he₀⟩ := mem_positiveResidualFiber.mp hp₀
  obtain ⟨hx₁, hs₁, he₁⟩ := mem_positiveResidualFiber.mp hp₁
  apply (isBounded_residualSegment_gap hf hx₀ hs₀ hx₁ hs₁ δ).subset
  rintro ⟨x,s⟩ ⟨θ, hθ, hp, hgap⟩
  obtain ⟨hx, hs, he⟩ := mem_positiveResidualFiber.mp hp
  refine ⟨hx, hs, ?_, hgap⟩
  rw [he₀, he₁, he, add_sub_cancel_left, add_sub_cancel_left, add_sub_cancel_left]
  have hh : θ ∈ segment ℝ θ₀ θ₁ := by
    simpa only [segment_eq_Icc _hθ] using hθ
  obtain ⟨a, b, ha, hb, hab, heθ⟩ := hh
  refine ⟨a, b, ha, hb, hab, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, ← heθ, smul_eq_mul, smul_eq_mul]

/-- **Equation (8.22)** of [ye1997interior]. With endpoint coordinate products
$w_0,w_1$ and residual direction $r$, the target at $\theta$ has coordinate
product $(1-\theta)w_0+\theta w_1$ and residual $\theta r$. -/
def residualSectionTarget (w₀ w₁ r : V) (θ : ℝ) : V × V :=
  ((1 - θ) • w₀ + θ • w₁, θ • r)

/-- **Lemma 8.22** of [ye1997interior]. Along the affine line of targets
$( (1-\theta)w_0+\theta w_1,\theta r)$ for a continuous monotone field on
the strictly positive orthant, the parameters for which a positive pair solves
the complementarity graph equation form an open set. The pair is unique and
varies continuously on this set.

**Generalization.** In the source, $w_0=X^0s^0$ and $w_1=X^1s^1$ are the products of two given
pairs on the fibers at $0$ and $r$. The lemma allows any endpoint products. -/
theorem lemma_8_22 {f : V → V}
    (hc : ContinuousOn f (interior (nonnegOrthant n)))
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫)
    (w₀ w₁ r : V) :
    let T := residualSectionTarget w₀ w₁ r ⁻¹' (residualMap f '' positivePairs n)
    IsOpen T ∧ ∃ solution : T → positivePairs n, Continuous solution ∧
      ∀ θ : T, ∀ p : positivePairs n,
        residualMap f p = residualSectionTarget w₀ w₁ r θ ↔ p = solution θ := by
  let target := residualSectionTarget w₀ w₁ r
  let T := target ⁻¹' (residualMap f '' positivePairs n)
  have ht : Continuous target := by
    unfold target residualSectionTarget
    fun_prop
  have emb := isOpenEmbedding_residualMap hc hf
  let e := emb.isEmbedding.toHomeomorph
  let lift (θ : T) : range ((positivePairs n).domRestrict (residualMap f)) :=
    ⟨target θ, by rw [range_domRestrict]; exact θ.property⟩
  have hLift : Continuous lift := (ht.comp continuous_subtypeVal).subtype_mk _
  refine ⟨?_, e.symm ∘ lift, e.symm.continuous.comp hLift, ?_⟩
  · change IsOpen (target ⁻¹' (residualMap f '' positivePairs n))
    rw [← range_domRestrict]
    exact emb.isOpen_range.preimage ht
  · intro θ p
    change residualMap f p = target θ ↔ p = e.symm (lift θ)
    rw [e.eq_symm_apply]
    constructor
    · intro he
      exact Subtype.ext he
    · intro he
      exact congrArg Subtype.val he

/-- **Theorem 8.23** of [ye1997interior]. The strictly positive residual range
of a continuous monotone field on the strictly positive orthant is open and convex. -/
theorem theorem_8_23 {f : V → V}
    (hc : ContinuousOn f (interior (nonnegOrthant n)))
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) :
    IsOpen (positiveResidualRange f) ∧ Convex ℝ (positiveResidualRange f) := by
  rw [positiveResidualRange_eq_image]
  exact isOpen_convex_image_residual hc hf

end Ye
