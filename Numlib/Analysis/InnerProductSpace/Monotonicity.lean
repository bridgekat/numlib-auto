/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Numlib.Analysis.Convex.Subdifferential.Monotone

/-!
# Monotone operators on sets

An operator is monotone on a set when its graph restricted to that set is a monotone
relation. Pseudomonotonicity compares the signs of a displacement paired with the
operator at its two endpoints. Power and strong monotonicity impose quantitative
lower bounds on the monotonicity pairing. The plus properties and cocoercivity
control equality of the operator values. A composite representation pulls an
operator back along a continuous linear map and its adjoint.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An operator is pseudomonotone on $K$ if a feasible displacement whose pairing with the
operator at its start is nonnegative also has nonnegative pairing at its endpoint. -/
def IsPseudoMonotoneOn (F : E → E) (K : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → 0 ≤ inner ℝ (F y) (x - y) → 0 ≤ inner ℝ (F x) (x - y)

/-- An operator is monotone on $K$ when its graph over $K$ is a monotone relation. -/
def IsMonotoneOperatorOn (F : E → E) (K : Set E) : Prop :=
  ConvexAnalysis.IsMonotoneRel (innerₗ E) {p : E × E | p.1 ∈ K ∧ p.2 = F p.1}

/-- The monotonicity of the restricted graph is the nonnegative inner product of input and
output differences. -/
theorem isMonotoneOperatorOn_iff {F : E → E} {K : Set E} :
    IsMonotoneOperatorOn F K ↔
      ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → 0 ≤ inner ℝ (F x - F y) (x - y) := by
  constructor
  · intro h x hx y hy
    have hxy := h (x, F x) ⟨hx, rfl⟩ (y, F y) ⟨hy, rfl⟩
    simpa only [innerₗ_apply_apply, real_inner_comm (x - y)] using hxy
  · intro h
    rintro ⟨x, fx⟩ ⟨hx, hfx⟩ ⟨y, fy⟩ ⟨hy, hfy⟩
    change fx = F x at hfx
    change fy = F y at hfy
    subst fx
    subst fy
    simpa only [innerₗ_apply_apply, real_inner_comm (x - y)] using h hx hy

/-- An operator is strictly monotone if the monotonicity pairing is strictly positive
for every pair of distinct points in its domain. -/
def IsStrictlyMonotoneOn (F : E → E) (K : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → x ≠ y → 0 < inner ℝ (F x - F y) (x - y)

/-- For an exponent $\xi>1$, an operator is $\xi$-monotone if the monotonicity pairing
is bounded below by $c\|x-y\|^\xi$ with a uniform constant $c>0$. -/
def IsPowerMonotoneOn (F : E → E) (K : Set E) (ξ : ℝ) : Prop :=
  1 < ξ ∧ ∃ c : ℝ, 0 < c ∧
    ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → c * ‖x - y‖ ^ ξ ≤ inner ℝ (F x - F y) (x - y)

/-- Strong monotonicity is power monotonicity of exponent two. -/
abbrev IsStronglyMonotoneOn (F : E → E) (K : Set E) : Prop :=
  IsPowerMonotoneOn F K 2

/-- A monotone operator on a set is pseudomonotone there. -/
theorem IsMonotoneOperatorOn.isPseudoMonotoneOn {F : E → E} {K : Set E}
    (h : IsMonotoneOperatorOn F K) : IsPseudoMonotoneOn F K := by
  intro x hx y hy hstart
  have hxy := isMonotoneOperatorOn_iff.mp h hx hy
  rw [inner_sub_left, sub_nonneg] at hxy
  exact hstart.trans hxy

/-- Strict monotonicity implies monotonicity. -/
theorem IsStrictlyMonotoneOn.isMonotoneOperatorOn {F : E → E} {K : Set E}
    (h : IsStrictlyMonotoneOn F K) : IsMonotoneOperatorOn F K := by
  refine isMonotoneOperatorOn_iff.mpr fun x hx y hy => ?_
  by_cases hxy : x = y
  · simp only [hxy, sub_self, inner_zero_right, le_refl]
  · exact (h hx hy hxy).le

/-- A positive power lower bound on the monotonicity pairing implies strict monotonicity. -/
theorem IsPowerMonotoneOn.isStrictlyMonotoneOn {F : E → E} {K : Set E} {ξ : ℝ}
    (h : IsPowerMonotoneOn F K ξ) : IsStrictlyMonotoneOn F K := by
  rcases h with ⟨_, c, hc, h⟩
  exact fun x hx y hy hxy =>
    (mul_pos hc (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) ξ)).trans_le
      (h hx hy)

/-- For a pseudomonotone-plus operator, equality in the endpoint pairing given a nonnegative
start pairing implies equality of the two operator values. -/
def IsPseudoMonotonePlusOn (F : E → E) (K : Set E) : Prop :=
  IsPseudoMonotoneOn F K ∧
    ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K →
      0 ≤ inner ℝ (F y) (x - y) → inner ℝ (F x) (x - y) = 0 → F x = F y

/-- A monotone-plus operator is monotone, and a zero monotonicity pairing forces equality of
the operator values. -/
def IsMonotonePlusOn (F : E → E) (K : Set E) : Prop :=
  IsMonotoneOperatorOn F K ∧
    ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → inner ℝ (F x - F y) (x - y) = 0 → F x = F y

/-- Monotonicity plus implies pseudomonotonicity plus. -/
theorem IsMonotonePlusOn.isPseudoMonotonePlusOn {F : E → E} {K : Set E}
    (h : IsMonotonePlusOn F K) : IsPseudoMonotonePlusOn F K := by
  refine ⟨h.1.isPseudoMonotoneOn, fun x hx y hy hstart hend => h.2 hx hy ?_⟩
  have hmono := isMonotoneOperatorOn_iff.mp h.1 hx hy
  rw [inner_sub_left, hend, zero_sub] at hmono ⊢
  exact neg_eq_zero.mpr (le_antisymm (neg_nonneg.mp hmono) hstart)

/-- The cocoercivity inequality with constant $c$ bounds the monotonicity pairing below by
$c$ times the squared distance between the operator values. -/
def IsCocoerciveOnWith (F : E → E) (K : Set E) (c : ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → c * ‖F x - F y‖ ^ 2 ≤ inner ℝ (F x - F y) (x - y)

/-- An operator is cocoercive on $K$ when the cocoercivity inequality holds with a positive
constant. -/
def IsCocoerciveOn (F : E → E) (K : Set E) : Prop :=
  ∃ c : ℝ, 0 < c ∧ IsCocoerciveOnWith F K c

/-- A cocoercive operator is monotone plus. -/
theorem IsCocoerciveOn.isMonotonePlusOn {F : E → E} {K : Set E}
    (h : IsCocoerciveOn F K) : IsMonotonePlusOn F K := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨isMonotoneOperatorOn_iff.mpr fun x hx y hy =>
    (mul_nonneg hc.le (sq_nonneg ‖F x - F y‖)).trans (h hx hy), ?_⟩
  intro x hx y hy hzero
  by_contra hne
  have hpos := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  exact (not_lt_of_ge (hzero ▸ h hx hy)) hpos

section Composite

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace E] [CompleteSpace H]

/-- A composite representation $A^*G(Ax)+b$ on $K$, where $G$ has a specified monotonicity
property on the range of the continuous linear map $A$. -/
def HasMonotoneCompositeRepresentationOn (P : (H → H) → Set H → Prop) (F : E → E)
    (K : Set E) : Prop :=
  ∃ (G : H → H) (A : E →L[ℝ] H) (b : E),
    P G (Set.range A) ∧ ∀ x ∈ K, F x = A.adjoint (G (A x)) + b

/-- A composite representation in which the intermediate operator also has a finite
Lipschitz constant on the range of the continuous linear map. -/
def HasLipschitzMonotoneCompositeRepresentationOn (P : (H → H) → Set H → Prop) (F : E → E)
    (K : Set E) : Prop :=
  HasMonotoneCompositeRepresentationOn
    (fun G S => P G S ∧ ∃ L : NNReal, LipschitzOnWith L G S) F K

end Composite
