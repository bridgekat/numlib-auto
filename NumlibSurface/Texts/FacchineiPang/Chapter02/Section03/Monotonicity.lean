/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Monotonicity
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# Monotonicity of Euclidean operators

Section 2.3 of [facchinei2003finite] defines the monotonicity properties used in the
study of variational inequalities. It also gives uniqueness under strict monotonicity,
orthogonality of solution displacements under pseudomonotonicity and uniqueness of
the operator value under pseudomonotonicity plus.
-/

open Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

variable {n : ℕ}

local notation "Rⁿ" => EuclideanSpace ℝ (Fin n)

/-- **Definition 2.3.1(a)** of [facchinei2003finite]. Pseudomonotonicity compares the signs of
the pairing of a feasible displacement with the field evaluated at its two endpoints. -/
abbrev definition_2_3_1_a (K : Set Rⁿ) (F : Rⁿ → Rⁿ) : Prop :=
  IsPseudoMonotoneOn F K

/-- **Definition 2.3.1(b)** of [facchinei2003finite]. Monotonicity means the input and output
differences have a nonnegative inner product. -/
abbrev definition_2_3_1_b (K : Set Rⁿ) (F : Rⁿ → Rⁿ) : Prop :=
  IsMonotoneOperatorOn F K

/-- **Definition 2.3.1(c)** of [facchinei2003finite]. Strict monotonicity requires a positive
monotonicity pairing for distinct points of the feasible set. -/
abbrev definition_2_3_1_c (K : Set Rⁿ) (F : Rⁿ → Rⁿ) : Prop :=
  IsStrictlyMonotoneOn F K

/-- **Definition 2.3.1(d)** of [facchinei2003finite]. The exponent $\xi>1$ gives a uniform
lower bound $c\|x-y\|^\xi$ on the monotonicity pairing with $c>0$. -/
abbrev definition_2_3_1_d (K : Set Rⁿ) (F : Rⁿ → Rⁿ) (ξ : ℝ) : Prop :=
  IsPowerMonotoneOn F K ξ

/-- **Definition 2.3.1(e)** of [facchinei2003finite]. Strong monotonicity is power
monotonicity with exponent two. -/
abbrev definition_2_3_1_e (K : Set Rⁿ) (F : Rⁿ → Rⁿ) : Prop :=
  IsStronglyMonotoneOn F K

/-- **Theorem 2.3.3(a)** of [facchinei2003finite]. A strictly monotone variational inequality
has at most one solution. -/
theorem theorem_2_3_3_a {K : Set Rⁿ} {F : Rⁿ → Rⁿ} (_hclosed : IsClosed K)
    (_hconv : Convex ℝ K) (_hF : ContinuousOn F K) (hm : definition_2_3_1_c K F) :
    (solutionSet K F).Subsingleton :=
  subsingleton_setOf_isVariationalInequalitySolution_of_strictlyMonotoneOn hm

/-- The recession directions of $S$ in §2.3 of [facchinei2003finite] are the directions of
rays based at some point of $S$ and contained in $S$. -/
def recessionDirections (S : Set Rⁿ) : Set Rⁿ :=
  {d | ∃ a ∈ S, ∀ t : ℝ, 0 ≤ t → a + t • d ∈ S}

/-- **Proposition 2.3.6** of [facchinei2003finite]. Under pseudomonotonicity, the displacement
between two solutions is orthogonal to both field values and hence to their difference.
The image of the solution set under the field is orthogonal to all its recession directions. -/
theorem proposition_2_3_6 {K : Set Rⁿ} {F : Rⁿ → Rⁿ} (_hconv : Convex ℝ K)
    (hm : definition_2_3_1_a K F) :
    (∀ x ∈ solutionSet K F, ∀ y ∈ solutionSet K F,
      inner ℝ (F x) (x - y) = 0 ∧ inner ℝ (F y) (x - y) = 0 ∧
        inner ℝ (F x - F y) (x - y) = 0) ∧
    F '' solutionSet K F ⊆ {w | ∀ d ∈ recessionDirections (solutionSet K F), inner ℝ w d = 0} := by
  constructor
  · intro x hx y hy
    obtain ⟨hx0, hy0⟩ := inner_solution_sub_eq_zero_of_pseudoMonotoneOn hm hx hy
    exact ⟨hx0, hy0, by rw [inner_sub_left, hx0, hy0, sub_zero]⟩
  · rintro _ ⟨x, hx, rfl⟩ d ⟨a, ha, hray⟩
    have had : a + d ∈ solutionSet K F := by
      simpa only [one_smul] using hray 1 zero_le_one
    exact inner_ray_direction_eq_zero_of_pseudoMonotoneOn hm hx ha had

/-- **Definition 2.3.9(a)** of [facchinei2003finite]. Pseudomonotonicity plus additionally
requires equal field values when the endpoint pairing is zero. -/
abbrev definition_2_3_9_a (K : Set Rⁿ) (F : Rⁿ → Rⁿ) : Prop :=
  IsPseudoMonotonePlusOn F K

/-- **Definition 2.3.9(b)** of [facchinei2003finite]. Monotonicity plus requires the field
values to agree when the monotonicity pairing is zero. -/
abbrev definition_2_3_9_b (K : Set Rⁿ) (F : Rⁿ → Rⁿ) : Prop :=
  IsMonotonePlusOn F K

/-- **Definition 2.3.9(c)** of [facchinei2003finite]. Cocoercivity bounds the monotonicity
pairing below by a positive constant times the squared output displacement. -/
abbrev definition_2_3_9_c (K : Set Rⁿ) (F : Rⁿ → Rⁿ) : Prop :=
  IsCocoerciveOn F K

/-- **Definition 2.3.9(d)** of [facchinei2003finite], monotone case.
The composite field has a monotone intermediate operator on the range of the linear map. -/
def definition_2_3_9_d (K : Set Rⁿ) (F : Rⁿ → Rⁿ) : Prop :=
  ∃ m : ℕ, HasMonotoneCompositeRepresentationOn
    (H := EuclideanSpace ℝ (Fin m)) IsMonotoneOperatorOn F K

/-- **Definition 2.3.9(d)** of [facchinei2003finite], strictly monotone case.
The intermediate operator is strictly monotone on the range of the linear map. -/
def definition_2_3_9_d_strict (K : Set Rⁿ) (F : Rⁿ → Rⁿ) : Prop :=
  ∃ m : ℕ, HasMonotoneCompositeRepresentationOn
    (H := EuclideanSpace ℝ (Fin m)) IsStrictlyMonotoneOn F K

/-- **Definition 2.3.9(d)** of [facchinei2003finite], strongly monotone case.
The intermediate operator is strongly monotone on the range of the linear map. -/
def definition_2_3_9_d_strong (K : Set Rⁿ) (F : Rⁿ → Rⁿ) : Prop :=
  ∃ m : ℕ, HasMonotoneCompositeRepresentationOn
    (H := EuclideanSpace ℝ (Fin m)) IsStronglyMonotoneOn F K

/-- **Definition 2.3.9(e)** of [facchinei2003finite], monotone case.
The intermediate operator is Lipschitz and monotone on the range of the linear map. -/
def definition_2_3_9_e (K : Set Rⁿ) (F : Rⁿ → Rⁿ) : Prop :=
  ∃ m : ℕ, HasLipschitzMonotoneCompositeRepresentationOn
    (H := EuclideanSpace ℝ (Fin m)) IsMonotoneOperatorOn F K

/-- **Definition 2.3.9(e)** of [facchinei2003finite], strictly monotone case.
The intermediate operator is Lipschitz and strictly monotone on the range of the linear map. -/
def definition_2_3_9_e_strict (K : Set Rⁿ) (F : Rⁿ → Rⁿ) : Prop :=
  ∃ m : ℕ, HasLipschitzMonotoneCompositeRepresentationOn
    (H := EuclideanSpace ℝ (Fin m)) IsStrictlyMonotoneOn F K

/-- **Definition 2.3.9(e)** of [facchinei2003finite], strongly monotone case.
The intermediate operator is Lipschitz and strongly monotone on the range of the linear map. -/
def definition_2_3_9_e_strong (K : Set Rⁿ) (F : Rⁿ → Rⁿ) : Prop :=
  ∃ m : ℕ, HasLipschitzMonotoneCompositeRepresentationOn
    (H := EuclideanSpace ℝ (Fin m)) IsStronglyMonotoneOn F K

/-- **Corollary 2.3.10** of [facchinei2003finite]. If the field is pseudomonotone plus,
it takes at most one value on the variational inequality solution set. -/
theorem corollary_2_3_10 {K : Set Rⁿ} {F : Rⁿ → Rⁿ} (_hconv : Convex ℝ K)
    (hm : definition_2_3_9_a K F) : (F '' solutionSet K F).Subsingleton :=
  isFUnique_of_pseudoMonotonePlusOn hm

end FacchineiPang.Chapter02
