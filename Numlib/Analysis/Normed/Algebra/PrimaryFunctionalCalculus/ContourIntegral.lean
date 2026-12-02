/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Complex.ContourIntegral
import Numlib.Analysis.Normed.Algebra.PrimaryFunctionalCalculus.Cauchy

/-!
# Contour formulas for the primary functional calculus

For an algebraic element of a complex Banach algebra, the resolvent expands into its poles
at the roots of the minimal polynomial. Integrating against a holomorphic function weights
the primary components by the Taylor coefficients and the winding numbers of the contours.

## Main results

* `complexLineIntegral_smul_resolvent_scalar_expansion` integrates the partial fractions of
  the weighted resolvent along a closed Lipschitz path.
* `pfc_eq_sum_complexLineIntegral_homological` recovers the primary calculus from a cycle
  winding once around each spectral point and zero times outside the domain of holomorphy.
* `complexLineIntegral_resolvent` computes the unweighted integral on a piecewise smooth loop.
-/

open Complex Polynomial Set MeasureTheory
open scoped Real Interval NNReal

/-- The scalar pole expansion of the weighted resolvent integral. The path
avoids the roots of the minimal polynomial. -/
theorem complexLineIntegral_smul_resolvent_scalar_expansion {B : Type*}
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] {a : B} (ha : IsIntegral ℂ a)
    {p : ℂ} (γ : Path p p) (hγ : γ.IsLipschitz)
    (hAvoid : ∀ w ∈ (minpoly ℂ a).roots.toFinset, w ∉ Set.range γ)
    {f : ℂ → ℂ} (hf : ContinuousOn f (Set.range γ)) :
    (2 * π * I)⁻¹ • complexLineIntegral γ (fun z => f z • Ring.inverse (algebraMap ℂ B z - a)) =
      ∑ w ∈ (minpoly ℂ a).roots.toFinset, ∑ j ∈ Finset.range ((minpoly ℂ a).rootMultiplicity w),
        ((2 * π * I)⁻¹ * complexLineIntegral γ (fun z => f z / (z - w) ^ (j + 1))) •
          ((a - algebraMap ℂ B w) ^ j * spectralIdempotent a w) := by
  let X (w : ℂ) (j : ℕ) := (a - algebraMap ℂ B w) ^ j * spectralIdempotent a w
  let F (w : ℂ) (j : ℕ) (z : ℂ) := f z / (z - w) ^ (j + 1)
  let terms (w : ℂ) (z : ℂ) := ∑ j ∈ Finset.range ((minpoly ℂ a).rootMultiplicity w),
    F w j z • X w j
  have hc (w : ℂ) (hw : w ∈ (minpoly ℂ a).roots.toFinset) (j : ℕ) :
      ContinuousOn (F w j) (Set.range γ) := by
    simp only [F, div_eq_mul_inv]
    exact hf.mul (continuousOn_inversePole (hAvoid w hw) (j + 1))
  have hEq : Set.EqOn (fun z => f z • Ring.inverse (algebraMap ℂ B z - a))
      (fun z => ∑ w ∈ (minpoly ℂ a).roots.toFinset, terms w z) (Set.range γ) := by
    intro z hz
    have hroot : z ∉ (minpoly ℂ a).roots := fun h => hAvoid z (Multiset.mem_toFinset.mpr h) hz
    simp only [inverse_sub_eq_sum_spectralIdempotent ha (IsAlgClosed.splits _) hroot,
      Finset.smul_sum, smul_smul, F, X, terms, div_eq_mul_inv]
  have hTerms (w : ℂ) (hw : w ∈ (minpoly ℂ a).roots.toFinset) :
      ContinuousOn (terms w) (Set.range γ) :=
    continuousOn_finsetSum _ fun j _ => (hc w hw j).smul continuousOn_const
  rw [complexLineIntegral_congr_on_path γ hEq,
    complexLineIntegral_finset_sum hγ _ terms hTerms, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  unfold terms
  rw [complexLineIntegral_finset_sum hγ _ (fun j z => F w j z • X w j)
    (fun j _ => (hc w hw j).smul continuousOn_const), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [complexLineIntegral_smul_const, smul_smul]

/-- The primary functional calculus is the weighted resolvent integral over
any finite Lipschitz cycle with the prescribed winding numbers. The open set
of holomorphy can be nonconvex or multiply connected. -/
theorem pfc_eq_sum_complexLineIntegral_homological {B : Type*}
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] {a : B} (ha : IsIntegral ℂ a)
    {ι : Type*} [Fintype ι] {p : ι → ℂ} (γ : (i : ι) → Path (p i) (p i))
    (hγ : ∀ i, (γ i).IsLipschitz) {U : Set ℂ} (hOpen : IsOpen U) (hRange : ∀ i, Set.range (γ i) ⊆ U)
    (hNull : ∀ z ∉ U, complexTotalPathIndex γ z = 0)
    (hAvoid : ∀ i w, w ∈ (minpoly ℂ a).roots.toFinset → w ∉ Set.range (γ i))
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hIndex : ∀ w ∈ (minpoly ℂ a).roots.toFinset, complexTotalPathIndex γ w = 1) :
    pfc f a = ∑ i, (2 * π * I)⁻¹ • complexLineIntegral (γ i) (fun z =>
      f z • Ring.inverse (algebraMap ℂ B z - a)) := by
  rw [pfc_eq_sum_spectralIdempotent ha (IsAlgClosed.splits _) f]
  simp_rw [complexLineIntegral_smul_resolvent_scalar_expansion ha (γ _) (hγ _) (hAvoid _)
    (hf.continuousOn.mono (hRange _))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, ← Finset.mul_sum,
    normalized_complexLineIntegral_div_sub_pow_family γ hγ hOpen hRange hNull hf
    (fun i => hAvoid i w hw) j,
    hIndex w hw, one_mul]


section Resolvent

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- The normalized weighted resolvent integral on a Lipschitz loop in an open convex set of
holomorphy has a primary expansion. The coefficient at each spectral value is its Taylor
coefficient multiplied by its winding number. -/
theorem complexLineIntegral_smul_resolvent {a : B} (ha : IsIntegral ℂ a) {p : ℂ} {S : Set ℂ}
    (γ : Path p p) (hγ : γ.IsLipschitz)
    (hOpen : IsOpen S) (hConvex : Convex ℝ S) (hRange : Set.range γ ⊆ S)
    (hAvoid : ∀ w ∈ (minpoly ℂ a).roots.toFinset, w ∉ Set.range γ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f S) :
    (2 * π * I)⁻¹ • complexLineIntegral γ (fun z =>
      f z • Ring.inverse (algebraMap ℂ B z - a)) =
      ∑ w ∈ (minpoly ℂ a).roots.toFinset, ∑ j ∈ Finset.range ((minpoly ℂ a).rootMultiplicity w),
        (complexPathIndex γ w * Hermite.taylorJet f w j) •
          ((a - algebraMap ℂ B w) ^ j * spectralIdempotent a w) := by
  rw [complexLineIntegral_smul_resolvent_scalar_expansion ha γ hγ hAvoid
    (hf.continuousOn.mono hRange)]
  refine Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (· • ((a - algebraMap ℂ B w) ^ j * spectralIdempotent a w))
    (normalized_complexLineIntegral_div_sub_pow γ hγ hOpen hConvex hRange (hAvoid w hw) hf j)

/-- A finite family of Lipschitz loops recovers the primary functional calculus when each
loop lies in an open convex set of holomorphy. The total winding number is one
at every spectral value. -/
theorem pfc_eq_sum_complexLineIntegral {a : B} (ha : IsIntegral ℂ a) {ι : Type*} [Fintype ι]
    {p : ι → ℂ} (γ : (i : ι) → Path (p i) (p i)) (hγ : ∀ i, (γ i).IsLipschitz)
    (S : ι → Set ℂ) (hOpen : ∀ i, IsOpen (S i)) (hConvex : ∀ i, Convex ℝ (S i))
    (hRange : ∀ i, Set.range (γ i) ⊆ S i)
    (hAvoid : ∀ i w, w ∈ (minpoly ℂ a).roots.toFinset → w ∉ Set.range (γ i))
    {f : ℂ → ℂ} (hf : ∀ i, DifferentiableOn ℂ f (S i))
    (hIndex : ∀ w ∈ (minpoly ℂ a).roots.toFinset, ∑ i, complexPathIndex (γ i) w = 1) :
    pfc f a = ∑ i, (2 * π * I)⁻¹ • complexLineIntegral (γ i) (fun z =>
      f z • Ring.inverse (algebraMap ℂ B z - a)) := by
  rw [pfc_eq_sum_spectralIdempotent ha (IsAlgClosed.splits _) f]
  simp_rw [complexLineIntegral_smul_resolvent ha (γ _) (hγ _)
    (hOpen _) (hConvex _) (hRange _) (hAvoid _) (hf _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_mul, hIndex w hw, one_mul]

/-- The normalized integral of the resolvent around a Lipschitz loop avoiding the spectrum
is the sum of its spectral idempotents weighted by the respective winding numbers. -/
theorem complexLineIntegral_resolvent_of_lipschitz {a : B} (ha : IsIntegral ℂ a) {z₀ : ℂ}
    (γ : Path z₀ z₀) (hγ : γ.IsLipschitz)
    (hAvoid : ∀ w ∈ (minpoly ℂ a).roots.toFinset, w ∉ Set.range γ) :
    (2 * π * I)⁻¹ • complexLineIntegral γ (fun z => Ring.inverse (algebraMap ℂ B z - a)) =
      ∑ w ∈ (minpoly ℂ a).roots.toFinset, complexPathIndex γ w • spectralIdempotent a w := by
  have h := complexLineIntegral_smul_resolvent ha γ hγ isOpen_univ (convex_univ) (subset_univ _)
    hAvoid (f := fun _ => 1) (differentiableOn_const 1)
  simp only [one_smul] at h
  rw [h]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.sum_eq_single 0]
  · simp [Hermite.taylorJet_zero]
  · intro j _ hj
    have hJet : Hermite.taylorJet (fun _ : ℂ => (1 : ℂ)) w j = 0 := by
      simp [Hermite.taylorJet, iteratedDeriv_const, hj]
    rw [hJet, mul_zero, zero_smul]
  · intro h0
    have hm := Multiset.mem_toFinset.mp hw
    exact (h0 (Finset.mem_range.mpr
      ((rootMultiplicity_pos (ne_zero_of_mem_roots hm)).mpr (isRoot_of_mem_roots hm)))).elim

/-- The normalized integral of the resolvent around a piecewise $C^1$ loop avoiding the spectrum
is the sum of its spectral idempotents weighted by the respective winding numbers. The inverse
is the ring inverse, and the operator is assumed integral over $\mathbb C$. -/
theorem complexLineIntegral_resolvent {a : B} (ha : IsIntegral ℂ a) {z₀ : ℂ}
    (γ : Path z₀ z₀) (hγ : γ.IsPiecewiseC1)
    (havoid : ∀ t ∈ unitInterval, γ.extend t ∉ (minpoly ℂ a).roots) :
    (2 * π * I)⁻¹ • complexLineIntegral γ (fun z => Ring.inverse (algebraMap ℂ B z - a)) =
      ∑ w ∈ (minpoly ℂ a).roots.toFinset, complexPathIndex γ w • spectralIdempotent a w := by
  apply complexLineIntegral_resolvent_of_lipschitz ha γ hγ.isLipschitz
  intro w hw
  rintro ⟨t, rfl⟩
  apply havoid t t.2
  rw [Path.extend_apply γ t.2]
  exact Multiset.mem_toFinset.mp hw

end Resolvent
