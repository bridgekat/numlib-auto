/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticComplement
import Numlib.Analysis.Analytic.SubanalyticArcReduction
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section06.SubanalyticCurveComparison
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section06.SubanalyticErrorBounds
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section06.SubanalyticImplicitErrorBound
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section06.Subanalytic

/-!
# Subanalytic error bounds using proved analytic curve selection

The comparisons and residual bounds retain bounded subanalytic
complementation in the ambient spaces used by their proofs. The
source-facing graph assumptions use the pointwise form of subanalyticity.
-/

open Bornology Complementarity Metric RealAnalyticGeometry Set

namespace FacchineiPang.Chapter06

private theorem isSubanalytic_univ_graphOn_of_pointwise
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V} (hf : Continuous f)
    (hfs : ∀ z ∈ (univ : Set E).graphOn f, IsSubanalyticAt ((univ : Set E).graphOn f) z) :
    IsSubanalytic ((univ : Set E).graphOn f) := by
  have hG : IsClosed ((univ : Set E).graphOn f) := by
    convert (isClosed_eq (hf.comp continuous_fst) continuous_snd) using 1
    ext z
    simp [mem_graphOn]
  exact hG.isSubanalytic_iff.mpr hfs

section Comparison

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The compact comparison in **Theorem 6.6.3** of [facchinei2003finite],
using proved planar analytic curve selection and bounded planar subanalytic
complementation. The graphs use the pointwise convention of Definition 6.6.1. -/
theorem theorem_6_6_3_of_bounded_subanalytic_complement {X : Set E} {φ ψ : E → ℝ}
    (hX : IsCompact X) (hφ : ContinuousOn φ X) (hψ : ContinuousOn ψ X)
    (hφs : ∀ z ∈ X.graphOn φ, IsSubanalyticAt (X.graphOn φ) z)
    (hψs : ∀ z ∈ X.graphOn ψ, IsSubanalyticAt (X.graphOn ψ) z)
    (hzero : ∀ x ∈ X, φ x = 0 → ψ x = 0)
    (hplanar : HasBoundedSubanalyticComplement (ℝ × ℝ)) :
    ∃ ρ > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ x ∈ X, ρ * |ψ x| ^ N ≤ |φ x| :=
  theorem_6_6_3_of_analyticCurveSelection hX hφ hψ hφs hψs hzero
    hplanar hasPlanarSubanalyticCurveSelection

/-- The two-sided comparison in **Theorem 6.6.3** of [facchinei2003finite]
under bounded planar subanalytic complementation. -/
theorem theorem_6_6_3_equiv_of_bounded_subanalytic_complement {X : Set E} {φ ψ : E → ℝ}
    (hX : IsCompact X) (hφ : ContinuousOn φ X) (hψ : ContinuousOn ψ X)
    (hφs : ∀ z ∈ X.graphOn φ, IsSubanalyticAt (X.graphOn φ) z)
    (hψs : ∀ z ∈ X.graphOn ψ, IsSubanalyticAt (X.graphOn ψ) z)
    (hzero : ∀ x ∈ X, φ x = 0 ↔ ψ x = 0)
    (hplanar : HasBoundedSubanalyticComplement (ℝ × ℝ)) :
    ∃ ρ₁ > (0 : ℝ), ∃ ρ₂ > (0 : ℝ), ∃ N₁ N₂ : ℕ, 0 < N₁ ∧ 0 < N₂ ∧
      ∀ x ∈ X, ρ₁ * |ψ x| ^ N₁ ≤ |φ x| ∧ |φ x| ≤ ρ₂ * |ψ x| ^ (1 / (N₂ : ℝ)) :=
  theorem_6_6_3_equiv_of_analyticCurveSelection hX hφ hψ hφs hψs hzero
    hplanar hasPlanarSubanalyticCurveSelection

end Comparison

section Constraints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {X T : Set E} {g : ι → E → ℝ} {h : κ → E → ℝ}

/-- The compact error bound in **Corollary 6.6.4** of [facchinei2003finite]
with the source's pointwise subanalytic graph hypotheses. Bounded
complementation is used for distance graphs and the planar comparison. -/
theorem corollary_6_6_4_of_bounded_subanalytic_complement {U : Set E}
    (hX : IsClosed X) (hXs : ∀ x ∈ X, IsSubanalyticAt X x) (hT : IsCompact T)
    (hTs : ∀ x ∈ T, IsSubanalyticAt T x) (hTX : T ⊆ X) (hXU : X ⊆ U)
    (hg : ∀ i, ContinuousOn (g i) U) (hh : ∀ j, ContinuousOn (h j) U)
    (hgs : ∀ i, ∀ z ∈ U.graphOn (g i), IsSubanalyticAt (U.graphOn (g i)) z)
    (hhs : ∀ j, ∀ z ∈ U.graphOn (h j), IsSubanalyticAt (U.graphOn (h j)) z)
    (hne : {x ∈ X | (∀ i, g i x ≤ 0) ∧ ∀ j, h j x = 0}.Nonempty)
    (hcomp : HasBoundedSubanalyticComplement (E × ℝ))
    (hplanar : HasBoundedSubanalyticComplement (ℝ × ℝ)) :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x ∈ T,
      infDist x {y ∈ X | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} ≤
        c * ((∑ i, max 0 (g i x)) + ∑ j, |h j x|) ^ γ :=
  corollary_6_6_4_of_pointwise_subanalytic_geometry hX (hX.isSubanalytic_iff.mpr hXs)
    hT (hT.isClosed.isSubanalytic_iff.mpr hTs) hTX hXU hg hh hgs hhs hne hcomp hplanar
    hasPlanarSubanalyticCurveSelection

/-- The global error bound in **Corollary 6.6.5** of [facchinei2003finite]
for a nonempty bounded feasible set of convex subanalytic inequalities,
with the same two bounded complementation hypotheses. -/
theorem corollary_6_6_5_of_bounded_subanalytic_complement
    (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hgs : ∀ i, ∀ z ∈ univ.graphOn (g i), IsSubanalyticAt (univ.graphOn (g i)) z)
    (hne : {x | ∀ i, g i x ≤ 0}.Nonempty) (hbdd : IsBounded {x | ∀ i, g i x ≤ 0})
    (hcomp : HasBoundedSubanalyticComplement (E × ℝ))
    (hplanar : HasBoundedSubanalyticComplement (ℝ × ℝ)) :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x,
      infDist x {y | ∀ i, g i y ≤ 0} ≤
        c * ((∑ i, max 0 (g i x)) + (∑ i, max 0 (g i x)) ^ γ) :=
  corollary_6_6_5_of_subanalytic_geometry hcv
    (fun i ↦ isSubanalytic_univ_graphOn_of_pointwise
      (continuousOn_univ.mp ((hcv i).continuousOn isOpen_univ)) (hgs i))
    hne hbdd hcomp hplanar hasPlanarSubanalyticCurveSelection

end Constraints

section ImplicitComplementarity

variable {n m p : ℕ}
local notation "E" => EuclideanSpace ℝ ((Fin n ⊕ Fin n) ⊕ Fin m)
local notation "W" => EuclideanSpace ℝ (Fin p)

/-- The compact-test error bound in **Proposition 6.6.6** of
[facchinei2003finite] for implicit complementarity. Bounded complementation
is used in the distance-graph space and the plane. -/
theorem proposition_6_6_6_of_bounded_subanalytic_complement {H : E → W} {T : Set E}
    (hH : Continuous H)
    (hHs : ∀ z ∈ univ.graphOn H, IsSubanalyticAt (univ.graphOn H) z)
    (hne : (implicitOrthantSolutions H).Nonempty) (hT : IsCompact T)
    (hcomp : HasBoundedSubanalyticComplement (E × ℝ))
    (hplanar : HasBoundedSubanalyticComplement (ℝ × ℝ)) :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x ∈ T,
      infDist x (implicitOrthantSolutions H) ≤ c * (implicitOrthantResidual H x) ^ γ :=
  proposition_6_6_6_of_subanalytic_geometry hH
    (isSubanalytic_univ_graphOn_of_pointwise hH hHs) hne hT hcomp hplanar
    hasPlanarSubanalyticCurveSelection

end ImplicitComplementarity

section ExactBounds

section Constraints

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Corollary 6.6.4** of [facchinei2003finite]. A continuous subanalytic
constraint residual controls the distance to the nonempty solution set
on every compact subanalytic part of the closed subanalytic domain. -/
theorem corollary_6_6_4 {n : ℕ}
    {X T U : Set (EuclideanSpace ℝ (Fin n))}
    {g : ι → EuclideanSpace ℝ (Fin n) → ℝ} {h : κ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hX : IsClosed X) (hXs : definition_6_6_1_set X) (hT : IsCompact T)
    (hTs : definition_6_6_1_set T) (hTX : T ⊆ X) (_hU : IsOpen U) (hXU : X ⊆ U)
    (hg : ∀ i, ContinuousOn (g i) U) (hh : ∀ j, ContinuousOn (h j) U)
    (hgs : ∀ i, ∀ z ∈ U.graphOn (g i), IsSubanalyticAt (U.graphOn (g i)) z)
    (hhs : ∀ j, ∀ z ∈ U.graphOn (h j), IsSubanalyticAt (U.graphOn (h j)) z)
    (hne : {x ∈ X | (∀ i, g i x ≤ 0) ∧ ∀ j, h j x = 0}.Nonempty) :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x ∈ T,
      infDist x {y ∈ X | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} ≤
        c * ((∑ i, max 0 (g i x)) + ∑ j, |h j x|) ^ γ :=
  corollary_6_6_4_of_bounded_subanalytic_complement hX hXs hT hTs hTX hXU hg hh hgs hhs hne
    (hasBoundedSubanalyticComplement (EuclideanSpace ℝ (Fin n) × ℝ))
    (hasBoundedSubanalyticComplement (ℝ × ℝ))

/-- **Corollary 6.6.5** of [facchinei2003finite]. Convex subanalytic
inequalities with nonempty bounded feasible set admit a global
Hölderian error bound with both linear and power terms. -/
theorem corollary_6_6_5 {n : ℕ} {g : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hgs : ∀ i, ∀ z ∈ univ.graphOn (g i), IsSubanalyticAt (univ.graphOn (g i)) z)
    (hne : {x | ∀ i, g i x ≤ 0}.Nonempty) (hbdd : IsBounded {x | ∀ i, g i x ≤ 0}) :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x,
      infDist x {y | ∀ i, g i y ≤ 0} ≤
        c * ((∑ i, max 0 (g i x)) + (∑ i, max 0 (g i x)) ^ γ) :=
  corollary_6_6_5_of_bounded_subanalytic_complement hcv hgs hne hbdd
    (hasBoundedSubanalyticComplement (EuclideanSpace ℝ (Fin n) × ℝ))
    (hasBoundedSubanalyticComplement (ℝ × ℝ))

end Constraints

section ImplicitComplementarity

variable {n m p : ℕ}
local notation "E" => EuclideanSpace ℝ ((Fin n ⊕ Fin n) ⊕ Fin m)
local notation "W" => EuclideanSpace ℝ (Fin p)

/-- **Proposition 6.6.6** of [facchinei2003finite]. The implicit
complementarity residual gives a Hölderian bound on each compact test set
when the continuous subanalytic system has a solution. -/
theorem proposition_6_6_6 {H : E → W} {T : Set E}
    (hH : Continuous H)
    (hHs : ∀ z ∈ univ.graphOn H, IsSubanalyticAt (univ.graphOn H) z)
    (hne : (implicitOrthantSolutions H).Nonempty) (hT : IsCompact T) :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x ∈ T,
      infDist x (implicitOrthantSolutions H) ≤ c * (implicitOrthantResidual H x) ^ γ :=
  proposition_6_6_6_of_bounded_subanalytic_complement hH hHs hne hT
    (hasBoundedSubanalyticComplement (E × ℝ))
    (hasBoundedSubanalyticComplement (ℝ × ℝ))

end ImplicitComplementarity

end ExactBounds

end FacchineiPang.Chapter06
