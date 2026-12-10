/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Horizontal
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.EquiMonotone
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.Differentiable

/-!
# Monotonicity in implicit complementarity

Definitions and basic implications from §11.4.2 of [facchinei2003finite].
-/

open Set Bornology Filter
open Complementarity Complementarity.InteriorPoint
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter11

variable {ι Z W : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

section Horizontal

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Remark 11.4.10 of [facchinei2003finite]. The representative-column
condition implies full column rank of the free block. -/
theorem remark_11_4_10 {A B : (ι → ℝ) →ₗ[ℝ] (V × Z)} {C : Z →ₗ[ℝ] (V × Z)}
    (h : equation_11_4_10 A B C) : Function.Injective C :=
  injective_freeBlock_of_representativeKernel h

/-- The mixed horizontal complementarity solution set (11.4.11). -/
noncomputable abbrev equation_11_4_11 (q : V × Z) (A B : (ι → ℝ) →ₗ[ℝ] (V × Z))
    (C : Z →ₗ[ℝ] (V × Z)) :=
  horizontalSolutions q A B C

/-- Proposition 11.4.11 of [facchinei2003finite]. The representative-column
criterion is equivalent to bounded solution sets at every translation. -/
theorem proposition_11_4_11 [FiniteDimensional ℝ Z]
    (A B : (ι → ℝ) →ₗ[ℝ] (V × Z)) (C : Z →ₗ[ℝ] (V × Z)) :
    equation_11_4_10 A B C ↔ ∀ q, IsBounded (equation_11_4_11 q A B C) :=
  representativeKernel_iff_bounded_horizontalSolutions A B C

end Horizontal

/-- Definition 11.4.12(a) of [facchinei2003finite]. -/
abbrev definition_11_4_12_equiMonotone (H : V × V × Z → W) (U : Set (V × V)) : Prop :=
  IsEquiMonotoneOn H U

/-- Definition 11.4.12(b) of [facchinei2003finite]. -/
abbrev definition_11_4_12_coMonotone [TopologicalSpace Z]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (H : V × V × Z → W) (U : Set (V × V)) : Prop :=
  IsCoMonotoneOn H U

/-- Definition 11.4.12(c) of [facchinei2003finite]. -/
abbrev definition_11_4_12_freeBlockInjective
    (H : V × V × Z → W) (U : Set (V × V)) : Prop :=
  IsFreeBlockInjectiveOn H U

/-- Definition 11.4.12(d) of [facchinei2003finite]. -/
def definition_11_4_12_freeBlockCoercive [NormedAddCommGroup Z] [NormedAddCommGroup W]
    (H : V × V × Z → W) (U : Set (V × V)) : Prop :=
  ∀ p : ℕ → V × V × Z, (∀ k, p k ∈ pairDomain U) →
    IsBounded (range (fun k => ((p k).1, (p k).2.1))) →
    Tendsto (fun k => ‖(p k).2.2‖) atTop atTop →
    Tendsto (fun k => ‖H (p k)‖) atTop atTop

/-- The sequence and sublevel versions of free-block coercivity agree. -/
theorem definition_11_4_12_freeBlockCoercive_iff [NormedAddCommGroup Z] [NormedAddCommGroup W]
    (H : V × V × Z → W) (U : Set (V × V)) :
    definition_11_4_12_freeBlockCoercive H U ↔ IsFreeBlockCoerciveOn H U :=
  (isFreeBlockCoerciveOn_iff_sequences H U).symm

/-- Lemma 11.4.13 of [facchinei2003finite]. Equal complementary products
and a nonnegative comparison pairing force positive pairs to agree. -/
theorem lemma_11_4_13 {x y x' y' : V}
    (hp : (x, y) ∈ positivePairs ι) (hp' : (x', y') ∈ positivePairs ι)
    (hprod : coordProduct x y = coordProduct x' y') (h : 0 ≤ ⟪x - x', y - y'⟫) :
    (x, y) = (x', y') :=
  let ⟨hx, hy⟩ := eq_of_coordProduct_eq_of_nonneg_inner_sub hp hp' hprod h
  Prod.ext hx hy

/-- The injectivity conclusion of Lemma 11.4.14 of [facchinei2003finite]. -/
theorem lemma_11_4_14_injective [TopologicalSpace Z] {H : V × V × Z → W}
    (hm : IsEquiMonotoneOn H (nonnegPairs ι))
    (hz : IsFreeBlockInjectiveOn H (positivePairs ι)) :
    InjOn (interiorMap H) (interior (domain ι Z)) :=
  hm.injOn_interiorMap hz

end FacchineiPang.Chapter11
