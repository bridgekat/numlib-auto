/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.OpenMap
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.CoMonotoneRange
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.MonotoneExistence

/-!
# Invariance of domain for the monotone implicit MiCP
-/

open Module Set Complementarity Complementarity.InteriorPoint

namespace FacchineiPang.Chapter11

variable {ι Z W : Type*} [Fintype ι]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup W]

local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × Z
local notation "D" => domain ι Z
local notation "P" => interior (domain ι Z)
local notation "I" => ι ⊕ (ι ⊕ Fin (finrank ℝ Z))

section
variable [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Lemma 11.4.14** of [facchinei2003finite]. The interior-point map is
injective on the positive domain and proper over the relative target. -/
theorem lemma_11_4_14
    (d : BrouwerDegree (EuclideanSpace ℝ I))
    (d₂ : BrouwerDegree (EuclideanSpace ℝ (I ⊕ I)))
    (hW : finrank ℝ W = Fintype.card ι + finrank ℝ Z) {H : E → W}
    (hH : ContinuousOn H D) (hm : IsEquiMonotoneOn H (nonnegPairs ι))
    (hi : IsFreeBlockInjectiveOn H (positivePairs ι))
    (hc : IsFreeBlockCoerciveOn H (nonnegPairs ι)) :
    InjOn (interiorMap H) P ∧
      IsProperOver (Set.domRestrict D (interiorMap H)) (relativeTarget H) :=
  lemma_11_4_14_of_isOpenMap hH hm hi hc
    (hm.isOpenMap_interiorMap_of_product_degree d d₂ hW hH hi)

/-- **Theorem 11.4.16** of [facchinei2003finite]. The positive restriction
is a homeomorphism onto the positive target, and the nonnegative domain
attains the relative target. -/
theorem theorem_11_4_16
    (d : BrouwerDegree (EuclideanSpace ℝ I))
    (d₂ : BrouwerDegree (EuclideanSpace ℝ (I ⊕ I)))
    (hW : finrank ℝ W = Fintype.card ι + finrank ℝ Z) {H : E → W}
    (hH : ContinuousOn H D) (hm : IsEquiMonotoneOn H (nonnegPairs ι))
    (hi : IsFreeBlockInjectiveOn H (positivePairs ι))
    (hc : IsFreeBlockCoerciveOn H (nonnegPairs ι)) :
    (∃ e : ↥P ≃ₜ ↥(positiveTarget H), ∀ p : ↥P, (e p).1 = interiorMap H p.1) ∧
      relativeTarget H ⊆ interiorMap H '' D ∧
      (0 ∈ positiveFieldRange H → ∀ a ∈ nonnegOrthant ι,
        ∃ p ∈ D, coordProduct p.1 p.2.1 = a ∧ H p = 0) :=
  theorem_11_4_16_of_isOpenMap hH hm hi hc
    (hm.isOpenMap_interiorMap_of_product_degree d d₂ hW hH hi)

end

variable [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Proposition 11.4.17** of [facchinei2003finite]. The positive
field range of a co-monotone implicit MiCP is convex. -/
theorem proposition_11_4_17
    (d : BrouwerDegree (EuclideanSpace ℝ I))
    (d₂ : BrouwerDegree (EuclideanSpace ℝ (I ⊕ I)))
    (hW : finrank ℝ W = Fintype.card ι + finrank ℝ Z) {H : E → W}
    (hH : ContinuousOn H D) (hm : IsCoMonotoneOn H (nonnegPairs ι))
    (hi : IsFreeBlockInjectiveOn H (positivePairs ι))
    (hc : IsFreeBlockCoerciveOn H (nonnegPairs ι)) :
    Convex ℝ (positiveFieldRange H) :=
  proposition_11_4_17_of_isOpenMap hH hm hc
    (hm.isEquiMonotoneOn.isOpenMap_interiorMap_of_product_degree d d₂ hW hH hi)

end FacchineiPang.Chapter11
