/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.CoMonotoneRange
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.MixedRelativeBounds
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.OpenMap
import Numlib.Analysis.Normed.Lp.ProdLp
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.CoMonotoneForms
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.MonotoneExistence

/-!
# Relative existence for monotone mixed complementarity
-/

open Module Set Complementarity Complementarity.InteriorPoint
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter11

variable {ι Z : Type*} [Fintype ι]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × Z
local notation "W" => WithLp 2 (V × Z)
local notation "D" => domain ι Z
local notation "P" => interior (domain ι Z)
local notation "I" => ι ⊕ (ι ⊕ Fin (finrank ℝ Z))

omit [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] in
private theorem continuousOn_mixedGraphField {f : V × Z → V} {g : V × Z → Z}
    (hf : ContinuousOn f (nonnegOrthant ι ×ˢ univ))
    (hg : ContinuousOn g (nonnegOrthant ι ×ˢ univ)) :
    ContinuousOn (mixedGraphField f g) D := by
  let L (p : E) := (p.1, p.2.2)
  have hL : Continuous L := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hLD : MapsTo L D (nonnegOrthant ι ×ˢ univ) := fun _ hp => ⟨hp.1, mem_univ _⟩
  exact (WithLp.prod_continuous_toLp 2 V Z).comp_continuousOn
      (((hf.comp hL.continuousOn hLD).sub
        (continuous_fst.comp continuous_snd).continuousOn).prodMk
        (hg.comp hL.continuousOn hLD))

omit [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] in
private theorem freeBlockInjectiveOn_mixedGraphField {f : V × Z → V} {g : V × Z → Z}
    (hi : ∀ x ∈ nonnegOrthant ι, Function.Injective (fun z => (f (x, z), g (x, z)))) :
    IsFreeBlockInjectiveOn (mixedGraphField f g) (positivePairs ι) := by
  intro p hp z w he
  apply hi p.1 (interior_subset hp.1)
  have hh : (f (p.1, z) - p.2, g (p.1, z)) = (f (p.1, w) - p.2, g (p.1, w)) :=
    (WithLp.toLp_injective 2) he
  have h₁ : f (p.1, z) = f (p.1, w) := sub_left_inj.mp (congrArg Prod.fst hh)
  have h₂ : g (p.1, z) = g (p.1, w) := congrArg Prod.snd hh
  exact Prod.ext h₁ h₂

/-- Corollary 11.4.19(a) of [facchinei2003finite], with openness
explicit. Compactness over the relevant field targets follows from
monotonicity and openness, so pointwise norm coercivity is dispensable. -/
theorem corollary_11_4_19_a_of_isOpenMap {f : V × Z → V} {g : V × Z → Z}
    (hf : ContinuousOn f (nonnegOrthant ι ×ˢ univ))
    (hg : ContinuousOn g (nonnegOrthant ι ×ˢ univ))
    (hm : ∀ p q : V × Z, p.1 ∈ nonnegOrthant ι → q.1 ∈ nonnegOrthant ι →
      0 ≤ ⟪p.1 - q.1, f p - f q⟫ + ⟪p.2 - q.2, g p - g q⟫)
    (hi : ∀ x ∈ nonnegOrthant ι, Function.Injective (fun z => (f (x, z), g (x, z))))
    (ho : IsOpenMap (Set.domRestrict P (interiorMap (mixedGraphField f g)))) :
    let H := mixedGraphField f g
    (∃ e : ↥P ≃ₜ ↥(positiveTarget H), ∀ p : ↥P, (e p).1 = interiorMap H p.1) ∧
      relativeTarget H ⊆ interiorMap H '' D ∧
      Convex ℝ (positiveFieldRange H) ∧
      ((∃ x : V, ∃ z : Z, (∀ i, 0 < x i) ∧ (∀ i, 0 < f (x, z) i) ∧ g (x, z) = 0) →
        ∀ a ∈ nonnegOrthant ι, ∃ p ∈ D, coordProduct p.1 p.2.1 = a ∧ H p = 0) := by
  let H := mixedGraphField f g
  change (∃ e : ↥P ≃ₜ ↥(positiveTarget H), ∀ p : ↥P, (e p).1 = interiorMap H p.1) ∧
    relativeTarget H ⊆ interiorMap H '' D ∧ Convex ℝ (positiveFieldRange H) ∧ _
  have hH := continuousOn_mixedGraphField hf hg
  have hmo : IsCoMonotoneOn H (nonnegPairs ι) := proposition_11_4_18_a hm
  have hi' := freeBlockInjectiveOn_mixedGraphField hi
  have hoH : IsOpenMap (Set.domRestrict P H) := isOpenMap_snd.comp ho
  have hc := isFreeBlockCoerciveOver_mixedGraph hm hoH
  have hc' : IsFreeBlockCoerciveOver H (positiveFieldRange H) :=
    fun K hK hKS => hc K hK (hKS.trans (subset_convexHull ℝ _))
  have hequi := hmo.isEquiMonotoneOn
  obtain ⟨hh, hr, hz⟩ := theorem_11_4_16_of_isProperOver hH (hequi.injOn_interiorMap hi') ho
    (hequi.isProperOver_of_isFreeBlockCoerciveOver hc' hH hoH)
  refine ⟨hh, hr, hmo.convex_positiveFieldRange_of_isFreeBlockCoerciveOver hc hH ho, ?_⟩
  rintro ⟨x, z, hx, hf, hg⟩
  apply hz
  exact ⟨(x, f (x, z), z), mem_interior_domain_iff.mpr ⟨hx, hf⟩,
    by simp [mixedGraphField, hg]⟩

/-- **Corollary 11.4.19(a)** of [facchinei2003finite]. The monotone mixed
graph has a homeomorphic positive restriction, a convex positive field
range, and the relative existence property. The coercivity needed in the
proof follows from monotonicity and openness. -/
theorem corollary_11_4_19_a
    (d : BrouwerDegree (EuclideanSpace ℝ I))
    (d₂ : BrouwerDegree (EuclideanSpace ℝ (I ⊕ I))) {f : V × Z → V} {g : V × Z → Z}
    (hf : ContinuousOn f (nonnegOrthant ι ×ˢ univ))
    (hg : ContinuousOn g (nonnegOrthant ι ×ˢ univ))
    (hm : ∀ p q : V × Z, p.1 ∈ nonnegOrthant ι → q.1 ∈ nonnegOrthant ι →
      0 ≤ ⟪p.1 - q.1, f p - f q⟫ + ⟪p.2 - q.2, g p - g q⟫)
    (hi : ∀ x ∈ nonnegOrthant ι, Function.Injective (fun z => (f (x, z), g (x, z)))) :
    let H := mixedGraphField f g
    (∃ e : ↥P ≃ₜ ↥(positiveTarget H), ∀ p : ↥P, (e p).1 = interiorMap H p.1) ∧
      relativeTarget H ⊆ interiorMap H '' D ∧
      Convex ℝ (positiveFieldRange H) ∧
      ((∃ x : V, ∃ z : Z, (∀ i, 0 < x i) ∧ (∀ i, 0 < f (x, z) i) ∧ g (x, z) = 0) →
        ∀ a ∈ nonnegOrthant ι, ∃ p ∈ D, coordProduct p.1 p.2.1 = a ∧ H p = 0) := by
  have hW : finrank ℝ W = Fintype.card ι + finrank ℝ Z := by
    rw [WithLp.finrank_prod, finrank_euclideanSpace]
  have hmo := (proposition_11_4_18_a hm).isEquiMonotoneOn
  exact corollary_11_4_19_a_of_isOpenMap hf hg hm hi
    (hmo.isOpenMap_interiorMap_of_product_degree d d₂ hW
      (continuousOn_mixedGraphField hf hg) (freeBlockInjectiveOn_mixedGraphField hi))

end FacchineiPang.Chapter11
