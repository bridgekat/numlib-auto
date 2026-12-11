/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.KKTExistence
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.OpenMap
import Numlib.Analysis.Normed.Lp.ProdLp
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.CoMonotoneRange
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.KKTCoercivity
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.KKTGraph
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.MonotoneExistence

/-!
# Relative existence for the KKT complementarity formulation
-/

open Module Set Bornology InnerProductSpace
open Complementarity Complementarity.InteriorPoint
open scoped Gradient

namespace FacchineiPang.Chapter11

variable {ι κ X : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

local notation "V" => EuclideanSpace ℝ ι
local notation "U" => EuclideanSpace ℝ κ
local notation "Z" => X × U
local notation "E" => V × V × Z
local notation "W" => WithLp 2 (V × WithLp 2 (X × U))
local notation "D" => domain ι Z
local notation "P" => interior (domain ι Z)
local notation "I" => ι ⊕ (ι ⊕ Fin (finrank ℝ Z))

/-- Lemma 11.4.23 of [facchinei2003finite]. A strictly feasible primal
point gives a strictly positive zero of the implicit KKT field. -/
theorem lemma_11_4_23 {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (b : U) (hF : Continuous F)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hd : ∀ i, ContDiff ℝ 1 (g i))
    (hK : IsBounded (equation_11_4_20 g A b))
    (hne : ∃ x ∈ equation_11_4_20 g A b, ∀ i, g i x < 0) :
    ∃ p : E, p ∈ P ∧ kktField F g A b p = 0 := by
  have he : relaxedKKTFeasible g A b 0 0 = equation_11_4_20 g A b := by
    ext x
    simp only [relaxedKKTFeasible, equation_11_4_20, mem_ofPred_eq, Pi.zero_apply, norm_le_zero_iff]
  obtain ⟨x, hx, hxs⟩ := hne
  exact exists_mem_interior_kktField_eq_zero A b hF hg hd (he.symm ▸ hK) ⟨x, hx.2, hxs⟩

private theorem continuousKKTField {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (b : U) (hF : Continuous F) (hd : ∀ i, ContDiff ℝ 1 (g i)) :
    Continuous (kktField F g A b) := by
  let x (p : E) := p.2.2.1
  let y (p : E) := p.2.2.2
  have hx : Continuous x := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hy : Continuous y := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hcv : Continuous (fun p : E => (WithLp.toLp 2 (fun i => g i (x p)) : V)) :=
    (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp
      (continuous_pi fun i => (hd i).continuous.comp hx)
  have hgrad (i : ι) : Continuous (gradient (g i)) := by
    change Continuous (fun x => (toDual ℝ X).symm (fderiv ℝ (g i) x))
    exact (toDual ℝ X).symm.continuous.comp ((hd i).continuous_fderiv one_ne_zero)
  have hstat : Continuous (fun p : E => lagrangianField F g A p.1 (x p) (y p)) := by
    unfold lagrangianField
    exact ((hF.comp hx).add (continuous_finsetSum _ fun i _ =>
      ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp continuous_fst).smul
        ((hgrad i).comp hx))).add (A.adjoint.continuous_of_finiteDimensional.comp hy)
  unfold kktField
  exact (WithLp.prod_continuous_toLp 2 _ _).comp
    (((continuous_fst.comp continuous_snd).add hcv).prodMk
      ((WithLp.prod_continuous_toLp 2 _ _).comp (hstat.prodMk
        ((A.continuous_of_finiteDimensional.comp hx).add continuous_const))))

/-- Corollary 11.4.24 of [facchinei2003finite]. With openness explicit,
the implicit KKT map is a homeomorphism on its positive domain, attains
the relative target and all complementarity products at zero field value,
and has a convex positive field range. -/
theorem corollary_11_4_24_of_isOpenMap {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (b : U) (hF : Continuous F) (hmon : IsMonotoneOperatorOn F univ)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hd : ∀ i, ContDiff ℝ 1 (g i))
    (hstrict : IsStrictlyMonotoneOn F univ ∨ ∃ i, StrictConvexOn ℝ univ (g i))
    (hA : Function.Injective A.adjoint)
    (hK : IsBounded (equation_11_4_20 g A b))
    (hne : ∃ x ∈ equation_11_4_20 g A b, ∀ i, g i x < 0)
    (ho : IsOpenMap (Set.domRestrict P (interiorMap (kktField F g A b)))) :
    let H := kktField F g A b
    (∃ e : ↥P ≃ₜ ↥(positiveTarget H), ∀ p : ↥P, (e p).1 = interiorMap H p.1) ∧
      relativeTarget H ⊆ interiorMap H '' D ∧
      (∀ a ∈ nonnegOrthant ι, ∃ p ∈ D, coordProduct p.1 p.2.1 = a ∧ H p = 0) ∧
      Convex ℝ (positiveFieldRange H) := by
  dsimp only
  have hH : ContinuousOn (kktField F g A b) D := (continuousKKTField A b hF hd).continuousOn
  have hm := lemma_11_4_20 A b hF hmon hg hd
  have hi := lemma_11_4_21 A b hF hmon hg hd hstrict hA
  have hc := lemma_11_4_22 A b hF hg hd hA hK (by obtain ⟨x, hx, _⟩ := hne; exact ⟨x, hx⟩)
  obtain ⟨hh, hr, hz⟩ := theorem_11_4_16_of_isOpenMap hH hm.isEquiMonotoneOn hi hc ho
  exact ⟨hh, hr, hz (lemma_11_4_23 A b hF hg hd hK hne),
    proposition_11_4_17_of_isOpenMap hH hm hc ho⟩

/-- **Corollary 11.4.24** of [facchinei2003finite]. The implicit KKT map
has a homeomorphic positive restriction and a convex positive field range.
Strict primal feasibility gives a zero at every nonnegative product. -/
theorem corollary_11_4_24
    (d : BrouwerDegree (EuclideanSpace ℝ I))
    (d₂ : BrouwerDegree (EuclideanSpace ℝ (I ⊕ I))) {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (b : U) (hF : Continuous F) (hmon : IsMonotoneOperatorOn F univ)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hd : ∀ i, ContDiff ℝ 1 (g i))
    (hstrict : IsStrictlyMonotoneOn F univ ∨ ∃ i, StrictConvexOn ℝ univ (g i))
    (hA : Function.Injective A.adjoint)
    (hK : IsBounded (equation_11_4_20 g A b))
    (hne : ∃ x ∈ equation_11_4_20 g A b, ∀ i, g i x < 0) :
    let H := kktField F g A b
    (∃ e : ↥P ≃ₜ ↥(positiveTarget H), ∀ p : ↥P, (e p).1 = interiorMap H p.1) ∧
      relativeTarget H ⊆ interiorMap H '' D ∧
      (∀ a ∈ nonnegOrthant ι, ∃ p ∈ D, coordProduct p.1 p.2.1 = a ∧ H p = 0) ∧
      Convex ℝ (positiveFieldRange H) := by
  have hW : finrank ℝ W = Fintype.card ι + finrank ℝ Z := by
    simp only [WithLp.finrank_prod, Module.finrank_prod, finrank_euclideanSpace]
  have hm := (lemma_11_4_20 A b hF hmon hg hd).isEquiMonotoneOn
  exact corollary_11_4_24_of_isOpenMap A b hF hmon hg hd hstrict hA hK hne
    (hm.isOpenMap_interiorMap_of_product_degree d d₂ hW
      (continuousKKTField A b hF hd).continuousOn (lemma_11_4_21 A b hF hmon hg hd hstrict hA))

end FacchineiPang.Chapter11
