/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.FacchineiPang.Chapter11.Section04.CoMonotoneForms
import NumlibSurface.FacchineiPang.Chapter11.Section04.CoMonotoneRange
import NumlibSurface.FacchineiPang.Chapter11.Section04.MonotoneExistence

/-!
# Relative existence for vertical complementarity
-/

open Set Bornology Complementarity Complementarity.InteriorPoint
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter11

variable {ι Z : Type*} [Fintype ι]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × Z
local notation "W" => WithLp 2 (V × V)
local notation "D" => domain ι Z
local notation "P" => interior (domain ι Z)
private noncomputable def verticalField (F G : Z → V) (p : E) : W :=
  WithLp.toLp 2 (p.1 - F p.2.2, p.2.1 - G p.2.2)

/-- Corollary 11.4.19(b) of [facchinei2003finite], with a consistent free
space for the domain of both maps and the openness hypothesis explicit. -/
theorem corollary_11_4_19_b_of_isOpenMap {F G : Z → V}
    (hF : Continuous F) (hG : Continuous G)
    (hm : ∀ z z', 0 ≤ ⟪F z - F z', G z - G z'⟫)
    (hi : Function.Injective (fun z => (F z, G z)))
    (hc : ∀ R : ℝ, IsBounded {z | ‖(WithLp.toLp 2 (F z, G z) : W)‖ ≤ R})
    (ho : IsOpenMap (Set.domRestrict P (interiorMap (verticalField F G)))) :
    let H := verticalField F G
    (∃ e : ↥P ≃ₜ ↥(positiveTarget H), ∀ p : ↥P, (e p).1 = interiorMap H p.1) ∧
      relativeTarget H ⊆ interiorMap H '' D ∧
      Convex ℝ (positiveFieldRange H) ∧
      ((∃ z : Z, (∀ i, 0 < F z i) ∧ (∀ i, 0 < G z i)) → ∀ a ∈ nonnegOrthant ι,
        ∃ z : Z, F z ∈ nonnegOrthant ι ∧ G z ∈ nonnegOrthant ι ∧ coordProduct (F z) (G z) = a) := by
  let H := verticalField F G
  change (∃ e : ↥P ≃ₜ ↥(positiveTarget H), ∀ p : ↥P, (e p).1 = interiorMap H p.1) ∧
    relativeTarget H ⊆ interiorMap H '' D ∧ Convex ℝ (positiveFieldRange H) ∧ _
  have hH : ContinuousOn H D := by
    apply Continuous.continuousOn
    exact (WithLp.prod_continuous_toLp 2 _ _).comp
      ((continuous_fst.sub (hF.comp (continuous_snd.comp continuous_snd))).prodMk
        ((continuous_fst.comp continuous_snd).sub (hG.comp (continuous_snd.comp continuous_snd))))
  have hm' : IsCoMonotoneOn H (nonnegPairs ι) :=
    (proposition_11_4_18_b hm).mono (subset_univ _)
  have hi' : IsFreeBlockInjectiveOn H (positivePairs ι) := by
    intro p _ z w h
    apply hi
    have hv : (p.1 - F z, p.2 - G z) = (p.1 - F w, p.2 - G w) :=
      (WithLp.toLp_injective 2) h
    exact Prod.ext (sub_right_inj.mp (congrArg Prod.fst hv))
      (sub_right_inj.mp (congrArg Prod.snd hv))
  have hc' : IsFreeBlockCoerciveOn H (nonnegPairs ι) := by
    intro R
    obtain ⟨B, hB⟩ := (hc (R + R + R)).exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨max R B, fun p hp => ?_⟩
    have hx : ‖p.1‖ ≤ R := (le_max_left _ _).trans hp.2.1
    have hy : ‖p.2.1‖ ≤ R := (le_max_right _ _).trans hp.2.1
    have hpair : ‖(WithLp.toLp 2 (p.1, p.2.1) : W)‖ ≤ R + R := by
      have he : (WithLp.toLp 2 (p.1, p.2.1) : W) =
          WithLp.toLp 2 (p.1, 0) + WithLp.toLp 2 (0, p.2.1) := by
        apply WithLp.ofLp_injective 2
        simp
      rw [he]
      exact (norm_add_le _ _).trans (by simpa using add_le_add hx hy)
    have he : (WithLp.toLp 2 (F p.2.2, G p.2.2) : W) =
        WithLp.toLp 2 (p.1, p.2.1) - H p := by
      apply WithLp.ofLp_injective 2
      simp [H, verticalField]
    have hz : ‖p.2.2‖ ≤ B := hB _ (by
      change ‖(WithLp.toLp 2 (F p.2.2, G p.2.2) : W)‖ ≤ R + R + R
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add hpair hp.2.2))
    exact max_le (hx.trans (le_max_left _ _))
      (max_le (hy.trans (le_max_left _ _)) (hz.trans (le_max_right _ _)))
  obtain ⟨hhome, hreach, hex⟩ :=
    theorem_11_4_16_of_isOpenMap hH hm'.isEquiMonotoneOn hi' hc' ho
  refine ⟨hhome, hreach, proposition_11_4_17_of_isOpenMap hH hm' hc' ho, ?_⟩
  rintro ⟨z, hzf, hzg⟩ a ha
  have hz : 0 ∈ positiveFieldRange H :=
    ⟨(F z, G z, z), mem_interior_domain_iff.mpr ⟨hzf, hzg⟩, by simp [H, verticalField]⟩
  obtain ⟨p, hp, hprod, he⟩ := hex hz a ha
  have hv : (p.1 - F p.2.2, p.2.1 - G p.2.2) = (0, 0) :=
    (WithLp.toLp_injective 2) he
  have hxf : p.1 = F p.2.2 := sub_eq_zero.mp (congrArg Prod.fst hv)
  have hyg : p.2.1 = G p.2.2 := sub_eq_zero.mp (congrArg Prod.snd hv)
  exact ⟨p.2.2, hxf ▸ hp.1, hyg ▸ hp.2.1, hxf ▸ hyg ▸ hprod⟩

end FacchineiPang.Chapter11
