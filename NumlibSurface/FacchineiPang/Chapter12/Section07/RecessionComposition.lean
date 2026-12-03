/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Duality.MonotoneConjugate
import Numlib.Analysis.Convex.Recession.Closedness

/-!
# Recession of a monotone convex composition

The intersection of the two epigraph constraints lives in a product
with the intermediate scalar as an extra coordinate. The assumption on
the outer function excludes any vertical recession direction that would
be lost when this scalar is eliminated.
-/

open Set ConvexAnalysis

namespace FacchineiPang.Chapter12

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private def keepFirstLast : (E × ℝ × ℝ) →ₗ[ℝ] (E × ℝ) :=
  (LinearMap.fst ℝ E (ℝ × ℝ)).prod
    ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ E (ℝ × ℝ)))

private def keepFirstMiddle : (E × ℝ × ℝ) →ₗ[ℝ] (E × ℝ) :=
  (LinearMap.fst ℝ E (ℝ × ℝ)).prod
    ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ E (ℝ × ℝ)))

omit [AddCommGroup E] [Module ℝ E] in
private theorem monotoneComp_of_eq_coe_full {r : ℝ → EReal} {φ : E → EReal}
    (hr : Monotone r) {x : E} {t : ℝ} (hx : φ x = (t : EReal)) :
    monotoneComp r φ x = r t := by
  refine le_antisymm (monotoneComp_le hx.le) ?_
  refine le_iInf fun u => le_iInf fun hu => hr ?_
  rw [hx, EReal.coe_le_coe_iff] at hu
  exact hu

private theorem epi_monotoneComp_eq_projection {r : ℝ → EReal} {φ : E → EReal}
    (hr : Monotone r) (hφ : ∀ x, φ x ≠ ⊥) :
    epi (monotoneComp r φ) = keepFirstLast ''
      (keepFirstMiddle ⁻¹' epi φ ∩ (LinearMap.snd ℝ E (ℝ × ℝ)) ⁻¹' epi r) := by
  ext p
  rcases p with ⟨x, v⟩
  constructor
  · intro hp
    have hp' : monotoneComp r φ x ≤ (v : EReal) := hp
    have htop : φ x ≠ ⊤ := by
      intro h
      rw [monotoneComp_of_eq_top r h] at hp'
      exact EReal.coe_ne_top _ (top_le_iff.mp hp')
    obtain ⟨u, hu⟩ := EReal.exists_coe_of_ne_bot_of_lt_top (hφ x) (lt_top_iff_ne_top.mpr htop)
    rw [monotoneComp_of_eq_coe_full hr hu] at hp'
    exact ⟨(x, u, v), ⟨hu.le, hp'⟩, rfl⟩
  · rintro ⟨⟨y, u, w⟩, ⟨hϕ, hr⟩, he⟩
    change (y, w) = (x, v) at he
    cases he
    exact (monotoneComp_le (show φ x ≤ (u : EReal) from hϕ)).trans hr

private theorem monotone_recessionFn {r : ℝ → EReal} (hr : Monotone r) :
    Monotone (recessionFn r) := by
  intro x y hxy
  by_contra hn
  obtain ⟨v, hv, hxv⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hn)
  have hy : (y, v) ∈ recessionCone (epi r) := by rw [← epi_recessionFn]; exact hv.le
  have hx : (x, v) ∈ recessionCone (epi r) := by
    refine mem_recessionCone.mpr fun ⟨a, b⟩ hab t ht => ?_
    have he := mem_recessionCone.mp hy (a, b) hab t ht
    change r (a + t * x) ≤ ((b + t * v : ℝ) : EReal)
    change r (a + t * y) ≤ ((b + t * v : ℝ) : EReal) at he
    exact (hr (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy ht))).trans he
  rw [← epi_recessionFn] at hx
  exact hxv.not_ge hx

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

set_option maxHeartbeats 1700000 in
-- The lifted epigraph uses three linear coordinate projections and two recession operations.
/-- Proposition 12.7.1 of [facchinei2003finite], with closedness of the
outer function stated explicitly. The formula is valid for any closed
proper nondecreasing outer function with infinite positive recession
slope; a prescribed half-line effective domain is unnecessary. -/
theorem proposition_12_7_1 {r : ℝ → EReal} {φ : V → EReal}
    (hr : ClosedProperConvexFn r) (hrmono : Monotone r) (hRecession : recessionFn r 1 = ⊤)
    (hφ : ClosedProperConvexFn φ)
    (hne : ∃ (x : V) (t : ℝ), φ x = (t : EReal) ∧ r t < ⊤) :
    ClosedProperConvexFn (monotoneComp r φ) ∧
      recessionFn (monotoneComp r φ) = monotoneComp (recessionFn r) (recessionFn φ) := by
  let P : (V × ℝ × ℝ) →ₗ[ℝ] (V × ℝ) := keepFirstLast
  let Q : (V × ℝ × ℝ) →ₗ[ℝ] (V × ℝ) := keepFirstMiddle
  let U : (V × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := LinearMap.snd ℝ V (ℝ × ℝ)
  let T := Q ⁻¹' epi φ ∩ U ⁻¹' epi r
  let g := monotoneComp r φ
  have hepi : epi g = P '' T := epi_monotoneComp_eq_projection hrmono hφ.proper.ne_bot
  obtain ⟨x₀, t₀, hx₀, ht₀⟩ := hne
  obtain ⟨v₀, hv₀⟩ := EReal.exists_coe_of_ne_bot_of_lt_top (hr.proper.ne_bot t₀) ht₀
  have hTne : T.Nonempty := ⟨(x₀, t₀, v₀), ⟨hx₀.le, hv₀.le⟩⟩
  have hφepi := convexFn_iff_convex_epi.mp hφ.convex
  have hrepi := convexFn_iff_convex_epi.mp hr.convex
  have hQcv := hφepi.linear_preimage Q
  have hUcv := hrepi.linear_preimage U
  have hQcl := hφ.isClosed_epi.preimage Q.continuous_of_finiteDimensional
  have hUcl := hr.isClosed_epi.preimage U.continuous_of_finiteDimensional
  have hTcv : Convex ℝ T := hQcv.inter hUcv
  have hTcl : IsClosed T := hQcl.inter hUcl
  have hrec : recessionCone T = Q ⁻¹' recessionCone (epi φ) ∩ U ⁻¹' recessionCone (epi r) := by
    rw [show T = Q ⁻¹' epi φ ∩ U ⁻¹' epi r from rfl, recessionCone_inter hQcv hQcl hUcv hUcl hTne,
      recessionCone_preimage Q hφepi hφ.isClosed_epi (hTne.mono inter_subset_left),
      recessionCone_preimage U hrepi hr.isClosed_epi (hTne.mono inter_subset_right)]
  have hker : recessionCone T ∩ (LinearMap.ker P : Set (V × ℝ × ℝ)) ⊆ {0} := by
    rintro ⟨x, u, v⟩ ⟨hrec', hk⟩
    have he := LinearMap.mem_ker.mp hk
    change (x, v) = (0, 0) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [hrec] at hrec'
    have hleft : ((0 : V), u) ∈ recessionCone (epi φ) := hrec'.1
    have hright : (u, (0 : ℝ)) ∈ recessionCone (epi r) := hrec'.2
    have hu : 0 ≤ u := by
      have htest := mem_recessionCone.mp hleft (x₀, t₀) hx₀.le 1 zero_le_one
      change φ (x₀ + (1 : ℝ) • (0 : V)) ≤ ((t₀ + 1 * u : ℝ) : EReal) at htest
      rw [smul_zero, add_zero, hx₀, EReal.coe_le_coe_iff] at htest
      linarith only [htest]
    have hu' : u ≤ 0 := by
      by_contra hn
      have hpos : 0 < u := lt_of_not_ge hn
      have he := smul_mem_recessionCone (inv_nonneg.mpr hu) hright
      have hh : u⁻¹ • (u, (0 : ℝ)) = ((1 : ℝ), (0 : ℝ)) := by
        apply Prod.ext
        · exact inv_mul_cancel₀ hpos.ne'
        · exact mul_zero _
      rw [hh, ← epi_recessionFn] at he
      have he' : recessionFn r 1 ≤ ((0 : ℝ) : EReal) := he
      rw [hRecession] at he'
      exact EReal.coe_ne_top _ (top_le_iff.mp he')
    rw [le_antisymm hu' hu]
    exact mem_singleton _
  refine ⟨ClosedProperConvexFn.of_isClosed_epi (convexFn_monotoneComp hr.convex hφ.convex)
    (hepi ▸ isClosed_image_of_recessionCone_inter_ker P hTcv hTcl hker) ?_, ?_⟩
  · refine ⟨⟨x₀, ?_⟩, fun x => ?_⟩
    · change monotoneComp r φ x₀ < ⊤
      rwa [monotoneComp_of_eq_coe_full hrmono hx₀]
    · by_cases ht : φ x = ⊤
      · rw [monotoneComp_of_eq_top r ht]
        exact top_ne_bot
      · obtain ⟨t, hxt⟩ :=
          EReal.exists_coe_of_ne_bot_of_lt_top (hφ.proper.ne_bot x) (lt_top_iff_ne_top.mpr ht)
        rw [monotoneComp_of_eq_coe_full hrmono hxt]
        exact hr.proper.ne_bot _
  · have hge : epi (recessionFn (monotoneComp r φ)) =
        epi (monotoneComp (recessionFn r) (recessionFn φ)) := by
      rw [epi_recessionFn, hepi,
        recessionCone_image_of_recessionCone_inter_ker P hTcv hTcl hTne hker,
        epi_monotoneComp_eq_projection (monotone_recessionFn hrmono) (recessionFn_ne_bot hφ.proper),
        epi_recessionFn, epi_recessionFn, hrec]
    exact le_antisymm (le_iff_epi_subset.mpr hge.ge) (le_iff_epi_subset.mpr hge.le)

end Normed

end FacchineiPang.Chapter12
