/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.PathConnected
import Numlib.Topology.LocalHomeomorphism.AffineContinuation
import NumlibSurface.Texts.FacchineiPang.Chapter08.Section01.UniformApproximation

/-!
# Section 8.1. Continuation and lifting of paths
-/

open Filter Set Topology
open scoped unitInterval

namespace FacchineiPang.Chapter08

variable {E : Type*} [NormedAddCommGroup E]
variable {G : E → E} {Ω : Set E} {q : ℝ → E}

/-- The continuation property on the domain gives continuation for the
restriction viewed as a function on the domain subtype. -/
theorem definition_8_1_2.hasPathContinuation (h : definition_8_1_2 G Ω q) :
    HasPathContinuation (Ω.domRestrict G) q := by
  intro t ht p hp hpq
  have hc := continuous_subtype_val.comp_continuousOn' hp
  have hm : MapsTo (fun s ↦ (p s : E)) (Ico (0 : ℝ) t) Ω :=
    fun s _ ↦ (p s).property
  obtain ⟨a, ha, hlim, haEq⟩ := h t ht (fun s ↦ (p s : E)) hc hm hpq
  exact ⟨⟨a, ha⟩, tendsto_subtype_rng.mpr hlim, haEq⟩

/-- Continuation gives a lift of the path from any prescribed point over
its initial value. -/
theorem definition_8_1_2.exists_lift (h : definition_8_1_2 G Ω q)
    (hG : IsLocalHomeomorph (Ω.domRestrict G)) (hq : ContinuousOn q (Icc 0 1)) {x : Ω}
    (hx : G x = q 0) :
    ∃ p : ℝ → Ω, ContinuousOn p (Icc 0 1) ∧
      EqOn ((Ω.domRestrict G) ∘ p) q (Icc 0 1) ∧ p 0 = x :=
  let ⟨p, hc, he, hp, _⟩ := hG.exists_lift_of_hasPathContinuation hq h.hasPathContinuation hx
  ⟨p, hc, he, hp⟩

/-- **Proposition 8.1.3(a)** of [facchinei2003finite]. Continuation along
affine segments implies surjectivity from a nonempty domain. -/
theorem proposition_8_1_3_a [NormedSpace ℝ E] (hne : Ω.Nonempty)
    (hG : IsLocalHomeomorph (Ω.domRestrict G))
    (hcont : ∀ y z : E, definition_8_1_2 G Ω (AffineMap.lineMap y z)) :
    G '' Ω = univ := by
  obtain ⟨x, hx⟩ := hne
  refine eq_univ_of_forall fun y ↦ ?_
  obtain ⟨p, _, hpq, _⟩ := (hcont (G x) y).exists_lift hG
    AffineMap.lineMap_continuous.continuousOn (x := ⟨x, hx⟩) (by simp)
  refine ⟨p 1, (p 1).property, ?_⟩
  simpa using hpq (x := (1 : ℝ)) (by simp)

/-- **Proposition 8.1.3(b)** of [facchinei2003finite]. The prescribed bottom
edge extends to a unique lift of the homotopy. The stated boundary condition
forces its two initial endpoints to coincide. -/
theorem proposition_8_1_3_b (hG : IsLocalHomeomorph (Ω.domRestrict G))
    {q : I × I → E} {r : I → Ω} (hq : Continuous q) (hr : Continuous r)
    (hrq : ∀ s, G (r s) = q (s, 0))
    (hcont : ∀ s, definition_8_1_2 G Ω (fun t ↦ q (s, projIcc 0 1 zero_le_one t))) :
    (∃! p : I × I → Ω, Continuous p ∧ (∀ s t, G (p (s, t)) = q (s, t)) ∧
        ∀ s, p (s, 0) = r s) ∧
      ((∀ s t, q (s, 1) = q (0, t) ∧ q (0, t) = q (1, t)) → r 0 = r 1) := by
  have hex := hG.exists_lift_family hq hr hrq (fun s ↦ (hcont s).hasPathContinuation)
  refine ⟨hex, fun hboundary ↦ ?_⟩
  obtain ⟨p, ⟨hp, he, hp₀⟩, _⟩ := hex
  have hsep := T2Space.isSeparatedMap (Ω.domRestrict G)
  have hrow (s : I) : Continuous (fun t : I ↦ p (s, t)) :=
    hp.comp (continuous_const.prodMk continuous_id)
  have hcol : Continuous (fun s : I ↦ p (s, 1)) :=
    hp.comp (continuous_id.prodMk continuous_const)
  have hq₀ (t : I) : q (0, t) = q (0, 0) :=
    ((hboundary 0 t).1).symm.trans (hboundary 0 0).1
  have hq₁ (t : I) : q (1, t) = q (0, 0) := ((hboundary 0 t).2).symm.trans (hq₀ t)
  have hv₀ : p (0, 0) = p (0, 1) :=
    hsep.const_of_comp hG.isLocallyInjective (hrow 0)
      (fun s t ↦ (he 0 s).trans ((hq₀ s).trans (hq₀ t).symm |>.trans (he 0 t).symm)) 0 1
  have hv₁ : p (1, 1) = p (1, 0) :=
    hsep.const_of_comp hG.isLocallyInjective (hrow 1)
      (fun s t ↦ (he 1 s).trans ((hq₁ s).trans (hq₁ t).symm |>.trans (he 1 t).symm)) 1 0
  have htop : p (0, 1) = p (1, 1) :=
    hsep.const_of_comp hG.isLocallyInjective hcol
      (fun s t ↦ (he s 1).trans
        (((hboundary s 0).1).trans (hboundary t 0).1.symm |>.trans (he t 1).symm)) 0 1
  exact (hp₀ 0).symm.trans (hv₀.trans (htop.trans (hv₁.trans (hp₀ 1))))

/-- **Proposition 8.1.3(c)** of [facchinei2003finite]. On a path-connected
domain, a local homeomorphism has continuation for all paths exactly when
it is a global homeomorphism. -/
theorem proposition_8_1_3_c [NormedSpace ℝ E] (hΩ : IsPathConnected Ω)
    (hG : IsLocalHomeomorph (Ω.domRestrict G)) :
    IsHomeomorph (Ω.domRestrict G) ↔
      ∀ q : ℝ → E, ContinuousOn q (Icc 0 1) → definition_8_1_2 G Ω q := by
  constructor
  · intro h q hq
    exact proposition_8_1_3_c_continuation (h.homeomorph _) (fun _ ↦ rfl) hq
  · intro h
    let : PathConnectedSpace Ω := isPathConnected_iff_pathConnectedSpace.mp hΩ
    exact hG.isHomeomorph_of_affine_continuation fun y z ↦
      (h _ AffineMap.lineMap_continuous.continuousOn).hasPathContinuation

/-- **Proposition 8.1.3(d)** of [facchinei2003finite]. On a nonempty convex
domain, continuation for affine segments suffices for a global homeomorphism. -/
theorem proposition_8_1_3_d [NormedSpace ℝ E] (hΩ : Convex ℝ Ω) (hne : Ω.Nonempty)
    (hG : IsLocalHomeomorph (Ω.domRestrict G)) :
    IsHomeomorph (Ω.domRestrict G) ↔
      ∀ y z : E, definition_8_1_2 G Ω (AffineMap.lineMap y z) := by
  constructor
  · intro h y z
    exact proposition_8_1_3_c_continuation (h.homeomorph _) (fun _ ↦ rfl)
      AffineMap.lineMap_continuous.continuousOn
  · intro h
    let : PathConnectedSpace Ω := isPathConnected_iff_pathConnectedSpace.mp (hΩ.isPathConnected hne)
    exact hG.isHomeomorph_of_affine_continuation fun y z ↦ (h y z).hasPathContinuation

end FacchineiPang.Chapter08
