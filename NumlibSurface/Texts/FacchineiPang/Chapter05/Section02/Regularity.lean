/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LocalHomeomorphism
import Numlib.Analysis.Variational.Equation.StrongStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section02.RootBounds

/-!
# Strong stability, regularity, and local inverse charts

The radius estimate in **Definition 5.2.7** of [facchinei2003finite] uses
the closed ball to include the unperturbed solution at zero right-hand side.
-/

open Filter Metric Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Definition 5.2.6** of [facchinei2003finite], strong stability of a zero. -/
abbrev definition_5_2_6 (D : Set E) (H : E → E) (a : E) : Prop :=
  IsEquationStronglyStableZero D H a

/-- **Definition 5.2.7(a)** of [facchinei2003finite], regularity of a zero. -/
abbrev definition_5_2_7_regular (D : Set E) (H : E → E) (a : E) : Prop :=
  IsEquationRegularZero D H a

/-- **Definition 5.2.7(b)** of [facchinei2003finite], strong regularity of a zero. -/
abbrev definition_5_2_7_stronglyRegular (D : Set E) (H : E → E) (a : E) : Prop :=
  IsEquationStronglyRegularZero D H a

/-- **Theorem 5.2.8(a)** of [facchinei2003finite]. A zero is strongly stable
if and only if it is strongly regular. -/
theorem theorem_5_2_8_a {D : Set E} {H : E → E} {a : E} (hH : ContinuousOn H D) :
    definition_5_2_6 D H a ↔ definition_5_2_7_stronglyRegular D H a :=
  ⟨fun h ↦ h.isEquationStronglyRegularZero hH, fun h ↦ h.isEquationStronglyStableZero hH⟩

/-- **Theorem 5.2.8(b)** of [facchinei2003finite] for a Lipschitz inverse chart
whose image is a neighborhood of the base zero. -/
theorem theorem_5_2_8_b_of_image_mem_nhds
    {D V : Set E} {H : E → E} {a : E} {L : ℝ≥0}
    (hH : ContinuousOn H D) (ha : H a = 0) (hVD : V ⊆ D) (hV : IsOpen V) (haV : a ∈ V)
    (hInv : AntilipschitzWith L (fun x : V ↦ H x)) (hImage : H '' V ∈ 𝓝 (0 : E)) :
    definition_5_2_6 D H a := by
  have hb (x : E) (hx : x ∈ V) (y : E) (hy : y ∈ V) :
      ‖x - y‖ ≤ ((L : ℝ) + 1) * ‖H x - H y‖ := by
    have hp : dist x y ≤ (L : ℝ) * dist (H x) (H y) := hInv.le_mul_dist ⟨x, hx⟩ ⟨y, hy⟩
    rw [dist_eq_norm, dist_eq_norm] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  exact (theorem_5_2_8_a hH).2
    (IsEquationStronglyRegularZero.of_local_inverse hH ha hVD hV haV hImage (by positivity) hb)

/-- **Theorem 5.2.8(c)** of [facchinei2003finite]. A strongly stable zero of a
locally Lipschitz map has a locally Lipschitz inverse. -/
theorem theorem_5_2_8_c {D : Set E} {H : E → E} {a : E} (hH : ContinuousOn H D)
    (hLip : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 a, LipschitzOnWith K H U)
    (h : definition_5_2_6 D H a) : IsLocallyLipschitzHomeomorphAtOn D H a :=
  ((theorem_5_2_8_a hH).1 h).isLocallyLipschitzHomeomorphAtOn hH hLip

/-- **Proposition 5.2.9** of [facchinei2003finite]. At a strictly Fréchet
differentiable zero the three stability conditions, nonsingularity of the
derivative, and a locally Lipschitz inverse are equivalent. -/
theorem proposition_5_2_9 {D : Set E} {H : E → E} {a : E} {A : E →L[ℝ] E}
    (hD : IsOpen D) (haD : a ∈ D) (hH : ContinuousOn H D) (ha : H a = 0)
    (hA : HasStrictFDerivAt H A a) :
    (definition_5_2_6 D H a ↔ definition_5_2_3_stable D H a) ∧
    (definition_5_2_3_stable D H a ↔ definition_5_2_7_regular D H a) ∧
    (definition_5_2_7_regular D H a ↔ IsUnit A) ∧
    (IsUnit A ↔ IsLocallyLipschitzHomeomorphAtOn D H a) := by
  have hChart : IsUnit A ↔ IsLocallyLipschitzHomeomorphAtOn D H a := by
    rw [hA.isLocallyLipschitzHomeomorphAtOn_iff hD haD, ContinuousLinearMap.isUnit_iff_bijective]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, A.toLinearMap.injective_iff_surjective.mp h⟩⟩
  have hAB (h : definition_5_2_6 D H a) : definition_5_2_3_stable D H a :=
    h.isEquationStableZero hH
  have hBC (h : definition_5_2_3_stable D H a) : definition_5_2_7_regular D H a :=
    h.isEquationRegularZero hH
  have hCD (h : definition_5_2_7_regular D H a) : IsUnit A := by
    have hB := hA.hasStrongBouligandDerivativeAt.1
    have hb : ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤ c * ‖H x - H a‖ := by
      simpa only [ha, sub_zero] using h.eventually_error_bound hH
    obtain ⟨c, _, hc⟩ := hB.eventually_norm_sub_le_mul_norm_sub_iff.mp hb
    have hker (x : E) (hx : A x = 0) : x = 0 := by
      simpa only [hx, norm_zero, mul_zero, norm_le_zero_iff] using hc x
    have hinj : Function.Injective A := fun x y hxy ↦
      sub_eq_zero.mp (hker (x - y) (by rw [map_sub, hxy, sub_self]))
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨hinj, A.toLinearMap.injective_iff_surjective.mp hinj⟩
  have hDA (h : IsUnit A) : definition_5_2_6 D H a := by
    let eA := (LinearEquiv.ofInjectiveEndo A.toLinearMap
      (ContinuousLinearMap.isUnit_iff_bijective.mp h).1).toContinuousLinearEquiv
    have hAe : HasStrictFDerivAt H (eA : E →L[ℝ] E) a := hA
    let e := hAe.toOpenPartialHomeomorph H
    have hea : a ∈ e.source := hAe.mem_toOpenPartialHomeomorph_source
    have heq : (e : E → E) = H := hAe.toOpenPartialHomeomorph_coe
    obtain ⟨V, hVD, hV, haV, _, L, _, hInv⟩ := hChart.mp h
    let W := V ∩ e.source
    have hW : IsOpen W := hV.inter e.open_source
    have haW : a ∈ W := ⟨haV, hea⟩
    have hImg : IsOpen (H '' W) := by
      rw [← heq]
      exact e.isOpen_image_of_subset_source hW inter_subset_right
    have hWImg : H '' W ∈ 𝓝 (0 : E) :=
      hImg.mem_nhds ⟨a, haW, ha⟩
    have hInv' : AntilipschitzWith L (fun x : W ↦ H x) := by
      refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
      exact hInv.le_mul_dist ⟨x, x.property.1⟩ ⟨y, y.property.1⟩
    exact theorem_5_2_8_b_of_image_mem_nhds hH ha (inter_subset_left.trans hVD)
      hW haW hInv' hWImg
  exact ⟨⟨hAB, fun hb ↦ hDA (hCD (hBC hb))⟩,
    ⟨hBC, fun hc ↦ hAB (hDA (hCD hc))⟩,
    ⟨hCD, fun hd ↦ hBC (hAB (hDA hd))⟩, hChart⟩

end FacchineiPang.Chapter05
