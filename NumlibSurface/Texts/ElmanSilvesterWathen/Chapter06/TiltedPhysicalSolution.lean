/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.CharacteristicEllipticLayer
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.TiltedCorrectionBoundary
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.TiltedLayerLower

/-!
# Elman, Silvester and Wathen, Chapter 6: Classical solution and interior layer of Example 6.1.3

This module accompanies Chapter 6 of [elman2014finite]. The bounded smooth interior solution has a
representative continuous up to the matching part of the closed square, with the exact benchmark
Dirichlet data.
-/

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 Chapter03 MeasureTheory Metric Set SobolevMultiIndex
open scoped ContDiff ENNReal

local notation "V" => FlowSpace 2
local notation "S" => squareStokesDomain
local notation "B" => squareStokesBoundaryData
local notation "T" => squareStokesTraceFamily
local notation "H" => SobolevEuclidean 2 1 2 S
local notation "μS" => volume.restrict (S : Set V)
local notation "K" => tiltedLayerClosedSquare \ tiltedLayerExceptionalPoints

/-- The bounded smooth interior solution has a representative continuous up to
the matching part of the closed square, with the exact benchmark Dirichlet data. -/
theorem example613TotalField_exists_boundedClassical_boundary {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : H) (v : V → ℝ), poissonBoundaryTrace T univ u = 0 ∧
      (∀ w : H, poissonBoundaryTrace T univ w = 0 →
        convectionDiffusionForm S ε example613WindLp u w =
          ∫ x, example613LiftCorrectionSource ε x * fn w x ∂μS) ∧
      example613TotalField u =ᵐ[μS] v ∧
      ContDiffOn ℝ ∞ v tiltedLayerSquare ∧ ContinuousOn v K ∧ HasExample613DirichletData v ∧
      (∀ x ∈ tiltedLayerSquare, v x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ tiltedLayerSquare, convectionDiffusionOperator ε example_6_1_3.wind v x = 0 := by
  obtain ⟨u, w, h₀, heq, hwd, hwae, hw⟩ := example613TotalField_exists_boundedClassical hε
  obtain ⟨v, hvae, hvd, hvc, hvdata, hL⟩ :=
    example613TotalField_exists_classical_boundary hε u h₀ heq
  have hvw : EqOn v w (S : Set V) :=
    Measure.eqOn_open_of_ae_eq (hvae.symm.trans hwae) (S).isOpen
      hvd.continuousOn hwd.continuousOn
  exact ⟨u, v, h₀, heq, hvae, hvd, hvc, hvdata, fun x hx ↦ (hvw hx).symm ▸ (hw x hx).1, hL⟩

/-- The actual bounded classical solution of Example 6.1.3 obeys the
full pointwise envelope. Away from the left and top outflows, its fixed
defect levels lie in the associated physical square-root-diffusion strip. -/
theorem example613TotalField_exists_localized {ε : ℝ} (hε : 0 < ε) (hes : ε ≤ 1 / 64) :
    ∃ (u : H) (v : V → ℝ), poissonBoundaryTrace T univ u = 0 ∧
      (∀ w : H, poissonBoundaryTrace T univ w = 0 →
        convectionDiffusionForm S ε example613WindLp u w =
          ∫ x, example613LiftCorrectionSource ε x * fn w x ∂μS) ∧
      example613TotalField u =ᵐ[μS] v ∧
      ContDiffOn ℝ ∞ v tiltedLayerSquare ∧ ContinuousOn v K ∧ HasExample613DirichletData v ∧
      (∀ x ∈ tiltedLayerSquare, v x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ tiltedLayerSquare, convectionDiffusionOperator ε example_6_1_3.wind v x = 0) ∧
      (∀ x ∈ tiltedLayerSquare, |v x - example_6_1_3_reduced x| ≤ 2 *
        (Real.exp (16 * (x 1 + 1) - |tiltedLayerCoordinate x| / Real.sqrt ε) +
          tiltedLayerTopBarrier ε x + tiltedLayerLeftBarrier ε x)) ∧
      ∀ {η d : ℝ}, 0 < η → η ≤ 1 → 0 < d → ε ≤ d / (2 * Real.log (8 / η)) →
        ∀ x ∈ tiltedLayerSquare, d ≤ x 0 + 1 → d ≤ 1 - x 1 →
          η ≤ |v x - example_6_1_3_reduced x| →
          infDist x {p | tiltedLayerCoordinate p = 0} <
            (32 + Real.log (8 / η)) / 2 * Real.sqrt ε := by
  obtain ⟨u, v, h₀, heq, hvae, hvd, hvc, hvdata, hvb, hL⟩ :=
    example613TotalField_exists_boundedClassical_boundary hε
  have hv₂ : ContDiffOn ℝ 2 v tiltedLayerSquare := hvd.of_le (by simp)
  have habs (x : V) (hx : x ∈ tiltedLayerSquare) : |v x| ≤ 1 :=
    (abs_of_nonneg (hvb x hx).1).trans_le (hvb x hx).2
  refine ⟨u, v, h₀, heq, hvae, hvd, hvc, hvdata, hvb, hL, ?_, ?_⟩
  · simpa only [one_add_one_eq_two] using
      tiltedInteriorLayer_example_6_1_3 hε hes zero_le_one v habs hv₂ hvc hvdata hL
  · intro η d hη hη₁ hd hs x hx hleft htop hlevel
    have hscale : ε ≤ d / (2 * Real.log (4 * (1 + 1) / η)) := by norm_num at hs ⊢; exact hs
    have hb := tiltedInteriorLayer_level_strip hε hes zero_le_one hη hη₁ hd hscale
      v habs hv₂ hvc hvdata hL hx hleft htop hlevel
    rw [tiltedLayer_dist_jump]
    norm_num at hb
    linarith only [hb]

/-- **Examples 6.1.2 and 6.1.3** of [elman2014finite]. The physical weak
wall-layer solution and the bounded classical tilted-layer solution have
matching square-root widths at positive levels. The tilted upper strip
applies away from both outflows, and its lower strip is in a fixed
downstream band. -/
theorem characteristicLayer_sqrt_diffusion {ε : ℝ} (hε : 0 < ε) (hes : ε ≤ 1 / 1048576) :
    (∃ (gD : Lp ℝ 2 ((B).σ.restrict example612Essential)) (u : H),
      (gD : V → ℝ) =ᵐ[(B).σ.restrict example612Essential] example612Lift ∧
      IsWeakConvectionDiffusionSolution S T example612Essential ε example612WindLp gD 0 0 u ∧
      ∀ᵐ x ∂μS,
        (x 1 + 1 ∈ Icc (15 / 16 : ℝ) (17 / 16) →
          (x 0 + 1 ≤ Real.sqrt ε / 32 ∨ 1 - x 0 ≤ Real.sqrt ε / 32) →
            1 / 16 ≤ 1 - fn u x) ∧
        (1 / 16 ≤ 1 - fn u x → x 0 + 1 < 10 * Real.sqrt ε ∨ 1 - x 0 < 10 * Real.sqrt ε)) ∧
    (∃ (w : H) (v : V → ℝ),
      poissonBoundaryTrace T univ w = 0 ∧
      (∀ φ : H, poissonBoundaryTrace T univ φ = 0 →
        convectionDiffusionForm S ε example613WindLp w φ =
          ∫ x, example613LiftCorrectionSource ε x * fn φ x ∂μS) ∧
      example613TotalField w =ᵐ[μS] v ∧
      ContDiffOn ℝ ∞ v tiltedLayerSquare ∧ ContinuousOn v K ∧ HasExample613DirichletData v ∧
      (∀ x ∈ tiltedLayerSquare, v x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ tiltedLayerSquare, convectionDiffusionOperator ε example_6_1_3.wind v x = 0) ∧
      (∀ x ∈ tiltedLayerSquare, x 1 ∈ Icc (-(17 / 32) : ℝ) (-(15 / 32)) →
        infDist x {p | tiltedLayerCoordinate p = 0} ≤ 4 * Real.sqrt ε →
          Real.exp (-9216) / 8 ≤ |v x - example_6_1_3_reduced x|) ∧
      ∀ {η d : ℝ}, 0 < η → η ≤ 1 → 0 < d → ε ≤ d / (2 * Real.log (8 / η)) →
        ∀ x ∈ tiltedLayerSquare, d ≤ x 0 + 1 → d ≤ 1 - x 1 →
          η ≤ |v x - example_6_1_3_reduced x| →
          infDist x {p | tiltedLayerCoordinate p = 0} <
            (32 + Real.log (8 / η)) / 2 * Real.sqrt ε) := by
  obtain ⟨gD, hgD, u, hu, _⟩ := example612_existsUnique_weak_solution hε
  have h₆₁₂ := example612_weak_characteristicLayer_bounds hε (hes.trans (by norm_num)) hgD hu
  refine ⟨⟨gD, u, hgD, hu, h₆₁₂⟩, ?_⟩
  obtain ⟨w, v, htr, hweak, hae, hD, hc, hdata, hbound, hL, _, hupper⟩ :=
    example613TotalField_exists_localized hε (hes.trans (by norm_num))
  refine ⟨w, v, htr, hweak, hae, hD, hc, hdata, hbound, hL, ?_, hupper⟩
  intro x hx hband hdist
  rw [tiltedLayer_dist_jump] at hdist
  have hr : |tiltedLayerCoordinate x| ≤ 8 * Real.sqrt ε := by linarith only [hdist]
  obtain ⟨hlo, hhi⟩ := tiltedInteriorLayer_lower_strip hε hes v hbound (hD.of_le (by simp))
    hc hdata hL hr hband
  by_cases hs : -1 < tiltedStreamlineCoordinate x
  · rw [example_6_1_3_reduced, ite_eq_left hs,
      abs_of_nonpos (sub_nonpos.mpr (hbound x hx).2), neg_sub]
    exact hhi
  · rw [example_6_1_3_reduced, ite_eq_right hs, sub_zero, abs_of_nonneg (hbound x hx).1]
    exact hlo

end ElmanSilvesterWathen.Chapter06
