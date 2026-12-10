/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleEfficiency

/-!
# Elman, Silvester and Wathen, Chapter 3: Non-reproduction of Poiseuille flow by Q1–P0

This module accompanies Chapter 3 of [elman2014finite]. The horizontal Poiseuille velocity is
genuinely quadratic in the transverse coordinate on every nondegenerate rectangular cell.
-/

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" T "]" => (volume.restrict (T : Set V))

/-- The horizontal Poiseuille velocity is genuinely quadratic in the
transverse coordinate on every nondegenerate rectangular cell. -/
theorem poiseuilleVelocity_not_ae_q1 (T : PoissonRectangle) (a b c d : ℝ) :
    ¬ (fun x => poiseuilleVelocity x 0) =ᵐ[μ[T.cell]] Chapter06.rectangularQ1 a b c d := by
  intro h
  have he : Set.EqOn (fun x => poiseuilleVelocity x 0)
      (Chapter06.rectangularQ1 a b c d) T.cell := by
    apply Measure.eqOn_open_of_ae_eq h T.cell.isOpen
    · simp only [poiseuilleVelocity, planeVector_zero_coord]
      fun_prop
    · unfold Chapter06.rectangularQ1
      fun_prop
  let r := T.height / 4
  let x (t : ℝ) : V := WithLp.toLp 2 ![T.center 0, T.center 1 + t]
  have hpos : 0 < r := div_pos T.height_pos (by norm_num)
  have hx (t : ℝ) (ht : -r ≤ t ∧ t ≤ r) : x t ∈ (T.cell : Set V) := by
    rw [PoissonRectangle.cell, EuclideanSpace.mem_rect]
    change T.center 0 - T.width / 2 < T.center 0 ∧ T.center 0 < T.center 0 + T.width / 2 ∧
      T.center 1 - T.height / 2 < T.center 1 + t ∧ T.center 1 + t < T.center 1 + T.height / 2
    refine ⟨by linarith [T.width_pos], by linarith [T.width_pos], ?_, ?_⟩
    · linarith [ht.1, show r = T.height / 4 from rfl, T.height_pos]
    · linarith [ht.2, show r = T.height / 4 from rfl, T.height_pos]
  have hpoly (t : ℝ) (ht : -r ≤ t ∧ t ≤ r) :
      1 - (T.center 1 + t) ^ 2 =
        a + b * T.center 0 + c * (T.center 1 + t) + d * T.center 0 * (T.center 1 + t) := by
    have hx₀ : x t 0 = T.center 0 := rfl
    have hx₁ : x t 1 = T.center 1 + t := rfl
    calc
      _ = a + b * T.center 0 + c * (T.center 1 + t) + d * (T.center 0 * (T.center 1 + t)) := by
        simpa only [poiseuilleVelocity, planeVector_zero_coord, Chapter06.rectangularQ1, hx₀, hx₁]
          using he (hx t ht)
      _ = _ := by ring
  have h₁ := hpoly r ⟨by linarith, le_rfl⟩
  have h₂ := hpoly (-r) ⟨le_rfl, by linarith⟩
  have h₀ := hpoly 0 ⟨by linarith, hpos.le⟩
  nlinarith only [h₁, h₂, h₀, sq_pos_of_pos hpos]

/-- No constant pressure on a nondegenerate cell represents the
Poiseuille pressure in any additive gauge. -/
theorem poiseuillePressure_not_ae_constant (T : PoissonRectangle) (g c : ℝ) :
    ¬ (fun x => poiseuillePressure x + g) =ᵐ[μ[T.cell]] (fun _ => c) := by
  intro h
  have he : Set.EqOn (fun x => poiseuillePressure x + g) (fun _ => c) T.cell := by
    apply Measure.eqOn_open_of_ae_eq h T.cell.isOpen
    · unfold poiseuillePressure
      fun_prop
    · exact continuousOn_const
  let r := T.width / 4
  let x (t : ℝ) : V := WithLp.toLp 2 ![T.center 0 + t, T.center 1]
  have hpos : 0 < r := div_pos T.width_pos (by norm_num)
  have hx (t : ℝ) (ht : -r ≤ t ∧ t ≤ r) : x t ∈ (T.cell : Set V) := by
    rw [PoissonRectangle.cell, EuclideanSpace.mem_rect]
    change T.center 0 - T.width / 2 < T.center 0 + t ∧
      T.center 0 + t < T.center 0 + T.width / 2 ∧
      T.center 1 - T.height / 2 < T.center 1 ∧ T.center 1 < T.center 1 + T.height / 2
    refine ⟨?_, ?_, by linarith [T.height_pos], by linarith [T.height_pos]⟩
    · linarith [ht.1, show r = T.width / 4 from rfl, T.width_pos]
    · linarith [ht.2, show r = T.width / 4 from rfl, T.width_pos]
  have h₁ : -2 * (T.center 0 + r) + 2 + g = c := he (hx r ⟨by linarith, le_rfl⟩)
  have h₂ : -2 * (T.center 0 + (-r)) + 2 + g = c := he (hx (-r) ⟨le_rfl, by linarith⟩)
  linarith

/-- **Remark 3.13** of [elman2014finite]. The Poiseuille pressure has
positive gradient seminorm on any rectangular cell, so its approximation
bound has a positive right-hand side for every positive mesh size. Neither
a (Q_1) horizontal velocity nor a (P_0) pressure reproduces this example. -/
theorem remark_3_13 (T : PoissonRectangle) (p : SobolevEuclidean 2 1 2 T.cell) (g : ℝ)
    (hp : fn p =ᵐ[μ[T.cell]] fun x => poiseuillePressure x + g)
    {C h H : ℝ} (hC : 0 < C) (hh : 0 < h) (hH : 0 ≤ H) :
    0 < C * h * (H + gradNorm p) ∧
      (∀ a b c d, ¬ (fun x => poiseuilleVelocity x 0) =ᵐ[μ[T.cell]]
      Chapter06.rectangularQ1 a b c d) ∧
      ∀ k, ¬ (fun x => poiseuillePressure x + g) =ᵐ[μ[T.cell]] (fun _ => k) := by
  let μ := μ[T.cell]
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (Metric.isBounded_closedBall.subset
      (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne
  let : NeZero μ := ⟨fun hz => by
    have h := poissonRectangle_measureReal_cell T
    change μ.real univ = _ at h
    rw [hz] at h
    have hv : 0 = T.width * T.height := by simpa [measureReal_def] using h
    exact (mul_pos T.width_pos T.height_pos).ne' hv.symm⟩
  have hgrad : 0 < gradNorm p := by
    have hnon := gradNorm_nonneg p
    by_contra h
    have hz := le_antisymm (le_of_not_gt h) hnon
    obtain ⟨A, _, hP⟩ := poissonRectangle_poincare_centered
    have h0 := hP T p
    rw [hz, mul_zero] at h0
    have hosc : Chapter06.elementResidualOscillation (weakDeriv p 0) = 0 :=
      le_antisymm h0 (norm_nonneg _)
    obtain ⟨k, hk⟩ := (Chapter06.elementResidualOscillation_eq_zero_iff (weakDeriv p 0)).mp hosc
    exact poiseuillePressure_not_ae_constant T g k (hp.symm.trans hk)
  exact ⟨mul_pos (mul_pos hC hh) (add_pos_of_nonneg_of_pos hH hgrad),
    poiseuilleVelocity_not_ae_q1 T, poiseuillePressure_not_ae_constant T g⟩

end
end ElmanSilvesterWathen.Chapter03
