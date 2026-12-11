/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.ModelCharts
import NumlibSurface.Texts.FacchineiPang.Chapter07.Section02.Model

/-!
# Nonsingularity of Newton approximations

Theorem 7.2.13 of [facchinei2003finite] treats ordinary and translated
perturbations of base models. The ordinary case first yields the uniform
direction and residual balls on the prescribed sets, and gives open charts
when the base sets are open. The translated case constructs open charts from
the prescribed sets of its single base model.
-/

open Set Filter Metric Topology
open scoped NNReal

namespace FacchineiPang.Chapter07

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem tendsto_radial_modulus {a : E} {Δ : ℝ → ℝ≥0}
    (hΔ : ContinuousAt Δ 0) (h0 : Δ 0 = 0) :
    Tendsto (fun x : E ↦ Δ ‖x - a‖) (𝓝 a) (𝓝 0) := by
  have hnorm : ContinuousAt (fun x : E ↦ ‖x - a‖) a :=
    (continuous_id.sub continuous_const).norm.continuousAt
  rw [← h0]
  exact hΔ.tendsto.comp (by simpa only [sub_self, norm_zero] using hnorm.tendsto)

/-- **Theorem 7.2.13(a)** of [facchinei2003finite], in inverse-estimate form.
The original direction sets and the perturbed images contain uniform inner
balls, and the inverse Lipschitz modulus is at most $2L$. The majorant is
extended continuously by zero at the origin. -/
theorem theorem_7_2_13_a_metric {G : E → E} {A : E → Set (E → E)} {a : E}
    (hA : definition_7_2_2 G A a) {r s : ℝ} {L : ℝ≥0}
    (hr : 0 < r) (hs : 0 < s) (hL : 0 < L)
    {Δ : ℝ → ℝ≥0} (hΔ : ContinuousAt Δ 0) (hΔ0 : Δ 0 = 0)
    (hpert : ∀ᶠ x in 𝓝 a, ∀ M ∈ A x, ∃ M₀ ∈ A a, ∃ U : Set E, ∃ V : Set E,
      Newton.ModelInverseOn M₀ U V r s L ∧
        LipschitzOnWith (Δ ‖x - a‖) (fun d ↦ M d - M₀ d) U) :
    ∃ t > 0, ∀ᶠ x in 𝓝 a, ∀ M ∈ A x, ∃ U V : Set E,
      Newton.ModelInverseOn M U V r t (L + L) :=
  Newton.eventually_modelInverseOn_of_ordinary_perturbation hA.2 hr hs hL
    (tendsto_radial_modulus hΔ hΔ0) hpert

/-- **Theorem 7.2.13(a)** of [facchinei2003finite], with open base charts. The
open base sets give open perturbed charts with a uniform inverse modulus.
The preceding inverse-estimate form permits the arbitrary base sets in (A). -/
theorem theorem_7_2_13_a {G : E → E} {A : E → Set (E → E)} {a : E}
    (hA : definition_7_2_2 G A a) {r s : ℝ} {L : ℝ≥0}
    (hr : 0 < r) (hs : 0 < s) (hL : 0 < L)
    {Δ : ℝ → ℝ≥0} (hΔ : ContinuousAt Δ 0) (hΔ0 : Δ 0 = 0)
    (hpert : ∀ᶠ x in 𝓝 a, ∀ M ∈ A x, ∃ M₀ ∈ A a, ∃ U : Set E, ∃ V : Set E,
      IsOpen U ∧ IsOpen V ∧ Newton.ModelInverseOn M₀ U V r s L ∧
        LipschitzOnWith (Δ ‖x - a‖) (fun d ↦ M d - M₀ d) U) :
    ∃ ρ, definition_7_2_2_nonsingular G A a ρ (L + L) := by
  obtain ⟨ρ, hρ, hreg⟩ := Newton.nonsingularAt_of_open_ordinary_perturbation hA.2 hr hs hL
    (tendsto_radial_modulus hΔ hΔ0) hpert
  exact ⟨ρ, hA, hρ, add_pos hL hL, hreg⟩

/-- **Theorem 7.2.13(a)** of [facchinei2003finite] with the printed base sets.
The ambient open-image property supplies the open residual charts. -/
theorem theorem_7_2_13_a_of_open_image {G : E → E} {A : E → Set (E → E)} {a : E}
    (hopen : ∀ (M : E → E) (W : Set E), IsOpen W → ContinuousOn M W →
      InjOn M W → IsOpen (M '' W))
    (hA : definition_7_2_2 G A a) {r s : ℝ} {L : ℝ≥0}
    (hr : 0 < r) (hs : 0 < s) (hL : 0 < L)
    {Δ : ℝ → ℝ≥0} (hΔ : ContinuousAt Δ 0) (hΔ0 : Δ 0 = 0)
    (hpert : ∀ᶠ x in 𝓝 a, ∀ M ∈ A x, ∃ M₀ ∈ A a, ∃ U : Set E, ∃ V : Set E,
      Newton.ModelInverseOn M₀ U V r s L ∧
        LipschitzOnWith (Δ ‖x - a‖) (fun d ↦ M d - M₀ d) U) :
    ∃ ρ, definition_7_2_2_nonsingular G A a ρ (L + L) := by
  obtain ⟨ρ, hρ, hreg⟩ := Newton.nonsingularAt_of_ordinary_perturbation_of_open_image
    hopen hA.2 hr hs hL (tendsto_radial_modulus hΔ hΔ0) hpert
  exact ⟨ρ, hA, hρ, add_pos hL hL, hreg⟩

/-- **Theorem 7.2.13(b)** of [facchinei2003finite]. A single-valued approximation
is nonsingular if the perturbation is small after translating the direction
by $a-x$. The base sets need only contain the stated balls. -/
theorem theorem_7_2_13_b {G : E → E} {A : E → Set (E → E)} {a : E}
    (hA : definition_7_2_2 G A a) {r s : ℝ} {L : ℝ≥0}
    (hr : 0 < r) (hs : 0 < s) (hL : 0 < L)
    {S : E → E → E} (hS : ∀ᶠ x in 𝓝 a, A x = {S x})
    {U V : Set E} (hbase : Newton.ModelInverseOn (S a) U V r s L)
    {Δ : ℝ → ℝ≥0} (hΔ : ContinuousAt Δ 0) (hΔ0 : Δ 0 = 0)
    (hpert : ∀ᶠ x in 𝓝 a,
      LipschitzOnWith (Δ ‖x - a‖) (fun d ↦ S x (a - x + d) - S a d) U) :
    ∃ ρ, definition_7_2_2_nonsingular G A a ρ (L + L) := by
  obtain ⟨W, hW, _, hLip⟩ := hA.1
  have hG := hLip.continuousOn.continuousAt hW
  have hSa : S a ∈ A a := by rw [hS.self_of_nhds]; exact mem_singleton _
  have hpert' : ∀ᶠ x in 𝓝 a, ∀ M ∈ A x,
      LipschitzOnWith (Δ ‖x - a‖) (fun d ↦ M (a - x + d) - S a d) U := by
    filter_upwards [hS, hpert] with x hAx hpx
    intro M hM
    rw [hAx, mem_singleton_iff] at hM
    simpa only [hM] using hpx
  obtain ⟨ρ, hρ, hreg⟩ := Newton.nonsingularAt_of_translated_perturbation
    hA.2 hG hr hs hL hSa hbase (tendsto_radial_modulus hΔ hΔ0) hpert'
  exact ⟨ρ, hA, hρ, add_pos hL hL, hreg⟩

end FacchineiPang.Chapter07
