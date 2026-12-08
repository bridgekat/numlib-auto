import Mathlib.MeasureTheory.Measure.Prod

/-!
# Invariant probabilities on measurable orbits
-/

open Set
open scoped ENNReal

namespace MeasureTheory

/-- Averaging over a right-invariant probability on a group identifies any
invariant probability concentrated on the orbit of one point. -/
theorem invariantProbability_eq_map_of_orbit
    {G E : Type*} [Mul G] [MeasurableSpace G] [MeasurableSpace E]
    (κ : Measure G) [IsProbabilityMeasure κ] (μ : Measure E) [IsProbabilityMeasure μ]
    (act : G → E → E) (x₀ : E)
    (hm : Measurable (Function.uncurry act))
    (hact : ∀ U V x, act (U * V) x = act U (act V x))
    (hR : ∀ V, Measurable (· * V : G → G))
    (hκ : ∀ V, κ.map (· * V) = κ)
    (hμ : ∀ U, μ.map (act U) = μ)
    (hOrbit : ∀ᵐ x ∂μ, x ∈ Set.range (fun U ↦ act U x₀)) :
    μ = κ.map (fun U ↦ act U x₀) := by
  ext s hs
  let g : E → ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := measurable_const.indicator hs
  let L := fun (U : G) (x : E) ↦ g (act U x)
  have hL : Measurable (Function.uncurry L) := hg.comp hm
  let f := fun U ↦ act U x₀
  have hf : Measurable f := hm.comp (measurable_id.prodMk measurable_const)
  have hleft (U : G) : (∫⁻ x, L U x ∂μ) = μ s := by
    have hU : Measurable (act U) := hm.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ x, g (act U x) ∂μ) = μ s
    rw [← lintegral_map hg hU, hμ U, lintegral_indicator_one hs]
  have hright : ∀ᵐ x ∂μ, (∫⁻ U, L U x ∂κ) = (κ.map f) s := by
    filter_upwards [hOrbit] with x hx
    obtain ⟨V, rfl⟩ := hx
    change (∫⁻ U, g (act U (act V x₀)) ∂κ) = (κ.map f) s
    simp_rw [← hact]
    change (∫⁻ U, (g ∘ f) (U * V) ∂κ) = (κ.map f) s
    rw [← lintegral_map (hg.comp hf) (hR V), hκ]
    change (∫⁻ U, g (f U) ∂κ) = (κ.map f) s
    rw [← lintegral_map hg hf]
    exact lintegral_indicator_one hs
  calc
    μ s = ∫⁻ U, ∫⁻ x, L U x ∂μ ∂κ := by simp_rw [hleft]; simp
    _ = ∫⁻ x, ∫⁻ U, L U x ∂κ ∂μ := lintegral_lintegral_swap hL.aemeasurable
    _ = _ := by rw [lintegral_congr_ae hright]; simp [f]

end MeasureTheory
