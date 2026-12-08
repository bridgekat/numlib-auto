import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Radially invariant integrands on the unit ball

For a function constant along positive rays, integrating over the
unit ball equals integrating over the sphere times the radial mass.
-/

open MeasureTheory Set Metric

namespace MeasureTheory

/-- A function constant on positive rays has the same ball integral as its
sphere integral multiplied by the radial volume of the unit interval. -/
theorem integral_unitBall_eq_radialMass_mul_toSphere
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {f : E → ℝ}
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = f x) :
    (∫ x in ball (0 : E) 1, f x ∂μ) =
      (1 / (Module.finrank ℝ E : ℝ)) *
        ∫ x : sphere (0 : E) 1, f x.val ∂μ.toSphere := by
  let E₀ := ({0}ᶜ : Set E)
  let e := homeomorphUnitSphereProd E
  let R := Iio (⟨1, mem_Ioi.mpr one_pos⟩ : Ioi (0 : ℝ))
  let ν := Measure.volumeIoiPow (Module.finrank ℝ E - 1)
  have hR : MeasurableSet R := measurableSet_Iio
  have he : e ⁻¹' (univ ×ˢ R) = (Subtype.val : E₀ → E) ⁻¹' ball (0 : E) 1 := by
    ext x
    simp only [mem_preimage, mem_prod, mem_univ, true_and, R, mem_Iio, mem_ball, dist_zero_right]
    change (e x).2.val < 1 ↔ ‖x.val‖ < 1
    rw [show (e x).2.val = ‖x.val‖ from homeomorphUnitSphereProd_apply_snd_coe E x]
  have hem := (μ.measurePreserving_homeomorphUnitSphereProd).restrict_preimage
    (MeasurableSet.univ.prod hR)
  have hr : (ν.restrict R).real univ = 1 / (Module.finrank ℝ E : ℝ) := by
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    change (Measure.volumeIoiPow (Module.finrank ℝ E - 1)
      (Iio (⟨1, mem_Ioi.mpr one_pos⟩ : Ioi (0 : ℝ)))).toReal = _
    have hd : Module.finrank ℝ E - 1 + 1 = Module.finrank ℝ E :=
      Nat.sub_add_cancel (Module.finrank_pos : 0 < Module.finrank ℝ E)
    have hd' : (↑(Module.finrank ℝ E - 1) : ℝ) + 1 = ↑(Module.finrank ℝ E) := by
      exact_mod_cast hd
    rw [Measure.volumeIoiPow_apply_Iio]
    simp [hd']
  have hf₀ (x : E₀) : f x.val = f (e x).1.val := by
    have hx : (e x).2.val • (e x).1.val = x.val := by
      simpa only [e, homeomorphUnitSphereProd_symm_apply_coe] using
        congrArg Subtype.val (e.symm_apply_apply x)
    rw [← hx]
    exact hf (e x).2.val (e x).2.property (e x).1.val
  have hnull : ∀ᵐ x ∂μ.restrict (ball (0 : E) 1), x ∈ E₀ := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp [E₀]
  calc
    _ = ∫ x : E₀, f x.val ∂(μ.restrict (ball (0 : E) 1)).comap Subtype.val := by
      rw [integral_subtype_comap ((measurableSet_singleton (0 : E)).compl)]
      rw [Measure.restrict_eq_self_of_ae_mem hnull]
    _ = ∫ x : E₀, f (e x).1.val ∂(μ.comap Subtype.val).restrict (e ⁻¹' (univ ×ˢ R)) := by
      rw [he, (MeasurableEmbedding.subtype_coe
        (measurableSet_singleton (0 : E)).compl).comap_restrict]
      exact integral_congr_ae (Filter.Eventually.of_forall hf₀)
    _ = ∫ z, f z.1.val ∂(μ.toSphere.prod ν).restrict (univ ×ˢ R) :=
      hem.integral_comp e.measurableEmbedding
        (fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f z.1.val)
    _ = _ := by
      rw [← Measure.prod_restrict, Measure.restrict_univ,
        integral_fun_fst (fun z : sphere (0 : E) 1 ↦ f z.val), hr, smul_eq_mul]

end MeasureTheory
