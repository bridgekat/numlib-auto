/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand

/-!
# Lower growth of Bouligand derivatives

Inverse Lipschitz estimates pass to the right-directional limit. In a
finite-dimensional domain a directional derivative with trivial zero set
has linear lower growth.
-/

open Filter Metric Set Topology
open scoped NNReal Asymptotics

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {D : E → F} {a : E}

/-- An inverse Lipschitz bound on a neighborhood is preserved by the Bouligand derivative. -/
theorem HasBouligandDerivativeAt.antilipschitzWith {K : ℝ≥0} {U : Set E}
    (h : HasBouligandDerivativeAt f D a) (hU : U ∈ 𝓝 a)
    (hAnti : AntilipschitzWith K (fun x : U ↦ f x)) :
    AntilipschitzWith K D := by
  refine AntilipschitzWith.of_le_mul_dist fun d e ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have ray (u : E) : Tendsto (fun t : ℝ ↦ a + t • u) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    have hc : ContinuousAt (fun t : ℝ ↦ a + t • u) 0 := by fun_prop
    simpa only [zero_smul, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hd := hasRightLineDerivAt_iff_tendsto.mp (h.2 d)
  have he := hasRightLineDerivAt_iff_tendsto.mp (h.2 e)
  refine ge_of_tendsto ((hd.sub he).norm.const_mul (K : ℝ)) ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    (ray d) hU, (ray e) hU] with t ht hd' he'
  have ht' : 0 < t := ht
  have hbound := hAnti.le_mul_dist ⟨a + t • d, hd'⟩ ⟨a + t • e, he'⟩
  change dist (a + t • d) (a + t • e) ≤
    (K : ℝ) * dist (f (a + t • d)) (f (a + t • e)) at hbound
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht'] at hbound
  change ‖d - e‖ ≤ (K : ℝ) * ‖rightLineSlope f a t d - rightLineSlope f a t e‖
  simp only [rightLineSlope, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos ht']
  calc
    ‖d - e‖ = t⁻¹ * (t * ‖d - e‖) := by rw [← mul_assoc, inv_mul_cancel₀ ht'.ne', one_mul]
    _ ≤ t⁻¹ * ((K : ℝ) * ‖f (a + t • d) - f (a + t • e)‖) :=
      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr ht'.le)
    _ = _ := by ring

variable [FiniteDimensional ℝ E]

/-- The Bouligand model has first-order remainder on the full neighborhood filter. -/
theorem HasBouligandDerivativeAt.isLittleO_error (h : HasBouligandDerivativeAt f D a) :
    (fun x ↦ f x - f a - D (x - a)) =o[𝓝 a] (fun x ↦ x - a) := by
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  have hnear := (Metric.tendsto_nhds.mp h.tendsto_normalized_error) ε hε
  rw [eventually_nhdsWithin_iff] at hnear
  filter_upwards [hnear] with x hx
  by_cases hxa : x = a
  · have hD0 : D 0 = 0 := by simpa using h.map_nonneg_smul (a := 0) le_rfl (0 : E)
    simp [hxa, hD0]
  · have hp : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
    have hb := hx hxa
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp,
      ← div_eq_inv_mul] at hb
    exact ((div_lt_iff₀ hp).mp hb).le

/-- A Bouligand derivative with trivial zero set is bounded below by a positive
multiple of the direction norm in finite dimensions. -/
theorem HasBouligandDerivativeAt.exists_lower_growth (h : HasBouligandDerivativeAt f D a)
    (hD : ∀ u, D u = 0 → u = 0) :
    ∃ c > 0, ∀ u, c * ‖u‖ ≤ ‖D u‖ := by
  have hmem (u : E) (hu : u ≠ 0) : ‖u‖⁻¹ • u ∈ sphere (0 : E) 1 := by
    have hp := norm_pos_iff.mpr hu
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp,
      inv_mul_cancel₀ hp.ne']
  rcases (sphere (0 : E) 1).eq_empty_or_nonempty with hs | hs
  · refine ⟨1, one_pos, fun u ↦ ?_⟩
    by_cases hu : u = 0
    · simp [hu]
    · have hh := hmem u hu
      rw [hs] at hh
      exact hh.elim
  obtain ⟨K, U, hU, hLip⟩ := h.1
  have hDc : Continuous D := (h.lipschitzWith hU hLip).continuous
  obtain ⟨d, hd, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hs hDc.norm.continuousOn
  have hd' : d ≠ 0 := by
    intro he
    simp [he] at hd
  have hp : 0 < ‖D d‖ := norm_pos_iff.mpr fun he ↦ hd' (hD d he)
  refine ⟨‖D d‖, hp, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  · have hpos := norm_pos_iff.mpr hu
    have hb : ‖D d‖ ≤ ‖D (‖u‖⁻¹ • u)‖ := hmin (hmem u hu)
    rw [h.map_nonneg_smul (inv_nonneg.mpr hpos.le), norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hpos, ← div_eq_inv_mul] at hb
    exact (le_div_iff₀ hpos).mp hb
