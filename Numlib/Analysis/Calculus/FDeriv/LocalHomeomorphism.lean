/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Numlib.Analysis.Calculus.FDeriv.Bouligand
import Numlib.Topology.LocalHomeomorphism

/-!
# Differential criteria for locally Lipschitz inverses

For a strictly differentiable map, the inverse Lipschitz condition is equivalent
to injectivity of the derivative in equal finite dimensions. For general maps,
the same condition excludes zero from the collection of limits of normalized
secant differences.
-/

open Filter Metric Set
open scoped Topology NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At a strict Fréchet differentiability point in a finite-dimensional real space,
the derivative is injective exactly when the map is a locally Lipschitz homeomorphism
onto its image. -/
theorem HasStrictFDerivAt.isLocallyLipschitzHomeomorphAtOn_iff
    [FiniteDimensional ℝ E] {f : E → E} {L : E →L[ℝ] E} {x : E} {D : Set E}
    (h : HasStrictFDerivAt f L x) (hD : IsOpen D) (hx : x ∈ D) :
    IsLocallyLipschitzHomeomorphAtOn D f x ↔ Function.Injective L := by
  constructor
  · intro hinv
    obtain ⟨_, U, hU, hxU, c, hc, hlow⟩ :=
      (_root_.isLocallyLipschitzHomeomorphAtOn_iff hD hx).mp hinv
    have hker (v : E) (hv : L v = 0) : v = 0 := by
      have hq : Tendsto (fun t : ℝ => rightLineSlope f x t v) (𝓝[>] 0) (𝓝 0) := by
        rw [← hv, ← hasRightLineDerivAt_iff_tendsto]
        exact (h.hasFDerivAt.hasLineDerivAt v).hasDerivWithinAt
      have hray : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
        have hcont : Continuous (fun t : ℝ => x + t • v) := by fun_prop
        simpa only [zero_smul, add_zero] using
          (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hnonpos : c * ‖v‖ ≤ 0 := by
        refine ge_of_tendsto (by simpa only [norm_zero] using hq.norm) ?_
        filter_upwards [hray (hU.mem_nhds hxU), self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)]
          with t htU ht
        have ht₀ : 0 < t := ht
        have hle := hlow (x + t • v) htU x hxU
        rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht₀] at hle
        rw [rightLineSlope, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht₀,
          ← div_eq_inv_mul, le_div_iff₀ ht₀]
        calc
          c * ‖v‖ * t = c * (t * ‖v‖) := by ring
          _ ≤ _ := hle
      have hnorm : ‖v‖ ≤ 0 := by
        by_contra! hnorm
        exact (mul_pos hc hnorm).not_ge hnonpos
      exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
    intro y z hyz
    exact sub_eq_zero.mp (hker (y - z) (by rw [map_sub, hyz, sub_self]))
  · intro hL
    let e := (LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv
    have he : HasStrictFDerivAt f (e : E →L[ℝ] E) x := h
    obtain ⟨U, hxU, hU, happrox⟩ := he.approximates_deriv_on_open_nhds
    have hApp := happrox.mono_set (inter_subset_left : U ∩ D ⊆ U)
    have hsmall := e.subsingleton_or_nnnorm_symm_pos.imp id
      (fun hs => NNReal.half_lt_self (inv_pos.mpr hs).ne')
    exact ⟨U ∩ D, inter_subset_right, hU.inter hD, ⟨hxU, hx⟩, _, _,
      lipschitzOnWith_iff_restrict.mpr hApp.lipschitzWith, hApp.antilipschitzWith hsmall⟩

/-- Limits of normalized secant differences along pairs of distinct points approaching
the base point. This is the set $\Delta f(x)$ of [facchinei2003finite]. -/
def normalizedSecantLimits (f : E → F) (x : E) : Set F :=
  {v | ∃ y z : ℕ → E, Tendsto y atTop (𝓝 x) ∧ Tendsto z atTop (𝓝 x) ∧
    (∀ n, y n ≠ z n) ∧ Tendsto (fun n => ‖y n - z n‖⁻¹ • (f (y n) - f (z n))) atTop (𝓝 v)}

omit [NormedSpace ℝ E] in
/-- Zero is absent from the secant limit set exactly when there is a positive
lower Lipschitz bound on some open neighborhood. -/
theorem zero_notMem_normalizedSecantLimits_iff {f : E → F} {x : E} :
    0 ∉ normalizedSecantLimits f x ↔
      ∃ U, IsOpen U ∧ x ∈ U ∧
        ∃ c : ℝ, 0 < c ∧ ∀ y ∈ U, ∀ z ∈ U, c * ‖y - z‖ ≤ ‖f y - f z‖ := by
  constructor
  · intro h
    by_contra! hn
    let r (n : ℕ) := (n + 1 : ℝ)⁻¹
    have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
    have hr0 : Tendsto r atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      change Tendsto (fun n : ℕ => ((↑(n + 1) : ℝ))⁻¹) atTop (𝓝 0) at h
      simpa only [r, Nat.cast_add, Nat.cast_one] using h
    have hfail (n : ℕ) : ∃ y ∈ ball x (r n), ∃ z ∈ ball x (r n),
        ‖f y - f z‖ < r n * ‖y - z‖ :=
      hn _ isOpen_ball (mem_ball_self (hr n)) _ (hr n)
    choose y hy z hz hlt using hfail
    have hne (n : ℕ) : y n ≠ z n := by
      intro he
      simpa only [he, sub_self, norm_zero, mul_zero, lt_self_iff_false] using hlt n
    have hy0 : Tendsto y atTop (𝓝 x) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(tendsto_order.mp hr0).2 ε hε] with n hn
      exact (mem_ball.mp (hy n)).trans hn
    have hz0 : Tendsto z atTop (𝓝 x) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(tendsto_order.mp hr0).2 ε hε] with n hn
      exact (mem_ball.mp (hz n)).trans hn
    refine h ⟨y, z, hy0, hz0, hne, ?_⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hr0
    have hp : 0 < ‖y n - z n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne n))
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, ← div_eq_inv_mul, div_le_iff₀ hp]
    exact (hlt n).le
  · rintro ⟨U, hU, hxU, c, hc, hlow⟩ ⟨y, z, hy, hz, hne, hlim⟩
    have he : c ≤ (0 : ℝ) := by
      refine ge_of_tendsto (by simpa only [norm_zero] using hlim.norm) ?_
      filter_upwards [hy (hU.mem_nhds hxU), hz (hU.mem_nhds hxU)] with n hyn hzn
      have hp : 0 < ‖y n - z n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne n))
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, ← div_eq_inv_mul, le_div_iff₀ hp]
      exact hlow _ hyn _ hzn
    exact hc.not_ge he

omit [NormedSpace ℝ E] in
/-- For a locally Lipschitz map, a Lipschitz inverse on the image of a neighborhood
exists exactly when zero is absent from its normalized secant limit set. -/
theorem isLocallyLipschitzHomeomorphAtOn_univ_iff_zero_notMem_normalizedSecantLimits
    {f : E → F} {x : E} (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U) :
    IsLocallyLipschitzHomeomorphAtOn univ f x ↔ 0 ∉ normalizedSecantLimits f x := by
  rw [isLocallyLipschitzHomeomorphAtOn_iff isOpen_univ (mem_univ _), and_iff_right hf,
    zero_notMem_normalizedSecantLimits_iff]
  simp only [dist_eq_norm]
