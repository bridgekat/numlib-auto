/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand

/-!
# Uniform comparison of directional derivatives near a strict derivative
-/

open Filter Set Topology
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : E → F} {L : E →L[ℝ] F} {a : E}

/-- Strict differentiability makes the linearization remainder arbitrarily
Lipschitz on small neighborhoods. Every Bouligand derivative at a point in
such a neighborhood differs from the strict derivative by the same bound
times the norm of the direction. -/
theorem HasStrictFDerivAt.exists_bouligand_comparison (h : HasStrictFDerivAt f L a)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ a ∈ U ∧ LipschitzOnWith ε (fun x ↦ f x - L x) U ∧
      ∀ x ∈ U, ∀ D : E → F, HasBouligandDerivativeAt f D x →
        ∀ d, ‖D d - L d‖ ≤ (ε : ℝ) * ‖d‖ := by
  let R (x : E) := f x - L x
  have hR : HasStrictFDerivAt R (0 : E →L[ℝ] F) a := by
    change HasStrictFDerivAt (f - (L : E → F)) (0 : E →L[ℝ] F) a
    simpa only [sub_self] using h.sub L.hasStrictFDerivAt
  obtain ⟨W, hW, hRL⟩ := hR.exists_lipschitzOnWith_of_nnnorm_lt ε (by simpa using hε)
  obtain ⟨U, hUW, hU, ha⟩ := mem_nhds_iff.mp hW
  have hRL' := hRL.mono hUW
  refine ⟨U, hU, ha, hRL', fun x hx D hD d ↦ ?_⟩
  have hn := hU.mem_nhds hx
  have hBD : HasBouligandDerivativeAt R (fun d ↦ D d - L d) x := by
    refine ⟨⟨ε, U, hn, hRL'⟩, fun v ↦ ?_⟩
    have hLv : HasRightLineDerivAt (fun x ↦ L x) (L v) x v := by
      change HasDerivWithinAt (fun t : ℝ ↦ L (x + t • v)) (L v) (Ici 0) 0
      simpa only [map_add, map_smul, one_smul, id_eq] using
        (((hasDerivAt_id (0 : ℝ)).smul_const (L v)).const_add (L x)).hasDerivWithinAt
    exact (hD.2 v).sub hLv
  have hnorm := (hBD.lipschitzWith hn hRL').dist_le_mul d 0
  have hz : D 0 = 0 := by simpa using hD.map_nonneg_smul (a := 0) le_rfl (0 : E)
  simpa only [dist_eq_norm, hz, map_zero, sub_zero] using hnorm

/-- When the base points approach the point of strict differentiability and
the directions stay bounded, the directional derivatives approach their
linear approximations uniformly along the sequence. -/
theorem HasStrictFDerivAt.tendsto_bouligand_sub_of_norm_bounded
    (h : HasStrictFDerivAt f L a) {x d : ℕ → E} {D : ℕ → E → F}
    (hx : Tendsto x atTop (𝓝 a)) (hD : ∀ k, HasBouligandDerivativeAt f (D k) (x k))
    {B : ℝ} (hB : ∀ k, ‖d k‖ ≤ B) :
    Tendsto (fun k ↦ D k (d k) - L (d k)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hM : 0 < max 1 B := one_pos.trans_le (le_max_left _ _)
  let δ : ℝ≥0 := ⟨ε / (2 * max 1 B), (div_pos hε (mul_pos two_pos hM)).le⟩
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hM)
  obtain ⟨U, hU, haU, _, hcomp⟩ := h.exists_bouligand_comparison hδ
  have scale : (δ : ℝ) * max 1 B = ε / 2 := by
    change ε / (2 * max 1 B) * max 1 B = ε / 2
    field_simp
  filter_upwards [hx.eventually (hU.mem_nhds haU)] with k hk
  rw [dist_zero_right]
  calc
    ‖D k (d k) - L (d k)‖ ≤ (δ : ℝ) * ‖d k‖ := hcomp (x k) hk _ (hD k) _
    _ ≤ (δ : ℝ) * max 1 B := mul_le_mul_of_nonneg_left
      ((hB k).trans (le_max_right _ _)) δ.2
    _ < ε := scale ▸ half_lt_self hε

/-- Strict differentiability controls varying positive difference quotients
when their base points converge and the directions are bounded. -/
theorem HasStrictFDerivAt.tendsto_rightLineSlope_sub_of_norm_bounded
    (h : HasStrictFDerivAt f L a) {x d : ℕ → E} {t : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 a)) (ht₀ : ∀ k, 0 < t k) (ht : Tendsto t atTop (𝓝 0))
    {B : ℝ} (hB : ∀ k, ‖d k‖ ≤ B) :
    Tendsto (fun k ↦ rightLineSlope f (x k) (t k) (d k) - L (d k)) atTop (𝓝 0) := by
  have htd : Tendsto (fun k ↦ t k • d k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (g := fun k ↦ t k * B) (fun k ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · rw [norm_smul, Real.norm_of_nonneg (ht₀ k).le]
      exact mul_le_mul_of_nonneg_left (hB k) (ht₀ k).le
    · simpa only [zero_mul] using ht.mul_const B
  let v (k : ℕ) := x k + t k • d k
  have hv : Tendsto v atTop (𝓝 a) := by simpa only [add_zero] using hx.add htd
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hM : 0 < max 1 B := one_pos.trans_le (le_max_left _ _)
  let δ : ℝ≥0 := ⟨ε / (2 * max 1 B), (div_pos hε (mul_pos two_pos hM)).le⟩
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hM)
  obtain ⟨U, hU, haU, hL, _⟩ := h.exists_bouligand_comparison hδ
  have scale : (δ : ℝ) * max 1 B = ε / 2 := by
    change ε / (2 * max 1 B) * max 1 B = ε / 2
    field_simp
  filter_upwards [hx.eventually (hU.mem_nhds haU), hv.eventually (hU.mem_nhds haU)] with k hk hkv
  have herr := lipschitzOnWith_iff_norm_sub_le.mp hL hkv hk
  have htpos := ht₀ k
  have hnorm : ‖v k - x k‖ = t k * ‖d k‖ := by
    change ‖(x k + t k • d k) - x k‖ = t k * ‖d k‖
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
  have he : rightLineSlope f (x k) (t k) (d k) - L (d k) =
      (t k)⁻¹ • ((f (v k) - L (v k)) - (f (x k) - L (x k))) := by
    rw [rightLineSlope, ← inv_smul_smul₀ htpos.ne' (L (d k)), ← smul_sub]
    congr 1
    simp only [v, map_add, map_smul]
    abel
  rw [dist_zero_right, he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
  calc
    _ ≤ (t k)⁻¹ * ((δ : ℝ) * (t k * ‖d k‖)) := by
      rw [← hnorm]
      exact mul_le_mul_of_nonneg_left herr (inv_nonneg.mpr htpos.le)
    _ = (δ : ℝ) * ‖d k‖ := by field_simp
    _ ≤ (δ : ℝ) * max 1 B :=
      mul_le_mul_of_nonneg_left ((hB k).trans (le_max_right _ _)) δ.2
    _ < ε := scale ▸ half_lt_self hε
