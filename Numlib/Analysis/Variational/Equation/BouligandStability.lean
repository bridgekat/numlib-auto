/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand.RootBound
import Numlib.Analysis.Variational.Equation.StabilityDegree
import Numlib.Topology.Degree.IndexApproximation

/-!
# Bouligand models and stability of equation zeros
-/

open Asymptotics BrouwerDegree Bornology Filter Metric Set Topology

namespace HasBouligandDerivativeAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {D : Set E} {H B : E → E} {a : E}

omit [FiniteDimensional ℝ E] in
private theorem translatedModel_hasBouligandDerivativeAt (hB : HasBouligandDerivativeAt H B a) :
    HasBouligandDerivativeAt (fun x => B (x - a)) B a := by
  obtain ⟨K, U, hU, hKU⟩ := hB.1
  have hsub : LipschitzWith 1 (fun x : E => x - a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul, le_rfl]
  have hL := (hB.lipschitzWith hU hKU).comp hsub
  refine ⟨⟨_, univ, univ_mem, hL.lipschitzOnWith⟩, fun v => ?_⟩
  rw [hasRightLineDerivAt_iff_tendsto]
  have hB₀ : B 0 = 0 := by simpa using hB.map_nonneg_smul (a := 0) le_rfl (0 : E)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
  have ht' : 0 < t := ht
  simp only [rightLineSlope, add_sub_cancel_left, sub_self, hB₀, sub_zero,
    hB.map_nonneg_smul ht'.le, inv_smul_smul₀ ht'.ne']

/-- A stable centered homogeneous Bouligand model is surjective and its
preimage of the unit ball is bounded. -/
theorem translatedModel_surjective_and_bounded_of_stable
    (hB : HasBouligandDerivativeAt H B a)
    (hs : IsEquationStableZero univ (fun x => B (x - a)) a) :
    Function.Surjective (fun x => B (x - a)) ∧
      IsBounded ((fun x => B (x - a)) ⁻¹' ball 0 1) := by
  obtain ⟨K, S, hSa, hKS⟩ := hB.1
  let Γ (x : E) := B (x - a)
  have hΓ : Continuous Γ := (hB.lipschitzWith hSa hKS).continuous.comp
    (continuous_id.sub continuous_const)
  have hΓ₀ : Γ a = 0 := hs.1.1.1
  have hreg := hs.isEquationRegularZero hΓ.continuousOn
  obtain ⟨U, hU⟩ := hreg.1.2
  obtain ⟨ε, hε, _, _, hsol, _⟩ := hreg.2 U hU
  constructor
  · intro u
    let t := ε / (2 * (‖u‖ + 1))
    have ht : 0 < t := div_pos hε (by positivity)
    have hsmall : ‖t • u‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      calc
        _ ≤ t * (‖u‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.le
        _ = ε / 2 := by dsimp only [t]; field_simp
        _ < ε := half_lt_self hε
    obtain ⟨x, _, hx⟩ := hsol (t • u) hsmall
    refine ⟨a + t⁻¹ • (x - a), ?_⟩
    change B (a + t⁻¹ • (x - a) - a) = u
    rw [add_sub_cancel_left, hB.map_nonneg_smul (inv_nonneg.mpr ht.le),
      show B (x - a) = t • u from hx, inv_smul_smul₀ ht.ne']
  · have h := hreg.eventually_error_bound hΓ.continuousOn
    have hlocal : ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤ c * ‖Γ x - Γ a‖ := by
      simpa only [hΓ₀, sub_zero] using h
    obtain ⟨c, hc, hglob⟩ :=
      hB.translatedModel_hasBouligandDerivativeAt.eventually_norm_sub_le_mul_norm_sub_iff.mp hlocal
    refine isBounded_iff_forall_norm_le.mpr ⟨c + ‖a‖, fun x hx => ?_⟩
    have hx' : ‖B (x - a)‖ < 1 := mem_ball_zero_iff.mp hx
    calc
      ‖x‖ = ‖x - a + a‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ c + ‖a‖ := add_le_add
        ((hglob (x - a)).trans (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hx'.le hc.le)) le_rfl

omit [FiniteDimensional ℝ E] in
/-- Bounded preimage of the unit ball forces a positively homogeneous
Bouligand derivative to have trivial kernel. -/
theorem kernel_eq_zero_of_bounded_model_preimage
    (hB : HasBouligandDerivativeAt H B a)
    (hb : IsBounded ((fun x => B (x - a)) ⁻¹' ball 0 1)) :
    ∀ v, B v = 0 → v = 0 := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  intro v hv
  by_contra hv'
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv'
  let t := (|C| + ‖a‖ + 1) / ‖v‖
  have ht : 0 < t := div_pos (by positivity) hp
  have hmem : a + t • v ∈ (fun x => B (x - a)) ⁻¹' ball 0 1 := by
    apply mem_ball_zero_iff.mpr
    change ‖B (a + t • v - a)‖ < 1
    simp only [add_sub_cancel_left, hB.map_nonneg_smul ht.le, hv, smul_zero, norm_zero, zero_lt_one]
  have hnorm : ‖t • v‖ ≤ C + ‖a‖ := by
    rw [← add_sub_cancel_left a (t • v)]
    exact (norm_sub_le _ _).trans (add_le_add (hC _ hmem) le_rfl)
  rw [norm_smul, Real.norm_of_nonneg ht.le, show t * ‖v‖ = |C| + ‖a‖ + 1 from
    div_mul_cancel₀ _ hp.ne'] at hnorm
  linarith only [hnorm, le_abs_self C]

/-- Stability gives a residual bound, so the Bouligand derivative has
trivial kernel without any assumption about the index or a companion. -/
theorem kernel_eq_zero_of_stable (hB : HasBouligandDerivativeAt H B a)
    (hH : ContinuousOn H D) (hs : IsEquationStableZero D H a) (v : E) (hv : B v = 0) : v = 0 := by
  have ha : H a = 0 := hs.1.1.1
  have hb := (hs.isEquationRegularZero hH).eventually_error_bound hH
  have hb' : ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤ c * ‖H x - H a‖ := by
    simpa only [ha, sub_zero] using hb
  obtain ⟨c, _, hker⟩ := hB.eventually_norm_sub_le_mul_norm_sub_iff.mp hb'
  simpa only [hv, norm_zero, mul_zero, norm_le_zero_iff] using hker v

/-- At a nonvanishing Bouligand model, stability of the model and of the
original equation is equivalent to the triviality of the directional kernel.
The model also has the equivalent global range and boundedness criterion,
and stability can be tested on a single bounded isolating neighborhood. -/
theorem stability_equivalences (d : BrouwerDegree E)
    (hD : D ∈ 𝓝 a) (hH : ContinuousOn H D) (ha : H a = 0)
    (hB : HasBouligandDerivativeAt H B a)
    (hNV : d.HasNonvanishingAt D (fun x => B (x - a)) a) :
    let Γ := fun x => B (x - a)
    let p := IsEquationStableZero univ Γ a
    let q := Function.Surjective Γ ∧ IsBounded (Γ ⁻¹' ball 0 1)
    let r := ∀ x, Γ x = 0 → x = a
    let s := IsEquationStableZero D H a
    let t := ∃ U, IsEquationRootNeighborhood D H a U ∧ ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ G, EquationPerturbationWithin D H (closure U) ε G →
        (∃ x ∈ U, G x = 0) ∧ ∀ x ∈ U, G x = 0 → ‖x - a‖ ≤ c * ‖H x‖
    (p ↔ q) ∧ (q ↔ r) ∧ (r ↔ s) ∧ (s ↔ t) := by
  let Γ (x : E) := B (x - a)
  have hΓ₀ : Γ a = 0 := by
    dsimp only [Γ]
    rw [sub_self]
    simpa using hB.map_nonneg_smul (a := 0) le_rfl (0 : E)
  obtain ⟨K, W, hW, hKW⟩ := hB.1
  have hΓ : Continuous Γ := (hB.lipschitzWith hW hKW).continuous.comp
    (continuous_id.sub continuous_const)
  have hqr (h : Function.Surjective Γ ∧ IsBounded (Γ ⁻¹' ball 0 1))
      (x : E) (hx : Γ x = 0) : x = a :=
    sub_eq_zero.mp (kernel_eq_zero_of_bounded_model_preimage hB h.2 (x - a) hx)
  have hkernel (h : ∀ x, Γ x = 0 → x = a) (v : E) (hv : B v = 0) : v = 0 := by
    have he := h (a + v) (by simpa only [Γ, add_sub_cancel_left] using hv)
    exact add_left_cancel (he.trans (add_zero a).symm)
  have hrp (h : ∀ x, Γ x = 0 → x = a) : IsEquationStableZero univ Γ a := by
    obtain ⟨c, hc, hb⟩ := hB.exists_lower_growth (hkernel h)
    have hbound : ∃ C > (0 : ℝ), ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤ C * ‖Γ x‖ := by
      refine ⟨c⁻¹, inv_pos.mpr hc, Eventually.of_forall fun x => ?_⟩
      rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
      exact hb (x - a)
    exact isEquationStableZero_of_index_ne_zero univ_mem hΓ.continuousOn hΓ₀ hbound
      (hNV.index_ne_zero hD hΓ.continuousOn hΓ₀ fun x _ => h x)
  have hrs (h : ∀ x, Γ x = 0 → x = a) : IsEquationStableZero D H a := by
    obtain ⟨c, hc, hb⟩ := hB.exists_lower_growth (hkernel h)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hD
    have hcl : closure (ball a (r / 2)) ⊆ D :=
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr))).trans hball
    have hsmall : (fun y => H y - Γ y) =o[𝓝 a] (fun y => y - a) := by
      simpa only [ha, sub_zero] using hB.isLittleO_error
    have hIndex := (d.index_eq_of_firstOrderApproximation isOpen_ball (mem_ball_self (half_pos hr))
      (hH.mono hcl) hΓ.continuousOn hsmall hc
      (Eventually.of_forall fun x => by simpa only [hΓ₀, sub_zero] using hb (x - a))).2.2
    refine isEquationStableZero_of_index_ne_zero (d := d) hD hH ha ?_ ?_
    · simpa only [ha, sub_zero] using
        hB.eventually_norm_sub_le_mul_norm_sub_of_kernel (hkernel h)
    · exact hIndex.symm ▸ (hNV.index_ne_zero hD hΓ.continuousOn hΓ₀ fun x _ => h x)
  dsimp only
  refine ⟨⟨hB.translatedModel_surjective_and_bounded_of_stable, fun h => hrp (hqr h)⟩,
    ⟨hqr, fun h => hB.translatedModel_surjective_and_bounded_of_stable (hrp h)⟩,
    ⟨hrs, ?_⟩, ?_⟩
  · intro hs x hx
    exact sub_eq_zero.mp (hB.kernel_eq_zero_of_stable hH hs (x - a) hx)
  · constructor
    · intro hs
      obtain ⟨U, hU⟩ := hs.1.1.2
      obtain ⟨ε, hε, c, hc, hb⟩ := hs.1.2 U hU
      obtain ⟨δ, hδ, hex⟩ := hs.2 U hU
      refine ⟨U, hU, min ε δ, lt_min hε hδ, c, hc, fun G hG => ⟨?_, ?_⟩⟩
      · exact hex G ⟨hG.1, fun x hx => (hG.2 x hx).trans_le (min_le_right _ _)⟩
      · exact hb G ⟨hG.1, fun x hx => (hG.2 x hx).trans_le (min_le_left _ _)⟩
    · rintro ⟨U, hU, ε, hε, c, hc, hstat⟩
      have h_cont := (hH a (mem_of_mem_nhds hD)).continuousAt hD
      have h_small : ∀ᶠ x in 𝓝 a, ‖H x‖ < ε := h_cont.norm.eventually_lt continuousAt_const
        (by simpa only [ha, norm_zero] using hε)
      have hbound : ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤ c * ‖H x - H a‖ := by
        refine ⟨c, hc, ?_⟩
        filter_upwards [hU.isOpen.mem_nhds hU.mem, h_small] with x hx hx'
        have hshift : EquationPerturbationWithin D H (closure U) ε (fun y => H y - H x) :=
          ⟨hH.sub continuousOn_const, fun y _ => by
            simpa only [sub_sub_cancel_left, norm_neg] using hx'⟩
        simpa only [ha, sub_zero] using (hstat _ hshift).2 x hx (sub_self _)
      obtain ⟨C, _, hker⟩ := hB.eventually_norm_sub_le_mul_norm_sub_iff.mp hbound
      apply hrs
      intro x hx
      apply sub_eq_zero.mp
      simpa only [show B (x - a) = 0 from hx, norm_zero, mul_zero, norm_le_zero_iff]
        using hker (x - a)

end HasBouligandDerivativeAt
