/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.DirectionRates

/-!
# Residual tests for full Newton steps
-/

open Filter Metric Set Topology

namespace Newton

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : E → F} {u : ℕ → E} {A : ℕ → E →L[ℝ] F} {a : E}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- With a nonzero denominator eventually, a norm ratio tends to zero exactly
when the numerator admits every positive multiple of the denominator as a bound. -/
theorem tendsto_norm_ratio_zero_iff {f : ℕ → F} {g : ℕ → E}
    (hg : ∀ᶠ k in atTop, g k ≠ 0) :
    Tendsto (fun k => ‖f k‖ / ‖g k‖) atTop (𝓝 0) ↔
      ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ‖f k‖ ≤ ε * ‖g k‖ := by
  constructor
  · intro h ε hε
    filter_upwards [h.eventually (gt_mem_nhds hε), hg] with k hk hne
    exact (div_lt_iff₀ (norm_pos_iff.mpr hne)).mp hk |>.le
  · intro h
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h (ε / 2) (half_pos hε), hg] with k hk hne
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact ((div_le_iff₀ (norm_pos_iff.mpr hne)).mpr hk).trans_lt (half_lt_self hε)

/-- A prescribed sequence of Newton model operators characterizes the
superlinear and quadratic rates through its linear solve residuals, when its
operator norms and inverse bounds are uniform and the model has the
corresponding remainder order at the limit. -/
theorem fullStep_residual_rates
    (hu : Tendsto u atTop (𝓝 a)) (hne : ∀ k, u k ≠ a)
    (hdne : ∀ᶠ k in atTop, u (k + 1) ≠ u k) (hG : ContinuousAt G a)
    {C L : ℝ} (hC : 0 < C) (hL : 0 < L)
    (hA : ∀ᶠ k in atTop, ‖A k‖ ≤ C ∧ ∀ v, ‖v‖ ≤ C * ‖A k v‖)
    (hLip : ∀ᶠ k in atTop, ‖G (u k) - G a‖ ≤ L * ‖u k - a‖) :
    let d k := u (k + 1) - u k
    let R k := G (u k) + A k (d k)
    let B k := G (u k) + A k (a - u k) - G a
    (∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ‖B k‖ ≤ ε * ‖u k - a‖) →
    ((G a = 0 ∧ ConvergesSuperlinearly u a) ↔
      Tendsto (fun k => ‖R k‖ / ‖d k‖) atTop (𝓝 0)) ∧
    ((∃ D > (0 : ℝ), ∀ᶠ k in atTop, ‖B k‖ ≤ D * ‖u k - a‖ ^ 2) →
      ((G a = 0 ∧ ConvergesWithOrder u a 2) ↔
        ∃ M > (0 : ℝ), ∀ᶠ k in atTop, ‖R k‖ ≤ M * ‖d k‖ ^ 2)) := by
  dsimp only
  let d k := u (k + 1) - u k
  let R k := G (u k) + A k (d k)
  let B k := G (u k) + A k (a - u k) - G a
  let e k := u k - a
  let u' k := u (k + 1) - a
  intro hB
  have he : ∀ᶠ k in atTop, e k ≠ 0 := Eventually.of_forall fun k => sub_ne_zero.mpr (hne k)
  have hd : ∀ᶠ k in atTop, d k ≠ 0 := hdne.mono fun _ hk => sub_ne_zero.mpr hk
  have hshift : Tendsto (fun k => u (k + 1)) atTop (𝓝 a) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 hu
  have hD : Tendsto (fun k => ‖d k‖) atTop (𝓝 0) := by
    simpa only [d, sub_self, norm_zero] using (hshift.sub hu).norm
  have hE : Tendsto (fun k => ‖e k‖) atTop (𝓝 0) := by
    simpa only [e, sub_self, norm_zero] using (hu.sub (tendsto_const_nhds (x := a))).norm
  have hR k : R k = B k + A k (u' k) + G a := by
    dsimp only [R, B, d, u']
    simp only [map_sub]
    abel
  have hD₁ k : ‖d k‖ ≤ ‖u' k‖ + ‖e k‖ := by
    rw [show d k = u' k - e k by dsimp only [d, u', e]; abel]
    exact norm_sub_le _ _
  have hD₂ k : ‖e k‖ ≤ ‖u' k‖ + ‖d k‖ := by
    rw [show e k = u' k - d k by dsimp only [d, u', e]; abel]
    exact norm_sub_le _ _
  have hSR : ConvergesSuperlinearly u a ↔
      ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ‖u' k‖ ≤ ε * ‖e k‖ :=
    (convergesSuperlinearly_iff_tendsto_ratio hne).trans (tendsto_norm_ratio_zero_iff he)
  have hRR : Tendsto (fun k => ‖R k‖ / ‖d k‖) atTop (𝓝 0) ↔
      ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ‖R k‖ ≤ ε * ‖d k‖ :=
    tendsto_norm_ratio_zero_iff hd
  have hcompare (hs : ConvergesSuperlinearly u a) :
      ∀ᶠ k in atTop, ‖d k‖ ≤ 2 * ‖e k‖ ∧ ‖e k‖ ≤ 2 * ‖d k‖ := by
    filter_upwards [hSR.mp hs (1 / 2) (by norm_num)] with k hk
    constructor
    · linarith [hD₁ k, norm_nonneg (e k)]
    · linarith [hD₂ k]
  have hforwards (hroot : G a = 0) :
      ∀ᶠ k in atTop, ‖R k‖ ≤ ‖B k‖ + C * ‖u' k‖ ∧
        ‖u' k‖ ≤ C * (‖R k‖ + ‖B k‖) := by
    filter_upwards [hA] with k hk
    have hEq : R k = B k + A k (u' k) := by rw [hR, hroot, add_zero]
    constructor
    · rw [hEq]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        (((A k).le_opNorm (u' k)).trans (mul_le_mul_of_nonneg_right hk.1 (norm_nonneg _))))
    · have hEq' : A k (u' k) = R k - B k := by rw [hEq, add_sub_cancel_left]
      exact (hk.2 (u' k)).trans (mul_le_mul_of_nonneg_left
        (hEq'.symm ▸ norm_sub_le (R k) (B k)) hC.le)
  have hsup : (G a = 0 ∧ ConvergesSuperlinearly u a) ↔
      Tendsto (fun k => ‖R k‖ / ‖d k‖) atTop (𝓝 0) := by
    rw [hRR]
    constructor
    · rintro ⟨hroot, hs⟩ ε hε
      let η := ε / (2 * (C + 1))
      have hη : 0 < η := by dsimp only [η]; positivity
      filter_upwards [hforwards hroot, hcompare hs, hSR.mp hs η hη, hB η hη] with k hk hc hb hbk
      calc
        ‖R k‖ ≤ ‖B k‖ + C * ‖u' k‖ := hk.1
        _ ≤ η * ‖e k‖ + C * (η * ‖e k‖) :=
          add_le_add hbk (mul_le_mul_of_nonneg_left hb hC.le)
        _ = ((C + 1) * η) * ‖e k‖ := by ring
        _ ≤ ((C + 1) * η) * (2 * ‖d k‖) :=
          mul_le_mul_of_nonneg_left hc.2 (by positivity)
        _ = ε * ‖d k‖ := by dsimp only [η]; field_simp
    · intro hrel
      have hbound : ∀ᶠ k in atTop, ‖G (u k)‖ ≤ (1 + C) * ‖d k‖ := by
        filter_upwards [hrel 1 one_pos, hA] with k hk hAk
        have hGk : G (u k) = R k - A k (d k) := by dsimp only [R]; abel
        calc
          ‖G (u k)‖ ≤ ‖R k‖ + ‖A k (d k)‖ := hGk.symm ▸ norm_sub_le _ _
          _ ≤ (1 + C) * ‖d k‖ := by
            rw [add_mul]
            exact add_le_add hk (((A k).le_opNorm (d k)).trans
              (mul_le_mul_of_nonneg_right hAk.1 (norm_nonneg _)))
      have hGl : Tendsto (fun k => ‖G (u k)‖) atTop (𝓝 0) :=
        squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound
          (by simpa only [mul_zero] using hD.const_mul (1 + C))
      have hroot : G a = 0 :=
        norm_eq_zero.mp (tendsto_nhds_unique ((hG.tendsto.comp hu).norm) hGl)
      have hDc : ∀ᶠ k in atTop, ‖d k‖ ≤ (2 * C * L) * ‖e k‖ := by
        let η := (1 / (2 * C))
        have hη : 0 < η := by dsimp only [η]; positivity
        have heq : C * η = 1 / 2 := by dsimp only [η]; field_simp
        filter_upwards [hrel η hη, hA, hLip] with k hk hAk hLk
        rw [hroot, sub_zero] at hLk
        have hEq : A k (d k) = R k - G (u k) := by dsimp only [R]; abel
        have hb := (hAk.2 (d k)).trans (mul_le_mul_of_nonneg_left
          (hEq.symm ▸ (norm_sub_le (R k) (G (u k))).trans (add_le_add hk hLk)) hC.le)
        rw [mul_add, ← mul_assoc, heq, ← mul_assoc] at hb
        linarith only [hb]
      refine ⟨hroot, hSR.mpr fun ε hε => ?_⟩
      let Q := 2 * C * L
      let η := ε / (C * (Q + 1))
      have hQ : 0 < Q + 1 := by dsimp only [Q]; positivity
      have hη : 0 < η := div_pos hε (mul_pos hC hQ)
      filter_upwards [hforwards hroot, hDc, hrel η hη, hB η hη] with k hk hdk hrs hbk
      calc
        ‖u' k‖ ≤ C * (‖R k‖ + ‖B k‖) := hk.2
        _ ≤ C * (η * (Q * ‖e k‖) + η * ‖e k‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (hrs.trans (mul_le_mul_of_nonneg_left hdk hη.le)) hbk) hC.le
        _ = ε * ‖e k‖ := by dsimp only [η]; field_simp [hC.ne', hQ.ne']
  refine ⟨hsup, ?_⟩
  rintro ⟨D, hDpos, hquad⟩
  constructor
  · rintro ⟨hroot, _, M, hM, hrate⟩
    have hrate' : ∀ᶠ k in atTop, ‖u' k‖ ≤ M * ‖e k‖ ^ 2 := by
      filter_upwards [hrate] with k hk
      simpa only [u', e, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] using hk
    have hsuper : ConvergesSuperlinearly u a := by
      refine hSR.mpr fun ε hε => ?_
      filter_upwards [hrate', hE.eventually (gt_mem_nhds (div_pos hε hM))] with k hk he'
      have he'' := (lt_div_iff₀ hM).mp he'
      exact hk.trans (by rw [pow_two, ← mul_assoc]
                         nlinarith [mul_nonneg (norm_nonneg (e k)) (sub_nonneg.mpr he''.le)])
    refine ⟨4 * (D + C * M), by positivity, ?_⟩
    filter_upwards [hquad, hforwards hroot, hcompare hsuper, hrate'] with k hk hfk hck hrk
    calc
      ‖R k‖ ≤ ‖B k‖ + C * ‖u' k‖ := hfk.1
      _ ≤ D * ‖e k‖ ^ 2 + C * (M * ‖e k‖ ^ 2) :=
        add_le_add hk (mul_le_mul_of_nonneg_left hrk hC.le)
      _ = (D + C * M) * ‖e k‖ ^ 2 := by ring
      _ ≤ (D + C * M) * (2 * ‖d k‖) ^ 2 := by gcongr; exact hck.2
      _ = _ := by ring
  · rintro ⟨M, hM, hrate⟩
    have hnormRatio : Tendsto (fun k => ‖R k‖ / ‖d k‖) atTop (𝓝 0) := by
      refine hRR.mpr fun ε hε => ?_
      filter_upwards [hrate, hD.eventually (gt_mem_nhds (div_pos hε hM))] with k hk hd'
      have hd'' := (lt_div_iff₀ hM).mp hd'
      exact hk.trans (by rw [pow_two, ← mul_assoc]
                         nlinarith [mul_nonneg (norm_nonneg (d k)) (sub_nonneg.mpr hd''.le)])
    obtain ⟨hroot, hs⟩ := hsup.mpr hnormRatio
    refine ⟨hroot, hu, C * (D + M * 4), by positivity, ?_⟩
    filter_upwards [hquad, hforwards hroot, hcompare hs, hrate] with k hk hfk hck hrk
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    calc
      ‖u' k‖ ≤ C * (‖R k‖ + ‖B k‖) := hfk.2
      _ ≤ C * (M * (2 * ‖e k‖) ^ 2 + D * ‖e k‖ ^ 2) := by
        gcongr
        exact hrk.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hck.1 2) hM.le)
      _ = _ := by ring

end Newton
