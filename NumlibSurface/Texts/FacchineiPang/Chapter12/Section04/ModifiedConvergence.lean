/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section04.ModifiedSearch
import Numlib.Topology.MetricSpace.Fejer

/-!
# Section 12.4.2. Convergence with the modified line search
-/

open ConvexAnalysis Filter LineSearch Metric Set
open scoped InnerProductSpace Topology

namespace FacchineiPang.Chapter12

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SetRel E E} {B : E → E}

omit [FiniteDimensional ℝ E] in
private theorem modifiedLimit_zero_of_scaled_trial
    (hT : IsMaximalMonotoneRel (innerₗ E) (addOperatorRel A B))
    {p x : ℕ → E} {c : ℕ → ℝ} {b : E}
    (hc : ∀ k, 0 < c k) (hp : ∀ k, (x k - c k • B (x k), p k) ∈ resolventRel A (c k))
    (hlim : Tendsto p atTop (𝓝 b))
    (hr : Tendsto (fun k ↦ (c k)⁻¹ • (x k - p k)) atTop (𝓝 0))
    (hB : Tendsto (fun k ↦ B (p k) - B (x k)) atTop (𝓝 0)) :
    (b, 0) ∈ addOperatorRel A B := by
  have hgraph (k : ℕ) :
      (p k, (c k)⁻¹ • (x k - p k) + (B (p k) - B (x k))) ∈ addOperatorRel A B := by
    have hz := scaled_displacement_mem_of_resolventRel (hc k) (hp k)
    change (p k, (c k)⁻¹ • (x k - p k) + (B (p k) - B (x k)) - B (p k)) ∈ A
    rw [show (c k)⁻¹ • (x k - p k) + (B (p k) - B (x k)) - B (p k) =
      (c k)⁻¹ • (x k - p k) - B (x k) by abel]
    exact hz
  have hs := hr.add hB
  rw [add_zero] at hs
  exact hT.isClosed.mem_of_tendsto (hlim.prodMk_nhds hs) (Eventually.of_forall hgraph)

set_option maxHeartbeats 1800000 in
-- The previous trial handles subsequences whose accepted steps tend to zero.
private theorem modifiedForwardBackward_converges
    (hA : IsMaximalMonotoneRel (innerₗ E) A)
    (hT : IsMaximalMonotoneRel (innerₗ E) (addOperatorRel A B))
    (hB : ContinuousOn B (Prod.fst '' (A : Set (E × E))))
    (hBm : IsMonotoneOperatorOn B (Prod.fst '' (A : Set (E × E))))
    {X : ℕ → Set E} (hcl : ∀ k, IsClosed (X k)) (hX : ∀ k, Convex ℝ (X k))
    (hne : ∃ a, (a, 0) ∈ addOperatorRel A B ∧ ∀ k, a ∈ X k)
    (hlocal : ∀ b ∈ Prod.fst '' (A : Set (E × E)), ∃ ε > (0 : ℝ), ∃ M > (0 : ℝ),
      ∀ z ∈ Prod.fst '' (A : Set (E × E)), dist z b < ε →
        ∃ w, (z, w) ∈ addOperatorRel A B ∧ ‖w‖ ≤ M)
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {x p : ℕ → E} {i : ℕ → ℕ}
    (hxD : ∀ k, x k ∈ Prod.fst '' (A : Set (E × E)))
    (hcluster : ∀ (b : E) (φ : ℕ → ℕ), StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 b) →
      b ∈ Prod.fst '' (A : Set (E × E)) ∧ ((b, 0) ∈ addOperatorRel A B → ∀ k, b ∈ X k))
    (hrun : algorithm_12_4_10 hA B γ X x p i) :
    ∃ a, (a, 0) ∈ addOperatorRel A B ∧ Tendsto x atTop (𝓝 a) := by
  let _ := FiniteDimensional.proper ℝ E
  let T := addOperatorRel A B
  let S := {a | (a, 0) ∈ T ∧ ∀ k, a ∈ X k}
  let D := Prod.fst '' (A : Set (E × E))
  by_cases hstop : ∃ k, (x k, 0) ∈ T
  · obtain ⟨k, hk⟩ := hstop
    refine ⟨x k, hk, ?_⟩
    have hs (j : ℕ) : x (k + j) = x k := by
      induction j with
      | zero => simp
      | succ j hj =>
        exact (((hrun.2 (k + j)).1 (show (x (k + j), (0 : E)) ∈ T from hj.symm ▸ hk)).2).trans hj
    have hs' : x =ᶠ[atTop] fun _ ↦ x k :=
      eventually_atTop.mpr ⟨k, fun j hj ↦ by
        simpa only [Nat.add_sub_cancel' hj] using hs (j - k)⟩
    exact tendsto_const_nhds.congr' hs'.symm
  have hnot (k : ℕ) : (x k, 0) ∉ T := fun h ↦ hstop ⟨k, h⟩
  have hdata (k : ℕ) := (hrun.2 k).2 (hnot k)
  let c (k : ℕ) := dyadicStep (i k)
  have hc (k : ℕ) : 0 < c k := dyadicStep_pos (i k)
  have hp (k : ℕ) : (x k - c k • B (x k), p k) ∈ resolventRel A (c k) := by
    rw [(hdata k).2.1]
    exact (hA.mem_resolventRel_iff (hc k) _ _).mpr rfl
  have hpD (k : ℕ) : p k ∈ D := by
    obtain ⟨a, ha, -⟩ := hp k
    exact ⟨(p k, a), ha, rfl⟩
  have hcoef : 0 < 1 - γ ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hγ.2) (by linarith only [hγ.1] : 0 < 1 + γ)]
  have hdesc (a : E) (ha : a ∈ S) (k : ℕ) :
      ‖x (k + 1) - a‖ ^ 2 ≤ ‖x k - a‖ ^ 2 - (1 - γ ^ 2) * ‖p k - x k‖ ^ 2 := by
    have hk := hdata k
    obtain ⟨η, hη, hdec, -⟩ :=
      theorem_12_4_13_b hA hBm Subset.rfl (hcl k) (hX k) hγ (ha.2 k) ha.1 hk.1.1
    rw [← hk.2.1, ← hk.2.2] at hdec
    exact hdec.trans (sub_le_self _ (mul_nonneg (mul_nonneg zero_le_two (hc k).le) hη))
  have hFejer (a : E) (ha : a ∈ S) : Antitone (fun k ↦ dist (x k) a) := by
    apply antitone_nat_of_succ_le
    intro k
    simp only [dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (hdesc a ha k).trans (sub_le_self _ (mul_nonneg hcoef.le (sq_nonneg _)))
  obtain ⟨a, ha⟩ : S.Nonempty := hne
  have hverr : Tendsto (fun k ↦ ‖p k - x k‖) atTop (𝓝 0) :=
    tendsto_zero_of_le_sub_sq (D := fun k ↦ ‖x k - a‖ ^ 2) hcoef
      ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩ (fun _ ↦ norm_nonneg _) (hdesc a ha)
  suffices hsub : ∀ (b : E) (φ : ℕ → ℕ), StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 b) →
      b ∈ S by
    obtain ⟨b, hb, hlim⟩ := tendsto_mem_of_dist_antitone_of_subseq_mem ⟨a, ha⟩ hFejer hsub
    exact ⟨b, hb.1, hlim⟩
  intro b φ hφ hb
  obtain ⟨hbD, hbX⟩ := hcluster b φ hφ hb
  suffices hb₀ : (b, 0) ∈ T from ⟨hb₀, hbX hb₀⟩
  have hbc : ∀ k, c (φ k) ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨(hc _).le, dyadicStep_le_one _⟩
  obtain ⟨d, hd, ψ, hψ, hdlim⟩ := isCompact_Icc.tendsto_subseq hbc
  let j := φ ∘ ψ
  have hj := (hφ.comp hψ).tendsto_atTop
  have hxlim : Tendsto (fun k ↦ x (j k)) atTop (𝓝 b) := hb.comp hψ.tendsto_atTop
  have hpSub : Tendsto (fun k ↦ p (j k)) atTop (𝓝 b) := by
    have hz : Tendsto (fun k ↦ p (j k) - x (j k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hverr.comp hj)
    simpa only [sub_add_cancel, zero_add] using hz.add hxlim
  have hBx : Tendsto (fun k ↦ B (x (j k))) atTop (𝓝 (B b)) :=
    (hB b hbD).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hxlim, Eventually.of_forall fun k ↦ hxD (j k)⟩)
  by_cases hd₀ : d = 0
  · have hsmall : Tendsto (fun k ↦ c (j k)) atTop (𝓝 0) := hd₀ ▸ hdlim
    let l (k : ℕ) := i (j k) - 1
    let c' (k : ℕ) := dyadicStep (l k)
    let p' (k : ℕ) := modifiedForwardBackwardTrial hA B (x (j k)) (l k)
    have hi : ∀ᶠ k in atTop, 0 < i (j k) := by
      filter_upwards [hsmall.eventually (gt_mem_nhds one_pos)] with k hk
      by_contra! he
      have hz : i (j k) = 0 := Nat.eq_zero_of_le_zero he
      simp [c, hz, dyadicStep] at hk
    have hprev : Tendsto c' atTop (𝓝 0) := by
      have hh : Tendsto (fun k ↦ 2 * c (j k)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hsmall.const_mul (2 : ℝ)
      apply hh.congr'
      filter_upwards [hi] with k hk
      rw [show c (j k) = dyadicStep (l k + 1) by
        simp only [c, l]
        congr 1
        omega, two_mul_dyadicStep_succ]
    have hc' (k : ℕ) : 0 < c' k := dyadicStep_pos (l k)
    have hp' (k : ℕ) : (x (j k) - c' k • B (x (j k)), p' k) ∈ resolventRel A (c' k) :=
      (hA.mem_resolventRel_iff (hc' k) _ _).mpr rfl
    have hp'D (k : ℕ) : p' k ∈ D := by
      obtain ⟨w, hw, -⟩ := hp' k
      exact ⟨(p' k, w), hw, rfl⟩
    obtain ⟨ε, hε, C, hC, hbnd⟩ := hlocal b hbD
    have hdisp : Tendsto (fun k ↦ p' k - x (j k)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (g := fun k ↦ c' k * C)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [hxlim.eventually (ball_mem_nhds b hε)] with k hk
        obtain ⟨w, hw, hn⟩ := hbnd _ (hxD (j k)) hk
        have hh := (norm_forwardBackward_step_le_of_mem hA (hc' k) hw).trans hn
        change (c' k)⁻¹ * ‖p' k - x (j k)‖ ≤ C at hh
        rw [← div_eq_inv_mul, div_le_iff₀ (hc' k), mul_comm] at hh
        exact hh
      · simpa only [zero_mul] using hprev.mul_const C
    have hp'lim : Tendsto p' atTop (𝓝 b) := by
      simpa only [sub_add_cancel, zero_add] using hdisp.add hxlim
    have hBp' : Tendsto (fun k ↦ B (p' k)) atTop (𝓝 (B b)) :=
      (hB b hbD).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hp'lim, Eventually.of_forall hp'D⟩)
    have hB' : Tendsto (fun k ↦ B (p' k) - B (x (j k))) atTop (𝓝 0) := by
      simpa only [sub_self] using hBp'.sub hBx
    have hres : Tendsto (fun k ↦ (c' k)⁻¹ • (x (j k) - p' k)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (g := fun k ↦ ‖B (p' k) - B (x (j k))‖ / γ)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [hi] with k hk
        have hn : ¬ modifiedForwardBackwardAccepts hA B γ (x (j k)) (l k) := by
          intro haccept
          have he := (hdata (j k)).1.2 haccept
          change i (j k) ≤ l k at he
          dsimp only [l] at he
          omega
        change ¬ c' k * ‖B (p' k) - B (x (j k))‖ ≤ γ * ‖p' k - x (j k)‖ at hn
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hc' k).le),
          norm_sub_rev (x (j k)) (p' k), ← div_eq_inv_mul, le_div_iff₀ hγ.1,
          div_mul_eq_mul_div, div_le_iff₀ (hc' k)]
        linarith only [lt_of_not_ge hn]
      · simpa only [norm_zero, zero_div] using hB'.norm.div_const γ
    exact modifiedLimit_zero_of_scaled_trial hT hc' hp' hp'lim hres hB'
  · have hdpos : 0 < d := lt_of_le_of_ne hd.1 (Ne.symm hd₀)
    have hdiff : Tendsto (fun k ↦ x (j k) - p (j k)) atTop (𝓝 0) := by
      simpa only [sub_self] using hxlim.sub hpSub
    have hres : Tendsto (fun k ↦ (c (j k))⁻¹ • (x (j k) - p (j k))) atTop (𝓝 0) := by
      have hdlim' : Tendsto (fun k ↦ c (j k)) atTop (𝓝 d) := by
        simpa only [j, Function.comp_def] using hdlim
      simpa only [smul_zero] using (hdlim'.inv₀ hdpos.ne').smul hdiff
    have hBp : Tendsto (fun k ↦ B (p (j k))) atTop (𝓝 (B b)) :=
      (hB b hbD).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hpSub, Eventually.of_forall fun k ↦ hpD (j k)⟩)
    exact modifiedLimit_zero_of_scaled_trial hT (fun k ↦ hc (j k)) (fun k ↦ hp (j k))
      hpSub hres (by simpa only [sub_self] using hBp.sub hBx)

/-- **Theorem 12.4.13(c)** of [facchinei2003finite], under closedness of the
backward domain and with every zero in every projection set. -/
theorem theorem_12_4_13_c_of_closed_domain
    (hA : IsMaximalMonotoneRel (innerₗ E) A)
    (hT : IsMaximalMonotoneRel (innerₗ E) (addOperatorRel A B))
    (hB : ContinuousOn B (Prod.fst '' (A : Set (E × E))))
    (hBm : IsMonotoneOperatorOn B (Prod.fst '' (A : Set (E × E))))
    (hDcl : IsClosed (Prod.fst '' (A : Set (E × E))))
    {X : ℕ → Set E} (hcl : ∀ k, IsClosed (X k)) (hX : ∀ k, Convex ℝ (X k))
    (hXS : ∀ a, (a, 0) ∈ addOperatorRel A B → ∀ k, a ∈ X k)
    (hne : ∃ a, (a, 0) ∈ addOperatorRel A B)
    (hlocal : ∀ b ∈ Prod.fst '' (A : Set (E × E)), ∃ ε > (0 : ℝ), ∃ M > (0 : ℝ),
      ∀ z ∈ Prod.fst '' (A : Set (E × E)), dist z b < ε →
        ∃ w, (z, w) ∈ addOperatorRel A B ∧ ‖w‖ ≤ M)
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {x p : ℕ → E} {i : ℕ → ℕ}
    (hxD : ∀ k, x k ∈ Prod.fst '' (A : Set (E × E)))
    (hrun : algorithm_12_4_10 hA B γ X x p i) :
    ∃ a, (a, 0) ∈ addOperatorRel A B ∧ Tendsto x atTop (𝓝 a) := by
  obtain ⟨a, ha⟩ := hne
  refine modifiedForwardBackward_converges hA hT hB hBm hcl hX ⟨a, ha, hXS a ha⟩
    hlocal hγ hxD (fun b φ _ hb ↦ ⟨?_, hXS b⟩) hrun
  exact hDcl.mem_of_tendsto hb (Eventually.of_forall fun k ↦ hxD (φ k))

/-- The modified forward–backward iteration converges when the projection
set is a fixed closed convex subset of the backward domain containing a
zero. The backward domain itself may be nonclosed. -/
theorem theorem_12_4_13_c_of_fixed_projection
    (hA : IsMaximalMonotoneRel (innerₗ E) A)
    (hT : IsMaximalMonotoneRel (innerₗ E) (addOperatorRel A B))
    (hB : ContinuousOn B (Prod.fst '' (A : Set (E × E))))
    (hBm : IsMonotoneOperatorOn B (Prod.fst '' (A : Set (E × E))))
    {X : Set E} (hcl : IsClosed X) (hX : Convex ℝ X)
    (hXD : X ⊆ Prod.fst '' (A : Set (E × E)))
    (hne : ∃ a ∈ X, (a, 0) ∈ addOperatorRel A B)
    (hlocal : ∀ b ∈ Prod.fst '' (A : Set (E × E)), ∃ ε > (0 : ℝ), ∃ M > (0 : ℝ),
      ∀ z ∈ Prod.fst '' (A : Set (E × E)), dist z b < ε →
        ∃ w, (z, w) ∈ addOperatorRel A B ∧ ‖w‖ ≤ M)
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {x p : ℕ → E} {i : ℕ → ℕ}
    (hrun : algorithm_12_4_10 hA B γ (fun _ ↦ X) x p i) :
    ∃ a, (a, 0) ∈ addOperatorRel A B ∧ Tendsto x atTop (𝓝 a) := by
  obtain ⟨a, haX, ha⟩ := hne
  have hxX (k : ℕ) : x k ∈ X := by
    induction k with
    | zero => exact hrun.1
    | succ k hk =>
        by_cases hz : (x k, 0) ∈ addOperatorRel A B
        · rw [((hrun.2 k).1 hz).2]
          exact hk
        · rw [((hrun.2 k).2 hz).2.2]
          exact bestApprox_mem ⟨a, haX⟩ hcl hX _
  refine modifiedForwardBackward_converges hA hT hB hBm (fun _ ↦ hcl) (fun _ ↦ hX)
    ⟨a, ha, fun _ ↦ haX⟩ hlocal hγ (fun k ↦ hXD (hxX k)) (fun _ φ _ hb ↦ ?_) hrun
  have hbX := hcl.mem_of_tendsto hb (Eventually.of_forall fun k ↦ hxX (φ k))
  exact ⟨hXD hbX, fun _ _ ↦ hbX⟩

end FacchineiPang.Chapter12
