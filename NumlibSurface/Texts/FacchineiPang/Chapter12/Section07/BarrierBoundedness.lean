/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Function.Gateaux
import Numlib.Analysis.Variational.Inequality.Recession
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.BarrierAlgorithm

/-!
# Uniform recession bounds for barrier Minty inequalities

Small supporting slopes keep the barrier from falling linearly in
an escaping direction. Large slopes exclude constraint violations in
that direction.
-/

open Filter Set Metric ConvexAnalysis InnerProductSpace
open scoped Topology

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace FacchineiPang.Chapter12

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [Fintype ι] {g : ι → E → ℝ} {r : ℝ → EReal} {η : EReal}

/-- Continuous convex constraints define a closed convex region. -/
theorem equationReductionRegion_closed_convex (hc : ∀ i, ConvexOn ℝ univ (g i))
    (hcont : ∀ i, Continuous (g i)) :
    IsClosed (equationReductionRegion g) ∧ Convex ℝ (equationReductionRegion g) := by
  have he : equationReductionRegion g = ⋂ i, {x ∈ (univ : Set E) | g i x ≤ 0} := by
    ext x
    simp [equationReductionRegion]
  rw [he]
  refine ⟨isClosed_iInter (fun i => ?_), convex_iInter fun i => (hc i).convex_le 0⟩
  simpa only [mem_univ, true_and] using isClosed_le (hcont i) continuous_const

/-- A coordinatewise collection of affine minorants gives a lower bound
for the scaled sum of barrier terms. -/
theorem barrierPenalty_lower_of_affineMinorants {ε : ℝ} (hε : 0 < ε) {x : E}
    (hx : x ∈ equationReductionBarrierDomain r g ε) {α β : ι → ℝ}
    (h : ∀ i t, t ∈ convexDom r → α i * t - β i ≤ (r t).toReal) :
    (∑ i, α i * g i x) - ε * (∑ i, β i) ≤ ε * equationReductionBarrierPenalty r g ε x := by
  rw [equationReductionBarrierPenalty, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have he := mul_le_mul_of_nonneg_left (h i _ (hx i)) hε.le
  convert he using 1
  field_simp

private theorem constraint_affine_lower (hc : ∀ i, ConvexOn ℝ univ (g i))
    (hd : ∀ i, Differentiable ℝ (g i)) :
    ∃ C > (0 : ℝ), ∀ x i, -C * (‖x‖ + 1) ≤ g i x := by
  let c (i : ι) := ‖gradient (g i) (0 : E)‖ + |g i 0|
  let C := 1 + ∑ i, c i
  have hn (i : ι) : 0 ≤ c i := by dsimp only [c]; positivity
  have hC : 0 < C := by
    dsimp only [C]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _ => hn i))
  refine ⟨C, hC, fun x i => ?_⟩
  have hci : c i ≤ C :=
    (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have h₁ := (hc i).add_lineDeriv_le (mem_univ (0 : E)) (mem_univ x)
    (fun v => (hd i 0).hasFDerivAt.hasLineDerivAt v)
  rw [sub_zero, ← inner_gradient_left] at h₁
  have hp := neg_le_of_abs_le (abs_real_inner_le_norm (gradient (g i) 0) x)
  have hc₁ : ‖gradient (g i) 0‖ ≤ C :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans hci
  have hc₂ : |g i 0| ≤ C := (le_add_of_nonneg_left (norm_nonneg _)).trans hci
  have hcmp := mul_le_mul_of_nonneg_right hc₁ (norm_nonneg x)
  linarith only [h₁, hp, hc₂, hcmp, neg_le_abs (g i 0)]

private theorem exists_escape_sequence {x : ℕ → E} (h : ¬ Bornology.IsBounded (range x)) :
    ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧ Tendsto (fun k => ‖x (ψ k)‖) atTop atTop ∧
      (∀ k, 1 ≤ ‖x (ψ k)‖) := by
  have htail (N : ℕ) (R : ℝ) : ∃ k, N ≤ k ∧ R < ‖x k‖ := by
    by_contra! hn
    apply h
    have hB := ((Finset.range N).finite_toSet.image x).isBounded.union
      (isBounded_closedBall (x := (0 : E)) (r := R))
    refine hB.subset ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : N ≤ k
    · exact Or.inr (by simpa only [mem_closedBall, dist_zero_right] using hn k hk)
    · exact Or.inl ⟨k, Finset.mem_range.mpr (lt_of_not_ge hk), rfl⟩
  choose ψ hψ hlarge using fun n => htail n ((n : ℝ) + 1)
  refine ⟨ψ, tendsto_atTop_mono hψ tendsto_id, ?_, fun k => ?_⟩
  · have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    exact tendsto_atTop_mono (fun k => (hlarge k).le) ht
  · have hn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith only [hlarge k, hn]

private theorem positive_constraint_growth (hc : ∀ i, ConvexOn ℝ univ (g i))
    (hcont : ∀ i, Continuous (g i)) {x : ℕ → E} {d : E}
    (ht : Tendsto (fun k => ‖x k‖) atTop atTop) (ht₁ : ∀ k, 1 ≤ ‖x k‖)
    (hd : Tendsto (fun k => ‖x k‖⁻¹ • x k) atTop (𝓝 d))
    (hne : d ∉ recessionCone (equationReductionRegion g)) :
    ∃ (i : ι) (δ : ℝ), 0 < δ ∧ ∀ᶠ k in atTop, δ ≤ g i (x k) / ‖x k‖ := by
  have he : ∃ y ∈ equationReductionRegion g, ∃ t : ℝ, 0 ≤ t ∧
      y + t • d ∉ equationReductionRegion g := by
    simpa only [mem_recessionCone, not_forall, exists_prop] using hne
  obtain ⟨y, hy, t, ht₀, htbad⟩ := he
  have htp : 0 < t := by
    refine ht₀.lt_of_ne fun ht => ?_
    subst t
    exact htbad (by simpa only [zero_smul, add_zero] using hy)
  have hi : ∃ i, 0 < g i (y + t • d) := by
    by_contra! h
    exact htbad h
  obtain ⟨i, hi⟩ := hi
  let a := (g i (y + t • d) - g i y) / (2 * t)
  have ha : 0 < a := div_pos (sub_pos.mpr ((hy i).trans_lt hi)) (mul_pos (by norm_num) htp)
  have hmargin : g i y + a * t < g i (y + t • d) := by
    have he : a * t = (g i (y + t • d) - g i y) / 2 := by dsimp only [a]; field_simp
    rw [he]
    linarith only [hi, hy i]
  let θ (k : ℕ) := t / ‖x k‖
  have hθ : Tendsto θ atTop (𝓝 0) := by
    simpa only [θ, div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp ht).const_mul t
  have hxT : Tendsto (fun k => (1 - θ k) • y + θ k • x k) atTop (𝓝 (y + t • d)) := by
    have hcθ : Tendsto (fun k => 1 - θ k) atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hθ
    have hu := (hcθ.smul_const y).add (hd.const_smul t)
    rw [sub_zero, one_smul] at hu
    refine hu.congr fun k => ?_
    rw [smul_smul, ← div_eq_mul_inv]
  have he := ((hcont i).tendsto (y + t • d)).comp hxT
  have hlarge := he.eventually (Ioi_mem_nhds hmargin)
  have heθ : ∀ᶠ k in atTop, θ k ≤ 1 := (hθ.eventually (Iio_mem_nhds zero_lt_one)).mono
    fun k hk => hk.le
  have hlow : ∀ᶠ k in atTop, a + g i y / ‖x k‖ ≤ g i (x k) / ‖x k‖ := by
    filter_upwards [hlarge, heθ] with k hk hkθ
    have hu : 0 < ‖x k‖ := zero_lt_one.trans_le (ht₁ k)
    have hθp : 0 < θ k := div_pos htp hu
    have hconv := (hc i).2 (mem_univ y) (mem_univ (x k)) (sub_nonneg.mpr hkθ)
      hθp.le (by ring : 1 - θ k + θ k = 1)
    have hh : g i y + a * t < g i ((1 - θ k) • y + θ k • x k) := hk
    simp only [smul_eq_mul] at hconv
    have hscalar := hh.le.trans hconv
    have he : a * t ≤ t * (g i (x k) / ‖x k‖ - g i y / ‖x k‖) := by
      simp only [θ, div_eq_mul_inv] at hscalar ⊢
      nlinarith only [hscalar]
    have hl := le_of_mul_le_mul_left (by simpa only [mul_comm a t] using he) htp
    linarith only [hl]
  have hsmall : Tendsto (fun k => g i y / ‖x k‖) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp ht).const_mul (g i y)
  refine ⟨i, a / 2, half_pos ha, ?_⟩
  filter_upwards [hlow, hsmall.eventually (Ioi_mem_nhds (show -(a / 2) < 0 by linarith))] with
    k hk hgk
  linarith only [hk, hgk]

set_option maxHeartbeats 3500000 in
-- Use a common normalization for the test inequalities and all affine minorants.
/-- Uniform boundedness for a family of barrier Minty inequalities.
The fixed test set can be chosen as the feasible region or its strict
interior, according to the scalar cutoff. -/
theorem barrier_minty_bounded (h : IsEquationReductionBarrier r η)
    (hcv : ∀ i, ConvexOn ℝ univ (g i)) (hdiff : ∀ i, Differentiable ℝ (g i))
    {F : E → E} {S : Set E} (hne : S.Nonempty)
    (hrec : ∀ d ∈ recessionCone (equationReductionRegion g),
      (∀ y ∈ S, inner ℝ (F y) d ≤ 0) → d = 0)
    {x e : ℕ → E} {ε : ℕ → ℝ} {M : ℝ} (hε : ∀ k, 0 < ε k ∧ ε k ≤ M)
    (hxe : ∀ k, x k ∈ equationReductionBarrierDomain r g (ε k))
    (he : Tendsto e atTop (𝓝 0))
    (hbound : ∀ y ∈ S, ∃ B : ℝ, ∀ᶠ k in atTop,
      inner ℝ (F y - e k) (x k - y) + ε k * equationReductionBarrierPenalty r g (ε k) (x k) ≤ B) :
    Bornology.IsBounded (range x) := by
  classical
  by_contra hnb
  obtain ⟨φ, hφ, hnφ, hφ₁⟩ := exists_escape_sequence hnb
  let w (k : ℕ) := ‖x (φ k)‖⁻¹ • x (φ k)
  have hw (k : ℕ) : w k ∈ sphere (0 : E) 1 := by
    have hp : 0 < ‖x (φ k)‖ := zero_lt_one.trans_le (hφ₁ k)
    rw [mem_sphere, dist_zero_right]
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  obtain ⟨d, hd, ψ, hψ, hdT⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hw
  let σ := φ ∘ ψ
  let z (k : ℕ) := x (σ k)
  let t (k : ℕ) := ‖z k‖
  have hσ : Tendsto σ atTop atTop := hφ.comp hψ.tendsto_atTop
  have ht : Tendsto t atTop atTop := hnφ.comp hψ.tendsto_atTop
  have ht₁ (k : ℕ) : 1 ≤ t k := hφ₁ (ψ k)
  have htp (k : ℕ) : 0 < t k := zero_lt_one.trans_le (ht₁ k)
  have hdlim : Tendsto (fun k => (t k)⁻¹ • z k) atTop (𝓝 d) := hdT
  have hInv : Tendsto (fun k => (t k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht
  have hεratio : Tendsto (fun k => ε (σ k) / t k) atTop (𝓝 0) := by
    have hen := hInv.const_mul M
    rw [mul_zero] at hen
    refine squeeze_zero (fun k => div_nonneg (hε _).1.le (htp k).le) (fun k => ?_) hen
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hε _).2 (inv_nonneg.mpr (htp k).le)
  obtain ⟨C, hC, hCaff⟩ := constraint_affine_lower hcv hdiff
  have hcLow (k : ℕ) (i : ι) : -(2 * C) ≤ g i (z k) / t k := by
    apply (le_div_iff₀ (htp k)).mpr
    have he := mul_le_mul_of_nonneg_left (ht₁ k) hC.le
    linarith only [hCaff (z k) i, he]
  have hbudget (y : E) (hy : y ∈ S) (α β : ι → ℝ)
      (hminor : ∀ i u, u ∈ convexDom r → α i * u - β i ≤ (r u).toReal) :
      ∃ U : ℕ → ℝ, Tendsto U atTop (𝓝 (-inner ℝ (F y) d)) ∧
        ∀ᶠ k in atTop, (∑ i, α i * (g i (z k) / t k)) ≤ U k := by
    obtain ⟨B, hB⟩ := hbound y hy
    let U (k : ℕ) := B / t k + (ε (σ k) / t k) * (∑ i, β i) -
      inner ℝ (F y - e (σ k)) ((t k)⁻¹ • z k - (t k)⁻¹ • y)
    refine ⟨U, ?_, ?_⟩
    · have hb : Tendsto (fun k => B / t k) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul B
      have hf := (tendsto_const_nhds (x := F y)).sub (he.comp hσ)
      have hg := hdlim.sub (hInv.smul_const y)
      have hU := (hb.add (hεratio.mul_const (∑ i, β i))).sub (hf.inner hg)
      simpa only [U, Function.comp_apply, sub_zero, zero_smul, zero_mul, add_zero, zero_sub]
        using hU
    · filter_upwards [hσ.eventually hB] with k hk
      have hl := barrierPenalty_lower_of_affineMinorants (hε (σ k)).1 (hxe (σ k)) hminor
      have hL : inner ℝ (F y - e (σ k)) (z k - y) +
          ((∑ i, α i * g i (z k)) - ε (σ k) * ∑ i, β i) ≤ B :=
        (add_le_add le_rfl hl).trans hk
      have hw : (∑ i, α i * (g i (z k) / t k)) =
          (∑ i, α i * g i (z k)) / t k := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hw]
      apply (div_le_iff₀ (htp k)).mpr
      have hcalc : U k * t k = B + ε (σ k) * (∑ i, β i) -
          inner ℝ (F y - e (σ k)) (z k - y) := by
        dsimp only [U]
        rw [← smul_sub, real_inner_smul_right]
        field_simp [(htp k).ne']
      rw [hcalc]
      linarith only [hL]
  have hdrec : d ∈ recessionCone (equationReductionRegion g) := by
    by_contra hn
    obtain ⟨i, δ, hδ, hgpos⟩ := positive_constraint_growth hcv (fun i => (hdiff i).continuous)
      ht ht₁ hdlim hn
    obtain ⟨y, hy⟩ := hne
    obtain ⟨a, b, ha₀, ha₁, hminor⟩ := h.exists_affineMinorant_smallSlope zero_lt_one
    let m : ℝ := Fintype.card ι
    let R := (|inner ℝ (F y) d| + 2 * C * m + 1) / δ
    have hR : 0 ≤ R := by dsimp only [R, m]; positivity
    obtain ⟨A, B, hRA, hlarge⟩ := h.exists_affineMinorant_largeSlope R
    let α (j : ι) := if j = i then A else a
    let β (j : ι) := if j = i then B else b
    have hm (j : ι) (u : ℝ) (hu : u ∈ convexDom r) : α j * u - β j ≤ (r u).toReal := by
      by_cases hj : j = i
      · simpa only [α, β, ite_eq_left hj] using hlarge u hu
      · simpa only [α, β, ite_eq_right hj] using hminor u hu
    obtain ⟨U, hU, hbudget'⟩ := hbudget y hy α β hm
    have hlower : ∀ᶠ k in atTop, A * δ - 2 * C * m ≤ U k := by
      filter_upwards [hgpos, hbudget'] with k hk hbk
      have hA : 0 ≤ A := hR.trans hRA.le
      have hN (j : ι) : 0 ≤ α j * (g j (z k) / t k) + 2 * C := by
        by_cases hj : j = i
        · subst j
          rw [show α i = A by simp [α]]
          exact add_nonneg (mul_nonneg hA (hδ.le.trans hk)) (by positivity)
        · rw [show α j = a by simp [α, hj]]
          have h₀ := mul_le_mul_of_nonneg_left (hcLow k j) ha₀
          have h₁ := mul_le_mul_of_nonneg_left ha₁ (show 0 ≤ 2 * C by positivity)
          linarith only [h₀, h₁]
      have he := Finset.single_le_sum (s := Finset.univ) (fun j _ => hN j) (Finset.mem_univ i)
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
      have hai : α i = A := by simp [α]
      rw [hai] at he
      have hpk := mul_le_mul_of_nonneg_left hk hA
      dsimp only [m]
      nlinarith only [he, hpk, hbk, hC]
    have hl := le_of_tendsto_of_tendsto tendsto_const_nhds hU hlower
    have hRδ := (div_lt_iff₀ hδ).mp hRA
    exact (by linarith only [hl, hRδ, neg_le_abs (inner ℝ (F y) d)] : False)
  have hpair (y : E) (hy : y ∈ S) : inner ℝ (F y) d ≤ 0 := by
    by_contra hn
    have hp := lt_of_not_ge hn
    let m : ℝ := Fintype.card ι
    let δ := inner ℝ (F y) d / (2 * C * m + 1)
    have hp₀ : 0 < 2 * C * m + 1 := by dsimp only [m]; positivity
    obtain ⟨α, β, hα, hαδ, hminor⟩ := h.exists_affineMinorant_smallSlope (div_pos hp hp₀)
    obtain ⟨U, hU, hbudget'⟩ := hbudget y hy (fun _ => α) (fun _ => β) (fun _ => hminor)
    have he : ∀ᶠ k in atTop, -(2 * C) * α * m ≤ U k := by
      filter_upwards [hbudget'] with k hk
      have hs := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
        (fun i _ => mul_le_mul_of_nonneg_left (hcLow k i) hα)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
      exact (by simpa only [m, mul_comm, mul_left_comm, mul_assoc] using hs.trans hk)
    have hl := le_of_tendsto_of_tendsto tendsto_const_nhds hU he
    have hδ' := (le_div_iff₀ hp₀).mp hαδ
    have hα' : 0 < α := by
      by_contra hnα
      have hz := le_antisymm (le_of_not_gt hnα) hα
      rw [hz, mul_zero, zero_mul] at hl
      linarith only [hl, hp]
    nlinarith only [hl, hδ', hα']
  have hzero := hrec d hdrec hpair
  have hn := mem_sphere.mp hd
  rw [hzero, dist_self] at hn
  exact zero_ne_one hn

end FacchineiPang.Chapter12
