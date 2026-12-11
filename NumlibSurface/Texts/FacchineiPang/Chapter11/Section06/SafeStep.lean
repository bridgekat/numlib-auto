/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LocalRemainder
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.MixedNewton

/-!
# Uniform safe steps with central-neighborhood margins
-/

open Set Filter Metric Complementarity.InteriorPoint
open scoped Topology

namespace FacchineiPang.Chapter11

variable {ι Z : Type*} [Fintype ι]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

local notation "V" => EuclideanSpace ℝ ι
local notation "W" => WithLp 2 (V × Z)
local notation "P" => V × V × Z
local notation "I" => interior (domain ι Z)

/-- The coordinate product along a centered Newton step has an exact
quadratic expansion. -/
theorem centeredStep_product {H : P → W} {p d : P} {σ : ℝ}
    (hstep : equation_11_5_2 H p d σ) (τ : ℝ) (i : ι) :
    (p + τ • d).1 i * (p + τ • d).2.1 i =
      (1 - τ) * (p.1 i * p.2.1 i) + τ * σ * averageComplementarity p +
        τ ^ 2 * (d.1 i * d.2.1 i) := by
  have he : p.2.1 i * d.1 i + p.1 i * d.2.1 i =
      σ * averageComplementarity p - p.1 i * p.2.1 i := by
    linarith only [hstep.1 i]
  change (p.1 i + τ * d.1 i) * (p.2.1 i + τ * d.2.1 i) = _
  calc
    _ = p.1 i * p.2.1 i + τ * (p.2.1 i * d.1 i + p.1 i * d.2.1 i) +
        τ ^ 2 * (d.1 i * d.2.1 i) := by ring
    _ = _ := by rw [he]; ring

/-- The corresponding mean complementary product is quadratic in the
step size, as in Equation (11.6.4) of [facchinei2003finite]. -/
theorem centeredStep_average [Nonempty ι] {H : P → W} {p d : P} {σ : ℝ}
    (hstep : equation_11_5_2 H p d σ) (τ : ℝ) :
    averageComplementarity (p + τ • d) =
      (1 - τ + τ * σ) * averageComplementarity p + τ ^ 2 * averageComplementarity d := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold averageComplementarity
  have hf := fun i : ι => centeredStep_product hstep τ i
  simp only [averageComplementarity] at hf
  simp_rw [hf, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  field_simp

omit [InnerProductSpace ℝ Z] in
private theorem abs_product_le_sq_of_norm_le {d : P} {B : ℝ} (hB : 0 ≤ B)
    (hd : ‖d‖ ≤ B) (i : ι) : |d.1 i * d.2.1 i| ≤ B ^ 2 := by
  have hx : |d.1 i| ≤ B := (PiLp.norm_apply_le d.1 i).trans ((le_max_left _ _).trans hd)
  have hy : |d.2.1 i| ≤ B := (PiLp.norm_apply_le d.2.1 i).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans hd))
  rw [abs_mul, pow_two]
  exact mul_le_mul hx hy (abs_nonneg _) hB

omit [InnerProductSpace ℝ Z] in
private theorem abs_average_le_sq_of_norm_le [Nonempty ι] {d : P} {B : ℝ}
    (hB : 0 ≤ B) (hd : ‖d‖ ≤ B) : |averageComplementarity d| ≤ B ^ 2 := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold averageComplementarity
  rw [abs_div, abs_of_pos hn]
  apply (div_le_iff₀ hn).mpr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => abs_product_le_sq_of_norm_le hB hd i)

set_option maxHeartbeats 650000 in
-- The algebra combines the exact second-order terms with three uniform margins.
private theorem centeredStep_safe_of_bounds [Nonempty ι] {H : P → W} {p d : P}
    {σ γ δ η δmax ηmin m B τ : ℝ} (hstep : equation_11_5_2 H p d σ)
    (hp : InCentralNeighborhood H δ η p) (hpositive : p + τ • d ∈ I)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hσ : 0 < σ) (hσ' : σ < 1) (hγ : γ < 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ δmax) (hδmax : δmax < 1)
    (hηmin : 0 < ηmin) (hη : ηmin ≤ η)
    (hm : 0 < m) (hμ : m ≤ averageComplementarity p)
    (hB : 0 ≤ B) (hd : ‖d‖ ≤ B)
    (hτ₁ : τ * B ^ 2 ≤ σ * (1 - δmax) * m / 2)
    (hτ₂ : τ * B ^ 2 ≤ σ * m / 2)
    (hτ₃ : τ * B ^ 2 ≤ (1 - γ) * (1 - σ) * m)
    (hrem : ‖H (p + τ • d) - (1 - τ) • H p‖ ≤ (ηmin * σ * m / 2) * τ) :
    InCentralNeighborhood H δ η (p + τ • d) ∧
      averageComplementarity (p + τ • d) ≤ (1 - τ * γ * (1 - σ)) * averageComplementarity p := by
  let μ := averageComplementarity p
  let r := averageComplementarity (p + τ • d)
  let c := 1 - τ + τ * σ
  have hη₀ : 0 ≤ η := hηmin.le.trans hη
  have hav : r = c * μ + τ ^ 2 * averageComplementarity d := centeredStep_average hstep τ
  have hAbs := abs_le.mp (abs_average_le_sq_of_norm_le hB hd)
  have hU : r ≤ c * μ + τ ^ 2 * B ^ 2 := by
    rw [hav]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hAbs.2 (sq_nonneg _))
  have hL : c * μ - τ ^ 2 * B ^ 2 ≤ r := by
    have h := mul_le_mul_of_nonneg_left hAbs.1 (sq_nonneg τ)
    linarith only [hav, h]
  have hτ' : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  have hσδ : 0 ≤ σ * (1 - δmax) := mul_nonneg hσ.le (sub_nonneg.mpr hδmax.le)
  refine ⟨⟨hpositive, ?_, ?_⟩, ?_⟩
  · intro i
    have hprod := centeredStep_product hstep τ i
    have hrow := mul_le_mul_of_nonneg_left (hp.2.1 i) hτ'
    have herr := mul_le_mul_of_nonneg_left
      (abs_le.mp (abs_product_le_sq_of_norm_le hB hd i)).1 (sq_nonneg τ)
    have hupper := mul_le_mul_of_nonneg_left hU hδ
    have hmarg₁ := mul_le_mul_of_nonneg_left hμ (mul_nonneg hτ.1 hσδ)
    have hmarg₂ : τ * σ * (1 - δmax) ≤ τ * σ * (1 - δ) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hδ' 1) (mul_nonneg hτ.1 hσ.le)
    have hmarg₃ := mul_le_mul_of_nonneg_right hmarg₂ (hm.le.trans hμ)
    have hquad := mul_le_mul_of_nonneg_left hτ₁ hτ.1
    have hdquadr : δ * (τ ^ 2 * B ^ 2) ≤ τ ^ 2 * B ^ 2 :=
      mul_le_of_le_one_left (by positivity) (hδ'.trans hδmax.le)
    dsimp [r, μ, c] at *
    nlinarith only [hprod, hrow, herr, hupper, hmarg₁, hmarg₃, hquad, hdquadr]
  · have hnorm := norm_add_le (H (p + τ • d) - (1 - τ) • H p) ((1 - τ) • H p)
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ'] at hnorm
    have hrs := mul_le_mul_of_nonneg_left hp.2.2 hτ'
    have hlow := mul_le_mul_of_nonneg_left hL hη₀
    have hsmall := mul_le_mul_of_nonneg_left hτ₂ (mul_nonneg hη₀ hτ.1)
    have hmul : ηmin * ((σ * m / 2) * τ) ≤ η * ((σ * m / 2) * τ) :=
      mul_le_mul_of_nonneg_right hη
        (mul_nonneg (div_nonneg (mul_nonneg hσ.le hm.le) (by norm_num)) hτ.1)
    have hmargin := mul_le_mul_of_nonneg_left hμ
      (mul_nonneg hη₀ (mul_nonneg hτ.1 hσ.le))
    dsimp [r, μ, c] at *
    nlinarith only [hnorm, hrem, hrs, hlow, hsmall, hmul, hmargin]
  · have hquad := mul_le_mul_of_nonneg_left hτ₃ hτ.1
    have hmargin := mul_le_mul_of_nonneg_left hμ
      (mul_nonneg hτ.1 ((mul_nonneg (sub_nonneg.mpr hγ.le)
        (sub_nonneg.mpr hσ'.le))))
    dsimp [r, μ, c] at *
    nlinarith only [hU, hquad, hmargin]

set_option maxHeartbeats 1100000 in
-- The local neighborhood combines the derivative inverse bound and the remainder bound.
/-- Lemma 11.6.1 of [facchinei2003finite] with the uniform margins
required by the algorithm. Centrality stays uniformly below one and
the residual factor stays uniformly above zero. -/
theorem lemma_11_6_1_of_uniform_margins [Nonempty ι] {H : P → W} {a : P}
    (hH : ContDiffOn ℝ 1 H I) (ha : a ∈ I) (A : P ≃L[ℝ] V × W)
    (hA : fderiv ℝ (interiorMap H) a = A.toContinuousLinearMap)
    {σ γ δmax ηmin : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hδmax : δmax < 1) (hηmin : 0 < ηmin) :
    ∃ N : Set P, IsOpen N ∧ a ∈ N ∧ ∃ b ∈ Ioc (0 : ℝ) 1,
      ∀ p ∈ N, ∀ {δ η : ℝ}, 0 ≤ δ → δ ≤ δmax → ηmin ≤ η →
      InCentralNeighborhood H δ η p → ∀ d, equation_11_5_2 H p d σ →
      ∀ τ ∈ Icc 0 b, InCentralNeighborhood H δ η (p + τ • d) ∧
        averageComplementarity (p + τ • d) ≤ (1 - τ * γ * (1 - σ)) * averageComplementarity p := by
  have hHa := hH.contDiffAt (isOpen_interior.mem_nhds ha)
  have hc : ContDiff ℝ 1 (fun p : P => coordProduct p.1 p.2.1) := by
    unfold coordProduct
    fun_prop
  have hG : ContDiffAt ℝ 1 (interiorMap H) a := hc.contDiffAt.prodMk hHa
  obtain ⟨c, hc₀, hcb⟩ := hG.exists_pos_fderiv_lowerBound A hA
  let rhs (p : P) : V × W :=
    (WithLp.toLp 2 (fun _ => σ * averageComplementarity p) - coordProduct p.1 p.2.1, -H p)
  have hrhs : ContinuousAt rhs a := by
    have hconst : Continuous (fun p : P => (WithLp.toLp 2 (fun _ : ι =>
        σ * averageComplementarity p) : V)) :=
      (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp
        (continuous_pi fun _ => continuous_const.mul continuous_averageComplementarity)
    exact (hconst.sub hc.continuous).continuousAt.prodMk hHa.continuousAt.neg
  let M := ‖rhs a‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hrhsM : ∀ᶠ p in 𝓝 a, ‖rhs p‖ ≤ M :=
    hrhs.norm.eventually (ge_mem_nhds (lt_add_of_pos_right _ one_pos))
  let B := M / c
  have hB : 0 < B := div_pos hM hc₀
  let m := averageComplementarity a / 2
  have hμa := averageComplementarity_pos ha
  have hm : 0 < m := half_pos hμa
  have hμ : ∀ᶠ p in 𝓝 a, m ≤ averageComplementarity p :=
    (continuous_averageComplementarity.tendsto a).eventually (le_mem_nhds (half_lt_self hμa))
  let ε := (ηmin * σ * m / 2) / B
  have hε : 0 < ε := by
    dsimp [ε]
    exact div_pos (half_pos (mul_pos (mul_pos hηmin hσ.1) hm)) hB
  obtain ⟨r, hr, hR⟩ := hHa.exists_pos_uniform_fderiv_remainder hε
  have hnear : ∀ᶠ p in 𝓝 a, p ∈ I := isOpen_interior.mem_nhds ha
  obtain ⟨s, hs, hsB⟩ := Metric.mem_nhds_iff.mp (hnear.and (hcb.and (hrhsM.and hμ)))
  let q := min r s / 2
  have hq : 0 < q := half_pos (lt_min hr hs)
  have hqs : q ≤ s / 2 := by
    dsimp [q]
    gcongr
    exact min_le_right _ _
  have hqr : q ≤ r / 2 := by
    dsimp [q]
    gcongr
    exact min_le_left _ _
  let bδ := σ * (1 - δmax) * m / 2 / B ^ 2
  let bη := σ * m / 2 / B ^ 2
  let bγ := (1 - γ) * (1 - σ) * m / B ^ 2
  let b := min 1 (min (q / B) (min bδ (min bη bγ)))
  have hbδ : 0 < bδ := div_pos
    (half_pos (mul_pos (mul_pos hσ.1 (sub_pos.mpr hδmax)) hm)) (sq_pos_of_pos hB)
  have hbη : 0 < bη := div_pos (half_pos (mul_pos hσ.1 hm)) (sq_pos_of_pos hB)
  have hbγ : 0 < bγ := div_pos
    (mul_pos (mul_pos (sub_pos.mpr hγ.2) (sub_pos.mpr hσ.2)) hm) (sq_pos_of_pos hB)
  have hb₀ : 0 < b := lt_min one_pos
    (lt_min (div_pos hq hB) (lt_min hbδ (lt_min hbη hbγ)))
  refine ⟨ball a q, isOpen_ball, mem_ball_self hq, b, ⟨hb₀, min_le_left _ _⟩, ?_⟩
  intro p hp δ η hδ hδ' hη hcentral d hstep τ hτ
  have hps : p ∈ ball a s := ball_subset_ball (hqs.trans (half_le_self hs.le)) hp
  obtain ⟨hpI, hpD, hpM, hpμ⟩ := hsB hps
  have hHD := (hH.contDiffAt (isOpen_interior.mem_nhds hpI)).differentiableAt_one.hasFDerivAt
  have hDer : fderiv ℝ (interiorMap H) p d = rhs p := by
    rw [(hasFDerivAt_interiorMap hHD).fderiv]
    apply Prod.ext
    · ext i
      change productDerivative p d i = σ * averageComplementarity p - p.1 i * p.2.1 i
      rw [productDerivative_apply]
      linarith only [hstep.1 i]
    · change fderiv ℝ H p d = -H p
      exact eq_neg_of_add_eq_zero_right hstep.2
  have hdB : ‖d‖ ≤ B := (le_div_iff₀ hc₀).mpr (by
    rw [mul_comm]
    exact (hpD d).trans (by rw [hDer]; exact hpM))
  have ht₀ : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
  have hdist : ‖(p + τ • d) - p‖ ≤ q := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
    exact (mul_le_mul_of_nonneg_left hdB hτ.1).trans
      ((le_div_iff₀ hB).mp (hτ.2.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hdistA : dist (p + τ • d) a < q + q := by
    have h := dist_triangle (p + τ • d) p a
    rw [dist_eq_norm (p + τ • d) p] at h
    exact h.trans_lt (add_lt_add_of_le_of_lt hdist (mem_ball.mp hp))
  have hposs : p + τ • d ∈ I := (hsB (mem_ball.mpr
    (hdistA.trans_le (by linarith only [hqs])))).1
  have hstep_r : p + τ • d ∈ closedBall a r :=
    mem_closedBall.mpr ((hdistA.trans_le (by linarith only [hqr])).le)
  have hp_r : p ∈ closedBall a r := mem_closedBall.mpr
    ((mem_ball.mp hp).le.trans (hqr.trans (half_le_self hr.le)))
  have hrem := hR p hp_r (p + τ • d) hstep_r
  rw [add_sub_cancel_left, map_smul, eq_neg_of_add_eq_zero_right hstep.2, smul_neg,
    sub_neg_eq_add] at hrem
  have hrem' : ‖H (p + τ • d) - (1 - τ) • H p‖ ≤ (ηmin * σ * m / 2) * τ := by
    have heq : H (p + τ • d) - (1 - τ) • H p =
        H (p + τ • d) - H p + τ • H p := by rw [sub_smul, one_smul]; abel
    rw [heq]
    refine hrem.trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
    have hmul : ε * B = ηmin * σ * m / 2 :=
      div_mul_cancel₀ _ hB.ne'
    calc
      _ ≤ ε * (τ * B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdB hτ.1) hε.le
      _ = _ := by rw [← hmul]; ring
  apply centeredStep_safe_of_bounds hstep hcentral hposs ht₀ hσ.1 hσ.2 hγ.2
    hδ hδ' hδmax hηmin hη hm hpμ hB.le hdB _ _ _ hrem'
  · exact (le_div_iff₀ (sq_pos_of_pos hB)).mp
      (hτ.2.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)))
  · exact (le_div_iff₀ (sq_pos_of_pos hB)).mp
      (hτ.2.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_left _ _)))
  · exact (le_div_iff₀ (sq_pos_of_pos hB)).mp
      (hτ.2.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_right _ _)))

end FacchineiPang.Chapter11
