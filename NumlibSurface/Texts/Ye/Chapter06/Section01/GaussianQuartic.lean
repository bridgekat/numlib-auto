/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Probability.GammaBeta
import NumlibSurface.Texts.Ye.Chapter06.Section01.ProjectionConcentration

/-!
# Ye, Section 6.1.2: Concentration of the transverse fourth-power sum

This module supports the proof of Theorem 6.3(i) of [ye1997interior]. For a uniform direction $v$
on the unit sphere of $\mathbb{R}^{n-1}$ and an orthonormal frame $H$, the fourth-power sum
$\sum_i (Hv)_i^4$ is at most $(13/4)/n$ with probability tending to one. The estimate uses the
independent normal coordinates of a Gaussian vector before normalization.
-/

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix Topology

namespace Ye

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev O (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

private theorem gaussianQuartic_memLp :
    MemLp (fun x : ℝ ↦ x ^ 4) 2 (gaussianReal 0 1) := by
  have h : MemLp id (8 : ℝ≥0∞) (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
  have hpow := h.norm_rpow_div (q := 4) (Or.inl (by norm_num)) (by simp)
  convert hpow using 2
  · rename_i x
    norm_num [Real.norm_eq_abs, Real.rpow_natCast, ← abs_pow,
      abs_of_nonneg (by positivity : 0 ≤ x^4)]
  · apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_div]
    norm_num

private theorem integral_stdGaussianReal_pow_four : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  let a : ℝ := 1/2
  let b : ℝ := 5/2
  have ha : 0 < a := by norm_num [a]
  have hb : 0 < b := by norm_num [b]
  have hm (c : ℝ) : Measurable (gammaPDF c a) := by unfold gammaPDF; fun_prop
  have hf (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF c a x < ∞ :=
    ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top)
  have h₁ : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = ∫ x, x^2 ∂gammaMeasure a a := by
    rw [show gammaMeasure a a = (gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 2)
      from gaussianReal_map_sq.symm, integral_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    ring
  have h₂ : ∫ x : ℝ, x^2 ∂gammaMeasure a a = 3 * ∫ _x : ℝ, (1 : ℝ) ∂gammaMeasure b a := by
    rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul (hm a) (hf a),
      gammaMeasure, integral_withDensity_eq_integral_toReal_smul (hm b) (hf b),
      ← integral_const_mul]
    apply integral_congr_ae
    have hNZ : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
      apply ae_iff.2
      simp [ofPred_eq_eq_singleton]
    filter_upwards [hNZ] with x hx
    simp only [smul_eq_mul, mul_one, gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha ha _),
      ENNReal.toReal_ofReal (gammaPDFReal_nonneg hb ha _)]
    by_cases hxpos : 0 < x
    · simp only [gammaPDFReal, ite_eq_left hxpos.le]
      have hG : Gamma b = (3/4) * Gamma a := by
        dsimp [b, a]
        rw [show (5/2 : ℝ) = (3/2) + 1 by ring, Gamma_add_one (by norm_num),
          show (3/2 : ℝ) = (1/2) + 1 by ring, Gamma_add_one (by norm_num)]
        ring
      have hrate : a ^ b = a ^ a * (1/4) := by
        rw [show b = a + 2 by norm_num [a, b], Real.rpow_add ha, Real.rpow_two]
        norm_num [a]
      have hpow : x ^ (b-1) = x ^ (a-1) * x ^ 2 := by
        rw [show b - 1 = (a - 1) + 2 by norm_num [a, b], Real.rpow_add hxpos, Real.rpow_two]
      rw [hG, hrate, hpow]
      field_simp [ne_of_gt (Gamma_pos_of_pos ha)]
    · have hn : ¬0 ≤ x := by
        intro h
        exact hx (le_antisymm (le_of_not_gt hxpos) h)
      simp [gammaPDFReal, hn]
  rw [h₁, h₂]
  have := isProbabilityMeasure_gammaMeasure hb ha
  simp

private noncomputable def gaussianQuarticVariance : ℝ :=
  Var[(fun x : ℝ ↦ x ^ 4); gaussianReal 0 1]

private theorem gaussianQuarticVariance_nonneg : 0 ≤ gaussianQuarticVariance :=
  variance_nonneg _ _

private theorem stdGaussian_fourth_sum_upper_tail {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 3 < u) :
    (stdGaussian (E n)).real {x | u * (n : ℝ) ≤ ∑ i, (x i) ^ 4} ≤
      gaussianQuarticVariance / ((u - 3) ^ 2 * n) := by
  let μ := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  let S : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i, x i ^ 4
  have hsummand (i : Fin n) : MemLp (fun x : Fin n → ℝ ↦ x i ^ 4) 2 μ :=
    gaussianQuartic_memLp.comp_measurePreserving (measurePreserving_eval _ i)
  have hS : MemLp S 2 μ := by
    simpa only [S] using memLp_finsetSum Finset.univ (fun i _ ↦ hsummand i)
  have hmean : μ[S] = 3 * (n : ℝ) := by
    change (∫ x, ∑ i, x i ^ 4 ∂μ) = _
    rw [integral_finsetSum _ (fun i _ ↦ (hsummand i).integrable (by norm_num))]
    have he (i : Fin n) : (∫ x : Fin n → ℝ, x i ^ 4 ∂μ) = 3 :=
      (integral_comp_eval (μ := fun _ : Fin n ↦ gaussianReal 0 1) (i := i)
        gaussianQuartic_memLp.aestronglyMeasurable).trans integral_stdGaussianReal_pow_four
    simp [he, mul_comm]
  have hvar : Var[S; μ] = n * gaussianQuarticVariance := by
    have hSsum : (∑ i : Fin n, fun x : Fin n → ℝ ↦ x i ^ 4) = S := by
      funext x
      simp [Finset.sum_apply, S]
    rw [← hSsum, variance_sum_pi (fun _ : Fin n ↦ gaussianQuartic_memLp)]
    simp [gaussianQuarticVariance, nsmul_eq_mul]
  have hdev : 0 < (u - 3) * (n : ℝ) :=
    mul_pos (sub_pos.mpr hu) (Nat.cast_pos.mpr hn)
  have htail := meas_ge_le_variance_div_sq hS hdev
  rw [hmean, hvar] at htail
  have hto : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → E n) := by fun_prop
  have hE : MeasurableSet {x : E n | u * (n : ℝ) ≤ ∑ i, (x i) ^ 4} :=
    measurableSet_le measurable_const (by fun_prop)
  rw [Measure.real, ← map_pi_eq_stdGaussian, Measure.map_apply hto hE]
  have hle : (WithLp.toLp 2 : (Fin n → ℝ) → E n) ⁻¹'
      {x | u * (n : ℝ) ≤ ∑ i, (x i) ^ 4} ⊆ {x | (u - 3) * (n : ℝ) ≤ |S x - 3 * n|} := by
    intro x hx
    change u * (n : ℝ) ≤ S x at hx
    exact (by linarith : (u - 3) * (n : ℝ) ≤ S x - 3 * n).trans (le_abs_self _)
  calc
    _ ≤ (ENNReal.ofReal ((n : ℝ) * gaussianQuarticVariance / ((u - 3) * n) ^ 2)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hle).trans htail)
    _ = _ := by
      rw [ENNReal.toReal_ofReal
        (div_nonneg (mul_nonneg (by positivity) gaussianQuarticVariance_nonneg) (sq_nonneg _))]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp [hn', (sub_pos.mpr hu).ne']

private noncomputable def tailEuclidean {k : ℕ} (z : E (k + 1)) : E k :=
  WithLp.toLp 2 (Fin.tail (WithLp.ofLp z))

private theorem measurable_tailEuclidean {k : ℕ} : Measurable (@tailEuclidean k) := by
  unfold tailEuclidean Fin.tail
  fun_prop

private theorem stdGaussian_map_tailEuclidean (k : ℕ) :
    (stdGaussian (E (k + 1))).map tailEuclidean = stdGaussian (E k) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
  let μ (n : ℕ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  have he : MeasurePreserving e (μ (k + 1)) ((gaussianReal 0 1).prod (μ k)) :=
    measurePreserving_piFinSuccAbove (fun _ ↦ gaussianReal 0 1) 0
  have hto {n : ℕ} : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → E n) := by fun_prop
  rw [← map_pi_eq_stdGaussian, Measure.map_map measurable_tailEuclidean hto,
    ← map_pi_eq_stdGaussian]
  have hcomp : (@tailEuclidean k) ∘ WithLp.toLp 2 = (WithLp.toLp 2 ∘ Prod.snd) ∘ e := rfl
  rw [hcomp, ← Measure.map_map (hto.comp measurable_snd) he.measurable, he.map_eq,
    ← Measure.map_map hto measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

private theorem normLp_four_pow {n : ℕ} (x : Fin n → ℝ) :
    ‖WithLp.toLp 4 x‖ ^ 4 = ∑ i, x i ^ 4 := by
  rw [PiLp.norm_eq_sum (by norm_num : 0 < (4 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat, ← abs_pow]
  have he (i : Fin n) : |x i ^ 4| = x i ^ 4 := abs_of_nonneg (by positivity)
  simp only [he]
  have hS : 0 ≤ ∑ i, x i ^ 4 := Finset.sum_nonneg (fun _ _ ↦ by positivity)
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hS]
  norm_num

private theorem projectionFrame_eq_axis_add_tail {k : ℕ} (F : O (k + 1)) (z : E (k + 1)) :
    orthogonalVectorAction F z =
      z 0 • projectionFrameAxis F + projectionFrameComplementIsometry F (tailEuclidean z) := by
  have htail : projectionFrameComplement F *ᵥ Fin.tail (WithLp.ofLp z) =
      F.val *ᵥ Fin.cons 0 (Fin.tail (WithLp.ofLp z)) := by
    ext i
    simp [projectionFrameComplement, mulVec, dotProduct, Fin.sum_univ_succ]
  have hhead : WithLp.ofLp z =
      z 0 • Fin.cons (1 : ℝ) 0 + Fin.cons 0 (Fin.tail (WithLp.ofLp z)) := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail]
  apply WithLp.ofLp_injective 2
  change F.val *ᵥ WithLp.ofLp z =
    z 0 • (F.val *ᵥ Fin.cons 1 0) + projectionFrameComplement F *ᵥ Fin.tail (WithLp.ofLp z)
  conv_lhs => rw [hhead]
  rw [mulVec_add, mulVec_smul, htail]

private noncomputable def fourthRootNat (n : ℕ) : ℝ := √(√(n : ℝ))

private theorem fourthRootNat_nonneg (n : ℕ) : 0 ≤ fourthRootNat n := sqrt_nonneg _

private theorem fourthRootNat_sq (n : ℕ) : fourthRootNat n ^ 2 = √(n : ℝ) :=
  sq_sqrt (sqrt_nonneg _)

private theorem fourthRootNat_pow (n : ℕ) : fourthRootNat n ^ 4 = n := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, fourthRootNat_sq, sq_sqrt (by positivity)]

private theorem projectionFrameAxis_norm_four_le {k : ℕ} (F : O (k + 1)) :
    ‖WithLp.toLp 4 (WithLp.ofLp (projectionFrameAxis F))‖ ≤ 1 := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) zero_le_one
  rw [normLp_four_pow, one_pow]
  calc
    _ ≤ ∑ i, (projectionFrameAxis F i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : ‖projectionFrameAxis F i‖ ≤ 1 :=
        (PiLp.norm_apply_le (projectionFrameAxis F) i).trans_eq (projectionFrameAxis_norm F)
      have hsq : (projectionFrameAxis F i) ^ 2 ≤ 1 := by
        simpa only [Real.norm_eq_abs, sq_abs, one_pow] using
          (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 hi
      nlinarith only [mul_nonneg (sq_nonneg (projectionFrameAxis F i)) (sub_nonneg.mpr hsq)]
    _ = _ := by rw [← EuclideanSpace.real_norm_sq_eq, projectionFrameAxis_norm, one_pow]

private theorem projectionFrame_gaussian_quartic_bound {k : ℕ} (F : O (k + 1))
    (z : E (k + 1))
    (hFourth : (∑ i, (orthogonalVectorAction F z i) ^ 4) ≤ (303 / 100 : ℝ) * (k + 1 : ℕ))
    (hHead : |z 0| ≤ fourthRootNat (k + 1) / 200)
    (hTail : (99 / 100 : ℝ) * (k + 1 : ℕ) ≤ ‖tailEuclidean z‖ ^ 2) :
    (∑ i, (projectionFrameComplementIsometry F (gaussianUnitDirection (tailEuclidean z)) i) ^ 4)
      ≤ (13 / 4 : ℝ) / (k + 1 : ℕ) := by
  let : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let N : ℝ := (k + 1 : ℕ)
  let R := fourthRootNat (k + 1)
  let g := projectionFrameAxis F
  let X := orthogonalVectorAction F z
  let w := projectionFrameComplementIsometry F (tailEuclidean z)
  have hR : 0 ≤ R := fourthRootNat_nonneg _
  have hR₄ : R^4 = N := fourthRootNat_pow _
  have hN : 0 < N := by positivity
  have hwn : 0 < ‖tailEuclidean z‖ := by
    by_contra! h
    have hz : ‖tailEuclidean z‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hTail
    linarith
  have hX : ‖WithLp.toLp 4 (WithLp.ofLp X)‖ ≤ (33 / 25 : ℝ) * R := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
    rw [normLp_four_pow, mul_pow, hR₄]
    exact hFourth.trans (mul_le_mul_of_nonneg_right (by norm_num) hN.le)
  have hw : ‖WithLp.toLp 4 (WithLp.ofLp w)‖ ≤ (53 / 40 : ℝ) * R := by
    have hw' : w = X - z 0 • g := by
      dsimp [X, w, g]
      rw [projectionFrame_eq_axis_add_tail F z]
      abel
    rw [hw', WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.toLp_sub, WithLp.toLp_smul]
    calc
      _ ≤ ‖WithLp.toLp 4 (WithLp.ofLp X)‖ +
          ‖z 0 • WithLp.toLp 4 (WithLp.ofLp g)‖ := norm_sub_le _ _
      _ ≤ (33 / 25 : ℝ) * R + R / 200 := by
        rw [norm_smul, Real.norm_eq_abs]
        refine add_le_add hX ?_
        exact (mul_le_mul_of_nonneg_left (projectionFrameAxis_norm_four_le F) (abs_nonneg _)).trans
          (by simpa using hHead)
      _ = _ := by ring
  have hw₄ := pow_le_pow_left₀ (norm_nonneg _) hw 4
  rw [normLp_four_pow, mul_pow, hR₄] at hw₄
  have htail₄ : ((99 / 100 : ℝ) * N) ^ 2 ≤ ‖tailEuclidean z‖ ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact (sq_le_sq₀ (by positivity) (sq_nonneg _)).2 hTail
  simp only [gaussianUnitDirection, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    mul_pow, ← Finset.mul_sum]
  rw [inv_pow, inv_mul_eq_div]
  apply (div_le_iff₀ (pow_pos hwn _)).2
  have hcoef : ((53 / 40 : ℝ) ^4) * N ≤ ((13 / 4 : ℝ) / N) * ((99 / 100 : ℝ) * N) ^ 2 := by
    have he : (13 / 4 : ℝ) / N * ((99 / 100 : ℝ) * N) ^ 2 =
        (13 / 4 : ℝ) * (99 / 100 : ℝ) ^2 * N := by field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right (by norm_num) hN.le
  exact hw₄.trans (hcoef.trans (mul_le_mul_of_nonneg_left htail₄ (by positivity)))

private noncomputable def quarticFailureBound (k : ℕ) : ℝ :=
  (gaussianQuarticVariance / ((303 / 100 : ℝ) - 3) ^ 2) / (k + 1 : ℕ) +
    (gaussianSquareVariance / (1 - (199 / 200 : ℝ)) ^ 2) / k +
    2 * Real.exp (-(√((k + 1 : ℕ) : ℝ) / 80000))

/-- A bound on the sum of fourth powers in a transverse frame is measurable. -/
theorem measurableSet_projectionFrameFourth_le {k : ℕ} (F : O (k + 1)) (y : ℝ) :
    MeasurableSet {v : E k | (∑ i, (projectionFrameComplementIsometry F v i) ^ 4) ≤ y} := by
  have hF := (projectionFrameComplementIsometry F).continuous
  apply measurableSet_le _ measurable_const
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact ((PiLp.continuous_apply 2 _ i).comp hF).measurable.pow_const 4

private theorem frameFourth_compl_le {k : ℕ} (hk : 200 ≤ k) (F : O (k + 1)) :
    (gaussianSphereLaw k).real {v | (13 / 4 : ℝ) / (k + 1 : ℕ) <
      ∑ i, (projectionFrameComplementIsometry F v i) ^ 4} ≤ quarticFailureBound k := by
  let μ := stdGaussian (E (k + 1))
  let ν := stdGaussian (E k)
  let N : ℝ := (k + 1 : ℕ)
  let c : ℝ := (13 / 4 : ℝ) / N
  let A := {z : E (k + 1) | (303 / 100 : ℝ) * N ≤ ∑ i, (orthogonalVectorAction F z i) ^ 4}
  let B := {z : E (k + 1) | fourthRootNat (k + 1) / 200 ≤ |z 0|}
  let C := {z : E (k + 1) | ‖tailEuclidean z‖ ^ 2 ≤ (199 / 200 : ℝ) * k}
  let S := {v : E k | c < ∑ i, (projectionFrameComplementIsometry F v i) ^ 4}
  have hS : MeasurableSet S := by
    have hm := (measurableSet_projectionFrameFourth_le F c).compl
    simpa only [Set.compl_ofPred, not_le] using hm
  have ht := measurable_tailEuclidean (k := k)
  have hn : 0 < k := by omega
  have hboundA : μ.real A ≤ gaussianQuarticVariance / (((303 / 100 : ℝ)-3) ^ 2 * N) := by
    have hF : Measurable (orthogonalVectorAction F) := by
      rw [show orthogonalVectorAction F = ⇑(Matrix.unitaryLinearIsometryEquiv F.property)
        from funext (orthogonalVectorAction_eq_isometry F)]
      exact (Matrix.unitaryLinearIsometryEquiv F.property).continuous.measurable
    have hmap : μ.map (orthogonalVectorAction F) = μ := by
      rw [show orthogonalVectorAction F = ⇑(Matrix.unitaryLinearIsometryEquiv F.property)
        from funext (orthogonalVectorAction_eq_isometry F)]
      exact stdGaussian_map _
    have hE : MeasurableSet {x : E (k + 1) | (303 / 100 : ℝ) * N ≤ ∑ i, (x i) ^ 4} :=
      measurableSet_le measurable_const (by fun_prop)
    change μ.real (orthogonalVectorAction F ⁻¹'
      {x : E (k + 1) | (303 / 100 : ℝ) * N ≤ ∑ i, (x i) ^ 4}) ≤ _
    rw [Measure.real, ← Measure.map_apply hF hE, hmap]
    exact stdGaussian_fourth_sum_upper_tail (by omega) (by norm_num)
  have hboundB : μ.real B ≤ 2 * Real.exp (-(√N / 80000)) := by
    let L : StrongDual ℝ (E (k + 1)) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (k + 1) ↦ ℝ) 0
    have hL : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z ↦ ?_)
      change ‖z 0‖ ≤ 1 * ‖z‖
      simpa only [one_mul] using PiLp.norm_apply_le z 0
    have hx := stdGaussian_dual_abs_tail L hL
      (t := fourthRootNat (k + 1) / 200) (div_nonneg (fourthRootNat_nonneg _) (by norm_num))
    have he : -((fourthRootNat (k + 1) / 200) ^ 2) / 2 = -(√N / 80000) := by
      rw [div_pow, fourthRootNat_sq]
      dsimp [N]
      ring
    rw [he] at hx
    exact hx
  have hboundC : μ.real C ≤ gaussianSquareVariance / ((1 - (199 / 200 : ℝ)) ^ 2 * k) := by
    have hE : MeasurableSet {x : E k | ‖x‖^2 ≤ (199 / 200 : ℝ) * k} :=
      measurableSet_le (by fun_prop) measurable_const
    change μ.real (tailEuclidean ⁻¹' {x : E k | ‖x‖^2 ≤ (199 / 200 : ℝ) * k}) ≤ _
    rw [Measure.real, ← Measure.map_apply ht hE]
    change ((stdGaussian (E (k + 1))).map tailEuclidean
      {x : E k | ‖x‖^2 ≤ (199 / 200 : ℝ) * k}).toReal ≤ _
    rw [stdGaussian_map_tailEuclidean]
    exact stdGaussian_norm_sq_lower_tail hn (by norm_num)
  have hinc : (gaussianUnitDirection ∘ tailEuclidean) ⁻¹' S ⊆ (A ∪ B) ∪ C := by
    intro z hz
    by_contra h
    have hA : z ∉ A := fun hzA ↦ h (Or.inl (Or.inl hzA))
    have hB : z ∉ B := fun hzB ↦ h (Or.inl (Or.inr hzB))
    have hC : z ∉ C := fun hzC ↦ h (Or.inr hzC)
    have hA' : (∑ i, (orthogonalVectorAction F z i) ^ 4) ≤ (303 / 100 : ℝ) * N :=
      le_of_lt (lt_of_not_ge hA)
    have hB' : |z 0| ≤ fourthRootNat (k + 1) / 200 := le_of_lt (lt_of_not_ge hB)
    have hk' : (200 : ℝ) ≤ k := by exact_mod_cast hk
    have hC' : (99 / 100 : ℝ) * N ≤ ‖tailEuclidean z‖^2 := by
      have hl : (199 / 200 : ℝ) * k ≤ ‖tailEuclidean z‖^2 := le_of_lt (lt_of_not_ge hC)
      dsimp [N]
      push_cast
      linarith
    exact (not_lt_of_ge (projectionFrame_gaussian_quartic_bound F z hA' hB' hC')) hz
  change (ν.map gaussianUnitDirection).real S ≤ _
  rw [show ν = μ.map tailEuclidean from (stdGaussian_map_tailEuclidean k).symm,
    Measure.map_map measurable_gaussianUnitDirection ht, Measure.real,
    Measure.map_apply (measurable_gaussianUnitDirection.comp ht) hS]
  change μ.real ((gaussianUnitDirection ∘ tailEuclidean) ⁻¹' S) ≤ _
  calc
    _ ≤ μ.real ((A ∪ B) ∪ C) := measureReal_mono hinc
    _ ≤ (μ.real A + μ.real B) + μ.real C :=
      (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)
    _ ≤ _ := by
      unfold quarticFailureBound
      rw [div_mul_eq_div_div] at hboundA hboundC
      linarith only [hboundA, hboundB, hboundC]

/-- Uniform transverse directions in an orthogonal frame have fourth-power
sum at most `(13 / 4)/n` with high probability in ambient dimension `n`. -/
theorem gaussianSphereLaw_frameFourth_highProbability (F : ∀ k, O (k + 1)) :
    Tendsto (fun k ↦ (gaussianSphereLaw k).real {v |
      (∑ i, (projectionFrameComplementIsometry (F k) v i) ^ 4) ≤ (13 / 4 : ℝ) / (k + 1 : ℕ)})
        atTop (𝓝 1) := by
  have hA : Tendsto (fun k : ℕ ↦
      (gaussianQuarticVariance / ((303 / 100 : ℝ) - 3) ^ 2) / (k + 1 : ℕ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
  have hB : Tendsto (fun k : ℕ ↦
      (gaussianSquareVariance / (1 - (199 / 200 : ℝ)) ^ 2) / k) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hC : Tendsto (fun k : ℕ ↦ 2 * Real.exp (-(√((k + 1 : ℕ) : ℝ) / 80000))) atTop (𝓝 0) := by
    have hN : Tendsto (fun k : ℕ ↦ √((k + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hz := (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp
        (hN.atTop_div_const (by norm_num : 0 < (80000 : ℝ))))).const_mul 2
    simpa using hz
  have hlim : Tendsto quarticFailureBound atTop (𝓝 0) := by
    change Tendsto (fun k ↦ quarticFailureBound k) atTop (𝓝 0)
    simpa only [quarticFailureBound, add_zero] using (hA.add hB).add hC
  have hlow : Tendsto (fun k ↦ 1 - quarticFailureBound k) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop (200 : ℕ)] with k hk
  have hb := frameFourth_compl_le hk (F k)
  let S := {v : E k |
      (∑ i, (projectionFrameComplementIsometry (F k) v i) ^ 4) ≤ (13 / 4 : ℝ) / (k + 1 : ℕ)}
  have hS : MeasurableSet S := measurableSet_projectionFrameFourth_le (F k) _
  have he : {v : E k | (13 / 4 : ℝ) / (k + 1 : ℕ) <
      ∑ i, (projectionFrameComplementIsometry (F k) v i) ^ 4} = Sᶜ := by
    ext v
    simp [S]
  rw [he] at hb
  rw [measureReal_compl hS, probReal_univ] at hb
  change 1 - quarticFailureBound k ≤ (gaussianSphereLaw k).real S
  linarith

end Ye
