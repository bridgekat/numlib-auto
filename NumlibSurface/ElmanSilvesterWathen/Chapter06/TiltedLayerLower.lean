/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter06.TiltedInteriorLayer
import Numlib.Analysis.InnerProductSpace.Calculus.LaplacianLocalMax

/-!
# Elman, Silvester and Wathen, Chapter 6: Lower width of the physical internal layer in Example 6.1.3

This module accompanies Chapter 6 of [elman2014finite]. A subsolution on each side of the
across-layer comparison. Its two longitudinal corrections make it nonpositive on the strip ends.
-/

open Filter InnerProductSpace Set TopologicalSpace
open scoped ContDiff InnerProductSpace Laplacian RealInnerProductSpace Topology

namespace ElmanSilvesterWathen.Chapter06

noncomputable section

local notation "V" => FlowSpace 2
local notation "r" => tiltedLayerCoordinate
local notation "L[" ε "]" => convectionDiffusionOperator ε example_6_1_3.wind

private def transverseBarrier (ε σ : ℝ) (x : V) : ℝ :=
  Real.exp (128 * (σ * r x / Real.sqrt ε - 64)) / 4

private def lowerEdgeBarrier (x : V) : ℝ :=
  Real.exp (-49152 * (x 1 + 3 / 4)) / 4

private def upperEdgeBarrier (x : V) : ℝ :=
  Real.exp (49152 * (x 1 + 1 / 4)) / 4

/-- A subsolution on each side of the across-layer comparison. Its two
longitudinal corrections make it nonpositive on the strip ends. -/
def tiltedLayerLowerBarrier (ε σ : ℝ) : V → ℝ :=
  transverseBarrier ε σ - lowerEdgeBarrier - upperEdgeBarrier

private theorem affineExp_regular (a b c : ℝ) :
    ContDiff ℝ 2 (fun x : V => Real.exp (a * x 0 + b * x 1 + c)) := by
  have h₀ : ContDiff ℝ 2 (fun x : V => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h₁ : ContDiff ℝ 2 (fun x : V => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have ha : ContDiff ℝ 2 (fun x : V => a * x 0) := contDiff_const.mul h₀
  have hb : ContDiff ℝ 2 (fun x : V => b * x 1) := contDiff_const.mul h₁
  exact ((ha.add hb).add contDiff_const).exp

private theorem scaledExp_operator (ε a b c : ℝ) (x : V) :
    L[ε] (fun y : V => Real.exp (a * y 0 + b * y 1 + c) / 4) x =
      (-ε * (a ^ 2 + b ^ 2) - a / 2 + (Real.sqrt 3 / 2) * b) *
        (Real.exp (a * x 0 + b * x 1 + c) / 4) := by
  let f (y : V) := Real.exp (a * y 0 + b * y 1 + c)
  have he : (fun y => f y / 4) = (1 / 4 : ℝ) • f := by
    funext y
    change f y / 4 = (1 / 4 : ℝ) * f y
    ring
  change L[ε] (fun y => f y / 4) x = _
  rw [he, tiltedLayerOperator_smul _ ε (affineExp_regular a b c).contDiffAt,
    tiltedLayer_affineExp_operator]
  ring

private theorem transverseBarrier_affine (ε σ : ℝ) :
    transverseBarrier ε σ = fun x : V =>
      Real.exp (128 * σ * Real.sqrt 3 / Real.sqrt ε * x 0 +
        128 * σ / Real.sqrt ε * x 1 + (128 * σ / Real.sqrt ε - 8192)) / 4 := by
  funext x
  unfold transverseBarrier tiltedLayerCoordinate tiltedStreamlineCoordinate
  congr 2
  ring

private theorem lowerEdgeBarrier_affine :
    lowerEdgeBarrier = fun x : V => Real.exp (0 * x 0 + (-49152) * x 1 - 36864) / 4 := by
  funext x
  unfold lowerEdgeBarrier
  congr 2
  ring

private theorem upperEdgeBarrier_affine :
    upperEdgeBarrier = fun x : V => Real.exp (0 * x 0 + 49152 * x 1 + 12288) / 4 := by
  funext x
  unfold upperEdgeBarrier
  congr 2
  ring

private theorem lowerBarrier_parts_regular (ε σ : ℝ) :
    ContDiff ℝ 2 (transverseBarrier ε σ) ∧ ContDiff ℝ 2 lowerEdgeBarrier ∧
      ContDiff ℝ 2 upperEdgeBarrier := by
  rw [transverseBarrier_affine, lowerEdgeBarrier_affine, upperEdgeBarrier_affine]
  exact ⟨(affineExp_regular _ _ _).div_const _, (affineExp_regular 0 (-49152) (-36864)).div_const _,
    (affineExp_regular _ _ _).div_const _⟩

/-- The interior comparison profile is smooth in physical coordinates. -/
theorem tiltedLayerLowerBarrier_regular (ε σ : ℝ) : ContDiff ℝ 2 (tiltedLayerLowerBarrier ε σ) := by
  obtain ⟨hA, hB, hC⟩ := lowerBarrier_parts_regular ε σ
  exact (hA.sub hB).sub hC

private theorem transverseBarrier_operator {ε σ : ℝ} (hε : 0 < ε) (hs : σ ^ 2 = 1) (x : V) :
    L[ε] (transverseBarrier ε σ) x = -65536 * transverseBarrier ε σ x := by
  rw [transverseBarrier_affine, scaledExp_operator]
  congr 1
  have hn : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.2 hε).ne'
  have hr : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε.le
  have h₃ : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  ring_nf
  rw [hs, h₃, hr]
  ring

private theorem edgeBarriers_operator (ε : ℝ) (x : V) :
    L[ε] lowerEdgeBarrier x = (-ε * 49152 ^ 2 - (Real.sqrt 3 / 2) * 49152) *
      lowerEdgeBarrier x ∧
    L[ε] upperEdgeBarrier x = (-ε * 49152 ^ 2 + (Real.sqrt 3 / 2) * 49152) *
      upperEdgeBarrier x := by
  rw [lowerEdgeBarrier_affine, upperEdgeBarrier_affine]
  constructor
  · have h := scaledExp_operator ε 0 (-49152) (-36864) x
    simp only [sub_eq_add_neg] at h ⊢
    rw [h]
    ring
  · rw [scaledExp_operator]
    ring

private theorem sqrt_three_bounds : 1 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 2 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;> rw [h] <;> norm_num

set_option maxHeartbeats 800000 in
-- The full operator acts on each part of the composite barrier.
private theorem lowerBarrier_operator_neg {ε σ : ℝ} (hε : 0 < ε)
    (hsmall : ε ≤ 1 / 1048576) (hs : σ = -1 ∨ σ = 1) {x : V}
    (hx : 0 < tiltedLayerLowerBarrier ε σ x) : L[ε] (tiltedLayerLowerBarrier ε σ) x < 0 := by
  have hσ : σ ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  obtain ⟨hA, hB, hC⟩ := lowerBarrier_parts_regular ε σ
  obtain ⟨hOpB, hOpC⟩ := edgeBarriers_operator ε x
  have hAB : ContDiffAt ℝ 2 (transverseBarrier ε σ - lowerEdgeBarrier) x :=
    (hA.sub hB).contDiffAt
  rw [tiltedLayerLowerBarrier, tiltedLayerOperator_sub hAB hC.contDiffAt,
    tiltedLayerOperator_sub hA.contDiffAt hB.contDiffAt,
    transverseBarrier_operator hε hσ, hOpB, hOpC]
  have hAn : 0 < transverseBarrier ε σ x := div_pos (Real.exp_pos _) (by norm_num)
  have hBn : 0 ≤ lowerEdgeBarrier x := (div_pos (Real.exp_pos _) (by norm_num)).le
  have hCn : 0 ≤ upperEdgeBarrier x := (div_pos (Real.exp_pos _) (by norm_num)).le
  have hBcoeff : ε * 49152 ^ 2 + (Real.sqrt 3 / 2) * 49152 ≤ 61440 := by
    obtain ⟨_, h3⟩ := sqrt_three_bounds
    linarith only [hsmall, h3]
  have hCcoeff : 0 ≤ -ε * 49152 ^ 2 + (Real.sqrt 3 / 2) * 49152 := by
    obtain ⟨h3, _⟩ := sqrt_three_bounds
    linarith only [hsmall, h3]
  have hBterm := mul_le_mul_of_nonneg_right hBcoeff hBn
  have hCterm := mul_nonneg hCcoeff hCn
  change 0 < transverseBarrier ε σ x - lowerEdgeBarrier x - upperEdgeBarrier x at hx
  linarith only [hAn, hBn, hCn, hBterm, hCterm, hx]

private def comparisonBox (ε : ℝ) : Set V :=
  {x | |r x| ≤ 64 * Real.sqrt ε ∧ x 1 ∈ Icc (-(3 / 4) : ℝ) (-(1 / 4))}

private def comparisonInterior (ε : ℝ) : Set V :=
  {x | |r x| < 64 * Real.sqrt ε ∧ x 1 ∈ Ioo (-(3 / 4) : ℝ) (-(1 / 4))}

private theorem transverse_continuous : Continuous r :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.const_mul _)).add continuous_const

private theorem comparisonBox_closed (ε : ℝ) : IsClosed (comparisonBox ε) :=
  (isClosed_le transverse_continuous.abs continuous_const).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

private theorem comparisonInterior_open (ε : ℝ) : IsOpen (comparisonInterior ε) :=
  (isOpen_lt transverse_continuous.abs continuous_const).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

private theorem comparisonInterior_subset (ε : ℝ) : comparisonInterior ε ⊆ comparisonBox ε :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

private theorem comparisonBox_geometry {ε : ℝ} (hε : 0 < ε) (hes : ε ≤ 1 / 1048576)
    {x : V} (hx : x ∈ comparisonBox ε) :
    x ∈ tiltedLayerSquare ∧ 1 / 8 ≤ x 0 + 1 ∧ 1 / 8 ≤ 1 - x 1 := by
  have hsqrt : Real.sqrt ε ≤ 1 / 1024 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt hε.le]
    exact hes.trans (by norm_num)
  have hr : |r x| ≤ 1 / 16 := hx.1.trans (by linarith)
  have h₀ : -13 / 16 ≤ Real.sqrt 3 * x 0 := by
    have h := (abs_le.mp hr).1
    change -(1 / 16 : ℝ) ≤ x 1 + Real.sqrt 3 * x 0 + 1 at h
    linarith only [h, hx.2.2]
  have h₁ : Real.sqrt 3 * x 0 ≤ 1 / 16 := by
    have h := (abs_le.mp hr).2
    change x 1 + Real.sqrt 3 * x 0 + 1 ≤ 1 / 16 at h
    linarith only [h, hx.2.1]
  have h3 := sqrt_three_bounds.1
  have hx₀ : -(13 / 16 : ℝ) ≤ x 0 := by
    by_contra! hn
    have hm := mul_le_mul_of_nonpos_right h3 (by linarith : x 0 ≤ 0)
    rw [one_mul] at hm
    linarith only [hn, h₀, hm]
  have hx₁ : x 0 ≤ 1 / 16 := by
    by_contra! hn
    have hm := le_mul_of_one_le_left (by linarith : 0 ≤ x 0) h3
    linarith only [hn, h₁, hm]
  exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩,
    by linarith, by linarith [hx.2.2]⟩

private theorem comparisonBox_bounded {ε : ℝ} (hε : 0 < ε) (hes : ε ≤ 1 / 1048576) :
    Bornology.IsBounded (comparisonBox ε) := by
  refine (isCompact_closedBall (0 : V) 2).isBounded.subset (fun x hx => ?_)
  have h := (comparisonBox_geometry hε hes hx).1
  have h₀ := (sq_le_sq₀ (abs_nonneg (x 0)) zero_le_one).2 (abs_le.mpr ⟨h.1.1.le, h.1.2.le⟩)
  have h₁ := (sq_le_sq₀ (abs_nonneg (x 1)) zero_le_one).2 (abs_le.mpr ⟨h.2.1.le, h.2.2.le⟩)
  rw [sq_abs] at h₀ h₁
  rw [Metric.mem_closedBall, dist_zero_right]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  linarith only [h₀, h₁]

private theorem transverseBarrier_le_quarter {ε σ : ℝ} (hε : 0 < ε)
    (hs : σ = -1 ∨ σ = 1) {x : V} (hx : x ∈ comparisonBox ε) :
    transverseBarrier ε σ x ≤ 1 / 4 := by
  have hroot := Real.sqrt_pos.2 hε
  have he : σ * r x ≤ 64 * Real.sqrt ε := by
    rcases hs with h | h
    · rw [h, neg_one_mul]
      exact (neg_le_abs _).trans hx.1
    · rw [h, one_mul]
      exact (le_abs_self _).trans hx.1
  have hp := (div_le_iff₀ hroot).2 he
  unfold transverseBarrier
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem lowerBarrier_le_zero_on_opposite {ε σ : ℝ} (hε : 0 < ε) {x : V}
    (hx : σ * r x = -(64 * Real.sqrt ε)) :
    tiltedLayerLowerBarrier ε σ x ≤ 0 := by
  have hA : transverseBarrier ε σ x = Real.exp (-16384) / 4 := by
    unfold transverseBarrier
    rw [hx]
    congr 2
    field_simp [(Real.sqrt_pos.2 hε).ne']
    ring
  have hB : 0 ≤ lowerEdgeBarrier x := (div_pos (Real.exp_pos _) (by norm_num)).le
  have hC : 0 ≤ upperEdgeBarrier x := (div_pos (Real.exp_pos _) (by norm_num)).le
  by_cases hy : x 1 ≤ -(1 / 2)
  · have he : transverseBarrier ε σ x ≤ lowerEdgeBarrier x := by
      rw [hA, lowerEdgeBarrier]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    change transverseBarrier ε σ x - lowerEdgeBarrier x - upperEdgeBarrier x ≤ 0
    linarith only [he, hC]
  · have he : transverseBarrier ε σ x ≤ upperEdgeBarrier x := by
      rw [hA, upperEdgeBarrier]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    change transverseBarrier ε σ x - lowerEdgeBarrier x - upperEdgeBarrier x ≤ 0
    linarith only [he, hB]

private theorem lowerBarrier_on_innerBand {ε σ : ℝ} (hε : 0 < ε) (hs : σ = -1 ∨ σ = 1)
    {x : V} (hr : |r x| ≤ 8 * Real.sqrt ε)
    (hy : x 1 ∈ Icc (-(17 / 32) : ℝ) (-(15 / 32))) :
    Real.exp (-9216) / 8 ≤ tiltedLayerLowerBarrier ε σ x := by
  have hroot := Real.sqrt_pos.2 hε
  have he : -(8 * Real.sqrt ε) ≤ σ * r x := by
    rcases hs with h | h
    · rw [h, neg_one_mul]
      linarith only [(abs_le.mp hr).2]
    · rw [h, one_mul]
      exact (abs_le.mp hr).1
  have hd := (le_div_iff₀ hroot).2 (show (-8 : ℝ) * Real.sqrt ε ≤ σ * r x from by
    linarith only [he])
  have hA : Real.exp (-9216) / 4 ≤ transverseBarrier ε σ x :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hd]))
      (by norm_num)
  have hB : lowerEdgeBarrier x ≤ Real.exp (-10752) / 4 :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hy.1])) (by norm_num)
  have hC : upperEdgeBarrier x ≤ Real.exp (-10752) / 4 :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hy.2])) (by norm_num)
  have hE : Real.exp (-10752) * 4 ≤ Real.exp (-9216) := by
    have hh : (4 : ℝ) ≤ Real.exp 1536 := by linarith [Real.add_one_le_exp 1536]
    calc
      Real.exp (-10752) * 4 ≤ Real.exp (-10752) * Real.exp 1536 :=
        mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
      _ = Real.exp (-9216) := by rw [← Real.exp_add]; norm_num
  change Real.exp (-9216) / 8 ≤ transverseBarrier ε σ x - lowerEdgeBarrier x - upperEdgeBarrier x
  linarith only [hA, hB, hC, hE]

private theorem comparisonBox_edge {ε σ : ℝ} (hε : 0 < ε) (hs : σ = -1 ∨ σ = 1)
    {u : V → ℝ} {x : V} (hx : x ∈ comparisonBox ε) (hn : x ∉ comparisonInterior ε)
    (hu : 0 ≤ u x) (hfar : σ * r x = 64 * Real.sqrt ε → 1 / 4 ≤ u x) :
    tiltedLayerLowerBarrier ε σ x ≤ u x := by
  have hA := transverseBarrier_le_quarter hε hs hx
  have hB : 0 ≤ lowerEdgeBarrier x := (div_pos (Real.exp_pos _) (by norm_num)).le
  have hC : 0 ≤ upperEdgeBarrier x := (div_pos (Real.exp_pos _) (by norm_num)).le
  change transverseBarrier ε σ x - lowerEdgeBarrier x - upperEdgeBarrier x ≤ u x
  by_cases hb : x 1 = -(3 / 4)
  · have he : lowerEdgeBarrier x = 1 / 4 := by rw [lowerEdgeBarrier, hb]; norm_num
    linarith only [hA, hC, he, hu]
  by_cases ht : x 1 = -(1 / 4)
  · have he : upperEdgeBarrier x = 1 / 4 := by rw [upperEdgeBarrier, ht]; norm_num
    linarith only [hA, hB, he, hu]
  have hI : x 1 ∈ Ioo (-(3 / 4) : ℝ) (-(1 / 4)) :=
    ⟨lt_of_le_of_ne hx.2.1 (Ne.symm hb), lt_of_le_of_ne hx.2.2 ht⟩
  have he : |r x| = 64 * Real.sqrt ε :=
    le_antisymm hx.1 (le_of_not_gt fun h => hn ⟨h, hI⟩)
  have ha : |σ| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hm : |σ * r x| = 64 * Real.sqrt ε := by rw [abs_mul, ha, one_mul, he]
  rcases (abs_eq (by positivity : 0 ≤ 64 * Real.sqrt ε)).mp hm with h | h
  · linarith only [hA, hB, hC, hfar h]
  · exact (lowerBarrier_le_zero_on_opposite hε h).trans hu

private theorem tilted_square_open : IsOpen tiltedLayerSquare :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

set_option maxHeartbeats 1000000 in
-- The maximum is taken on the closed physical comparison box.
private theorem lowerBarrier_le_on_box {ε σ : ℝ} (hε : 0 < ε) (hes : ε ≤ 1 / 1048576)
    (hs : σ = -1 ∨ σ = 1) {u : V → ℝ} (hu : ContDiffOn ℝ 2 u tiltedLayerSquare)
    (heq : ∀ x ∈ tiltedLayerSquare, L[ε] u x = 0)
    (hn : ∀ x ∈ comparisonBox ε, 0 ≤ u x)
    (hfar : ∀ x ∈ comparisonBox ε, σ * r x = 64 * Real.sqrt ε → 1 / 4 ≤ u x) :
    ∀ x ∈ comparisonBox ε, tiltedLayerLowerBarrier ε σ x ≤ u x := by
  intro x hx
  by_contra! hpos
  let f : V → ℝ := tiltedLayerLowerBarrier ε σ - u
  have hK : IsCompact (comparisonBox ε) :=
    Metric.isCompact_of_isClosed_isBounded (comparisonBox_closed ε) (comparisonBox_bounded hε hes)
  have hfc : ContinuousOn f (comparisonBox ε) :=
    (tiltedLayerLowerBarrier_regular ε σ).continuous.continuousOn.sub
      (hu.continuousOn.mono (fun _ h => (comparisonBox_geometry hε hes h).1))
  obtain ⟨z, hz, hzmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hfc
  have hp : 0 < f z := (sub_pos.mpr hpos).trans_le (hzmax hx)
  have hzI : z ∈ comparisonInterior ε := by
    by_contra hzN
    exact hp.not_ge (sub_nonpos.mpr
      (comparisonBox_edge hε hs hz hzN (hn z hz) (hfar z hz)))
  have hloc : IsLocalMax f z := by
    filter_upwards [(comparisonInterior_open ε).mem_nhds hzI] with y hy
    exact hzmax (comparisonInterior_subset ε hy)
  have hzs := (comparisonBox_geometry hε hes hz).1
  have hD : ContDiffAt ℝ 2 u z := hu.contDiffAt (tilted_square_open.mem_nhds hzs)
  have hB := (tiltedLayerLowerBarrier_regular ε σ).contDiffAt (x := z)
  have hC : ContDiffAt ℝ 2 f z := hB.sub hD
  have hl := hloc.laplacian_nonpos hC
  have hopen : 0 < tiltedLayerLowerBarrier ε σ z := by
    have hdiff : 0 < tiltedLayerLowerBarrier ε σ z - u z := hp
    linarith only [hn z hz, hdiff]
  have hstrict : L[ε] f z < 0 := by
    change L[ε] (tiltedLayerLowerBarrier ε σ - u) z < 0
    rw [tiltedLayerOperator_sub hB hD, heq z hzs, sub_zero]
    exact lowerBarrier_operator_neg hε hes hs hopen
  rw [convectionDiffusionOperator, classicalConvection, real_inner_comm,
    inner_gradient_left, hloc.fderiv_eq_zero, zero_apply, add_zero] at hstrict
  exact hstrict.not_ge (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hε.le) hl)

private theorem reduced_on_positive_side {x : V} (h : 0 < r x) :
    example_6_1_3_reduced x = 1 := by
  have ht : -1 < tiltedStreamlineCoordinate x := by
    change 0 < tiltedStreamlineCoordinate x + 1 at h
    linarith only [h]
  simp only [example_6_1_3_reduced, ht, ite_true]

private theorem reduced_on_negative_side {x : V} (h : r x < 0) :
    example_6_1_3_reduced x = 0 := by
  have ht : ¬ -1 < tiltedStreamlineCoordinate x := by
    change tiltedStreamlineCoordinate x + 1 < 0 at h
    linarith only [h]
  simp only [example_6_1_3_reduced, ht, ite_false]

set_option maxHeartbeats 1400000 in
-- Compare on both sides using the physical defect estimate on the two long edges.
/-- At a fixed downstream band, both states mix throughout an inner strip
of width proportional to $sqrt{epsilon}$. The level is independent of
diffusivity, and the barriers use the full tilted elliptic operator. -/
theorem tiltedInteriorLayer_lower_strip {ε : ℝ} (hε : 0 < ε) (hes : ε ≤ 1 / 1048576)
    (u : V → ℝ) (hbound : ∀ x ∈ tiltedLayerSquare, u x ∈ Icc (0 : ℝ) 1)
    (hu : ContDiffOn ℝ 2 u tiltedLayerSquare)
    (hc : ContinuousOn u (tiltedLayerClosedSquare \ tiltedLayerExceptionalPoints))
    (hdata : HasExample613DirichletData u)
    (heq : ∀ x ∈ tiltedLayerSquare, L[ε] u x = 0) {x : V}
    (hr : |r x| ≤ 8 * Real.sqrt ε)
    (hy : x 1 ∈ Icc (-(17 / 32) : ℝ) (-(15 / 32))) :
    Real.exp (-9216) / 8 ≤ u x ∧ Real.exp (-9216) / 8 ≤ 1 - u x := by
  have hroot := Real.sqrt_pos.2 hε
  have hs₀ : 0 < Real.log (32 : ℝ) := Real.log_pos (by norm_num)
  have hs₁ : Real.log (32 : ℝ) ≤ 31 := (Real.log_le_sub_one_of_pos (by norm_num)).trans
    (by norm_num)
  have heps : ε ≤ (1 / 8) / (2 * Real.log (4 * (1 + 1) / (1 / 4))) := by
    rw [show (4 * (1 + 1) / (1 / 4) : ℝ) = 32 by norm_num]
    apply (le_div_iff₀ (by positivity)).2
    have hmul := mul_le_mul_of_nonneg_left hs₁ hε.le
    linarith only [hmul, hes]
  have habs (z : V) (hz : z ∈ tiltedLayerSquare) : |u z| ≤ 1 := by
    obtain ⟨hl, hh⟩ := hbound z hz
    rwa [abs_of_nonneg hl]
  have hside (z : V) (hz : z ∈ comparisonBox ε) (hrz : |r z| = 64 * Real.sqrt ε) :
      |u z - example_6_1_3_reduced z| < 1 / 4 := by
    by_contra! h
    obtain ⟨hS, hL, hT⟩ := comparisonBox_geometry hε hes hz
    have ht := tiltedInteriorLayer_level_strip hε (hes.trans (by norm_num))
      zero_le_one (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num)
      (show (0 : ℝ) < 1 / 8 by norm_num) heps u habs hu hc hdata heq hS hL hT h
    rw [hrz, show (4 * (1 + 1) / (1 / 4) : ℝ) = 32 by norm_num] at ht
    have hc' := mul_le_mul_of_nonneg_right hs₁ hroot.le
    linarith only [ht, hc', hroot]
  have hp (z : V) (hz : z ∈ comparisonBox ε) (hrz : (1 : ℝ) * r z = 64 * Real.sqrt ε) :
      1 / 4 ≤ u z := by
    rw [one_mul] at hrz
    have hplus : 0 < r z := hrz ▸ by positivity
    have h := hside z hz ((abs_of_nonneg hplus.le).trans hrz)
    rw [reduced_on_positive_side hplus] at h
    linarith only [(abs_lt.mp h).1]
  have hm (z : V) (hz : z ∈ comparisonBox ε) (hrz : (-1 : ℝ) * r z = 64 * Real.sqrt ε) :
      1 / 4 ≤ 1 - u z := by
    rw [neg_one_mul] at hrz
    have hminus : r z < 0 := by linarith only [hrz, hroot]
    have h := hside z hz ((abs_of_neg hminus).trans hrz)
    rw [reduced_on_negative_side hminus, sub_zero] at h
    linarith only [(abs_lt.mp h).2]
  let v : V → ℝ := (fun _ => 1) - u
  have hv : ContDiffOn ℝ 2 v tiltedLayerSquare := contDiffOn_const.sub hu
  have hveq (z : V) (hz : z ∈ tiltedLayerSquare) : L[ε] v z = 0 := by
    change L[ε] ((fun _ : V => (1 : ℝ)) - u) z = 0
    have hc₁ : ContDiffAt ℝ 2 (fun _ : V => (1 : ℝ)) z := contDiffAt_const
    rw [tiltedLayerOperator_sub hc₁ (hu.contDiffAt (tilted_square_open.mem_nhds hz)),
      tiltedLayerOperator_const, heq z hz, sub_zero]
  have hbox : x ∈ comparisonBox ε :=
    ⟨hr.trans (by linarith only [hroot]), by linarith [hy.1], by linarith [hy.2]⟩
  have hp' := lowerBarrier_le_on_box hε hes (Or.inr rfl) hu heq
    (fun z hz => (hbound z (comparisonBox_geometry hε hes hz).1).1) hp x hbox
  have hm' := lowerBarrier_le_on_box hε hes (Or.inl rfl) hv hveq
    (fun z hz => sub_nonneg.mpr (hbound z (comparisonBox_geometry hε hes hz).1).2) hm x hbox
  exact ⟨(lowerBarrier_on_innerBand hε (Or.inr rfl) hr hy).trans hp',
    (lowerBarrier_on_innerBand hε (Or.inl rfl) hr hy).trans hm'⟩

end

end ElmanSilvesterWathen.Chapter06
