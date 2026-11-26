/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularP2StarBubbleEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section04

/-! # The physical triangular correction shapes in the convection residual estimator -/

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 Chapter03 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" U "]" => SobolevEuclidean 2 1 2 U
local notation "μ[" U "]" => volume.restrict (U : Set V)

variable {Ω : Opens V} (M : Triangulation Ω) (K : M.elems)

local notation "T" => M.Kopens K
local notation "λ[" a "]" => edgeMeasure (K.val a) (K.val (a + 1))

private theorem inverseChart_vertex (a : Fin 3) :
    (M.linearPart K).symm (K.val a - K.val 0) = referenceTriangleVertex a := by
  nth_rw 1 [← M.affine_referenceTriangleVertex K a]
  exact M.affine_symm K _

private theorem inverseChart_lineMap (a b : Fin 3) (t : ℝ) :
    (M.linearPart K).symm (AffineMap.lineMap (K.val a) (K.val b) t - K.val 0) =
      AffineMap.lineMap (referenceTriangleVertex a) (referenceTriangleVertex b) t := by
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
    ← inverseChart_vertex M K a, ← inverseChart_vertex M K b, ← map_smul, ← map_smul,
    ← map_add]
  congr 1
  module

private theorem baryCoord_lineMap_vertices (a b j : Fin 3) (t : ℝ) :
    baryCoord j (AffineMap.lineMap (referenceTriangleVertex a) (referenceTriangleVertex b) t) =
      (1 - t) * (if j = a then 1 else 0) + t * (if j = b then 1 else 0) := by
  rw [← baryCoord_apply_vertex, ← baryCoord_apply_vertex, AffineMap.lineMap_apply_module]
  fin_cases j
  · simp [baryCoord, PiLp.add_apply, PiLp.smul_apply]
    ring
  · simp [baryCoord, PiLp.add_apply, PiLp.smul_apply]
  · simp [baryCoord, PiLp.add_apply, PiLp.smul_apply]

/-- The quadratic shape at the midpoint of an oriented triangle side. -/
def convectionTriangleMidpointBubble (a : Fin 3) : V → ℝ :=
  stokesTriangleMidpointShape M K a (a + 1)

/-- On the selected side the bubble is $4t(1-t)$. On every other side
it vanishes. The formula uses the physical arclength parameterization. -/
theorem convectionTriangleMidpointBubble_lineMap (a b : Fin 3) (t : ℝ) :
    convectionTriangleMidpointBubble M K a (AffineMap.lineMap (K.val b) (K.val (b + 1)) t) =
      if a = b then 4 * t * (1 - t) else 0 := by
  simp only [convectionTriangleMidpointBubble, stokesTriangleMidpointShape,
    stokesTriangleLocalBarycentric, inverseChart_lineMap, baryCoord_lineMap_vertices]
  fin_cases a <;> fin_cases b <;> norm_num <;> ring

private theorem midpointBubble_contDiff (a : Fin 3) :
    ContDiff ℝ 1 (convectionTriangleMidpointBubble M K a) := by
  exact contDiff_const.mul ((stokesTriangleLocalBarycentric_contDiff M K a).mul
    (stokesTriangleLocalBarycentric_contDiff M K (a + 1)))

/-- The first two midpoint moments are calculated against physical
arclength. The normalized coefficients depend only on the reference
quadratic, so neither depends on the size or angle of the triangle. -/
theorem convectionTriangleMidpointBubble_edge_moments (a : Fin 3) :
    (∫ x, convectionTriangleMidpointBubble M K a x ∂λ[a]) =
        (2 / 3) * ‖K.val (a + 1) - K.val a‖ ∧
    (∫ x, (convectionTriangleMidpointBubble M K a x) ^ 2 ∂λ[a]) =
        (8 / 15) * ‖K.val (a + 1) - K.val a‖ := by
  let b := convectionTriangleMidpointBubble M K a
  have hb : Continuous b := (midpointBubble_contDiff M K a).continuous
  have hline (t : ℝ) :
      b (AffineMap.lineMap (K.val a) (K.val (a + 1)) t) = 4 * t * (1 - t) := by
    exact (convectionTriangleMidpointBubble_lineMap M K a a t).trans (ite_eq_left rfl)
  have h1 : (∫ t in (0 : ℝ)..1, 4 * t * (1 - t)) = 2 / 3 := by
    simp_rw [mul_assoc (4 : ℝ)]
    rw [intervalIntegral.integral_const_mul]
    have h := integral_pow_mul_one_sub_pow 1 1
    norm_num at h ⊢
    rw [h]
    norm_num
  have h2 : (∫ t in (0 : ℝ)..1, (4 * t * (1 - t)) ^ 2) = 8 / 15 := by
    have he : (fun t : ℝ => (4 * t * (1 - t)) ^ 2) =
        fun t => (4 : ℝ) ^ 2 * (t ^ 2 * (1 - t) ^ 2) := by funext t; ring
    rw [he, intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow]
    norm_num
  constructor
  · change (∫ x, b x ∂λ[a]) = _
    rw [integral_edgeMeasure hb.continuousOn]
    simp_rw [hline]
    rw [h1, mul_comm]
  · have hb₂ : Continuous (fun x : V => b x ^ 2) := hb.pow 2
    change (∫ x, (fun y => b y ^ 2) x ∂λ[a]) = _
    rw [integral_edgeMeasure hb₂.continuousOn]
    simp_rw [hline]
    rw [h2, mul_comm]

/-- The midpoint shape stays between zero and one on the open cell. -/
theorem convectionTriangleMidpointBubble_mem_Icc (a : Fin 3) {x : V} (hx : x ∈ M.K K) :
    convectionTriangleMidpointBubble M K a x ∈ Icc (0 : ℝ) 1 := by
  let f (j : Fin 3) := stokesTriangleLocalBarycentric M K j x
  have hn (j) : 0 ≤ f j := (stokesTriangleLocalBarycentric_mem_unit M K hx j).1
  have hsum : f a + f (a + 1) ≤ 1 := by
    have ha : a ≠ a + 1 := by fin_cases a <;> decide
    have h := Finset.sum_le_sum_of_subset_of_nonneg (show {a, a + 1} ⊆ Finset.univ from
      Finset.subset_univ _) (f := f) (fun j _ _ => hn j)
    rw [Finset.sum_insert (by simp [ha]), Finset.sum_singleton,
      stokesTriangleLocalBarycentric_sum M K x] at h
    exact h
  change 0 ≤ 4 * (f a * f (a + 1)) ∧ 4 * (f a * f (a + 1)) ≤ 1
  refine ⟨mul_nonneg (by norm_num) (mul_nonneg (hn a) (hn _)), ?_⟩
  have hs := pow_le_pow_left₀ (add_nonneg (hn a) (hn _)) hsum 2
  nlinarith only [hs, sq_nonneg (f a - f (a + 1))]

/-- Each smooth correction shape is represented by an actual cell Sobolev
function, including its continuous values up to the sides. -/
theorem exists_convectionTriangleCorrectionShape
    (f : V → ℝ) (hf : ContDiff ℝ 1 f) : ∃ v : H[T], fn v =ᵐ[μ[T]] f :=
  ((hf.contDiffOn.contDiffOnClosure (T).isOpen).memSobolevMultiIndex_of_isBounded
    T (M.isBounded_K K) 2).exists_sobolevMultiIndex

/-- Restrict the physical local Sobolev trace to one oriented triangle side. -/
def convectionTriangleCorrectionEdgeTrace (a : Fin 3) : H[T] →L[ℝ] Lp ℝ 2 λ[a] :=
  (Lp.monoMeasureL (edgeMeasure_le_triangleBoundaryMeasure K.1 a)).comp
    ((M.elemTraceFamily K).traceL 2 ENNReal.ofNat_ne_top)

/-- The arclength trace of the cell Sobolev representative agrees with its
continuous pointwise values on that side. -/
theorem convectionTriangleCorrectionEdgeTrace_ae_eq (a : Fin 3) (v : H[T])
    {f : V → ℝ} (hf : ContinuousOn f (closure (T : Set V))) (hv : fn v =ᵐ[μ[T]] f) :
    (convectionTriangleCorrectionEdgeTrace M K a v : V → ℝ) =ᵐ[λ[a]] f := by
  let γ := (M.elemTraceFamily K).traceL 2 ENNReal.ofNat_ne_top
  have hνμ : λ[a] ≤ (M.elemBoundaryData K).σ := edgeMeasure_le_triangleBoundaryMeasure K.1 a
  have htr : (γ v : V → ℝ) =ᵐ[(M.elemBoundaryData K).σ] f :=
    (M.elemTraceFamily K).traceL_ae_eq 2 ENNReal.ofNat_ne_top v f hv hf
  exact (Lp.coeFn_monoMeasureL hνμ (γ v)).trans (htr.filter_mono (ae_mono hνμ))

private theorem triangleSide_subset_frontier (a : Fin 3) :
    segment ℝ (K.val a) (K.val (a + 1)) ⊆ frontier (M.K K) := by
  change _ ⊆ frontier (openTriangle (K.val 0) (K.val 1) (K.val 2))
  rw [openTriangle_eq_rot _ a]
  exact segment_subset_frontier_openTriangle (linearIndependent_rot (M.li K) a)

/-- The cubic center correction contributes no flux pairing on any edge. -/
theorem convectionTriangleCenterBubble_edge_zero (a : Fin 3) :
    stokesTriangleLocalBubble M K =ᵐ[λ[a]] 0 := by
  filter_upwards [ae_mem_segment (K.val a) (K.val (a + 1))] with x hx
  exact stokesTriangleLocalBubble_zero_on_frontier M K (triangleSide_subset_frontier M K a hx)

/-- Different midpoint corrections have disjoint physical edge traces. -/
theorem convectionTriangleMidpointBubble_other_edge_zero {a b : Fin 3} (h : a ≠ b) :
    convectionTriangleMidpointBubble M K a =ᵐ[λ[b]] 0 := by
  filter_upwards [ae_mem_segment (K.val b) (K.val (b + 1))] with x hx
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  rw [convectionTriangleMidpointBubble_lineMap, ite_eq_right h, Pi.zero_apply]

local instance finiteCellVolume : IsFiniteMeasure μ[T] :=
  (M.elemBoundaryData K).isFiniteMeasure_volume_restrict

private theorem shape_integrableOn {f : V → ℝ} (hf : Continuous f) :
    IntegrableOn f (M.K K) volume :=
  (hf.continuousOn.integrableOn_compact (M.isBounded_K K).isCompact_closure).mono_set subset_closure

private theorem triangleArea_pos : 0 < volume.real (M.K K) := by
  have h := stokesTriangleTwiceArea_pos M K
  rw [stokesTriangleTwiceArea_eq_measure] at h
  linarith

private def midpointMeanFactor (a : Fin 3) : ℝ :=
  (∫ x in M.K K, convectionTriangleMidpointBubble M K a x) /
    ((9 / 20) * volume.real (M.K K))

private theorem midpointMeanFactor_bounds (a : Fin 3) :
    0 ≤ midpointMeanFactor M K a ∧ midpointMeanFactor M K a ≤ 20 / 9 := by
  have hA := triangleArea_pos M K
  have hden : 0 < (9 / 20 : ℝ) * volume.real (M.K K) := by positivity
  have hpt : ∀ᵐ x ∂μ[T], convectionTriangleMidpointBubble M K a x ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem (T).isOpen.measurableSet).mono fun _ hx =>
      convectionTriangleMidpointBubble_mem_Icc M K a hx
  have hlow := integral_nonneg_of_ae (hpt.mono fun _ hx => hx.1)
  refine ⟨div_nonneg hlow hden.le, (div_le_iff₀ hden).2 ?_⟩
  let : IsFiniteMeasure (volume.restrict (M.K K)) :=
    isFiniteMeasure_restrict.mpr (M.isBounded_K K).measure_lt_top.ne
  have hup := integral_mono_ae (shape_integrableOn M K (midpointBubble_contDiff M K a).continuous)
    (integrable_const (1 : ℝ)) (hpt.mono fun _ hx => hx.2)
  rw [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at hup
  exact hup.trans_eq (by ring)

/-- Subtracting a multiple of the cubic preserves the midpoint trace and
eliminates its cell volume mean. -/
def convectionTriangleCenteredMidpointBubble (a : Fin 3) : V → ℝ :=
  fun x => convectionTriangleMidpointBubble M K a x -
    midpointMeanFactor M K a * stokesTriangleLocalBubble M K x

private theorem centeredMidpointBubble_contDiff (a : Fin 3) :
    ContDiff ℝ 1 (convectionTriangleCenteredMidpointBubble M K a) :=
  (midpointBubble_contDiff M K a).sub
    (contDiff_const.mul (stokesTriangleLocalBubble_contDiff M K))

/-- The mean-free shape isolates the edge residual from the constant
part of the volume residual in the local solved correction. -/
theorem convectionTriangleCenteredMidpointBubble_integral_zero (a : Fin 3) :
    (∫ x in M.K K, convectionTriangleCenteredMidpointBubble M K a x) = 0 := by
  have hb := shape_integrableOn M K (midpointBubble_contDiff M K a).continuous
  have hc := shape_integrableOn M K (stokesTriangleLocalBubble_contDiff M K).continuous
  have hd : (9 / 20 : ℝ) * volume.real (M.K K) ≠ 0 :=
    (mul_pos (by norm_num) (triangleArea_pos M K)).ne'
  unfold convectionTriangleCenteredMidpointBubble
  rw [integral_sub hb (hc.const_mul _), integral_const_mul, stokesTriangleLocalBubble_integral,
    midpointMeanFactor, div_mul_cancel₀ _ hd, sub_self]

/-- Centering the midpoint shape does not change any of its side traces. -/
theorem convectionTriangleCenteredMidpointBubble_ae_eq (a b : Fin 3) :
    convectionTriangleCenteredMidpointBubble M K a =ᵐ[λ[b]]
      convectionTriangleMidpointBubble M K a := by
  filter_upwards [convectionTriangleCenterBubble_edge_zero M K b] with x hx
  simp only [convectionTriangleCenteredMidpointBubble, hx, Pi.zero_apply, mul_zero, sub_zero]

set_option maxHeartbeats 850000 in
-- Estimate both weak coordinate derivatives in the physical cell measure.
/-- A uniform pointwise derivative bound controls the physical Sobolev
gradient by the square root of twice the cell area. -/
theorem convectionTriangleCorrectionShape_gradNorm_le (v : H[T])
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) (hv : fn v =ᵐ[μ[T]] f) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ M.K K, ‖fderiv ℝ f x‖ ≤ C) :
    gradNorm v ≤ Real.sqrt (2 * volume.real (M.K K)) * C := by
  have hc (j : Fin 2) : ‖weakDeriv v (MultiIndexLE.single j)‖ ^ 2 ≤
      volume.real (M.K K) * C ^ 2 := by
    let z := weakDeriv v (MultiIndexLE.single j)
    have hδ := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn T hf.contDiffOn hv j
    have hpt : ∀ᵐ x ∂μ[T], z x * z x ≤ C ^ 2 := by
      filter_upwards [hδ, ae_restrict_mem (T).isOpen.measurableSet] with x hx hxT
      have hle : |z x| ≤ C := by
        change z x = _ at hx
        rw [hx, ← Real.norm_eq_abs]
        exact ((fderiv ℝ f x).le_opNorm (EuclideanSpace.single j 1)).trans
          (by simpa [EuclideanSpace.single, PiLp.norm_single] using hbound x hxT)
      rw [← pow_two, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    change ‖z‖ ^ 2 ≤ _
    rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
    have hb := integral_mono_ae ((Lp.memLp z).integrable_mul (Lp.memLp z))
      (integrable_const (C ^ 2)) hpt
    rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at hb
    exact hb
  rw [Elliptic.gradNorm_eq_sqrt]
  calc
    _ ≤ Real.sqrt ((2 * volume.real (M.K K)) * C ^ 2) := by
      apply Real.sqrt_le_sqrt
      rw [Fin.sum_univ_two]
      linarith only [hc 0, hc 1]
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * volume.real (M.K K)), Real.sqrt_sq hC]

/-- The center and centered side shapes have a single physical gradient
bound after scaling by the inverse affine chart and cell area. -/
theorem exists_convectionTriangleCorrectionShapes_gradNorm_le :
    ∃ A > 0, ∀ {D : Opens V} (N : Triangulation D) (E : N.elems) (v : H[N.Kopens E]),
      let μE := μ[N.Kopens E]
      let G := A * Real.sqrt (2 * volume.real (N.K E)) *
        ‖(N.linearPart E).symm.toContinuousLinearMap‖
      (fn v =ᵐ[μE] stokesTriangleLocalBubble N E → gradNorm v ≤ G) ∧
      (∀ a : Fin 3, fn v =ᵐ[μE] convectionTriangleCenteredMidpointBubble N E a →
        gradNorm v ≤ G) := by
  obtain ⟨C, hC, hder⟩ := exists_stokesTriangleLocalBubble_fderiv_norm_le
  let A : ℝ := 16 + (20 / 9 + 1) * C
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro D N E v μE G
  let inv := ‖(N.linearPart E).symm.toContinuousLinearMap‖
  have hInv : 0 ≤ inv := norm_nonneg _
  have hAn : 0 ≤ A * inv := mul_nonneg hA.le hInv
  have hform (f : V → ℝ) (hf : ContDiff ℝ 1 f) (hv : fn v =ᵐ[μE] f)
      (hd : ∀ x ∈ N.K E, ‖fderiv ℝ f x‖ ≤ A * inv) : gradNorm v ≤ G :=
    (convectionTriangleCorrectionShape_gradNorm_le N E v hf hv hAn hd).trans_eq
      (by dsimp only [G]; ring)
  constructor
  · intro hv
    refine hform _ (stokesTriangleLocalBubble_contDiff N E) hv (fun x hx => ?_)
    have h : C ≤ A := by dsimp only [A]; linarith
    exact (hder N E hx).trans (mul_le_mul_of_nonneg_right h hInv)
  · intro a hv
    let F := convectionTriangleMidpointBubble N E a
    let H := stokesTriangleLocalBubble N E
    let b := midpointMeanFactor N E a
    have hb := midpointMeanFactor_bounds N E a
    refine hform _ (centeredMidpointBubble_contDiff N E a) hv (fun x hx => ?_)
    have h₁ : DifferentiableAt ℝ F x :=
      (midpointBubble_contDiff N E a).differentiable one_ne_zero x
    have h₂ : DifferentiableAt ℝ H x :=
      (stokesTriangleLocalBubble_contDiff N E).differentiable one_ne_zero x
    change ‖fderiv ℝ (fun y => F y - b * H y) x‖ ≤ A * inv
    rw [fderiv_fun_sub h₁ (h₂.const_mul _), fderiv_const_mul h₂]
    have hmid : ‖fderiv ℝ F x‖ ≤ 16 * inv :=
      stokesTriangleMidpointShape_fderiv_norm_le N E a (a + 1) hx
    have hcent : ‖fderiv ℝ H x‖ ≤ C * inv := hder N E hx
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb.1]
    calc
      _ ≤ 16 * inv + (20 / 9) * (C * inv) :=
        add_le_add hmid (mul_le_mul hb.2 hcent (norm_nonneg _) (by norm_num))
      _ ≤ A * inv := by
        dsimp only [A]
        nlinarith [mul_nonneg hC.le hInv]

/-- The physical polynomial for the center or a mean-free side correction. -/
def convectionTriangleCorrectionShape : Option (Fin 3) → V → ℝ :=
  fun a => a.elim (stokesTriangleLocalBubble M K) (convectionTriangleCenteredMidpointBubble M K)

private theorem correctionShape_contDiff (a : Option (Fin 3)) :
    ContDiff ℝ 1 (convectionTriangleCorrectionShape M K a) := by
  cases a
  · exact stokesTriangleLocalBubble_contDiff M K
  · exact centeredMidpointBubble_contDiff M K _

private theorem correctionShape_zero_vertex (a : Option (Fin 3)) :
    convectionTriangleCorrectionShape M K a (K.val 0) = 0 := by
  have hc : stokesTriangleLocalBubble M K (K.val 0) = 0 :=
    stokesTriangleLocalBubble_zero_on_frontier M K
      (triangleSide_subset_frontier M K 0 (left_mem_segment ℝ _ _))
  cases a with
  | none => exact hc
  | some a =>
    have h := convectionTriangleMidpointBubble_lineMap M K a 0 0
    rw [AffineMap.lineMap_apply_zero] at h
    have hz : convectionTriangleMidpointBubble M K a (K.val 0) = 0 := by
      rw [h]
      split_ifs <;> norm_num
    change convectionTriangleMidpointBubble M K a (K.val 0) -
      midpointMeanFactor M K a * stokesTriangleLocalBubble M K (K.val 0) = 0
    rw [hz, hc, mul_zero, sub_self]

/-- The reference center and side shapes as actual scalar Sobolev functions
on the open physical triangle. -/
def convectionTriangleCorrectionBasis (a : Option (Fin 3)) : H[T] :=
  (exists_convectionTriangleCorrectionShape M K (convectionTriangleCorrectionShape M K a)
    (correctionShape_contDiff M K a)).choose

/-- The physical Sobolev basis functions have the stated polynomial representatives. -/
theorem convectionTriangleCorrectionBasis_fn (a : Option (Fin 3)) :
    fn (convectionTriangleCorrectionBasis M K a) =ᵐ[μ[T]]
      convectionTriangleCorrectionShape M K a :=
  (exists_convectionTriangleCorrectionShape M K (convectionTriangleCorrectionShape M K a)
    (correctionShape_contDiff M K a)).choose_spec

/-- The local space has the cubic center and the quadratic midpoint
correction on each selected physical side. Centering the latter in volume
is a basis change using the cubic. -/
def convectionTriangleCorrectionSpace (active : Finset (Fin 3)) : Submodule ℝ H[T] :=
  Submodule.span ℝ (Set.range fun a : Option {j : Fin 3 // j ∈ active} =>
    convectionTriangleCorrectionBasis M K (a.map Subtype.val))

private theorem correctionSpace_finite (active : Finset (Fin 3)) :
    FiniteDimensional ℝ (convectionTriangleCorrectionSpace M K active) :=
  Module.Finite.span_of_finite ℝ (Set.finite_range _)

private theorem correctionSpace_basis_mem (active : Finset (Fin 3))
    (a : Option {j : Fin 3 // j ∈ active}) :
    convectionTriangleCorrectionBasis M K (a.map Subtype.val) ∈
      convectionTriangleCorrectionSpace M K active :=
  Submodule.subset_span ⟨a, rfl⟩

private theorem correctionSpace_rep {active : Finset (Fin 3)} {v : H[T]}
    (hv : v ∈ convectionTriangleCorrectionSpace M K active) :
    ∃ f : V → ℝ, ContDiff ℝ 1 f ∧ fn v =ᵐ[μ[T]] f ∧ f (K.val 0) = 0 := by
  refine Submodule.span_induction (p := fun w _ =>
    ∃ f : V → ℝ, ContDiff ℝ 1 f ∧ fn w =ᵐ[μ[T]] f ∧ f (K.val 0) = 0) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, correctionShape_contDiff M K _, convectionTriangleCorrectionBasis_fn M K _,
      correctionShape_zero_vertex M K _⟩
  · exact ⟨0, contDiff_const, fn_zero, rfl⟩
  · rintro u w _ _ ⟨f, hf, hu, hz₁⟩ ⟨g, hg, hw, hz₂⟩
    exact ⟨f + g, hf.add hg, (fn_add u w).trans (hu.add hw), by
      simp only [Pi.add_apply, hz₁, hz₂, add_zero]⟩
  · rintro c u _ ⟨f, hf, h₀, hz⟩
    exact ⟨c • f, hf.const_smul c, (fn_smul c u).trans (h₀.const_smul c), by
      simp only [Pi.smul_apply, hz, smul_zero]⟩

set_option maxHeartbeats 1000000 in
-- Compare the pointwise smooth derivative with the physical weak gradient.
private theorem correctionSpace_pos_gradNorm {active : Finset (Fin 3)}
    (v : convectionTriangleCorrectionSpace M K active) (hv : v ≠ 0) :
    0 < gradNorm (v : H[T]) := by
  by_contra! h
  have hzero := le_antisymm h (gradNorm_nonneg (v : H[T]))
  obtain ⟨f, hf, hfv, hfz⟩ := correctionSpace_rep M K v.property
  have hder (j : Fin 2) :
      (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) =ᵐ[μ[T]] 0 := by
    have hz : weakDeriv (v : H[T]) (MultiIndexLE.single j) = 0 := norm_eq_zero.mp
      (le_antisymm ((norm_weakDeriv_single_le_gradNorm (v : H[T]) j).trans_eq hzero)
        (norm_nonneg _))
    have ha := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn T hf.contDiffOn hfv j
    rw [hz] at ha
    exact ha.symm.trans (Lp.coeFn_zero ℝ 2 μ[T])
  have hF : fderiv ℝ f =ᵐ[μ[T]] 0 := by
    filter_upwards [ae_all_iff.mpr hder] with x hx
    have hL : (fderiv ℝ f x).toLinearMap = (0 : V →ₗ[ℝ] ℝ) := by
      apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext
      intro j
      rw [LinearMap.zero_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact hx j
    exact ContinuousLinearMap.ext fun y => DFunLike.congr_fun hL y
  have hpt := Measure.eqOn_open_of_ae_eq hF (T).isOpen
    (hf.continuous_fderiv one_ne_zero).continuousOn continuousOn_const
  obtain ⟨c, hc⟩ := (T).isOpen.exists_is_const_of_fderiv_eq_zero
    (M.convex_K K).isPreconnected (hf.differentiable one_ne_zero).differentiableOn hpt
  have hvtx : K.val 0 ∈ closure (T : Set V) := by
    change K.val 0 ∈ closure (M.K K)
    rw [M.closure_K]
    exact M.vertex_mem_closedK K 0
  have hC : EqOn f (fun _ => c) (closure (T : Set V)) :=
    Set.EqOn.closure (fun x hx => hc x hx) hf.continuous continuous_const
  have hz : c = 0 := (hC hvtx).symm.trans hfz
  have hrep : fn (v : H[T]) =ᵐ[μ[T]] 0 := by
    refine hfv.trans ((ae_restrict_mem (T).isOpen.measurableSet).mono fun x hx => ?_)
    exact (hc x hx).trans hz
  have hvz : (v : H[T]) = 0 := ext_of_fn_ae_eq (hrep.trans fn_zero.symm)
  exact hv (Subtype.ext hvz)

/-- The actual triangular local correction equation has exactly one solution
for every positive diffusivity and all physical cell and side residuals. -/
theorem existsUnique_convectionTriangleCorrection {ε : ℝ} (hε : 0 < ε)
    (r : Lp ℝ 2 μ[T]) (faces : CorrectionFaces T (Fin 3)) (active : Finset (Fin 3)) :
    ∃! v, IsLocalConvectionDiffusionCorrection ε r faces
      (convectionTriangleCorrectionSpace M K active) v := by
  let := correctionSpace_finite M K active
  exact existsUnique_localCorrection_of_pos_gradient hε r faces _ (correctionSpace_pos_gradNorm M K)

/-- The actual local solved correction uses the physical center and active
quadratic side traces. -/
def convectionTriangleCorrection {ε : ℝ} (hε : 0 < ε)
    (r : Lp ℝ 2 μ[T]) (faces : CorrectionFaces T (Fin 3)) (active : Finset (Fin 3)) : H[T] :=
  (existsUnique_convectionTriangleCorrection M K hε r faces active).exists.choose

/-- The assembled local solution satisfies both space membership and all
test equations of the correction. -/
theorem convectionTriangleCorrection_spec {ε : ℝ} (hε : 0 < ε)
    (r : Lp ℝ 2 μ[T]) (faces : CorrectionFaces T (Fin 3)) (active : Finset (Fin 3)) :
    IsLocalConvectionDiffusionCorrection ε r faces (convectionTriangleCorrectionSpace M K active)
      (convectionTriangleCorrection M K hε r faces active) :=
  (existsUnique_convectionTriangleCorrection M K hε r faces active).exists.choose_spec

private theorem correction_volume_pairing (v : H[T]) {f : V → ℝ}
    (hf : fn v =ᵐ[μ[T]] f) (c : ℝ) :
    ⟪Lp.const 2 μ[T] c, weakDeriv v 0⟫_ℝ = c * ∫ x, f x ∂μ[T] := by
  rw [L2.inner_eq_integral_mul, ← integral_const_mul]
  exact integral_congr_ae ((Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ[T]) (c := c)).mul hf)

/-- The actual midpoint Sobolev test has its original quadratic arclength
trace, including after cancellation of the volume mean. -/
theorem convectionTriangleMidpointBasis_trace_ae_eq (a b : Fin 3) :
    (convectionTriangleCorrectionEdgeTrace M K b (convectionTriangleCorrectionBasis M K (some a)) :
      V → ℝ) =ᵐ[λ[b]] convectionTriangleMidpointBubble M K a := by
  have h := convectionTriangleCorrectionEdgeTrace_ae_eq M K b
    (convectionTriangleCorrectionBasis M K (some a))
    (centeredMidpointBubble_contDiff M K a).continuous.continuousOn
    (convectionTriangleCorrectionBasis_fn M K (some a))
  exact h.trans (convectionTriangleCenteredMidpointBubble_ae_eq M K a b)

/-- The squared L² norm of the actual midpoint test trace is $8/15$
times the side length. -/
theorem convectionTriangleMidpointBasis_trace_norm_sq (a : Fin 3) :
    ‖convectionTriangleCorrectionEdgeTrace M K a (convectionTriangleCorrectionBasis M K (some a))‖ ^
      2 = (8 / 15) * ‖K.val (a + 1) - K.val a‖ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul,
    ← (convectionTriangleMidpointBubble_edge_moments M K a).2]
  apply integral_congr_ae
  filter_upwards [convectionTriangleMidpointBasis_trace_ae_eq M K a a] with x hx
  rw [hx, pow_two]

section Tests

variable {ΓD : Set V} (hΓD : MeasurableSet ΓD)
variable (gN : Lp ℝ 2 (M.boundaryMeasure.restrict (frontier (Ω : Set V) \ ΓD)))
variable (U : ∀ J : M.elems, SobolevEuclidean 2 2 2 (M.Kopens J))

local notation "F" => triangulationCorrectionFaces M hΓD gN U K
local notation "q[" a "]" => convectionTriangleCorrectionBasis M K a

private theorem faceTrace_center_eq_zero (a : Fin 3) : (F).trace a q[none] = 0 := by
  change convectionTriangleCorrectionEdgeTrace M K a q[none] = 0
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  exact (convectionTriangleCorrectionEdgeTrace_ae_eq M K a q[none]
    (stokesTriangleLocalBubble_contDiff M K).continuous.continuousOn
    (convectionTriangleCorrectionBasis_fn M K none))
      |>.trans (convectionTriangleCenterBubble_edge_zero M K a)

private theorem faceTrace_midpoint_eq_zero {a b : Fin 3} (hab : a ≠ b) :
    (F).trace b q[some a] = 0 := by
  change convectionTriangleCorrectionEdgeTrace M K b q[some a] = 0
  exact Lp.eq_zero_iff_ae_eq_zero.mpr
    ((convectionTriangleMidpointBasis_trace_ae_eq M K a b).trans
      (convectionTriangleMidpointBubble_other_edge_zero M K hab))

/-- The cubic test reads out the cell mean in the solved correction, as
all natural and interior flux terms vanish against its trace. -/
theorem convectionTriangleCorrection_center_test {ε : ℝ}
    (r : Lp ℝ 2 μ[T]) (active : Finset (Fin 3)) (c : H[T])
    (hc : IsLocalConvectionDiffusionCorrection ε r F
      (convectionTriangleCorrectionSpace M K active) c) :
    ε * Elliptic.dirichletForm T c q[none] =
      elementResidualMean r * ((9 / 20) * volume.real (M.K K)) := by
  have h := hc.2 q[none] (correctionSpace_basis_mem M K active none)
  change ε * Elliptic.dirichletForm T c q[none] =
    localCorrectionLoad ε (elementResidualMean r) F q[none] at h
  rw [h, localCorrectionLoad_apply]
  have hvol := correction_volume_pairing M K q[none] (convectionTriangleCorrectionBasis_fn M K none)
    (elementResidualMean r)
  change _ = elementResidualMean r * ∫ x in M.K K, stokesTriangleLocalBubble M K x at hvol
  simp only [faceTrace_center_eq_zero, inner_zero_right, Finset.sum_const_zero, mul_zero, sub_zero]
  rw [hvol, stokesTriangleLocalBubble_integral]

/-- The mean-free quadratic test reads out a single edge moment in the
actual solved correction. -/
theorem convectionTriangleCorrection_midpoint_test {ε : ℝ} (hε : 0 < ε)
    (r : Lp ℝ 2 μ[T]) {active : Finset (Fin 3)} {c : H[T]}
    (hc : IsLocalConvectionDiffusionCorrection ε r F
      (convectionTriangleCorrectionSpace M K active) c)
    (a : Fin 3) (ha : a ∈ active) :
    Elliptic.dirichletForm T c q[some a] =
      -⟪edgeResidual ((F).data a), (F).trace a q[some a]⟫_ℝ := by
  have h := hc.2 q[some a] (correctionSpace_basis_mem M K active (some ⟨a, ha⟩))
  change ε * Elliptic.dirichletForm T c q[some a] =
    localCorrectionLoad ε (elementResidualMean r) F q[some a] at h
  rw [localCorrectionLoad_apply] at h
  have hvol := correction_volume_pairing M K q[some a]
    (convectionTriangleCorrectionBasis_fn M K (some a))
    (elementResidualMean r)
  change _ = elementResidualMean r *
    ∫ x in M.K K, convectionTriangleCenteredMidpointBubble M K a x at hvol
  rw [convectionTriangleCenteredMidpointBubble_integral_zero, mul_zero] at hvol
  rw [hvol, zero_sub] at h
  have hS : (∑ b, ⟪edgeResidual ((F).data b), (F).trace b q[some a]⟫_ℝ) =
      ⟪edgeResidual ((F).data a), (F).trace a q[some a]⟫_ℝ := by
    apply Finset.sum_eq_single a
    · intro b _ hba
      rw [faceTrace_midpoint_eq_zero M K hΓD gN U (Ne.symm hba), inner_zero_right]
    · simp
  rw [hS, ← mul_neg] at h
  exact (mul_right_inj' hε.ne').mp h

end Tests

end

end ElmanSilvesterWathen.Chapter06
