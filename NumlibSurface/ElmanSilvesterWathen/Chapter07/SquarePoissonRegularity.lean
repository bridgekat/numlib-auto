/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.WeightedSquareSine
import Numlib.Analysis.Fourier.Series.CosineBasis
import Numlib.Analysis.PDE.Elliptic.Regularity
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Elman, Silvester and Wathen, Chapter 7: Square Dirichlet regularity for Poisson and its nonnegative shifts

This module accompanies Chapter 7 of [elman2014finite]. Products of the two coordinate functions
integrate as interval products on the unit square.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "μG" => volume.restrict (G : Set V)
local notation "μI" => volume.restrict (Ioo (0 : ℝ) 1)

/-- Products of the two coordinate functions integrate as interval products on the unit square. -/
theorem unitSquare_integral_product (f g : ℝ → ℝ) :
    (∫ x : V, f (x 0) * g (x 1) ∂μG) =
      (∫ r, f r ∂μI) * (∫ s, g s ∂μI) := by
  let e : V ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    (MeasurableEquiv.finTwoArrow (α := ℝ))
  have hp₀ : MeasurePreserving e (volume : Measure V) (volume : Measure (ℝ × ℝ)) :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hp : MeasurePreserving e μG ((μI).prod μI) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hp₀.restrict_preimage (measurableSet_Ioo.prod measurableSet_Ioo)
  calc
    _ = ∫ p : ℝ × ℝ, f p.1 * g p.2 ∂((μI).prod μI) :=
      hp.integral_comp' (fun p : ℝ × ℝ => f p.1 * g p.2)
    _ = _ := integral_prod_mul f g

/-- The positive frequency used by a unit-interval sine or cosine mode. -/
def poissonSquareFrequency (k : ℕ) : ℝ := ((k : ℝ) + 1) * Real.pi

/-- The normalized positive-frequency sine or cosine on the unit interval. -/
def poissonSquareAxisMode (cosine : Bool) (k : ℕ) (x : ℝ) : ℝ :=
  if cosine then Real.sqrt 2 * Real.cos (poissonSquareFrequency k * x) else sinUnitFun k x

/-- Interval sine modes and positive-frequency cosine modes are orthonormal. -/
theorem poissonSquareAxisMode_mul_integral (cosine : Bool) (j k : ℕ) :
    (∫ t, poissonSquareAxisMode cosine j t * poissonSquareAxisMode cosine k t ∂μI) =
      if j = k then 1 else 0 := by
  cases cosine
  · rw [← inner_sinUnitLp]
    symm
    rw [L2.inner_eq_integral_mul]
    exact integral_congr_ae ((coeFn_sinUnitLp j).mul (coeFn_sinUnitLp k))
  · have hcos := integral_cos_mul_cos_unit (m := j + 1) (n := k + 1)
      (Nat.succ_pos j) (Nat.succ_pos k)
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_left_inj] at hcos
    calc
      _ = 2 * (∫ t, Real.cos (poissonSquareFrequency j * t) *
          Real.cos (poissonSquareFrequency k * t) ∂μI) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        refine Eventually.of_forall fun t => ?_
        simp only [poissonSquareAxisMode, ite_true]
        have hr := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        linear_combination
          (Real.cos (poissonSquareFrequency j * t) * Real.cos (poissonSquareFrequency k * t)) * hr
      _ = _ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
        rw [poissonSquareFrequency, poissonSquareFrequency, hcos]
        split_ifs <;> norm_num

/-- Tensor products of normalized unit-interval trigonometric modes. -/
def poissonSquareMode (a b : Bool) (j : ℕ × ℕ) (x : V) : ℝ :=
  poissonSquareAxisMode a j.1 (x 0) * poissonSquareAxisMode b j.2 (x 1)

private theorem poissonSquareMode_eq_two_sine (j : ℕ × ℕ) (x : V) :
    poissonSquareMode false false j x = 2 * weightedSquareSine 1 0 j.1 j.2 x := by
  change poissonSquareMode false false j x =
    2 * ((Real.exp (((0 : V) 0 / (2 * 1)) * x 0) *
      Real.sin (((j.1 : ℝ) + 1) * Real.pi * x 0)) *
      (Real.exp (((0 : V) 1 / (2 * 1)) * x 1) *
        Real.sin (((j.2 : ℝ) + 1) * Real.pi * x 1)))
  simp only [PiLp.zero_apply, zero_div, zero_mul, Real.exp_zero, one_mul,
    poissonSquareMode, poissonSquareAxisMode, Bool.false_eq_true, ite_false, sinUnitFun]
  have ht := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linear_combination (Real.sin (((j.1 : ℝ) + 1) * Real.pi * x 0) *
    Real.sin (((j.2 : ℝ) + 1) * Real.pi * x 1)) * ht

/-- Uniform pointwise amplitude of a normalized axis mode. -/
theorem poissonSquareAxisMode_bound (a : Bool) (j : ℕ) (t : ℝ) :
    ‖poissonSquareAxisMode a j t‖ ≤ Real.sqrt 2 := by
  cases a <;> simp only [poissonSquareAxisMode, Bool.false_eq_true, ite_false, ite_true,
    sinUnitFun, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  · exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)).trans_eq
      (mul_one _)
  · exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.sqrt_nonneg _)).trans_eq
      (mul_one _)

private theorem poissonSquareMode_memLp (a b : Bool) (j : ℕ × ℕ) :
    MemLp (poissonSquareMode a b j) 2 μG := by
  let : IsFiniteMeasure μG :=
    (rectangularCavityBoundaryData zero_lt_one zero_lt_one).isFiniteMeasure_volume_restrict
  have hc (a : Bool) (k : ℕ) : Continuous (poissonSquareAxisMode a k) := by
    change Continuous (fun t : ℝ => poissonSquareAxisMode a k t)
    cases a <;> simp only [poissonSquareAxisMode, Bool.false_eq_true, ite_false, ite_true]
    · exact continuous_sinUnitFun k
    · fun_prop
  have h : Continuous (poissonSquareMode a b j) :=
    ((hc a j.1).comp (EuclideanSpace.proj 0).continuous).mul
      ((hc b j.2).comp (EuclideanSpace.proj 1).continuous)
  apply MemLp.of_bound h.aestronglyMeasurable 2
  refine Eventually.of_forall fun x => ?_
  rw [poissonSquareMode, norm_mul]
  exact (mul_le_mul (poissonSquareAxisMode_bound a j.1 (x 0))
    (poissonSquareAxisMode_bound b j.2 (x 1)) (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (by norm_num))

/-- The trigonometric tensor modes as physical square volume classes. -/
def poissonSquareModeLp (a b : Bool) (j : ℕ × ℕ) : poissonL2 G :=
  (poissonSquareMode_memLp a b j).toLp (poissonSquareMode a b j)

/-- Each volume class has its displayed continuous tensor representative. -/
theorem poissonSquareModeLp_ae_eq (a b : Bool) (j : ℕ × ℕ) :
    (poissonSquareModeLp a b j : V → ℝ) =ᵐ[μG] poissonSquareMode a b j :=
  (poissonSquareMode_memLp a b j).coeFn_toLp

/-- Each fixed choice of sine or cosine in the two coordinates is orthonormal. -/
theorem orthonormal_poissonSquareModeLp (a b : Bool) :
    Orthonormal ℝ (poissonSquareModeLp a b) := by
  apply orthonormal_iff_ite.2
  intro j k
  rw [poissonL2_inner]
  calc
    _ = ∫ x : V, (poissonSquareAxisMode a j.1 (x 0) * poissonSquareAxisMode a k.1 (x 0)) *
          (poissonSquareAxisMode b j.2 (x 1) * poissonSquareAxisMode b k.2 (x 1)) ∂μG := by
        apply integral_congr_ae
        filter_upwards [poissonSquareModeLp_ae_eq a b j,
          poissonSquareModeLp_ae_eq a b k] with x hj hk
        rw [hj, hk, poissonSquareMode, poissonSquareMode]
        ring
    _ = _ := by
        let f (t : ℝ) := poissonSquareAxisMode a j.1 t * poissonSquareAxisMode a k.1 t
        let g (t : ℝ) := poissonSquareAxisMode b j.2 t * poissonSquareAxisMode b k.2 t
        change (∫ x, f (x 0) * g (x 1) ∂μG) = _
        rw [unitSquare_integral_product]
        simp only [f, g, poissonSquareAxisMode_mul_integral, Prod.ext_iff]
        split_ifs <;> simp_all

open SobolevMultiIndex

local notation "H₂" => SobolevEuclidean 2 2 2 G
local notation "B" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)

/-- The Dirichlet Laplace eigenvalue of a unit-square sine mode. -/
def poissonSquareModeEigenvalue (j : ℕ × ℕ) : ℝ :=
  poissonSquareFrequency j.1 ^ 2 + poissonSquareFrequency j.2 ^ 2

/-- Each positive sine frequency is at least one. -/
theorem poissonSquareFrequency_one_le (j : ℕ) : 1 ≤ poissonSquareFrequency j := by
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  simpa only [poissonSquareFrequency, one_mul] using
    (mul_le_mul hj hπ zero_le_one (by positivity))

private theorem poissonSquareModeEigenvalue_one_le (j : ℕ × ℕ) :
    1 ≤ poissonSquareModeEigenvalue j := by
  have h := pow_le_pow_left₀ zero_le_one (poissonSquareFrequency_one_le j.1) 2
  simp only [one_pow] at h
  exact h.trans (le_add_of_nonneg_right (sq_nonneg _))

/-- Coefficient of the opposite trigonometric mode after one derivative. -/
def axisModeDerivativeCoefficient (a : Bool) (j : ℕ) : ℝ :=
  if a then -poissonSquareFrequency j else poissonSquareFrequency j

/-- Differentiation flips sine and cosine and multiplies by the signed frequency. -/
theorem poissonSquareAxisMode_hasDerivAt (a : Bool) (j : ℕ) (x : ℝ) :
    HasDerivAt (poissonSquareAxisMode a j)
      (axisModeDerivativeCoefficient a j * poissonSquareAxisMode (!a) j x) x := by
  let freq := poissonSquareFrequency j
  have hfreq : HasDerivAt (fun t : ℝ => freq * t) freq x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul freq
  cases a
  · change HasDerivAt (fun t : ℝ => Real.sqrt 2 * Real.sin (freq * t))
      (freq * (Real.sqrt 2 * Real.cos (freq * x))) x
    convert ((Real.hasDerivAt_sin (freq * x)).comp x hfreq).const_mul (Real.sqrt 2) using 1
    · rfl
    · ring
  · change HasDerivAt (fun t : ℝ => Real.sqrt 2 * Real.cos (freq * t))
      (-freq * (Real.sqrt 2 * Real.sin (freq * x))) x
    convert ((Real.hasDerivAt_cos (freq * x)).comp x hfreq).const_mul (Real.sqrt 2) using 1
    · rfl
    · ring

set_option maxHeartbeats 1000000 in
-- Elaborate the smooth coordinate functions and the trigonometric compositions.
/-- Every square tensor mode is smooth in physical coordinates. -/
theorem poissonSquareMode_contDiff {q : ℕ∞} (a b : Bool) (j : ℕ × ℕ) :
    ContDiff ℝ q (poissonSquareMode a b j) := by
  have h (a : Bool) (k : ℕ) : ContDiff ℝ q (poissonSquareAxisMode a k) := by
    have hk : ContDiff ℝ q (fun t : ℝ => poissonSquareFrequency k * t) :=
      contDiff_const.mul contDiff_id
    cases a
    · change ContDiff ℝ q (fun t : ℝ => Real.sqrt 2 * Real.sin (poissonSquareFrequency k * t))
      exact contDiff_const.mul (Real.contDiff_sin.comp hk)
    · change ContDiff ℝ q (fun t : ℝ => Real.sqrt 2 * Real.cos (poissonSquareFrequency k * t))
      exact contDiff_const.mul (Real.contDiff_cos.comp hk)
  exact ((h a j.1).comp (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).contDiff).mul
    ((h b j.2).comp (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).contDiff)

private def squareModeFlipped (a b : Bool) (d : Fin 2) : Bool × Bool :=
  if d = 0 then (!a, b) else (a, !b)

private def squareModeDerivativeCoefficient (a b : Bool) (d : Fin 2) (j : ℕ × ℕ) : ℝ :=
  if d = 0 then axisModeDerivativeCoefficient a j.1 else axisModeDerivativeCoefficient b j.2

private theorem abs_squareModeDerivativeCoefficient (a b : Bool) (d : Fin 2) (j : ℕ × ℕ) :
    |squareModeDerivativeCoefficient a b d j| =
      if d = 0 then poissonSquareFrequency j.1 else poissonSquareFrequency j.2 := by
  have h (k : ℕ) : 0 ≤ poissonSquareFrequency k :=
    zero_le_one.trans (poissonSquareFrequency_one_le k)
  fin_cases d <;> cases a <;> cases b <;>
    simp [squareModeDerivativeCoefficient, axisModeDerivativeCoefficient, abs_of_nonneg (h _)]

private theorem poissonSquareMode_hasWeakSingle (a b : Bool) (d : Fin 2) (j : ℕ × ℕ) :
    let e := squareModeFlipped a b d
    HasWeakIteratedLineDerivOn ![EuclideanSpace.single d (1 : ℝ)] (poissonSquareMode a b j)
      (squareModeDerivativeCoefficient a b d j • poissonSquareMode e.1 e.2 j) G volume := by
  intro e
  have hf : ContDiffOn ℝ 1 (poissonSquareMode a b j) (G : Set V) :=
    (poissonSquareMode_contDiff (q := 1) a b j).contDiffOn
  have h := hf.hasWeakIteratedLineDerivOn_single G d
  refine h.congr_ae (EventuallyEq.refl _ _) (Eventually.of_forall fun x => ?_)
  have hu := square_product_coordinate_partials (poissonSquareAxisMode_hasDerivAt a j.1 (x 0))
    (poissonSquareAxisMode_hasDerivAt b j.2 (x 1))
  have hd : d = 0 ∨ d = 1 := by omega
  rcases hd with rfl | rfl
  · exact hu.1.trans (by
      simp only [e, squareModeFlipped, squareModeDerivativeCoefficient, ite_true,
        poissonSquareMode, Pi.smul_apply, smul_eq_mul]
      ring)
  · exact hu.2.trans (by
      simp only [e, squareModeFlipped, squareModeDerivativeCoefficient, one_ne_zero, ite_false,
        poissonSquareMode, Pi.smul_apply, smul_eq_mul]
      ring)

/-- The normalized sine product as a second-order Sobolev function. -/
def poissonSquareSineH2 (j : ℕ × ℕ) : H₂ := (2 : ℝ) • weightedSquareSineH2 1 0 j.1 j.2

/-- The Sobolev sine product agrees with its normalized continuous representative. -/
theorem poissonSquareSineH2_ae_eq (j : ℕ × ℕ) :
    fn (poissonSquareSineH2 j) =ᵐ[μG] poissonSquareMode false false j := by
  filter_upwards [fn_smul (2 : ℝ) (weightedSquareSineH2 1 0 j.1 j.2),
    weightedSquareSineH2_ae_eq 1 0 j.1 j.2] with x hs hx
  change fn ((2 : ℝ) • weightedSquareSineH2 1 0 j.1 j.2) x = _
  rw [hs]
  change 2 * fn (weightedSquareSineH2 1 0 j.1 j.2) x = _
  rw [hx, poissonSquareMode_eq_two_sine]

private theorem poissonSquareModeLp_smul_ae_eq (a b : Bool) (j : ℕ × ℕ) (c : ℝ) :
    (⇑(c • poissonSquareModeLp a b j) : V → ℝ) =ᵐ[μG] c • poissonSquareMode a b j := by
  filter_upwards [Lp.coeFn_smul c (poissonSquareModeLp a b j), poissonSquareModeLp_ae_eq a b j]
    with x hc hx
  simp only [hc, Pi.smul_apply, hx]

private theorem abs_squareModeDerivativeCoefficient_le (a b : Bool) (d : Fin 2)
    (j : ℕ × ℕ) : |squareModeDerivativeCoefficient a b d j| ≤ poissonSquareModeEigenvalue j := by
  rw [abs_squareModeDerivativeCoefficient]
  have h (k : ℕ) : poissonSquareFrequency k ≤ poissonSquareFrequency k ^ 2 := by
    have hk := poissonSquareFrequency_one_le k
    nlinarith [mul_nonneg (show 0 ≤ poissonSquareFrequency k from zero_le_one.trans hk)
      (sub_nonneg.2 hk)]
  fin_cases d
  · exact (h _).trans (le_add_of_nonneg_right (sq_nonneg _))
  · simpa [poissonSquareModeEigenvalue] using (h j.2).trans
      (le_add_of_nonneg_left (sq_nonneg (poissonSquareFrequency j.1)))

private theorem abs_squareModeDerivativeCoefficient_mul_le (a b e f : Bool) (d d' : Fin 2)
    (j : ℕ × ℕ) :
    |squareModeDerivativeCoefficient a b d j * squareModeDerivativeCoefficient e f d' j| ≤
      poissonSquareModeEigenvalue j := by
  rw [abs_mul, abs_squareModeDerivativeCoefficient, abs_squareModeDerivativeCoefficient]
  fin_cases d <;> fin_cases d' <;>
    norm_num [poissonSquareModeEigenvalue] <;>
    nlinarith [sq_nonneg (poissonSquareFrequency j.1 - poissonSquareFrequency j.2),
      sq_nonneg (poissonSquareFrequency j.1), sq_nonneg (poissonSquareFrequency j.2)]

set_option maxHeartbeats 1300000 in
-- Use the weak tuple composition and its invariance under the order of the two directions.
/-- Every weak derivative through order two of a square sine mode is a
scalar multiple of one fixed sine or cosine tensor family, with multiplier
bounded by that mode's Laplace eigenvalue. -/
theorem poissonSquareSineH2_weakDeriv (α : MultiIndexLE (Fin 2) 2) :
    ∃ a b : Bool, ∃ c : ℕ × ℕ → ℝ, (∀ j, |c j| ≤ poissonSquareModeEigenvalue j) ∧
      ∀ j, weakDeriv (poissonSquareSineH2 j) α = c j • poissonSquareModeLp a b j := by
  by_cases hα : ∑ i, α.1 i = 2
  · obtain ⟨d, d', hdir⟩ := exists_eq_single_add_single_of_sum_eq_two hα
    let e := squareModeFlipped false false d'
    let g := squareModeFlipped e.1 e.2 d
    let c (j : ℕ × ℕ) :=
      squareModeDerivativeCoefficient false false d' j * squareModeDerivativeCoefficient e.1 e.2 d j
    refine ⟨g.1, g.2, c, fun j => abs_squareModeDerivativeCoefficient_mul_le _ _ _ _ _ _ _, ?_⟩
    intro j
    apply SobolevMultiIndex.weakDeriv_eq_of_hasWeakIteratedLineDerivOn _
      (poissonSquareSineH2_ae_eq j)
    have h1 := poissonSquareMode_hasWeakSingle false false d' j
    have h2 := (poissonSquareMode_hasWeakSingle e.1 e.2 d j).const_smul
      (squareModeDerivativeCoefficient false false d' j)
    simp only [smul_smul] at h2
    change HasWeakIteratedLineDerivOn ![EuclideanSpace.single d (1 : ℝ)]
      (squareModeDerivativeCoefficient false false d' j • poissonSquareMode e.1 e.2 j)
      (c j • poissonSquareMode g.1 g.2 j) G volume at h2
    have h3 := h1.cons h2
    have h4 := h3.of_perm (show
        (List.ofFn (Fin.cons (EuclideanSpace.single d (1 : ℝ))
          ![EuclideanSpace.single d' 1])).Perm (List.ofFn (multiIndexTuple (B : Fin 2 → V) α.1)) by
      have ht : Fin.cons (EuclideanSpace.single d (1 : ℝ)) ![EuclideanSpace.single d' 1] =
          ![EuclideanSpace.single d 1, EuclideanSpace.single d' 1] := by
        funext i
        fin_cases i <;> rfl
      rw [hdir, ht]
      simpa only [EuclideanSpace.basisFun_toBasis_apply] using
        (multiIndexTuple_single_add_single_perm (B : Fin 2 → V) d d').symm)
    exact h4.congr_ae (EventuallyEq.refl _ _) (poissonSquareModeLp_smul_ae_eq g.1 g.2 j _).symm
  · have hle : ∑ i, α.1 i ≤ 1 := by have := α.2; omega
    let β : MultiIndexLE (Fin 2) 1 := ⟨α.1, hle⟩
    rcases MultiIndexLE.eq_zero_or_exists_eq_single β with h0 | ⟨d, hd⟩
    · have hα0 : α = 0 := Subtype.ext (congrArg (fun z : MultiIndexLE (Fin 2) 1 => z.val) h0)
      subst α
      refine ⟨false, false, fun _ => 1, fun j => by
        simpa only [abs_one] using poissonSquareModeEigenvalue_one_le j, ?_⟩
      intro j
      rw [one_smul]
      apply Lp.ext
      exact (poissonSquareSineH2_ae_eq j).trans (poissonSquareModeLp_ae_eq false false j).symm
    · let e := squareModeFlipped false false d
      let c := squareModeDerivativeCoefficient false false d
      refine ⟨e.1, e.2, c, fun j => abs_squareModeDerivativeCoefficient_le _ _ _ _, ?_⟩
      intro j
      apply SobolevMultiIndex.weakDeriv_eq_of_hasWeakIteratedLineDerivOn _
        (poissonSquareSineH2_ae_eq j)
      have hd' : α.1 = Pi.single d 1 := congrArg Subtype.val hd
      have h := (poissonSquareMode_hasWeakSingle false false d j).of_perm (show
          (List.ofFn ![EuclideanSpace.single d (1 : ℝ)]).Perm
            (List.ofFn (multiIndexTuple (B : Fin 2 → V) α.1)) by
        rw [hd']
        simpa only [EuclideanSpace.basisFun_toBasis_apply] using
          (multiIndexTuple_single_perm (B : Fin 2 → V) d).symm)
      exact h.congr_ae (EventuallyEq.refl _ _) (poissonSquareModeLp_smul_ae_eq e.1 e.2 j _).symm


private theorem orthogonal_span_poissonSquareSine_eq_bot :
    (Submodule.span ℝ (Set.range (poissonSquareModeLp false false)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  apply Lp.ext
  refine (weightedSquareSine_separatesL2 1 0 (Lp.memLp f) (fun j k => ?_)).trans
    (Lp.coeFn_zero ℝ 2 μG).symm
  have hi : ⟪f, poissonSquareModeLp false false (j, k)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hf _ (Submodule.subset_span ⟨(j, k), rfl⟩)
  rw [poissonL2_inner] at hi
  have hm : (∫ x : V, f x * poissonSquareModeLp false false (j, k) x ∂μG) =
      2 * (∫ x : V, f x * weightedSquareSine 1 0 j k x ∂μG) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [poissonSquareModeLp_ae_eq false false (j, k)] with x hx
    rw [hx, poissonSquareMode_eq_two_sine]
    ring
  exact (mul_eq_zero.mp (hm.symm.trans hi)).resolve_left (by norm_num)

/-- The normalized sine products form a Hilbert basis of physical square volume classes. -/
def poissonSquareSineBasis : HilbertBasis (ℕ × ℕ) ℝ (poissonL2 G) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_poissonSquareModeLp false false)
    orthogonal_span_poissonSquareSine_eq_bot

/-- The Hilbert-basis vectors are the normalized Dirichlet sine modes. -/
theorem poissonSquareSineBasis_apply (j : ℕ × ℕ) :
    poissonSquareSineBasis j = poissonSquareModeLp false false j := by
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_poissonSquareModeLp false false)
    orthogonal_span_poissonSquareSine_eq_bot) j

private theorem poissonSquare_inverseEigenvalue_derivative_hasSum
    {τ : ℝ} (hτ : 0 ≤ τ) (f : poissonL2 G) (α : MultiIndexLE (Fin 2) 2) :
    ∃ z : poissonL2 G, ‖z‖ ≤ ‖f‖ ∧
      HasSum (fun j => (poissonSquareSineBasis.repr f j / (poissonSquareModeEigenvalue j + τ)) •
        weakDeriv (poissonSquareSineH2 j) α) z := by
  obtain ⟨a, b, k, hk, hd⟩ := poissonSquareSineH2_weakDeriv α
  let c := poissonSquareSineBasis.repr f
  let e (j : ℕ × ℕ) := c j / (poissonSquareModeEigenvalue j + τ) * k j
  have he (j : ℕ × ℕ) : ‖e j‖ ≤ ‖c j‖ := by
    have hp : 0 < poissonSquareModeEigenvalue j + τ :=
      add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (poissonSquareModeEigenvalue_one_le j)) hτ
    change ‖c j / (poissonSquareModeEigenvalue j + τ) * k j‖ ≤ ‖c j‖
    rw [norm_mul, norm_div, Real.norm_eq_abs (k j),
      Real.norm_eq_abs (poissonSquareModeEigenvalue j + τ),
      abs_of_pos hp, div_mul_eq_mul_div, div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left
      ((hk j).trans (le_add_of_nonneg_right hτ)) (norm_nonneg _)
  have hm : Memℓp e 2 := by
    apply memℓp_gen
    exact Summable.of_nonneg_of_le (fun j => Real.rpow_nonneg (norm_nonneg _) _)
      (fun j => Real.rpow_le_rpow (norm_nonneg _) (he j) ENNReal.toReal_nonneg)
      ((lp.memℓp c).summable (by norm_num))
  let d : lp (fun _ : ℕ × ℕ => ℝ) 2 := ⟨e, hm⟩
  let F := (orthonormal_poissonSquareModeLp a b).orthogonalFamily
  refine ⟨F.linearIsometry d, ?_, ?_⟩
  · rw [LinearIsometry.norm_map, ← poissonSquareSineBasis.repr.norm_map f]
    exact lp.norm_mono (x := d) (y := c) (by norm_num) he
  · convert F.hasSum_linearIsometry d using 1
    funext j
    rw [hd, smul_smul]
    rfl

/-- Dividing the sine coefficients of an $L^2$ load by the Dirichlet eigenvalues plus
a nonnegative shift $\tau$ yields a convergent series in $H^2$. Each weak derivative
through order two has $L^2$ norm at most the load norm. -/
theorem poissonSquareShiftedSineSeries_hasSum {τ : ℝ} (hτ : 0 ≤ τ) (f : poissonL2 G) :
    ∃ u : H₂,
      HasSum (fun j => (poissonSquareSineBasis.repr f j / (poissonSquareModeEigenvalue j + τ)) •
        poissonSquareSineH2 j) u ∧
      ‖u‖ ≤ Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2)) * ‖f‖ := by
  classical
  let v (j : ℕ × ℕ) :=
    (poissonSquareSineBasis.repr f j / (poissonSquareModeEigenvalue j + τ)) • poissonSquareSineH2 j
  choose z hnorm hz using poissonSquare_inverseEigenvalue_derivative_hasSum hτ f
  let T := SobolevMultiIndexTuple ℝ (Fin 2) 2 2 G volume
  have hcoord (α : MultiIndexLE (Fin 2) 2) : HasSum (fun j => weakDeriv (v j) α) (z α) := by
    simpa only [v, ← weakDerivL_apply, map_smul] using hz α
  have hprod : Tendsto (fun s : Finset (ℕ × ℕ) => fun α => weakDeriv (∑ j ∈ s, v j) α)
      atTop (𝓝 z) := by
    apply tendsto_pi_nhds.2
    intro α
    have hs := hcoord α
    change Tendsto (fun s : Finset (ℕ × ℕ) => ∑ j ∈ s, weakDeriv (v j) α)
      atTop (𝓝 (z α)) at hs
    convert hs using 1
    funext s
    exact map_sum (weakDerivL ℝ B 2 2 G volume α) v s
  let w : T := WithLp.toLp 2 z
  have hw : Tendsto (fun s : Finset (ℕ × ℕ) => (∑ j ∈ s, v j).val) atTop (𝓝 w) :=
    (PiLp.continuous_toLp 2
      (fun _ : MultiIndexLE (Fin 2) 2 => poissonL2 G)).continuousAt.tendsto.comp hprod
  have hmem : w ∈ SobolevMultiIndex ℝ B 2 2 G volume :=
    SobolevMultiIndex.isClosed.mem_of_tendsto hw (Eventually.of_forall fun s => (∑ j ∈ s, v j).prop)
  let u : H₂ := ⟨w, hmem⟩
  refine ⟨u, ?_, norm_le_sqrt_card_mul_of_forall_norm_weakDeriv_le u hnorm⟩
  exact tendsto_subtype_rng.2 hw

/-- The sine coefficients divided by the Dirichlet eigenvalues give the unshifted
Poisson solution as a convergent $H^2$ series. -/
theorem poissonSquareSineSeries_hasSum (f : poissonL2 G) :
    ∃ u : H₂,
      HasSum (fun j => (poissonSquareSineBasis.repr f j / poissonSquareModeEigenvalue j) •
        poissonSquareSineH2 j) u ∧
      ‖u‖ ≤ Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2)) * ‖f‖ := by
  simpa only [add_zero] using poissonSquareShiftedSineSeries_hasSum (τ := 0) le_rfl f

local notation "H₁" => SobolevEuclidean 2 1 2 G
local notation "energy" => toLowerOrderL ℝ B 2 G volume (by decide : 1 ≤ 2)
local notation "T" => rectangularCavity_traceFamily zero_lt_one zero_lt_one
local notation "trace" => BoundaryData.TraceFamily.traceL T 2 ENNReal.ofNat_ne_top

private theorem poissonSquareModeEigenvalue_eq_weighted (j : ℕ × ℕ) :
    weightedSquareSineEigenvalue 1 1 0 j.1 j.2 = poissonSquareModeEigenvalue j := by
  simp only [weightedSquareSineEigenvalue, poissonSquareModeEigenvalue, poissonSquareFrequency,
    div_one, PiLp.zero_apply, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, one_mul]
  ring

/-- The physical negative Laplacian of a normalized sine mode is its eigenvalue
 times the volume mode. -/
theorem poissonSquareSineH2_neg_laplacian (j : ℕ × ℕ) :
    -sobolevLaplacianL G (poissonSquareSineH2 j) =
      poissonSquareModeEigenvalue j • poissonSquareSineBasis j := by
  rw [poissonSquareSineBasis_apply, poissonSquareSineH2, map_smul, ← smul_neg]
  let u := weightedSquareSineH2 1 0 j.1 j.2
  have ha := poissonLaplacian_ae_eq ((weightedSquareSine_contDiff (q := 2) 1 0 j.1 j.2).contDiffOn)
    (weightedSquareSineH2_ae_eq 1 0 j.1 j.2)
  change (sobolevLaplacianL G u : V → ℝ) =ᵐ[μG] _ at ha
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (2 : ℝ) (-sobolevLaplacianL G u),
    Lp.coeFn_neg (sobolevLaplacianL G u), ha,
    poissonSquareModeLp_smul_ae_eq false false j (poissonSquareModeEigenvalue j)] with x hx hn hΔ hm
  have hstrong := weightedSquareSine_strongEigenpair (ε := 1) (r := 1)
    one_ne_zero one_ne_zero (0 : V) j.1 j.2 x
  simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, neg_one_mul,
    mul_one, poissonSquareModeEigenvalue_eq_weighted] at hstrong
  change ((2 : ℝ) • (-sobolevLaplacianL G u) : poissonL2 G) x = _
  rw [hx, hm, Pi.smul_apply, Pi.smul_apply, hn, Pi.neg_apply, hΔ, hstrong,
    poissonSquareMode_eq_two_sine]
  ring

private theorem poissonSquareSineH2_trace (j : ℕ × ℕ) :
    trace (energy (poissonSquareSineH2 j)) = 0 := by
  have he : energy (poissonSquareSineH2 j) = (2 : ℝ) • (weightedSquareSineH10 1 0 j.1 j.2).val := by
    rw [poissonSquareSineH2, map_smul]
    rfl
  rw [he, map_smul, (T).traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top
    (weightedSquareSineH10 1 0 j.1 j.2).prop, smul_zero]

private theorem poissonSquareSineH2_volumeValue (j : ℕ × ℕ) :
    poissonVolumeValue (energy (poissonSquareSineH2 j)) = poissonSquareSineBasis j := by
  apply Lp.ext
  rw [poissonSquareSineBasis_apply]
  exact (poissonSquareSineH2_ae_eq j).trans (poissonSquareModeLp_ae_eq false false j).symm

set_option maxHeartbeats 1300000 in
-- Pass the shifted operator and the trace through the convergent Sobolev series.
/-- The Dirichlet problem for $-\Delta + \tau$ on the unit square, with
$\tau \geq 0$ and $L^2$ load $f$, has an $H^2$ solution. Its $H^2$ bound
is independent of $\tau$. The weak equation tests the gradient and volume
forms against all $H^1$ functions of zero trace. -/
theorem poissonUnitSquare_shiftedDirichletH2 {τ : ℝ} (hτ : 0 ≤ τ) (f : poissonL2 G) :
    ∃ u : H₂, trace (energy u) = 0 ∧
      (∀ v : (trace).ker, Elliptic.dirichletForm G (energy u) v.val +
        τ * inner ℝ (poissonVolumeValue (energy u)) (poissonVolumeValue v.val) =
          Elliptic.load G f v.val) ∧
      ‖u‖ ≤ Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2)) * ‖f‖ := by
  classical
  obtain ⟨u, hu, hbound⟩ := poissonSquareShiftedSineSeries_hasSum hτ f
  let Q : H₂ →L[ℝ] poissonL2 G := -sobolevLaplacianL G + τ • poissonVolumeValue.comp energy
  have hQ : Q u = f := by
    apply HasSum.unique (hu.mapL Q)
    have hterms (j : ℕ × ℕ) : Q ((poissonSquareSineBasis.repr f j /
        (poissonSquareModeEigenvalue j + τ)) • poissonSquareSineH2 j) =
        poissonSquareSineBasis.repr f j • poissonSquareSineBasis j := by
      rw [map_smul]
      have he : Q (poissonSquareSineH2 j) =
          (poissonSquareModeEigenvalue j + τ) • poissonSquareSineBasis j := by
        change -sobolevLaplacianL G (poissonSquareSineH2 j) +
          τ • poissonVolumeValue (energy (poissonSquareSineH2 j)) = _
        rw [poissonSquareSineH2_neg_laplacian, poissonSquareSineH2_volumeValue, add_smul]
      rw [he, smul_smul, div_mul_cancel₀]
      exact (add_pos_of_pos_of_nonneg
        (zero_lt_one.trans_le (poissonSquareModeEigenvalue_one_le j)) hτ).ne'
    simpa only [hterms] using poissonSquareSineBasis.hasSum_repr f
  let tr := ContinuousLinearMap.comp trace energy
  have htr : tr u = 0 := by
    apply HasSum.unique (hu.mapL tr)
    have hterms (j : ℕ × ℕ) : tr ((poissonSquareSineBasis.repr f j /
        (poissonSquareModeEigenvalue j + τ)) • poissonSquareSineH2 j) = 0 := by
      rw [map_smul]
      change _ • trace (energy (poissonSquareSineH2 j)) = _
      rw [poissonSquareSineH2_trace, smul_zero]
    have hz : HasSum (fun _ : ℕ × ℕ =>
        (0 : Lp ℝ 2 (rectangularCavityBoundaryData zero_lt_one zero_lt_one).σ)) 0 := hasSum_zero
    simpa only [hterms] using hz
  refine ⟨u, htr, fun v => ?_, hbound⟩
  have he : trace v.val = 0 := v.prop
  have hv := greenPoisson_h2 T u v.val
  rw [poissonWeakLoad_apply, he, inner_zero_right, add_zero] at hv
  rw [hv]
  change inner ℝ (-sobolevLaplacianL G u) (poissonVolumeValue v.val) +
    τ * inner ℝ (poissonVolumeValue (energy u)) (poissonVolumeValue v.val) =
      inner ℝ f (poissonVolumeValue v.val)
  rw [← hQ]
  change _ = inner ℝ (-sobolevLaplacianL G u + τ • poissonVolumeValue (energy u))
    (poissonVolumeValue v.val)
  rw [inner_add_left, real_inner_smul_left]

/-- On the unit square the homogeneous Dirichlet problem with any $L^2$
load has a weak solution in $H^2$. The bound uses one $L^2$ estimate for
each weak derivative through order two. -/
theorem poissonUnitSquare_dirichletH2 {σN : Measure V}
    (traceN : H₁ →L[ℝ] Lp ℝ 2 σN) (f : poissonL2 G) :
    ∃ u : H₂, isWeakPoissonSolution G trace traceN 0 0 f (energy u) ∧
      ‖u‖ ≤ Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2)) * ‖f‖ := by
  obtain ⟨u, htr, hweak, hbound⟩ := poissonUnitSquare_shiftedDirichletH2 (τ := 0) le_rfl f
  refine ⟨u, ⟨htr, fun v => ?_⟩, hbound⟩
  rw [poissonWeakLoad_apply, inner_zero_left, add_zero]
  simpa only [zero_mul, add_zero] using hweak v

end
end ElmanSilvesterWathen.Chapter07
