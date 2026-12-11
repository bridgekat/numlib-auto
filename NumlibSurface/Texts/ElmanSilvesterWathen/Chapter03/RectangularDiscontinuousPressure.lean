/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section04

/-!
# Elman, Silvester and Wathen, Chapter 3: Discontinuous pressure in Sections 3.3.1 and 3.4.1

The one-cell $Q_2$–$P_{-1}$ divergence test uses the two components of the interior node shape. The
$P_0$ restriction keeps only the constant pressure test, which measures the element's outward flux.
This material accompanies Chapter 3 of [elman2014finite].

## Not formalized

The local rows use Cartesian representatives of the center shape. The construction of conforming
zero-extended velocity bases on a full mesh, the mesh-uniform tests for the cellwise pressure means,
and the global inf–sup and approximation estimates remain open. The flux theorem takes a separate
cell trace family and uses the full discontinuous pressure test space.
-/

noncomputable section

namespace ElmanSilvesterWathen.Chapter03

open Approximation MeasureTheory Matrix Set TopologicalSpace
open scoped Matrix Interval InnerProductSpace

section LocalRectangle

/-- Map one Cartesian coordinate to the centered reference coordinate in (3.59). -/
def stokesRectReferenceCoord (h x : ℝ) : ℝ := 2 * x / h - 1

/-- **Equation (3.59)** of [elman2014finite]. The three pressure shapes on the
rectangle with lower left corner at the local coordinate origin. -/
def stokesRectPMinusOneBasis (hx hy : ℝ) (j : Fin 3) (z : ℝ × ℝ) : ℝ :=
  ![1, stokesRectReferenceCoord hx z.1, stokesRectReferenceCoord hy z.2] j

/-- **Equations (3.57)–(3.58)** of [elman2014finite]. The local affine pressure
given by its centroid value and two scaled slopes. -/
def stokesRectPMinusOnePressure (hx hy : ℝ) (p : Fin 3 → ℝ) (z : ℝ × ℝ) : ℝ :=
  p 0 + p 1 * stokesRectReferenceCoord hx z.1 + p 2 * stokesRectReferenceCoord hy z.2

/-- The local pressure is the expansion in the three rectangular pressure shapes. -/
theorem stokesRectPMinusOnePressure_eq_sum (hx hy : ℝ) (p : Fin 3 → ℝ) (z : ℝ × ℝ) :
    stokesRectPMinusOnePressure hx hy p z = ∑ j, p j * stokesRectPMinusOneBasis hx hy j z := by
  simp [stokesRectPMinusOnePressure, stokesRectPMinusOneBasis, Fin.sum_univ_three, add_assoc]

/-- The $P_0$ restriction sets both slope coefficients to zero. -/
@[simp]
theorem stokesRectPMinusOnePressure_of_constant (hx hy a : ℝ) (z : ℝ × ℝ) :
    stokesRectPMinusOnePressure hx hy ![a, 0, 0] z = a := by
  simp [stokesRectPMinusOnePressure]

private theorem stokesRectReferenceCoord_deriv (h x : ℝ) :
    HasDerivAt (stokesRectReferenceCoord h) (2 / h) x := by
  change HasDerivAt (fun y : ℝ => 2 * y / h - 1) (2 / h) x
  simpa only [id_eq, mul_one] using
    (((hasDerivAt_id x).const_mul (2 : ℝ)).div_const h).sub_const 1

/-- **Equation (3.60)** of [elman2014finite]. The centroid value is the first
coefficient and the directional derivatives are the two scaled slopes. -/
theorem stokesRectPMinusOnePressure_coefficients {hx hy : ℝ} (hX : 0 < hx) (hY : 0 < hy)
    (p : Fin 3 → ℝ) (z : ℝ × ℝ) :
    stokesRectPMinusOnePressure hx hy p (hx / 2, hy / 2) = p 0 ∧
    (hx / 2) * deriv (fun x => stokesRectPMinusOnePressure hx hy p (x, z.2)) z.1 = p 1 ∧
    (hy / 2) * deriv (fun y => stokesRectPMinusOnePressure hx hy p (z.1, y)) z.2 = p 2 := by
  have h (s : ℝ) (hs : s ≠ 0) : stokesRectReferenceCoord s (s / 2) = 0 := by
    unfold stokesRectReferenceCoord
    field_simp
    ring
  have hdx : HasDerivAt (fun x => stokesRectPMinusOnePressure hx hy p (x, z.2))
      (p 1 * (2 / hx)) z.1 :=
    (((stokesRectReferenceCoord_deriv hx z.1).const_mul (p 1)).const_add (p 0)).add_const
      (p 2 * stokesRectReferenceCoord hy z.2)
  have hdy : HasDerivAt (fun y => stokesRectPMinusOnePressure hx hy p (z.1, y))
      (p 2 * (2 / hy)) z.2 :=
    ((stokesRectReferenceCoord_deriv hy z.2).const_mul (p 2)).const_add
      (p 0 + p 1 * stokesRectReferenceCoord hx z.1)
  refine ⟨by simp [stokesRectPMinusOnePressure, h hx hX.ne', h hy hY.ne'], ?_, ?_⟩
  · rw [hdx.deriv]
    field_simp
  · rw [hdy.deriv]
    field_simp

/-- The physical $Q_2$ center-node shape $\varphi_9$. -/
def stokesRectQ2Bubble (hx hy : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 - stokesRectReferenceCoord hx z.1 ^ 2) * (1 - stokesRectReferenceCoord hy z.2 ^ 2)

private theorem q2Axis_midpoint_factor (x : ℝ) :
    (Lagrange.basis Finset.univ Chapter01.q2Axis 1).eval x = 1 - x ^ 2 := by
  rw [Lagrange.basis, show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide]
  norm_num [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), Lagrange.basisDivisor,
    Chapter01.q2Axis]
  ring

/-- The bubble is the Chapter 1 tensor-product nodal shape at the midpoint in
both reference coordinates. -/
theorem stokesRectQ2Bubble_eq_centerShape (hx hy : ℝ) (z : ℝ × ℝ) :
    stokesRectQ2Bubble hx hy z =
      TensorLagrange.shape Chapter01.q2Axis (fun _ : Fin 2 => 1)
        ![stokesRectReferenceCoord hx z.1, stokesRectReferenceCoord hy z.2] := by
  simp [TensorLagrange.shape, Fin.prod_univ_two, q2Axis_midpoint_factor, stokesRectQ2Bubble]

/-- The center shape has homogeneous data on all four faces of the rectangle. -/
theorem stokesRectQ2Bubble_zero_faces {hx hy : ℝ} (hX : 0 < hx) (hY : 0 < hy)
    (z : ℝ × ℝ) (hz : z.1 = 0 ∨ z.1 = hx ∨ z.2 = 0 ∨ z.2 = hy) :
    stokesRectQ2Bubble hx hy z = 0 := by
  have h (s : ℝ) (hs : s ≠ 0) : stokesRectReferenceCoord s s = 1 := by
    unfold stokesRectReferenceCoord
    field_simp
    ring
  have h0 (s : ℝ) : stokesRectReferenceCoord s 0 = -1 := by
    simp [stokesRectReferenceCoord]
  rcases hz with he | he | he | he <;>
    simp [stokesRectQ2Bubble, he, h hx hX.ne', h hy hY.ne', h0]

/-- The Cartesian derivative of the center-node shape in the selected direction. -/
def stokesRectQ2BubblePartial (hx hy : ℝ) (i : Fin 2) (z : ℝ × ℝ) : ℝ :=
  if i = 0 then deriv (fun x => stokesRectQ2Bubble hx hy (x, z.2)) z.1
  else deriv (fun y => stokesRectQ2Bubble hx hy (z.1, y)) z.2

/-- Each partial derivative is linear in its own coordinate and retains the
midpoint quadratic in the transverse coordinate. -/
theorem stokesRectQ2BubblePartial_apply (hx hy : ℝ) (i : Fin 2) (z : ℝ × ℝ) :
    stokesRectQ2BubblePartial hx hy i z =
      if i = 0 then
        (-4 / hx) * stokesRectReferenceCoord hx z.1 *
          (1 - stokesRectReferenceCoord hy z.2 ^ 2)
      else
        (1 - stokesRectReferenceCoord hx z.1 ^ 2) *
          ((-4 / hy) * stokesRectReferenceCoord hy z.2) := by
  by_cases hi : i = 0
  · simp only [stokesRectQ2BubblePartial, ite_eq_left hi, stokesRectQ2Bubble]
    rw [show deriv (fun x => (1 - stokesRectReferenceCoord hx x ^ 2) *
        (1 - stokesRectReferenceCoord hy z.2 ^ 2)) z.1 = _ from
      (((stokesRectReferenceCoord_deriv hx z.1).pow 2).const_sub 1).mul_const
        (1 - stokesRectReferenceCoord hy z.2 ^ 2) |>.deriv]
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
    ring
  · simp only [stokesRectQ2BubblePartial, ite_eq_right hi, stokesRectQ2Bubble]
    rw [show deriv (fun y => (1 - stokesRectReferenceCoord hx z.1 ^ 2) *
        (1 - stokesRectReferenceCoord hy y ^ 2)) z.2 = _ from
      (((stokesRectReferenceCoord_deriv hy z.2).pow 2).const_sub 1).const_mul
        (1 - stokesRectReferenceCoord hx z.1 ^ 2) |>.deriv]
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
    ring

/-- The open Cartesian box, in local coordinates with origin at the lower left. -/
def stokesRectLocalBox (hx hy : ℝ) : Set (ℝ × ℝ) :=
  Ioo 0 hx ×ˢ Ioo 0 hy

private theorem stokesRect_integral_pullback {hx hy : ℝ} (hX : 0 < hx) (hY : 0 < hy)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    (∫ z in stokesRectLocalBox hx hy, f z) =
      q1p0MacroelementCellIntegral hx hy (fun x y => f (hx * x, hy * y)) := by
  have hc : IntegrableOn f (Icc (0 : ℝ) hx ×ˢ Icc (0 : ℝ) hy) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod] at hc
  rw [stokesRectLocalBox, Measure.volume_eq_prod,
    setIntegral_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc),
    setIntegral_prod _ hc]
  simp_rw [← setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)),
    ← intervalIntegral.integral_of_le hX.le, ← intervalIntegral.integral_of_le hY.le]
  simpa [q1p0MacroelementCellSign, q1p0MacroelementCellMap] using
    (q1p0MacroelementCellIntegral_eq_cartesian hx hy 2 (fun x y => f (x, y))).symm

private theorem stokesRect_cellIntegral_separable (hx hy : ℝ) (f g : ℝ → ℝ) :
    q1p0MacroelementCellIntegral hx hy (fun x y => f x * g y) =
      (hx * hy) * ((∫ x in (0 : ℝ)..1, f x) * (∫ y in (0 : ℝ)..1, g y)) := by
  unfold q1p0MacroelementCellIntegral
  simp_rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const]

private theorem stokesRectReferenceCoord_pullback {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    stokesRectReferenceCoord h (h * x) = 2 * x - 1 := by
  unfold stokesRectReferenceCoord
  field_simp

private theorem stokesRect_reference_moments :
    (∫ x in (0 : ℝ)..1, 2 * x - 1) = 0 ∧
    (∫ x in (0 : ℝ)..1, (2 * x - 1) ^ 2) = 1 / 3 ∧
    (∫ x in (0 : ℝ)..1, 1 - (2 * x - 1) ^ 2) = 2 / 3 := by
  have h₁ : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x : ℝ => x ^ 2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have hc (r : ℝ) : IntervalIntegrable (fun _ : ℝ => r) volume 0 1 :=
    intervalIntegrable_const
  have hlin : (∫ x in (0 : ℝ)..1, 2 * x - 1) = 0 := by
    rw [intervalIntegral.integral_sub (h₁.const_mul 2) (hc 1), intervalIntegral.integral_const_mul]
    norm_num [integral_id]
  have hsq : (∫ x in (0 : ℝ)..1, (2 * x - 1) ^ 2) = 1 / 3 := by
    simp_rw [show ∀ x : ℝ, (2 * x - 1) ^ 2 = (4 * x ^ 2 - 4 * x) + 1 by intro x; ring]
    rw [intervalIntegral.integral_add ((h₂.const_mul 4).sub (h₁.const_mul 4)) (hc 1),
      intervalIntegral.integral_sub (h₂.const_mul 4) (h₁.const_mul 4)]
    rw [intervalIntegral.integral_const_mul 4 (fun x : ℝ => x ^ 2),
      intervalIntegral.integral_const_mul 4 (fun x : ℝ => x)]
    norm_num [integral_id, integral_pow]
  refine ⟨hlin, hsq, ?_⟩
  rw [intervalIntegral.integral_sub (hc 1)
    ((show Continuous (fun x : ℝ => (2 * x - 1) ^ 2) by fun_prop).intervalIntegrable _ _), hsq]
  norm_num

/-- The physical integral of the interior shape is four ninths of the cell area. -/
theorem stokesRectQ2Bubble_integral {hx hy : ℝ} (hX : 0 < hx) (hY : 0 < hy) :
    (∫ z in stokesRectLocalBox hx hy, stokesRectQ2Bubble hx hy z) = (4 / 9 : ℝ) * (hx * hy) := by
  have hc : Continuous (stokesRectQ2Bubble hx hy) := by
    unfold stokesRectQ2Bubble stokesRectReferenceCoord
    fun_prop
  rw [stokesRect_integral_pullback hX hY hc]
  simp only [stokesRectQ2Bubble, stokesRectReferenceCoord_pullback hX.ne',
    stokesRectReferenceCoord_pullback hY.ne']
  rw [stokesRect_cellIntegral_separable, stokesRect_reference_moments.2.2]
  ring

/-- The two bubble tests evaluate the actual signed weak divergence integrals
of (3.61) and (3.62). The column order is $(1,\xi,\eta)$. -/
def stokesRectPMinusOneDivergenceTranspose (hx hy : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  fun i j => -(∫ z in stokesRectLocalBox hx hy,
    stokesRectPMinusOneBasis hx hy j z * stokesRectQ2BubblePartial hx hy i z)

private theorem stokesRectPressureBubble_integrand_continuous (hx hy : ℝ)
    (i : Fin 2) (j : Fin 3) :
    Continuous (fun z => stokesRectPMinusOneBasis hx hy j z *
      stokesRectQ2BubblePartial hx hy i z) := by
  simp only [stokesRectQ2BubblePartial_apply, stokesRectPMinusOneBasis]
  fin_cases j <;> split_ifs <;> dsimp [stokesRectReferenceCoord] <;> fun_prop

/-- **Equation (3.63)** of [elman2014finite]. The two negative-divergence
rows of the center-node velocity shape, with exact rectangle volume integrals. -/
theorem stokesRectPMinusOneDivergenceTranspose_eq {hx hy : ℝ} (hX : 0 < hx) (hY : 0 < hy) :
    stokesRectPMinusOneDivergenceTranspose hx hy =
      !![0, (8 / 9 : ℝ) * hy, 0; 0, 0, (8 / 9 : ℝ) * hx] := by
  ext i j
  change -(∫ z in stokesRectLocalBox hx hy,
    stokesRectPMinusOneBasis hx hy j z * stokesRectQ2BubblePartial hx hy i z) = _
  rw [stokesRect_integral_pullback hX hY (stokesRectPressureBubble_integrand_continuous hx hy i j)]
  simp only [stokesRectPMinusOneBasis, stokesRectQ2BubblePartial_apply,
    stokesRectReferenceCoord_pullback hX.ne', stokesRectReferenceCoord_pullback hY.ne']
  obtain ⟨hlin, hsq, hb⟩ := stokesRect_reference_moments
  let r (t : ℝ) := 2 * t - 1
  let b (t : ℝ) := 1 - r t ^ 2
  fin_cases i <;> fin_cases j <;> norm_num
  · change q1p0MacroelementCellIntegral hx hy
      (fun x y => ((-4 / hx) * r x) * b y) = 0
    rw [stokesRect_cellIntegral_separable, intervalIntegral.integral_const_mul, hlin]
    ring
  · change -q1p0MacroelementCellIntegral hx hy
      (fun x y => r x * (((-4 / hx) * r x) * b y)) = _
    rw [show (fun x y => r x * (((-4 / hx) * r x) * b y)) =
      (fun x y => ((-4 / hx) * r x ^ 2) * b y) by funext x y; ring,
      stokesRect_cellIntegral_separable, intervalIntegral.integral_const_mul, hsq, hb]
    field_simp
    ring
  · change q1p0MacroelementCellIntegral hx hy
      (fun x y => r y * (((-4 / hx) * r x) * b y)) = 0
    rw [show (fun x y => r y * (((-4 / hx) * r x) * b y)) =
      (fun x y => ((-4 / hx) * r x) * (r y * b y)) by funext x y; ring,
      stokesRect_cellIntegral_separable, intervalIntegral.integral_const_mul, hlin]
    ring
  · change q1p0MacroelementCellIntegral hx hy
      (fun x y => b x * ((-4 / hy) * r y)) = 0
    rw [stokesRect_cellIntegral_separable, intervalIntegral.integral_const_mul, hlin]
    ring
  · change q1p0MacroelementCellIntegral hx hy
      (fun x y => r x * (b x * ((-4 / hy) * r y))) = 0
    rw [show (fun x y => r x * (b x * ((-4 / hy) * r y))) =
      (fun x y => (r x * b x) * ((-4 / hy) * r y)) by funext x y; ring,
      stokesRect_cellIntegral_separable, intervalIntegral.integral_const_mul, hlin]
    ring
  · change -q1p0MacroelementCellIntegral hx hy
      (fun x y => r y * (b x * ((-4 / hy) * r y))) = _
    rw [show (fun x y => r y * (b x * ((-4 / hy) * r y))) =
      (fun x y => b x * ((-4 / hy) * r y ^ 2)) by funext x y; ring,
      stokesRect_cellIntegral_separable, intervalIntegral.integral_const_mul, hsq, hb]
    field_simp
    ring

/-- The one-cell kernel is exactly the constant pressure coefficients. -/
theorem stokesRectPMinusOneDivergenceTranspose_kernel {hx hy : ℝ}
    (hX : 0 < hx) (hY : 0 < hy) (p : Fin 3 → ℝ) :
    stokesRectPMinusOneDivergenceTranspose hx hy *ᵥ p = 0 ↔ p 1 = 0 ∧ p 2 = 0 := by
  rw [stokesRectPMinusOneDivergenceTranspose_eq hX hY]
  have h₁ : (8 / 9 : ℝ) * hy ≠ 0 := by positivity
  have h₂ : (8 / 9 : ℝ) * hx ≠ 0 := by positivity
  constructor
  · intro he
    have e₀ : ((8 / 9 : ℝ) * hy) * p 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun he (0 : Fin 2)
    have e₁ : ((8 / 9 : ℝ) * hx) * p 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun he (1 : Fin 2)
    exact ⟨(mul_eq_zero.mp e₀).resolve_left h₁, (mul_eq_zero.mp e₁).resolve_left h₂⟩
  · rintro ⟨hp₁, hp₂⟩
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hp₁, hp₂]

/-- The interior bubble tests leave the sole $P_0$ pressure coefficient
unconstrained. The global constant-mode test uses cell flux instead. -/
theorem stokesRectPZeroBubbleDivergence {hx hy : ℝ} (hX : 0 < hx) (hY : 0 < hy)
    (a : ℝ) :
    stokesRectPMinusOneDivergenceTranspose hx hy *ᵥ ![a, 0, 0] = 0 :=
  (stokesRectPMinusOneDivergenceTranspose_kernel hX hY _).mpr ⟨rfl, rfl⟩

end LocalRectangle

section ElementFlux

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {E : Type*}
variable (M : StokesElementPartition Ω E) (e : E)

local notation "V" => FlowSpace n
local notation "K" => M.cell e
local notation "μK" => (volume.restrict (K : Set V))
local notation "μΩ" => (volume.restrict (Ω : Set V))

private theorem stokesCellPressureExtension_memLp (f : V → ℝ) (hf : MemLp f 2 μK) :
    MemLp ((K : Set V).indicator f) 2 μΩ := by
  apply (memLp_indicator_iff_restrict (M.cell e).isOpen.measurableSet.nullMeasurableSet).mpr
  rwa [Measure.restrict_restrict_of_subset (M.cell_le e)]

/-- **Equation (3.56)** of [elman2014finite]. A square-integrable local pressure
is inserted into the global pressure space by zero extension. -/
def stokesCellPressureExtension (f : V → ℝ) (hf : MemLp f 2 μK) : StokesPressure Ω :=
  (stokesCellPressureExtension_memLp M e f hf).toLp ((K : Set V).indicator f)

/-- The zero extension represents the local pressure on its cell and vanishes off it. -/
theorem stokesCellPressureExtension_ae (f : V → ℝ) (hf : MemLp f 2 μK) :
    (stokesCellPressureExtension M e f hf : V → ℝ) =ᵐ[μΩ] (K : Set V).indicator f :=
  (stokesCellPressureExtension_memLp M e f hf).coeFn_toLp

/-- The constant pressure on one element, extended by zero to the other cells. -/
def stokesCellConstantPressure (hK : IsFiniteMeasure μK) : StokesPressure Ω :=
  letI := hK
  stokesCellPressureExtension M e (fun _ => 1) (memLp_const (1 : ℝ))

/-- The cell-constant pressure space uses one coefficient per element. -/
def stokesCellwisePZero (hK : ∀ e, IsFiniteMeasure (volume.restrict (M.cell e : Set V))) :
    Submodule ℝ (StokesPressure Ω) :=
  Submodule.span ℝ (Set.range fun e => stokesCellConstantPressure M e (hK e))

/-- The pressure pairing of a zero-extended cell shape is its cell integral
against the ambient weak divergence. -/
theorem stokesPressureForm_cellExtension (f : V → ℝ) (hf : MemLp f 2 μK)
    (u : StokesVelocity Ω) :
    stokesPressureForm Ω (stokesCellPressureExtension M e f hf) u =
      ∫ x in (K : Set V), f x * stokesDivergence Ω u x := by
  change ⟪stokesCellPressureExtension M e f hf, stokesDivergence Ω u⟫_ℝ = _
  rw [L2.inner_eq_integral_mul]
  let g : V → ℝ := stokesDivergence Ω u
  change (∫ x, stokesCellPressureExtension M e f hf x * g x ∂μΩ) = _
  have h := integral_congr_ae ((stokesCellPressureExtension_ae M e f hf).mono
    fun x hx => congrArg (fun t : ℝ => t * g x) hx)
  have hi : (fun x => (K : Set V).indicator f x * g x) =
      (K : Set V).indicator (fun x => f x * g x) := by
    funext x
    by_cases hx : x ∈ (K : Set V) <;> simp [hx]
  rw [h, hi, integral_indicator (M.cell e).isOpen.measurableSet,
    Measure.restrict_restrict_of_subset (M.cell_le e)]

/-- The cell restriction of a conforming velocity in the Sobolev space. -/
def stokesCellVelocityRestrict (u : StokesVelocity Ω) : StokesVelocity K :=
  WithLp.toLp 2 fun i => SobolevMultiIndex.restrictL ℝ
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 1 2 volume (M.cell_le e) (u i)

/-- Restricting a velocity to the cell also restricts its weak divergence
almost everywhere there. -/
theorem stokesCellVelocityRestrict_divergence_ae (u : StokesVelocity Ω) :
    (stokesDivergence K (stokesCellVelocityRestrict M e u) : V → ℝ) =ᵐ[μK]
      (stokesDivergence Ω u : V → ℝ) := by
  rw [stokesDivergence_apply, stokesDivergence_apply]
  let d (i : Fin n) := SobolevMultiIndex.weakDeriv (u i) (MultiIndexLE.single i)
  let dK (i : Fin n) :=
    SobolevMultiIndex.weakDeriv (stokesCellVelocityRestrict M e u i) (MultiIndexLE.single i)
  have hr (i : Fin n) : (dK i : V → ℝ) =ᵐ[μK] (d i : V → ℝ) :=
    SobolevMultiIndex.weakDeriv_restrictL (M.cell_le e) (u i) (MultiIndexLE.single i)
  change (↑↑(∑ i, dK i) : V → ℝ) =ᵐ[μK] (↑↑(∑ i, d i) : V → ℝ)
  refine (Lp.coeFn_fun_finsetSum Finset.univ dK).trans ?_
  have hle : μK ≤ μΩ := Measure.restrict_mono (M.cell_le e) le_rfl
  have hsum : (↑↑(∑ i, d i) : V → ℝ) =ᵐ[μK] fun x => ∑ i, d i x :=
    ae_mono hle (Lp.coeFn_fun_finsetSum Finset.univ d)
  refine Filter.EventuallyEq.trans ?_ hsum.symm
  filter_upwards [ae_all_iff.mpr hr] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

/-- **Equation (3.64)** of [elman2014finite]. The constant test on a single
element equals the outward flux of the restricted velocity. The cell trace
family uses the physical boundary data of that element. -/
theorem stokesCellConstantPressure_eq_boundaryFlux (B : BoundaryData K) (T : B.TraceFamily)
    (u : StokesVelocity Ω) :
    stokesPressureForm Ω (stokesCellConstantPressure M e B.isFiniteMeasure_volume_restrict) u =
      stokesBoundaryFlux K B T (stokesCellVelocityRestrict M e u) := by
  let := B.isFiniteMeasure_volume_restrict
  let one : StokesPressure K := (memLp_const (μ := μK) (p := 2) (1 : ℝ)).toLp (fun _ => 1)
  have hone : (one : V → ℝ) =ᵐ[μK] fun _ => 1 :=
    (memLp_const (μ := μK) (p := 2) (1 : ℝ)).coeFn_toLp
  let v := stokesCellVelocityRestrict M e u
  have hpair : stokesPressureForm K one v = ∫ x in (K : Set V), stokesDivergence K v x := by
    change ⟪one, stokesDivergence K v⟫_ℝ = _
    rw [L2.inner_eq_integral_mul]
    exact integral_congr_ae (hone.mono fun x hx => by
      change one x * stokesDivergence K v x = stokesDivergence K v x
      rw [show one x = 1 from hx, one_mul])
  change stokesPressureForm Ω (stokesCellPressureExtension M e (fun _ => 1) _) u = _
  rw [stokesPressureForm_cellExtension]
  simp only [one_mul]
  rw [integral_congr_ae (stokesCellVelocityRestrict_divergence_ae M e u).symm, ← hpair]
  exact stokesPressureForm_one_eq_boundaryFlux K B T one hone v

/-- Any discrete continuity equation whose pressure space contains the cell
indicator enforces zero net outward flux on that cell. This applies to both
discontinuous affine and cell-constant pressure when the indicators are tests. -/
theorem stokesElement_netFlux_zero (B : BoundaryData K) (T : B.TraceFamily)
    {Q : Submodule ℝ (StokesPressure Ω)} (u : StokesVelocity Ω)
    (hcell : stokesCellConstantPressure M e B.isFiniteMeasure_volume_restrict ∈ Q)
    (hdiv : ∀ q : Q, stokesPressureForm Ω q u = 0) :
    stokesBoundaryFlux K B T (stokesCellVelocityRestrict M e u) = 0 := by
  rw [← stokesCellConstantPressure_eq_boundaryFlux M e B T u]
  exact hdiv ⟨_, hcell⟩

/-- Testing against the full $P_0$ pressure space yields zero outward
flux on each cell. By pressure-space inclusion the same holds for $P_{-1}$. -/
theorem stokesCellwisePZero_netFlux_zero (B : ∀ e, BoundaryData (M.cell e))
    (T : ∀ e, (B e).TraceFamily) (u : StokesVelocity Ω)
    (hdiv : ∀ q : stokesCellwisePZero M (fun e => (B e).isFiniteMeasure_volume_restrict),
      stokesPressureForm Ω q u = 0) (e : E) :
    stokesBoundaryFlux (M.cell e) (B e) (T e) (stokesCellVelocityRestrict M e u) = 0 :=
  stokesElement_netFlux_zero M e (B e) (T e) u
    (Submodule.subset_span (Set.mem_range_self e)) hdiv

end ElementFlux


section RectangularPressureSpaces

variable {Ω : Opens (FlowSpace 2)} {E : Type*}
variable (M : StokesElementPartition Ω E)

/-- Read the local pressure basis in Cartesian coordinates translated from the
lower-left corner of a physical cell. -/
def stokesRectPMinusOneShape (lower : ℝ × ℝ) (hx hy : ℝ) (j : Fin 3) (x : FlowSpace 2) : ℝ :=
  stokesRectPMinusOneBasis hx hy j (x 0 - lower.1, x 1 - lower.2)

private theorem stokesRectPMinusOneShape_continuous (lower : ℝ × ℝ) (hx hy : ℝ) (j : Fin 3) :
    Continuous (stokesRectPMinusOneShape lower hx hy j) := by
  fin_cases j
  · exact continuous_const
  · change Continuous (fun x : FlowSpace 2 => 2 * (x 0 - lower.1) / hx - 1)
    fun_prop
  · change Continuous (fun x : FlowSpace 2 => 2 * (x 1 - lower.2) / hy - 1)
    fun_prop

/-- A local affine pressure degree of freedom as a discontinuous global
$L^2$ pressure supported on its own cell. -/
def stokesRectPMinusOneCellPressure (e : E)
    (hb : Bornology.IsBounded (M.cell e : Set (FlowSpace 2)))
    (lower : ℝ × ℝ) (hx hy : ℝ) (j : Fin 3) : StokesPressure Ω := by
  letI : IsFiniteMeasure (volume.restrict (M.cell e : Set (FlowSpace 2))) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let f := stokesRectPMinusOneShape lower hx hy j
  have h := (stokesRectPMinusOneShape_continuous lower hx hy j).continuousOn
    |>.memLp_top_restrict_of_isBounded (μ := volume) hb (M.cell e).isOpen.measurableSet
  exact stokesCellPressureExtension M e f (h.mono_exponent le_top)

/-- **Equation (3.56)** of [elman2014finite]. The span of the three supplied
zero-extended affine pressure generators per cell. -/
def stokesRectCellwisePMinusOne
    (hb : ∀ e, Bornology.IsBounded (M.cell e : Set (FlowSpace 2)))
    (lower : E → ℝ × ℝ) (hx hy : E → ℝ) : Submodule ℝ (StokesPressure Ω) :=
  Submodule.span ℝ (Set.range fun ej : E × Fin 3 =>
    stokesRectPMinusOneCellPressure M ej.1 (hb ej.1) (lower ej.1) (hx ej.1) (hy ej.1) ej.2)

/-- The discontinuous affine space contains the cell-constant pressure space. -/
theorem stokesCellwisePZero_le_rectPMinusOne
    (hb : ∀ e, Bornology.IsBounded (M.cell e : Set (FlowSpace 2)))
    (hK : ∀ e, IsFiniteMeasure (volume.restrict (M.cell e : Set (FlowSpace 2))))
    (lower : E → ℝ × ℝ) (hx hy : E → ℝ) :
    stokesCellwisePZero M hK ≤ stokesRectCellwisePMinusOne M hb lower hx hy := by
  rw [stokesCellwisePZero, Submodule.span_le]
  rintro _ ⟨e, rfl⟩
  apply Submodule.subset_span
  exact ⟨(e, 0), rfl⟩

/-- The affine discontinuous continuity equation implies the cell-constant
continuity equation for the same velocity. -/
theorem stokesRectCellwisePMinusOne_continuity_PZero
    (hb : ∀ e, Bornology.IsBounded (M.cell e : Set (FlowSpace 2)))
    (hK : ∀ e, IsFiniteMeasure (volume.restrict (M.cell e : Set (FlowSpace 2))))
    (lower : E → ℝ × ℝ) (hx hy : E → ℝ) (u : StokesVelocity Ω)
    (hdiv : ∀ q : stokesRectCellwisePMinusOne M hb lower hx hy, stokesPressureForm Ω q u = 0)
    (q : stokesCellwisePZero M hK) : stokesPressureForm Ω q u = 0 :=
  hdiv ⟨q, stokesCellwisePZero_le_rectPMinusOne M hb hK lower hx hy q.property⟩

end RectangularPressureSpaces

end ElmanSilvesterWathen.Chapter03
