/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter04.RectangularQ2PressureMass
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquarePhysicalStencil
import NumlibSurface.ElmanSilvesterWathen.Chapter07.WeightedSquareSine

/-! # Biquadratic and refined bilinear stiffness on common rectangle nodes -/

open Matrix
open scoped Matrix Kronecker

namespace ElmanSilvesterWathen.Chapter02

noncomputable section

/-- The piecewise linear mass on the reference interval split at zero. -/
def refinedQ1AxisMass : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 6 : ℝ) • !![2, 1, 0; 1, 4, 1; 0, 1, 2]

/-- The piecewise linear stiffness on the reference interval split at zero. -/
def refinedQ1AxisStiffness : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1, 0; -1, 2, -1; 0, -1, 1]

/-- The quadratic stiffness of the endpoint-midpoint Lagrange basis. -/
def q2AxisStiffness : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 6 : ℝ) • !![7, -8, 1; -8, 16, -8; 1, -8, 7]

local notation "M₁" => refinedQ1AxisMass
local notation "K₁" => refinedQ1AxisStiffness
local notation "M₂" => Chapter04.RectangularQ2Pressure.axisMass
local notation "K₂" => q2AxisStiffness

private theorem q1_refinedAxis_mass_posSemidef : (M₁).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [refinedQ1AxisMass, Matrix.conjTranspose_apply]
  · intro x
    simp only [refinedQ1AxisMass, dotProduct, mulVec, star_trivial, Fin.sum_univ_three,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 0),
      sq_nonneg (x 1), sq_nonneg (x 2)]

private theorem q1_refinedAxis_stiffness_posSemidef : (K₁).PosSemidef := by
  let D : Matrix (Fin 2) (Fin 3) ℝ := !![-1, 1, 0; 0, -1, 1]
  have hD : Dᴴ * D = K₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        refinedQ1AxisStiffness]
  rw [← hD]
  exact posSemidef_conjTranspose_mul_self D

private theorem q2Axis_stiffness_sub_refined_posSemidef : (K₂ - K₁).PosSemidef := by
  have h : K₂ - K₁ = (1 / 6 : ℝ) • vecMulVec ![1, -2, 1] ![1, -2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [q2AxisStiffness, refinedQ1AxisStiffness, Matrix.vecMulVec_apply]
  rw [h]
  apply Matrix.PosSemidef.smul _ (by norm_num)
  simpa using Matrix.posSemidef_vecMulVec_self_star (R := ℝ) ![1, -2, 1]

private theorem q2Axis_stiffness_le_refined_posSemidef : ((4 / 3 : ℝ) • K₁ - K₂).PosSemidef := by
  have h : (4 / 3 : ℝ) • K₁ - K₂ = (1 / 6 : ℝ) • vecMulVec ![1, 0, -1] ![1, 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [q2AxisStiffness, refinedQ1AxisStiffness, Matrix.vecMulVec_apply]
  rw [h]
  apply Matrix.PosSemidef.smul _ (by norm_num)
  simpa using Matrix.posSemidef_vecMulVec_self_star (R := ℝ) ![1, 0, -1]

private theorem q2Axis_mass_sub_refined_posSemidef : (M₂ - (1 / 3 : ℝ) • M₁).PosSemidef := by
  rw [Chapter04.RectangularQ2Pressure.axisMass_eq, posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [refinedQ1AxisMass, Matrix.conjTranspose_apply]
  · intro x
    simp only [refinedQ1AxisMass, dotProduct, mulVec, star_trivial, Fin.sum_univ_three,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 0 - x 2),
      sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private theorem q2Axis_mass_le_refined_posSemidef : ((3 : ℝ) • M₁ - M₂).PosSemidef := by
  rw [Chapter04.RectangularQ2Pressure.axisMass_eq, posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [refinedQ1AxisMass, Matrix.conjTranspose_apply]
  · intro x
    simp only [refinedQ1AxisMass, dotProduct, mulVec, star_trivial, Fin.sum_univ_three,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 0 + x 2),
      sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

/-- The parent-cell tensor energy of the four refined bilinear subcells. -/
def refinedQ1CellStiffness (wx wy : ℝ) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  wx • (K₁ ⊗ₖ M₁) + wy • (M₁ ⊗ₖ K₁)

/-- The biquadratic energy on the same nine nodal coefficients. -/
def q2CellStiffness (wx wy : ℝ) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  wx • (K₂ ⊗ₖ M₂) + wy • (M₂ ⊗ₖ K₂)

private theorem posSemidef_kronecker_sub {m n : Type*}
    {A A' : Matrix m m ℝ} {B B' : Matrix n n ℝ}
    (hA' : A'.PosSemidef) (hB : B.PosSemidef)
    (hA : (A - A').PosSemidef) (hB' : (B - B').PosSemidef)
    [Finite m] [Finite n] : (A ⊗ₖ B - A' ⊗ₖ B').PosSemidef := by
  have h : A ⊗ₖ B - A' ⊗ₖ B' = (A - A') ⊗ₖ B + A' ⊗ₖ (B - B') := by
    ext i j
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [h]
  exact (hA.kronecker hB).add (hA'.kronecker hB')

/-- In parent-cell coordinates the $Q_2$ energy is between one third and
four times the refined $Q_1$ energy, with the same nonnegative directional weights. -/
theorem q2_refinedQ1Cell_stiffness_bounds (wx wy : ℝ) (hx : 0 ≤ wx) (hy : 0 ≤ wy) :
    (q2CellStiffness wx wy - (1 / 3 : ℝ) • refinedQ1CellStiffness wx wy).PosSemidef ∧
      ((4 : ℝ) • refinedQ1CellStiffness wx wy - q2CellStiffness wx wy).PosSemidef := by
  have hK₁ := q1_refinedAxis_stiffness_posSemidef
  have hM₁ := q1_refinedAxis_mass_posSemidef
  have hK₂ : (K₂).PosSemidef := by
    simpa only [sub_add_cancel] using q2Axis_stiffness_sub_refined_posSemidef.add hK₁
  have hM₂ : (M₂).PosSemidef := by
    simpa only [sub_add_cancel] using
      q2Axis_mass_sub_refined_posSemidef.add (hM₁.smul (by norm_num : (0 : ℝ) ≤ 1 / 3))
  have hM₁low := hM₁.smul (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hM₁high := hM₁.smul (by norm_num : (0 : ℝ) ≤ 3)
  have hK₁high := hK₁.smul (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have hLx := posSemidef_kronecker_sub hK₁ hM₂
    q2Axis_stiffness_sub_refined_posSemidef q2Axis_mass_sub_refined_posSemidef
  have hLy := posSemidef_kronecker_sub hM₁low hK₂
    q2Axis_mass_sub_refined_posSemidef q2Axis_stiffness_sub_refined_posSemidef
  have hUx := posSemidef_kronecker_sub hK₂ hM₁high
    q2Axis_stiffness_le_refined_posSemidef q2Axis_mass_le_refined_posSemidef
  have hUy := posSemidef_kronecker_sub hM₂ hK₁high
    q2Axis_mass_le_refined_posSemidef q2Axis_stiffness_le_refined_posSemidef
  constructor
  · convert (hLx.smul hx).add (hLy.smul hy) using 1
    ext i j
    simp only [q2CellStiffness, refinedQ1CellStiffness, Matrix.kroneckerMap_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · convert (hUx.smul hx).add (hUy.smul hy) using 1
    ext i j
    simp only [q2CellStiffness, refinedQ1CellStiffness, Matrix.kroneckerMap_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- The quadratic form comparison is retained when the two cell families are
assembled with the same scatter from the nine nodes. -/
theorem q2_refinedQ1_assembly_bounds {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E]
    (S : E → Matrix I (Fin 3 × Fin 3) ℝ) (wx wy : E → ℝ) (hx : ∀ e, 0 ≤ wx e) (hy : ∀ e, 0 ≤ wy e) :
    let A₂ : Matrix I I ℝ := ∑ e,
      S e * q2CellStiffness (wx e) (wy e) * (S e)ᵀ
    let A₁ : Matrix I I ℝ := ∑ e,
      S e * refinedQ1CellStiffness (wx e) (wy e) * (S e)ᵀ
    (A₂ - (1 / 3 : ℝ) • A₁).PosSemidef ∧ ((4 : ℝ) • A₁ - A₂).PosSemidef := by
  intro A₂ A₁
  have h₁ (e : E) := (q2_refinedQ1Cell_stiffness_bounds _ _ (hx e) (hy e)).1
    |>.mul_mul_conjTranspose_same (S e)
  have h₂ (e : E) := (q2_refinedQ1Cell_stiffness_bounds _ _ (hx e) (hy e)).2
    |>.mul_mul_conjTranspose_same (S e)
  constructor
  · have h := posSemidef_sum Finset.univ (fun e _ => h₁ e)
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Finset.sum_sub_distrib, ← Finset.smul_sum, A₁, A₂] using h
  · have h := posSemidef_sum Finset.univ (fun e _ => h₂ e)
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Finset.sum_sub_distrib, ← Finset.smul_sum, A₁, A₂] using h

open Chapter01 Chapter07 Chapter04.RectangularQ2Pressure MeasureTheory Set
open scoped Interval

local notation "V" => FlowSpace 2

private def q2AxisDerivative (i : Fin 3) (t : ℝ) : ℝ :=
  (![1, -2, 1] : Fin 3 → ℝ) i * t + (![(-1 : ℝ) / 2, 0, 1 / 2] : Fin 3 → ℝ) i

private theorem q2AxisShape_hasDerivAt (i : Fin 3) (x : ℝ) :
    HasDerivAt (axisShape i) (q2AxisDerivative i x) x := by
  have hf : axisShape i = fun t => (![1 / 2, -1, 1 / 2] : Fin 3 → ℝ) i * t ^ 2 +
      (![(-1 : ℝ) / 2, 0, 1 / 2] : Fin 3 → ℝ) i * t + (![0, 1, 0] : Fin 3 → ℝ) i :=
    funext (fun t => axisShape_polynomial i t)
  rw [hf]
  convert (((hasDerivAt_pow 2 x).const_mul ((![1 / 2, -1, 1 / 2] : Fin 3 → ℝ) i)).add
    ((hasDerivAt_id x).const_mul ((![(-1 : ℝ) / 2, 0, 1 / 2] : Fin 3 → ℝ) i))).add_const
      ((![0, 1, 0] : Fin 3 → ℝ) i) using 1
  · rfl
  · fin_cases i <;> norm_num [q2AxisDerivative] <;> ring

/-- Integrating the derivatives of the endpoint and midpoint Lagrange polynomials
gives the exact quadratic reference stiffness. -/
private theorem q2AxisStiffness_integral (i j : Fin 3) :
    (∫ t in (-1 : ℝ)..1, q2AxisDerivative i t * q2AxisDerivative j t) = q2AxisStiffness i j := by
  let a : Fin 3 → ℝ := ![1, -2, 1]
  let b : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]
  let F (t : ℝ) := a i * a j * t ^ 3 / 3 + (a i * b j + b i * a j) * t ^ 2 / 2 + b i * b j * t
  have hF (t : ℝ) : HasDerivAt F (q2AxisDerivative i t * q2AxisDerivative j t) t := by
    have h3 := ((hasDerivAt_pow 3 t).const_mul (a i * a j)).div_const 3
    have h2 := ((hasDerivAt_pow 2 t).const_mul (a i * b j + b i * a j)).div_const 2
    have h1 := (hasDerivAt_id t).const_mul (b i * b j)
    refine ((h3.add h2).add h1).congr_deriv ?_
    simp only [q2AxisDerivative, a, b]
    push_cast
    ring
  have hc : Continuous (fun t => q2AxisDerivative i t * q2AxisDerivative j t) := by
    unfold q2AxisDerivative
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) (hc.intervalIntegrable _ _)]
  fin_cases i <;> fin_cases j <;> norm_num [F, a, b, q2AxisStiffness, smul_eq_mul]

/-- The true tensor Lagrange shape for a vertex, edge midpoint, or cell center of a rectangle. -/
def rectangleQ2Shape (R : PoissonRectangle) (i : Fin 3 × Fin 3) (x : V) : ℝ :=
  axisShape i.1 ((x 0 - R.center 0) / (R.width / 2)) *
    axisShape i.2 ((x 1 - R.center 1) / (R.height / 2))

private theorem q2AxisShape_scaled_hasDerivAt (i : Fin 3) (c s x : ℝ) :
    HasDerivAt (fun t => axisShape i ((t - c) / s))
      (q2AxisDerivative i ((x - c) / s) / s) x := by
  have h := ((hasDerivAt_id x).sub_const c).div_const s
  convert (q2AxisShape_hasDerivAt i ((x - c) / s)).comp x h using 1
  · rfl
  · simp only [div_eq_mul_inv, one_mul]

private theorem rectangleQ2Shape_fderiv (R : PoissonRectangle) (i : Fin 3 × Fin 3) (x : V) :
    fderiv ℝ (rectangleQ2Shape R i) x (EuclideanSpace.single 0 1) =
      (q2AxisDerivative i.1 ((x 0 - R.center 0) / (R.width / 2)) / (R.width / 2)) *
        axisShape i.2 ((x 1 - R.center 1) / (R.height / 2)) ∧
    fderiv ℝ (rectangleQ2Shape R i) x (EuclideanSpace.single 1 1) =
      axisShape i.1 ((x 0 - R.center 0) / (R.width / 2)) *
        (q2AxisDerivative i.2 ((x 1 - R.center 1) / (R.height / 2)) / (R.height / 2)) :=
  square_product_coordinate_partials
    (q2AxisShape_scaled_hasDerivAt i.1 (R.center 0) (R.width / 2) (x 0))
    (q2AxisShape_scaled_hasDerivAt i.2 (R.center 1) (R.height / 2) (x 1))

/-- Integrated gradient products of the physical rectangular biquadratic shapes. -/
def rectangleQ2Stiffness (R : PoissonRectangle) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  Matrix.of fun i j => ∫ x in (R.cell : Set V), ∑ k : Fin 2,
    fderiv ℝ (rectangleQ2Shape R i) x (EuclideanSpace.single k 1) *
    fderiv ℝ (rectangleQ2Shape R j) x (EuclideanSpace.single k 1)

private theorem rectangleAxisQ2_stiffness_physical (c s : ℝ) (hs : 0 < s) (i j : Fin 3) :
    (∫ x in c - s..c + s, (q2AxisDerivative i ((x - c) / s) / s) *
      (q2AxisDerivative j ((x - c) / s) / s)) = q2AxisStiffness i j / s := by
  let f (x : ℝ) := q2AxisDerivative i ((x - c) / s) * q2AxisDerivative j ((x - c) / s)
  have he : (fun x => f (s * x + c)) = fun x => q2AxisDerivative i x * q2AxisDerivative j x := by
    funext x
    simp only [f, add_sub_cancel_right, mul_div_cancel_left₀ _ hs.ne']
  have h := intervalIntegral.mul_integral_comp_mul_add (f := f) (a := -1) (b := 1) s c
  have hf : ∫ x in c - s..c + s, f x = s * q2AxisStiffness i j := by
    simpa only [he, mul_neg, mul_one, sub_eq_add_neg, add_comm (-s) c, add_comm s c,
      q2AxisStiffness_integral] using h.symm
  calc
    _ = ∫ x in c - s..c + s, f x / s ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [f, div_mul_div_comm, pow_two]
    _ = _ := by
      rw [intervalIntegral.integral_div, hf]
      field_simp [hs.ne']

private theorem rectangleAxisQ2_mass_physical (c s : ℝ) (hs : 0 < s) (i j : Fin 3) :
    (∫ x in c - s..c + s, axisShape i ((x - c) / s) * axisShape j ((x - c) / s)) =
      s * axisMass i j := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  exact axisMass_physical c s hs i j

set_option maxHeartbeats 1000000 in
-- Separate physical directional derivatives and rescale the two interval integrals.
/-- The physical rectangle's $Q_2$ stiffness has the two aspect-weighted tensor terms. -/
theorem rectangleQ2Stiffness_eq (R : PoissonRectangle) :
    rectangleQ2Stiffness R = q2CellStiffness (R.height / R.width) (R.width / R.height) := by
  ext i j
  let w := R.width / 2
  let h := R.height / 2
  let p (a : Fin 3) (t : ℝ) := axisShape a ((t - R.center 0) / w)
  let q (a : Fin 3) (t : ℝ) := axisShape a ((t - R.center 1) / h)
  let D₀ (a : Fin 3) (t : ℝ) := q2AxisDerivative a ((t - R.center 0) / w) / w
  let D₁ (a : Fin 3) (t : ℝ) := q2AxisDerivative a ((t - R.center 1) / h) / h
  let f (t : ℝ) := D₀ i.1 t * D₀ j.1 t
  let g (t : ℝ) := q i.2 t * q j.2 t
  let k (t : ℝ) := p i.1 t * p j.1 t
  let l (t : ℝ) := D₁ i.2 t * D₁ j.2 t
  have hw : 0 < w := half_pos R.width_pos
  have hh : 0 < h := half_pos R.height_pos
  have hsplit : rectangleQ2Stiffness R i j =
      ∫ x in (R.cell : Set V), f (x 0) * g (x 1) + k (x 0) * l (x 1) := by
    change (∫ x in (R.cell : Set V), ∑ a : Fin 2, _) = _
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp only
    rw [Fin.sum_univ_two, (rectangleQ2Shape_fderiv R i x).1, (rectangleQ2Shape_fderiv R j x).1,
      (rectangleQ2Shape_fderiv R i x).2, (rectangleQ2Shape_fderiv R j x).2]
    dsimp only [f, g, k, l, p, q, D₀, D₁, w, h]
    ring
  have hc (a : Fin 3) : Continuous (axisShape a) :=
    (Lagrange.basis Finset.univ q2Axis a).continuous
  have hd (a : Fin 3) : Continuous (q2AxisDerivative a) := by
    unfold q2AxisDerivative
    fun_prop
  have hf : Continuous (fun x : V => f (x 0) * g (x 1)) := by
    dsimp only [f, g, D₀, q]
    have hx (a : Fin 3) : Continuous (fun x : V => q2AxisDerivative a ((x 0 - R.center 0) / w) / w) :=
      ((hd a).comp (((EuclideanSpace.proj 0 : V →L[ℝ] ℝ).continuous.sub continuous_const).div_const _)).div_const _
    have hy (a : Fin 3) : Continuous (fun x : V => axisShape a ((x 1 - R.center 1) / h)) :=
      (hc a).comp (((EuclideanSpace.proj 1 : V →L[ℝ] ℝ).continuous.sub continuous_const).div_const _)
    exact ((hx i.1).mul (hx j.1)).mul ((hy i.2).mul (hy j.2))
  have hk : Continuous (fun x : V => k (x 0) * l (x 1)) := by
    dsimp only [k, l, p, D₁]
    have hx (a : Fin 3) : Continuous (fun x : V => axisShape a ((x 0 - R.center 0) / w)) :=
      (hc a).comp (((EuclideanSpace.proj 0 : V →L[ℝ] ℝ).continuous.sub continuous_const).div_const _)
    have hy (a : Fin 3) : Continuous (fun x : V => q2AxisDerivative a ((x 1 - R.center 1) / h) / h) :=
      ((hd a).comp (((EuclideanSpace.proj 1 : V →L[ℝ] ℝ).continuous.sub continuous_const).div_const _)).div_const _
    exact ((hx i.1).mul (hx j.1)).mul ((hy i.2).mul (hy j.2))
  rw [hsplit, integral_add (integrableOn_rectangle R hf) (integrableOn_rectangle R hk),
    rectangle_integral_product R f g, rectangle_integral_product R k l]
  change ((∫ t in R.center 0 - w..R.center 0 + w, f t) *
    (∫ t in R.center 1 - h..R.center 1 + h, g t)) +
      ((∫ t in R.center 0 - w..R.center 0 + w, k t) *
        (∫ t in R.center 1 - h..R.center 1 + h, l t)) = _
  simp only [f, g, k, l, D₀, q, p, D₁, rectangleAxisQ2_stiffness_physical _ w hw,
    rectangleAxisQ2_stiffness_physical _ h hh, rectangleAxisQ2_mass_physical _ w hw,
    rectangleAxisQ2_mass_physical _ h hh, q2CellStiffness, Matrix.add_apply,
    Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
  dsimp only [h, w]
  field_simp [R.width_pos.ne', R.height_pos.ne']

/-- The child interval's two endpoints are adjacent nodes of the parent three-node grid. -/
def refinedQ1AxisNode (c i : Fin 2) : Fin 3 :=
  ⟨(c : ℕ) + (i : ℕ), by omega⟩

private theorem refinedQ1AxisScatter_zero :
    (connectivity (refinedQ1AxisNode 0) : Matrix (Fin 3) (Fin 2) ℝ) = !![1, 0; 0, 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.connectivity_apply, refinedQ1AxisNode, Fin.ext_iff]

private theorem refinedQ1AxisScatter_one :
    (connectivity (refinedQ1AxisNode 1) : Matrix (Fin 3) (Fin 2) ℝ) = !![0, 0; 1, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.connectivity_apply, refinedQ1AxisNode, Fin.ext_iff]

private theorem refinedQ1AxisStiffness_eq_scatter :
    refinedQ1AxisStiffness = ∑ c : Fin 2,
      connectivity (refinedQ1AxisNode c) * symmTridiagonalToeplitz 2 (-1) 1 *
        (connectivity (refinedQ1AxisNode c))ᵀ := by
  rw [Fin.sum_univ_two, refinedQ1AxisScatter_zero, refinedQ1AxisScatter_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [refinedQ1AxisStiffness, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_two, symmTridiagonalToeplitz_apply']

private theorem refinedQ1AxisMass_eq_scatter :
    refinedQ1AxisMass = ∑ c : Fin 2,
      connectivity (refinedQ1AxisNode c) * symmTridiagonalToeplitz 2 (1 / 6) (1 / 3) *
        (connectivity (refinedQ1AxisNode c))ᵀ := by
  rw [Fin.sum_univ_two, refinedQ1AxisScatter_zero, refinedQ1AxisScatter_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [refinedQ1AxisMass, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_two, symmTridiagonalToeplitz_apply']

/-- One of the four physical children obtained by bisecting both rectangle edges. -/
def poissonRectangleQ2Child (R : PoissonRectangle) (c : Fin 2 × Fin 2) : PoissonRectangle where
  center := WithLp.toLp 2 ![R.center 0 + rectangleAxisSlope c.1 * (R.width / 4),
    R.center 1 + rectangleAxisSlope c.2 * (R.height / 4)]
  width := R.width / 2
  height := R.height / 2
  width_pos := half_pos R.width_pos
  height_pos := half_pos R.height_pos

/-- The physical location of a parent tensor node. -/
def poissonRectangleQ2Node (R : PoissonRectangle) (i : Fin 3 × Fin 3) : V :=
  WithLp.toLp 2 ![R.center 0 + q2Axis i.1 * (R.width / 2),
    R.center 1 + q2Axis i.2 * (R.height / 2)]

/-- Every fine bilinear corner is the corresponding parent biquadratic node. -/
theorem poissonRectangleQ2Child_vertex (R : PoissonRectangle) (c : Fin 2 × Fin 2) (i : Fin 4) :
    (poissonRectangleQ2Child R c).vertex i = poissonRectangleQ2Node R
      (refinedQ1AxisNode c.1 (poissonSquareCorner i).1,
        refinedQ1AxisNode c.2 (poissonSquareCorner i).2) := by
  obtain ⟨c₀, c₁⟩ := c
  ext k
  change ((poissonRectangleQ2Child R (c₀, c₁)).linearPart
    (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex i)) +
    (poissonRectangleQ2Child R (c₀, c₁)).center) k = _
  fin_cases k <;> fin_cases i <;> fin_cases c₀ <;> fin_cases c₁ <;>
    norm_num [poissonRectangleQ2Child, poissonRectangleQ2Node, refinedQ1AxisNode,
      PoissonRectangle.linearPart_apply, poissonReferenceTensorNode, Approximation.TensorLagrange.node,
      poissonSquareCorner,
      q1Axis, q2Axis, quadrilateralVertexIndex, rectangleAxisSlope, PiLp.add_apply,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
    ring

private def refinedQ1CellScatter (c : Fin 2 × Fin 2) :
    Matrix (Fin 3 × Fin 3) (Fin 2 × Fin 2) ℝ :=
  connectivity (refinedQ1AxisNode c.1) ⊗ₖ connectivity (refinedQ1AxisNode c.2)

/-- The physical refined bilinear stiffness assembled at the nine parent nodes. -/
def rectangleRefinedQ1Stiffness (R : PoissonRectangle) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  ∑ c : Fin 2 × Fin 2, refinedQ1CellScatter c *
    (rectangleQ1Stiffness (poissonRectangleQ2Child R c)).submatrix
      poissonSquareCorner.symm poissonSquareCorner.symm *
    (refinedQ1CellScatter c)ᵀ

/-- For the four children, summing their true stiffnesses gives exactly the
parent-cell refined bilinear tensor energy. -/
theorem rectangleRefinedQ1Stiffness_eq (R : PoissonRectangle) :
    rectangleRefinedQ1Stiffness R = refinedQ1CellStiffness (R.height / R.width)
      (R.width / R.height) := by
  let K := symmTridiagonalToeplitz 2 (-1 : ℝ) 1
  let M := symmTridiagonalToeplitz 2 (1 / 6 : ℝ) (1 / 3)
  have hcell (c : Fin 2 × Fin 2) :
      (rectangleQ1Stiffness (poissonRectangleQ2Child R c)).submatrix
        poissonSquareCorner.symm poissonSquareCorner.symm =
      (R.height / R.width) • (K ⊗ₖ M) + (R.width / R.height) • (M ⊗ₖ K) := by
    ext i j
    rw [Matrix.submatrix_apply, rectangleQ1Stiffness_tensor]
    simp only [poissonRectangleQ2Child, K, M, Equiv.apply_symm_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    field_simp [R.width_pos.ne', R.height_pos.ne']
  simp only [rectangleRefinedQ1Stiffness, hcell, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, refinedQ1CellScatter, ← Matrix.kroneckerMap_transpose,
    ← mul_kronecker_mul, Finset.sum_add_distrib, ← Finset.smul_sum, refinedQ1CellStiffness,
    refinedQ1AxisStiffness_eq_scatter, refinedQ1AxisMass_eq_scatter]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, add_kronecker, kronecker_add, K, M]
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The actual physical $Q_2$ and refined $Q_1$ cell energy matrices admit
uniform comparison on their common physical nodal coordinates. -/
theorem rectangleQ2_refinedQ1_stiffness_bounds (R : PoissonRectangle) :
    (rectangleQ2Stiffness R - (1 / 3 : ℝ) • rectangleRefinedQ1Stiffness R).PosSemidef ∧
      ((4 : ℝ) • rectangleRefinedQ1Stiffness R - rectangleQ2Stiffness R).PosSemidef := by
  rw [rectangleQ2Stiffness_eq, rectangleRefinedQ1Stiffness_eq]
  exact q2_refinedQ1Cell_stiffness_bounds _ _
    (div_nonneg R.height_pos.le R.width_pos.le) (div_nonneg R.width_pos.le R.height_pos.le)

/-- Scatter the three parent nodes to the common essential-boundary-free grid. -/
def poissonSquareQ2AxisScatter (m : ℕ) (c : Fin (m + 1)) : Matrix (Fin (2 * m + 1)) (Fin 3) ℝ :=
  Matrix.of fun i j => if (i : ℕ) + 1 = 2 * (c : ℕ) + (j : ℕ) then 1 else 0

private def squareQ2FineCell (m : ℕ) : (Fin (m + 1) × Fin 2) ≃ Fin (2 * m + 1 + 1) :=
  finProdFinEquiv.trans (finCongr (by omega))

private theorem squareQ2FineCell_val (m : ℕ) (c : Fin (m + 1)) (d : Fin 2) :
    (squareQ2FineCell m (c, d) : ℕ) = (d : ℕ) + 2 * (c : ℕ) := rfl

private theorem squareQ2AxisScatter_comp (m : ℕ) (c : Fin (m + 1)) (d : Fin 2) :
    poissonSquareQ2AxisScatter m c * connectivity (refinedQ1AxisNode d) =
      poissonInteriorAxisScatter (2 * m + 1) (squareQ2FineCell m (c, d)) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (refinedQ1AxisNode d j)]
  · simp only [connectivity_apply, ite_true, mul_one]
    change (if (i : ℕ) + 1 = 2 * (c : ℕ) + ((d : ℕ) + (j : ℕ)) then (1 : ℝ) else 0) =
      (if (squareQ2FineCell m (c, d) : ℕ) + (j : ℕ) = (i : ℕ) + 1 then 1 else 0)
    rw [squareQ2FineCell_val, Nat.add_comm (d : ℕ) (2 * (c : ℕ)), Nat.add_assoc]
    exact if_congr eq_comm rfl rfl
  · intro b _ hb
    simp only [connectivity_apply, ite_eq_right hb, mul_zero]
  · simp

private def squareQ2ParentScatter (m : ℕ) (c : Fin (m + 1) × Fin (m + 1)) :
    Matrix (Fin (2 * m + 1) × Fin (2 * m + 1)) (Fin 3 × Fin 3) ℝ :=
  poissonSquareQ2AxisScatter m c.1 ⊗ₖ poissonSquareQ2AxisScatter m c.2

private def squareQ2FineCellPair (m : ℕ) :
    (Fin (m + 1) × Fin (m + 1)) × (Fin 2 × Fin 2) ≃
      (Fin (2 * m + 1 + 1) × Fin (2 * m + 1 + 1)) :=
  (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr (squareQ2FineCell m) (squareQ2FineCell m))

private theorem squareQ2ParentScatter_comp (m : ℕ)
    (c : Fin (m + 1) × Fin (m + 1)) (d : Fin 2 × Fin 2) :
    squareQ2ParentScatter m c * refinedQ1CellScatter d =
      poissonInteriorAxisScatter (2 * m + 1) (squareQ2FineCellPair m (c, d)).1 ⊗ₖ
        poissonInteriorAxisScatter (2 * m + 1) (squareQ2FineCellPair m (c, d)).2 := by
  rw [squareQ2ParentScatter, refinedQ1CellScatter, ← mul_kronecker_mul,
    squareQ2AxisScatter_comp, squareQ2AxisScatter_comp]
  rfl

private theorem refinedQ1CellStiffness_one_eq_sum :
    refinedQ1CellStiffness 1 1 = ∑ d : Fin 2 × Fin 2,
      refinedQ1CellScatter d * poissonSquareQ1ElementStiffness * (refinedQ1CellScatter d)ᵀ := by
  simp only [refinedQ1CellStiffness, refinedQ1CellScatter, poissonSquareQ1ElementStiffness, one_smul,
    Matrix.mul_add, Matrix.add_mul, ← Matrix.kroneckerMap_transpose, ← mul_kronecker_mul,
    Finset.sum_add_distrib, refinedQ1AxisStiffness_eq_scatter, refinedQ1AxisMass_eq_scatter]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, add_kronecker, kronecker_add]
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.add_apply]
  ring

/-- The homogeneous biquadratic stiffness on a square grid with $m+1$ parent cells per axis. -/
def poissonSquareQ2AssembledStiffness (m : ℕ) :
    Matrix (Fin (2 * m + 1) × Fin (2 * m + 1)) (Fin (2 * m + 1) × Fin (2 * m + 1)) ℝ :=
  ∑ c, squareQ2ParentScatter m c * q2CellStiffness 1 1 * (squareQ2ParentScatter m c)ᵀ

/-- Assembling the refined parent blocks is exactly the fine uniform square
$Q_1$ matrix used by the geometric multigrid hierarchy. -/
theorem poissonSquareRefinedQ1AssembledStiffness_eq (m : ℕ) :
    (∑ c, squareQ2ParentScatter m c * refinedQ1CellStiffness 1 1 * (squareQ2ParentScatter m c)ᵀ) =
      poissonSquareQ1AssembledStiffness (2 * m + 1) := by
  classical
  simp only [refinedQ1CellStiffness_one_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  let F (a : (Fin (m + 1) × Fin (m + 1)) × (Fin 2 × Fin 2)) :=
    squareQ2ParentScatter m a.1 *
      (refinedQ1CellScatter a.2 * poissonSquareQ1ElementStiffness * (refinedQ1CellScatter a.2)ᵀ) *
      (squareQ2ParentScatter m a.1)ᵀ
  change (∑ c, ∑ d, F (c, d)) = _
  rw [← Fintype.sum_prod_type F]
  unfold poissonSquareQ1AssembledStiffness
  refine Fintype.sum_equiv (squareQ2FineCellPair m) _ _ fun a => ?_
  rcases a with ⟨c, d⟩
  calc
    F (c, d) = (squareQ2ParentScatter m c * refinedQ1CellScatter d) *
        poissonSquareQ1ElementStiffness *
        (squareQ2ParentScatter m c * refinedQ1CellScatter d)ᵀ := by
      simp only [F, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [squareQ2ParentScatter_comp]

/-- The free uniform-square $Q_2$ stiffness is between one third and four
times the free refined $Q_1$ stiffness in the same nodal ordering. -/
theorem poissonSquareQ2_refinedQ1_bounds (m : ℕ) :
    let A₂ := poissonSquareQ2AssembledStiffness m
    let A₁ := poissonSquareQ1AssembledStiffness (2 * m + 1)
    (A₂ - (1 / 3 : ℝ) • A₁).PosSemidef ∧ ((4 : ℝ) • A₁ - A₂).PosSemidef := by
  have h := q2_refinedQ1_assembly_bounds (squareQ2ParentScatter m)
    (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (fun _ => zero_le_one)
  exact poissonSquareRefinedQ1AssembledStiffness_eq m ▸ h

/-- The free uniform-square biquadratic stiffness is positive definite. -/
theorem poissonSquareQ2AssembledStiffness_posDef (m : ℕ) :
    (poissonSquareQ2AssembledStiffness m).PosDef := by
  have h₁ : (poissonSquareQ1AssembledStiffness (2 * m + 1)).PosDef := by
    rw [poissonSquareQ1AssembledStiffness_eq]
    exact poissonSquareQ1Stencil_posDef _
  have h := (h₁.smul (by norm_num : (0 : ℝ) < 1 / 3)).posSemidef_add
    (poissonSquareQ2_refinedQ1_bounds m).1
  simpa only [sub_add_cancel] using h

private theorem poissonSquareQ2AxisScatter_at_center (m : ℕ) (c : Fin (m + 1)) (j : Fin 3) :
    poissonSquareQ2AxisScatter m c 0 j = if c = 0 ∧ j = 1 then 1 else 0 := by
  unfold poissonSquareQ2AxisScatter
  rw [Matrix.of_apply]
  apply if_congr ?_ rfl rfl
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, zero_add]
  omega

private theorem squareQ2ParentScatter_gather_center (m : ℕ)
    (c : Fin (m + 1) × Fin (m + 1)) :
    (squareQ2ParentScatter m c)ᵀ *ᵥ
        (Pi.single (0, 0) 1 : Fin (2 * m + 1) × Fin (2 * m + 1) → ℝ) =
      if c = (0, 0) then (Pi.single (1, 1) 1 : Fin 3 × Fin 3 → ℝ) else 0 := by
  funext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply, squareQ2ParentScatter,
    Matrix.kroneckerMap_apply, poissonSquareQ2AxisScatter_at_center, poissonSquareQ2AxisScatter_at_center]
  simp only [ite_apply, Prod.ext_iff, Pi.single_apply, Pi.zero_apply]
  split_ifs <;> simp_all

private theorem squareQ2ParentAssembly_center (m : ℕ) (T : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) :
    let v : Fin (2 * m + 1) × Fin (2 * m + 1) → ℝ := Pi.single (0, 0) 1
    let A := ∑ c, squareQ2ParentScatter m c * T * (squareQ2ParentScatter m c)ᵀ
    v ⬝ᵥ (A *ᵥ v) = T (1, 1) (1, 1) := by
  classical
  intro v A
  change v ⬝ᵥ ((∑ c, squareQ2ParentScatter m c * T * (squareQ2ParentScatter m c)ᵀ) *ᵥ v) = _
  rw [Matrix.sum_mulVec, dotProduct_sum]
  have hcell (c : Fin (m + 1) × Fin (m + 1)) :
      v ⬝ᵥ ((squareQ2ParentScatter m c * T * (squareQ2ParentScatter m c)ᵀ) *ᵥ v) =
        let w := (squareQ2ParentScatter m c)ᵀ *ᵥ v
        w ⬝ᵥ (T *ᵥ w) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose (squareQ2ParentScatter m c)ᵀ v,
      Matrix.transpose_transpose]
  simp only [hcell, v, squareQ2ParentScatter_gather_center]
  rw [Finset.sum_eq_single (0, 0)]
  · simp only [ite_true, mulVec_single_one, single_dotProduct, one_mul, col_apply]
  · intro c _ hc
    simp only [ite_eq_right hc, mulVec_zero, zero_dotProduct]
  · simp

/-- The vector of unit value at the first cell center gives an exact $Q_2$
to refined $Q_1$ stiffness ratio of $32/15$. -/
theorem poissonSquareQ2_refinedQ1_center_ratio (m : ℕ) :
    let v : Fin (2 * m + 1) × Fin (2 * m + 1) → ℝ := Pi.single (0, 0) 1
    v ≠ 0 ∧
      v ⬝ᵥ (poissonSquareQ2AssembledStiffness m *ᵥ v) =
        (32 / 15 : ℝ) * (v ⬝ᵥ (poissonSquareQ1AssembledStiffness (2 * m + 1) *ᵥ v)) := by
  intro v
  constructor
  · intro h
    have hz := congrFun h (0, 0)
    simp [v] at hz
  · rw [poissonSquareQ2AssembledStiffness,
      ← poissonSquareRefinedQ1AssembledStiffness_eq,
      squareQ2ParentAssembly_center, squareQ2ParentAssembly_center]
    norm_num [q2CellStiffness, refinedQ1CellStiffness, q2AxisStiffness, refinedQ1AxisStiffness,
      refinedQ1AxisMass, Chapter04.RectangularQ2Pressure.axisMass_eq, Matrix.kroneckerMap_apply]

end
end ElmanSilvesterWathen.Chapter02
