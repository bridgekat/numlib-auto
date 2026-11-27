/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.MeasureTheory.Integral.AxisBox
import Numlib.LinearAlgebra.Matrix.Kronecker.Spectral
import Numlib.Analysis.Matrix.SpectralNorm
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquarePhysicalStencil

/-! # Physical tensor assembly and Galerkin transfer on Cartesian boxes -/

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 EuclideanSpace Matrix MeasureTheory Multigrid Set
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {d : ℕ}

local notation "V" => FlowSpace d
local notation "Corner" => (Fin d → Fin 2)
private abbrev HyperrectangleNodes (n : Fin d → ℕ) := (k : Fin d) → Fin (n k)
local notation "Nodes[" n "]" => HyperrectangleNodes n
local notation "K[" n "]" => symmTridiagonalToeplitz n (-1 : ℝ) 2
local notation "M[" n "]" => symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)
local notation "K₀" => symmTridiagonalToeplitz 2 (-1 : ℝ) 1
local notation "M₀" => symmTridiagonalToeplitz 2 (1 / 6 : ℝ) (1 / 3)

/-! ## Local integration and assembly -/

/-- The open physical cell with center `c` and coordinate spacings `w`. -/
def poissonHyperrectangleCell (c : V) (w : Fin d → ℝ) :=
  axisBox (fun k => c k - w k / 2) (fun k => c k + w k / 2)

/-- The multilinear shape function of a physical corner. -/
def poissonHyperrectangleShape (c : V) (w : Fin d → ℝ) (i : Corner) (x : V) : ℝ :=
  ∏ k, rectangleAxisHat (i k) (c k) (w k) (x k)

theorem poissonHyperrectangleShape_partial (c : V) (w : Fin d → ℝ)
    (i : Corner) (x : V) (k : Fin d) :
    fderiv ℝ (poissonHyperrectangleShape c w i) x (EuclideanSpace.single k 1) =
      ∏ j, if j = k then rectangleAxisSlope (i j) / w j
        else rectangleAxisHat (i j) (c j) (w j) (x j) := by
  let f (j : Fin d) (y : V) := rectangleAxisHat (i j) (c j) (w j) (y j)
  have hd : HasFDerivAt (𝕜 := ℝ) (fun y => ∏ j, f j y)
      (∑ j, (∏ a ∈ Finset.univ.erase j, f a x) •
        ((rectangleAxisSlope (i j) / w j) • (EuclideanSpace.proj j : V →L[ℝ] ℝ))) x :=
    HasFDerivAt.finsetProd fun j _ => rectangleAxisHat_hasFDerivAt (i j) (c j) (w j) j x
  change fderiv ℝ (fun y => ∏ j, f j y) x _ = _
  rw [hd.fderiv]
  have hproj (j : Fin d) :
      (EuclideanSpace.proj j : V →L[ℝ] ℝ) (EuclideanSpace.single k 1) =
        if j = k then 1 else 0 := by
    change Pi.single (M := fun _ : Fin d => ℝ) k (1 : ℝ) j = _
    simp only [Pi.single_apply, eq_comm]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, hproj]
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left rfl, mul_one, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ite_eq_left rfl]
    rw [mul_comm (∏ a ∈ Finset.univ.erase k, f a x)]
    congr 1
    exact Finset.prod_congr rfl fun j hj => (ite_eq_right (Finset.ne_of_mem_erase hj)).symm
  · intro j _ hj
    rw [ite_eq_right hj, mul_zero, mul_zero]
  · simp

private theorem hyperrectangle_integral_product (c : V) {w : Fin d → ℝ} (hw : ∀ k, 0 < w k)
    (f : Fin d → ℝ → ℝ) :
    (∫ x in (poissonHyperrectangleCell c w : Set V), ∏ k, f k (x k)) =
      ∏ k, ∫ t in c k - w k / 2..c k + w k / 2, f k t := by
  rw [poissonHyperrectangleCell, integral_axisBox_prod]
  apply Finset.prod_congr rfl
  intro k _
  rw [intervalIntegral.integral_of_le (by linarith [hw k]), integral_Ioc_eq_integral_Ioo]

/-- Mass entries are products of the physical corner hats integrated over the cell. -/
def poissonHyperrectangleElementMass (c : V) (w : Fin d → ℝ) : Matrix Corner Corner ℝ :=
  fun i j => ∫ x in (poissonHyperrectangleCell c w : Set V),
    poissonHyperrectangleShape c w i x * poissonHyperrectangleShape c w j x

/-- The local stiffness integrates the physical scalar product of the gradients. -/
def poissonHyperrectangleElementStiffness (c : V) (w : Fin d → ℝ) :
    Matrix Corner Corner ℝ :=
  fun i j => ∫ x in (poissonHyperrectangleCell c w : Set V),
    ∑ k, fderiv ℝ (poissonHyperrectangleShape c w i) x (EuclideanSpace.single k 1) *
      fderiv ℝ (poissonHyperrectangleShape c w j) x (EuclideanSpace.single k 1)

private def hyperrectangleAxisDirectional (w : Fin d → ℝ) (k j : Fin d) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  if j = k then (w j)⁻¹ • K₀ else w j • M₀

/-- Each interval mass contributes exactly its physical side length. -/
theorem poissonHyperrectangleElementMass_tensor (c : V) {w : Fin d → ℝ} (hw : ∀ k, 0 < w k) :
    poissonHyperrectangleElementMass c w = piKronecker (fun k => w k • M₀) := by
  ext i j
  change (∫ x in (poissonHyperrectangleCell c w : Set V),
    (∏ k, rectangleAxisHat (i k) (c k) (w k) (x k)) *
      (∏ k, rectangleAxisHat (j k) (c k) (w k) (x k))) = _
  simp_rw [← Finset.prod_mul_distrib]
  rw [hyperrectangle_integral_product c hw (fun k t =>
    rectangleAxisHat (i k) (c k) (w k) t * rectangleAxisHat (j k) (c k) (w k) t)]
  simp only [rectangleAxisHat_mass _ _ _ _ (hw _), piKronecker_apply, Matrix.smul_apply,
    smul_eq_mul]

/-- A derivative direction contributes its inverse physical spacing and
the other axes contribute their physical interval masses. -/
theorem poissonHyperrectangleElementStiffness_tensor (c : V) {w : Fin d → ℝ}
    (hw : ∀ k, 0 < w k) :
    poissonHyperrectangleElementStiffness c w =
      ∑ k, piKronecker (hyperrectangleAxisDirectional w k) := by
  ext i j
  let f (k a : Fin d) (t : ℝ) :=
    if a = k then (rectangleAxisSlope (i a) / w a) * (rectangleAxisSlope (j a) / w a)
    else rectangleAxisHat (i a) (c a) (w a) t * rectangleAxisHat (j a) (c a) (w a) t
  have hf (k a : Fin d) : Continuous (fun x : V => f k a (x a)) := by
    by_cases ha : a = k
    · simpa only [f, ite_eq_left ha] using continuous_const
    · simp only [f, ite_eq_right ha]
      have hproj : Continuous (fun x : V => x a) :=
        (EuclideanSpace.proj a : V →L[ℝ] ℝ).continuous
      exact ((rectangleAxisHat_continuous _ _ _).comp hproj).mul
        ((rectangleAxisHat_continuous _ _ _).comp hproj)
  have hint (k : Fin d) : IntegrableOn (fun x : V => ∏ a, f k a (x a))
      (poissonHyperrectangleCell c w : Set V) :=
    ((continuous_finsetProd _ fun a _ => hf k a).continuousOn.integrableOn_compact
      (axisBox_isBounded _ _).isCompact_closure).mono_set subset_closure
  have he (x : V) (k : Fin d) :
      fderiv ℝ (poissonHyperrectangleShape c w i) x (EuclideanSpace.single k 1) *
      fderiv ℝ (poissonHyperrectangleShape c w j) x (EuclideanSpace.single k 1) =
        ∏ a, f k a (x a) := by
    rw [poissonHyperrectangleShape_partial, poissonHyperrectangleShape_partial,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a _
    by_cases ha : a = k <;> simp [f, ha]
  have hi (k a : Fin d) :
      (∫ t in c a - w a / 2..c a + w a / 2, f k a t) =
        hyperrectangleAxisDirectional w k a (i a) (j a) := by
    by_cases ha : a = k
    · simp only [f, hyperrectangleAxisDirectional, ite_eq_left ha, intervalIntegral.integral_const,
        smul_eq_mul, Matrix.smul_apply, ← rectangleAxisSlope_mul]
      rw [show c a + w a / 2 - (c a - w a / 2) = w a by ring]
      field_simp [(hw a).ne']
    · simp only [f, hyperrectangleAxisDirectional, ite_eq_right ha, Matrix.smul_apply, smul_eq_mul,
        rectangleAxisHat_mass _ _ _ _ (hw _)]
  simp only [poissonHyperrectangleElementStiffness, he, Matrix.sum_apply]
  rw [integral_finsetSum _ (fun k _ => hint k)]
  simp_rw [hyperrectangle_integral_product c hw, hi, piKronecker_apply]

private theorem hyperrectangle_assemble_tensor (n : Fin d → ℕ)
    (B : Fin d → Matrix (Fin 2) (Fin 2) ℝ) :
    (∑ cell : (k : Fin d) → Fin (n k + 1),
      let S := piKronecker fun k => poissonInteriorAxisScatter (n k) (cell k)
      S * piKronecker B * Sᵀ) =
        piKronecker (fun k => ∑ a : Fin (n k + 1),
          let S := poissonInteriorAxisScatter (n k) a
          S * B k * Sᵀ) := by
  ext i j
  simp only [Matrix.sum_apply, transpose_piKronecker, piKronecker_mul_piKronecker,
    piKronecker_apply, Fintype.prod_sum]

/-- The center of a physical uniform cell, with a separate resolution on each axis. -/
def poissonHyperrectangleCellCenter (n : Fin d → ℕ) (w : Fin d → ℝ)
    (a : (k : Fin d) → Fin (n k + 1)) : V :=
  WithLp.toLp 2 fun k => (((a k : ℕ) : ℝ) + 1 / 2) * w k

/-- Physical stiffness assembled with the exterior Dirichlet nodes eliminated. -/
def poissonHyperrectanglePhysicalStiffness (n : Fin d → ℕ) (w : Fin d → ℝ) :
    Matrix (Nodes[n]) (Nodes[n]) ℝ :=
  ∑ a, let S := piKronecker fun k => poissonInteriorAxisScatter (n k) (a k)
       S * poissonHyperrectangleElementStiffness (poissonHyperrectangleCellCenter n w a) w * Sᵀ

/-- Consistent mass assembled on the same physical free nodes. -/
def poissonHyperrectanglePhysicalMass (n : Fin d → ℕ) (w : Fin d → ℝ) :
    Matrix (Nodes[n]) (Nodes[n]) ℝ :=
  ∑ a, let S := piKronecker fun k => poissonInteriorAxisScatter (n k) (a k)
       S * poissonHyperrectangleElementMass (poissonHyperrectangleCellCenter n w a) w * Sᵀ

/-- The assembled, physically scaled interval factor in each stiffness direction. -/
def poissonHyperrectangleAxisFactor (n : Fin d → ℕ) (w : Fin d → ℝ) (k j : Fin d) :
    Matrix (Fin (n j)) (Fin (n j)) ℝ :=
  if j = k then (w j)⁻¹ • K[n j] else w j • M[n j]

/-- Physical assembly preserves the finite-family tensor stiffness formula. -/
theorem poissonHyperrectanglePhysicalStiffness_eq (n : Fin d → ℕ) {w : Fin d → ℝ}
    (hw : ∀ k, 0 < w k) :
    poissonHyperrectanglePhysicalStiffness n w =
      ∑ k, piKronecker (poissonHyperrectangleAxisFactor n w k) := by
  simp only [poissonHyperrectanglePhysicalStiffness,
    poissonHyperrectangleElementStiffness_tensor _ hw, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [hyperrectangle_assemble_tensor]
  congr 1
  funext j
  by_cases hj : j = k
  · simp [hyperrectangleAxisDirectional, poissonHyperrectangleAxisFactor, hj,
      Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, poissonAxisScatter_toeplitz]
  · simp [hyperrectangleAxisDirectional, poissonHyperrectangleAxisFactor, hj,
      Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, poissonAxisScatter_toeplitz]
    norm_num

/-- Physical assembly retains the product of the consistent interval mass matrices. -/
theorem poissonHyperrectanglePhysicalMass_eq (n : Fin d → ℕ) {w : Fin d → ℝ}
    (hw : ∀ k, 0 < w k) :
    poissonHyperrectanglePhysicalMass n w = piKronecker (fun k => w k • M[n k]) := by
  simp only [poissonHyperrectanglePhysicalMass, poissonHyperrectangleElementMass_tensor _ hw,
    hyperrectangle_assemble_tensor]
  congr 1
  funext k
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, poissonAxisScatter_toeplitz]
  norm_num

/-! ## Physical nodal transfer and coarsening -/

/-- Simultaneous bisection adds one fine vertex between each pair of coarse vertices. -/
abbrev poissonHyperrectangleFineCount (n : Fin d → ℕ) (k : Fin d) : ℕ := 2 * n k + 1

/-- The width of the overall box in each direction is preserved by refinement. -/
theorem poissonHyperrectangle_extent (n : Fin d → ℕ) (w : Fin d → ℝ) (k : Fin d) :
    ((poissonHyperrectangleFineCount n k : ℝ) + 1) * (w k / 2) =
      ((n k : ℝ) + 1) * w k := by
  push_cast [poissonHyperrectangleFineCount]
  ring

/-- The tensor of the physical coarse nodal hats on the individual axes. -/
def poissonHyperrectangleNodalHat (n : Fin d → ℕ) (w : Fin d → ℝ) (j : Nodes[n])
    (x : V) : ℝ :=
  ∏ k, max 0 (1 - |x k / w k - ((j k : ℕ) + 1 : ℝ)|)

/-- A physical free interior vertex of the box. -/
def poissonHyperrectangleInteriorVertex (n : Fin d → ℕ) (w : Fin d → ℝ)
    (i : Nodes[n]) : V :=
  WithLp.toLp 2 fun k => ((i k : ℕ) + 1 : ℝ) * w k

private theorem hyperrectangle_axis_hat_on_cell {n : ℕ} {h : ℝ} (hh : 0 < h)
    (k : Fin (n + 1)) (i : Fin n) (x : ℝ)
    (hx : x ∈ Icc (((k : ℕ) : ℝ) * h) ((((k : ℕ) : ℝ) + 1) * h)) :
    max 0 (1 - |x / h - ((i : ℕ) + 1 : ℝ)|) =
      ∑ p : Fin 2, poissonInteriorAxisScatter n k i p *
        rectangleAxisHat p ((((k : ℕ) : ℝ) + 1 / 2) * h) h x := by
  let t := x / h
  have hleft : ((k : ℕ) : ℝ) ≤ t := (le_div_iff₀ hh).2 hx.1
  have hright : t ≤ ((k : ℕ) : ℝ) + 1 := (div_le_iff₀ hh).2 hx.2
  have hs : (x - ((((k : ℕ) : ℝ) + 1 / 2) * h - h / 2)) / h =
      t - ((k : ℕ) : ℝ) := by
    dsimp only [t]
    field_simp [hh.ne']
    ring
  simp only [Fin.sum_univ_two, poissonInteriorAxisScatter, Matrix.of_apply, Fin.val_zero,
    Fin.val_one, Nat.add_zero, rectangleAxisHat, hs, poissonUnitIntervalHat_affine]
  change max 0 (1 - |t - (((i : ℕ) : ℝ) + 1)|) = _
  by_cases hk : (k : ℕ) = (i : ℕ) + 1
  · have hcast : ((k : ℕ) : ℝ) = ((i : ℕ) : ℝ) + 1 := by exact_mod_cast hk
    rw [abs_of_nonneg (by linarith only [hleft, hcast]),
      max_eq_right (by linarith only [hright, hcast])]
    simp [hk, rectangleAxisSlope]
    linarith only [hcast]
  · by_cases hk' : (k : ℕ) = (i : ℕ)
    · have hval : ((k : ℕ) : ℝ) = ((i : ℕ) : ℝ) := by exact_mod_cast hk'
      have hcast : ((k : ℕ) : ℝ) + 1 = ((i : ℕ) : ℝ) + 1 := congrArg (· + 1) hval
      rw [abs_of_nonpos (by linarith only [hright, hcast]),
        max_eq_right (by linarith only [hleft, hcast])]
      simp [hk', rectangleAxisSlope]
      linarith only [hcast]
    · have ho : (k : ℕ) + 1 ≤ i ∨ (i : ℕ) + 2 ≤ k := by omega
      have habs : 1 ≤ |t - (((i : ℕ) : ℝ) + 1)| := by
        rcases ho with h | h
        · have hc : ((k : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
          exact le_trans (by linarith only [hright, hc]) (neg_le_abs _)
        · have hc : ((i : ℕ) : ℝ) + 2 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast h
          exact le_trans (by linarith only [hleft, hc]) (le_abs_self _)
      rw [max_eq_left (sub_nonpos.mpr habs)]
      simp [hk, hk']

/-- Exact multilinear interpolation on the refined free nodal coordinates. -/
def poissonHyperrectangleProlong (n : Fin d → ℕ) :
    Matrix (Nodes[poissonHyperrectangleFineCount n]) (Nodes[n]) ℝ :=
  piKronecker fun k => linearInterpolation (n k)

private theorem hyperrectangle_axis_hat_fine {m : ℕ} (i : Fin (2 * m + 1)) (j : Fin m) :
    max 0 (1 - |((i : ℕ) + 1 : ℝ) / 2 - ((j : ℕ) + 1 : ℝ)|) =
      linearInterpolation m i j := by
  rw [linearInterpolation_apply]
  split_ifs with h₀ h₁ h₂
  · have hi : ((i : ℕ) : ℝ) = 2 * ((j : ℕ) : ℝ) + 1 := by exact_mod_cast h₀
    rw [hi, show (2 * ((j : ℕ) : ℝ) + 1 + 1) / 2 - (((j : ℕ) : ℝ) + 1) = 0 by ring]
    norm_num
  · have hi : ((i : ℕ) : ℝ) = 2 * ((j : ℕ) : ℝ) := by exact_mod_cast h₁
    rw [hi, show (2 * ((j : ℕ) : ℝ) + 1) / 2 - (((j : ℕ) : ℝ) + 1) = -1 / 2 by ring]
    norm_num
  · have hi : ((i : ℕ) : ℝ) = 2 * ((j : ℕ) : ℝ) + 2 := by exact_mod_cast h₂
    rw [hi, show (2 * ((j : ℕ) : ℝ) + 2 + 1) / 2 - (((j : ℕ) : ℝ) + 1) = 1 / 2 by ring]
    norm_num
  · have hi : (i : ℕ) + 1 ≤ 2 * (j : ℕ) ∨ 2 * (j : ℕ) + 4 ≤ (i : ℕ) + 1 := by omega
    apply max_eq_left
    apply sub_nonpos.mpr
    rcases hi with h | h
    · have ho : ((i : ℕ) : ℝ) + 1 ≤ 2 * ((j : ℕ) : ℝ) := by exact_mod_cast h
      exact le_trans (by linarith only [ho]) (neg_le_abs _)
    · have ho : 2 * ((j : ℕ) : ℝ) + 4 ≤ ((i : ℕ) : ℝ) + 1 := by exact_mod_cast h
      exact le_trans (by linarith only [ho]) (le_abs_self _)

/-- Prolongation entries sample actual coarse hats at the physical fine nodes. -/
theorem poissonHyperrectangleProlong_physical (n : Fin d → ℕ) {w : Fin d → ℝ}
    (hw : ∀ k, 0 < w k) (i : Nodes[poissonHyperrectangleFineCount n]) (j : Nodes[n]) :
    poissonHyperrectangleProlong n i j =
      poissonHyperrectangleNodalHat n w j
        (poissonHyperrectangleInteriorVertex _ (fun k => w k / 2) i) := by
  rw [poissonHyperrectangleProlong, piKronecker_apply, poissonHyperrectangleNodalHat]
  apply Finset.prod_congr rfl
  intro k _
  change linearInterpolation (n k) (i k) (j k) =
    max 0 (1 - |(((i k : ℕ) + 1 : ℝ) * (w k / 2)) / w k - ((j k : ℕ) + 1 : ℝ)|)
  rw [show (((i k : ℕ) + 1 : ℝ) * (w k / 2)) / w k =
      ((i k : ℕ) + 1 : ℝ) / 2 by field_simp [(hw k).ne']]
  exact (hyperrectangle_axis_hat_fine (i k) (j k)).symm

private theorem hyperrectangleCoarse_tensor (n : Fin d → ℕ)
    (B : (k : Fin d) → Matrix (Fin (poissonHyperrectangleFineCount n k))
      (Fin (poissonHyperrectangleFineCount n k)) ℝ) :
    poissonCoarseMatrix (piKronecker B) (poissonHyperrectangleProlong n) =
      piKronecker (fun k => poissonCoarseMatrix (B k) (linearInterpolation (n k))) := by
  simp only [poissonCoarseMatrix, poissonHyperrectangleProlong, transpose_piKronecker,
    piKronecker_mul_piKronecker]

private theorem hyperrectangleCoarse_axisMass (n : ℕ) (w : ℝ) :
    poissonCoarseMatrix ((w / 2) • M[2 * n + 1]) (linearInterpolation n) =
      w • M[n] := by
  rw [poissonCoarseMatrix, Matrix.mul_smul, Matrix.smul_mul, ← poissonCoarseMatrix,
    poissonLinear_coarseMass, smul_smul]
  congr 1
  ring

private theorem hyperrectangleCoarse_axisStiffness (n : ℕ) {w : ℝ} (hw : 0 < w) :
    poissonCoarseMatrix ((w / 2)⁻¹ • K[2 * n + 1]) (linearInterpolation n) =
      w⁻¹ • K[n] := by
  rw [poissonCoarseMatrix, Matrix.mul_smul, Matrix.smul_mul, ← poissonCoarseMatrix,
    poissonLinear_coarseStencil, smul_smul]
  congr 1
  field_simp [hw.ne']

/-- Exact Galerkin coarsening for the physical consistent mass on a fixed box. -/
theorem poissonHyperrectanglePhysicalMass_galerkin (n : Fin d → ℕ) {w : Fin d → ℝ}
    (hw : ∀ k, 0 < w k) :
    poissonCoarseMatrix
        (poissonHyperrectanglePhysicalMass (poissonHyperrectangleFineCount n) (fun k => w k / 2))
        (poissonHyperrectangleProlong n) =
      poissonHyperrectanglePhysicalMass n w := by
  rw [poissonHyperrectanglePhysicalMass_eq _ (fun k => half_pos (hw k)),
    poissonHyperrectanglePhysicalMass_eq _ hw, hyperrectangleCoarse_tensor]
  congr 1
  funext k
  exact hyperrectangleCoarse_axisMass (n k) (w k)

/-- Exact Galerkin coarsening for physical gradient stiffness on a fixed box. -/
theorem poissonHyperrectanglePhysicalStiffness_galerkin (n : Fin d → ℕ) {w : Fin d → ℝ}
    (hw : ∀ k, 0 < w k) :
    poissonCoarseMatrix
        (poissonHyperrectanglePhysicalStiffness (poissonHyperrectangleFineCount n)
          (fun k => w k / 2)) (poissonHyperrectangleProlong n) =
      poissonHyperrectanglePhysicalStiffness n w := by
  rw [poissonHyperrectanglePhysicalStiffness_eq _ (fun k => half_pos (hw k)),
    poissonHyperrectanglePhysicalStiffness_eq _ hw]
  simp only [poissonCoarseMatrix, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← poissonCoarseMatrix, hyperrectangleCoarse_tensor]
  congr 1
  funext j
  by_cases hj : j = k
  · simp only [poissonHyperrectangleAxisFactor, ite_eq_left hj]
    exact hyperrectangleCoarse_axisStiffness (n j) (hw j)
  · simp only [poissonHyperrectangleAxisFactor, ite_eq_right hj]
    exact hyperrectangleCoarse_axisMass (n j) (w j)

/-! ## The physical Jacobi smoother -/

private theorem hyperrectangle_piKronecker_zero {I : Fin 0 → Type*}
    [∀ k, DecidableEq (I k)] (B : ∀ k, Matrix (I k) (I k) ℝ) :
    piKronecker B = 1 := by
  ext i j
  have h : i = j := funext fun k => Fin.elim0 k
  subst j
  simp

private theorem hyperrectangle_piKronecker_succ {m : ℕ} {I : Fin (m + 1) → Type*}
    (B : ∀ k, Matrix (I k) (I k) ℝ) :
    piKronecker B =
      (B 0 ⊗ₖ piKronecker (fun k : Fin m => B k.succ)).submatrix
        (Fin.consEquiv I).symm (Fin.consEquiv I).symm := by
  ext i j
  simp [Fin.prod_univ_succ, Fin.tail]

/-- Finite tensor products preserve positive definiteness. -/
theorem hyperrectangle_piKronecker_posDef :
    ∀ {m : ℕ} {I : Fin m → Type*} [∀ k, Finite (I k)]
      (B : ∀ k, Matrix (I k) (I k) ℝ), (∀ k, (B k).PosDef) → (piKronecker B).PosDef := by
  classical
  intro m
  induction m with
  | zero =>
    intro I _ B _
    rw [hyperrectangle_piKronecker_zero]
    exact PosDef.one
  | succ m ih =>
    intro I _ B hB
    let (k : Fin (m + 1)) : Fintype (I k) := Fintype.ofFinite _
    rw [hyperrectangle_piKronecker_succ]
    exact ((hB 0).kronecker (ih _ fun k => hB k.succ)).submatrix (Fin.consEquiv I).symm.injective

set_option maxHeartbeats 1500000 in
-- Reindex the dependent matrix axes when peeling off a Kronecker factor.
/-- The spectral norm of a finite tensor product is bounded by the product of the norms. -/
theorem hyperrectangle_piKronecker_norm_le :
    ∀ {m : ℕ} {I : Fin m → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
      (B : ∀ k, Matrix (I k) (I k) ℝ), ‖piKronecker B‖ ≤ ∏ k, ‖B k‖ := by
  intro m
  induction m with
  | zero =>
    intro I _ _ B
    rw [hyperrectangle_piKronecker_zero, Fin.prod_univ_zero]
    exact l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one (by simp)
  | succ m ih =>
    intro I _ _ B
    rw [hyperrectangle_piKronecker_succ, Fin.prod_univ_succ,
      l2_opNorm_submatrix_equiv, l2_opNorm_kronecker]
    exact mul_le_mul_of_nonneg_left (ih (fun k : Fin m => B k.succ)) (norm_nonneg _)

/-- The physical Dirichlet stiffness is positive definite in every positive dimension. -/
theorem poissonHyperrectanglePhysicalStiffness_posDef (hd : 0 < d) (n : Fin d → ℕ)
    {w : Fin d → ℝ} (hw : ∀ k, 0 < w k) :
    (poissonHyperrectanglePhysicalStiffness n w).PosDef := by
  rw [poissonHyperrectanglePhysicalStiffness_eq n hw]
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  apply posDef_sum Finset.univ_nonempty
  intro k _
  apply hyperrectangle_piKronecker_posDef
  intro j
  by_cases hj : j = k
  · simp only [poissonHyperrectangleAxisFactor, ite_eq_left hj]
    exact (posDef_symmTridiagonalToeplitz_neg_one_two _).smul (inv_pos.mpr (hw j))
  · simp only [poissonHyperrectangleAxisFactor, ite_eq_right hj]
    exact (posDef_symmTridiagonalToeplitz _ (by norm_num :
      2 * |(1 / 6 : ℝ)| < 2 / 3)).smul (hw j)

private theorem hyperrectangle_prod_split (k : Fin d) (f g : Fin d → ℝ) :
    (∏ j, if j = k then f j else g j) = f k * ∏ j ∈ Finset.univ.erase k, g j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ite_eq_left rfl]
  congr 1
  exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)

/-- The transverse cell measure divided by the differentiated axis spacing. -/
def poissonHyperrectangleDirectionalWeight (w : Fin d → ℝ) (k : Fin d) : ℝ :=
  (w k)⁻¹ * ∏ j ∈ Finset.univ.erase k, w j

theorem hyperrectangleDirectionalWeight_pos {w : Fin d → ℝ} (hw : ∀ k, 0 < w k)
    (k : Fin d) : 0 < poissonHyperrectangleDirectionalWeight w k :=
  mul_pos (inv_pos.mpr (hw k)) (Finset.prod_pos fun j _ => hw j)

/-- A bound for the physical stiffness spectrum in Euclidean nodal coordinates. -/
def poissonHyperrectangleJacobiDenominator (w : Fin d → ℝ) : ℝ :=
  4 * ∑ k, poissonHyperrectangleDirectionalWeight w k

theorem poissonHyperrectangleJacobiDenominator_pos (hd : 0 < d) {w : Fin d → ℝ}
    (hw : ∀ k, 0 < w k) : 0 < poissonHyperrectangleJacobiDenominator w := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact mul_pos (by norm_num) <|
    Finset.sum_pos (fun k _ => hyperrectangleDirectionalWeight_pos hw k) Finset.univ_nonempty

theorem hyperrectangleAxisStiffness_norm_le (n : ℕ) : ‖K[n]‖ ≤ 4 := by
  have hc := Real.cos_le_one (Real.pi / ((n : ℝ) + 1))
  rw [← l2_opNorm_toEuclideanCLM]
  apply norm_toEuclideanCLM_le_of_isSymmetricBoundedBy (by norm_num)
  apply (isSymmetricBoundedBy_symmTridiagonalToeplitz n (-1) 2).mono <;>
    norm_num <;> linarith

private theorem hyperrectangleAxisMass_norm_le (n : ℕ) : ‖M[n]‖ ≤ 1 := by
  have hc := Real.cos_le_one (Real.pi / ((n : ℝ) + 1))
  rw [← l2_opNorm_toEuclideanCLM]
  apply norm_toEuclideanCLM_le_of_isSymmetricBoundedBy zero_le_one
  apply (isSymmetricBoundedBy_symmTridiagonalToeplitz n (1 / 6) (2 / 3)).mono <;>
    norm_num <;> linarith

/-- The norm bound uses exactly the directional physical weights of the assembled grid. -/
theorem poissonHyperrectanglePhysicalStiffness_norm_le (n : Fin d → ℕ) {w : Fin d → ℝ}
    (hw : ∀ k, 0 < w k) :
    ‖poissonHyperrectanglePhysicalStiffness n w‖ ≤ poissonHyperrectangleJacobiDenominator w := by
  rw [poissonHyperrectanglePhysicalStiffness_eq n hw, poissonHyperrectangleJacobiDenominator,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (hyperrectangle_piKronecker_norm_le _).trans ?_
  calc
    (∏ j, ‖poissonHyperrectangleAxisFactor n w k j‖) ≤
        ∏ j, if j = k then (w j)⁻¹ * 4 else w j := by
      apply Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
      intro j _
      by_cases hj : j = k
      · simp only [poissonHyperrectangleAxisFactor, ite_eq_left hj, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (hw j).le)]
        exact mul_le_mul_of_nonneg_left (hyperrectangleAxisStiffness_norm_le _)
          (inv_nonneg.mpr (hw j).le)
      · simp only [poissonHyperrectangleAxisFactor, ite_eq_right hj, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hw j)]
        exact mul_le_of_le_one_right (hw j).le (hyperrectangleAxisMass_norm_le _)
    _ = 4 * poissonHyperrectangleDirectionalWeight w k := by
      rw [hyperrectangle_prod_split, poissonHyperrectangleDirectionalWeight]
      ring

/-- The exact common diagonal of the physical box stiffness. -/
theorem poissonHyperrectanglePhysicalStiffness_diag (n : Fin d → ℕ) {w : Fin d → ℝ}
    (hw : ∀ k, 0 < w k) (i : Nodes[n]) :
    poissonHyperrectanglePhysicalStiffness n w i i =
      ((2 / 3 : ℝ) ^ (d - 1) / 2) * poissonHyperrectangleJacobiDenominator w := by
  rw [poissonHyperrectanglePhysicalStiffness_eq n hw]
  simp only [Matrix.sum_apply, piKronecker_apply]
  have hdiag (k j : Fin d) :
      poissonHyperrectangleAxisFactor n w k j (i j) (i j) =
        if j = k then (w j)⁻¹ * 2 else w j * (2 / 3) := by
    by_cases hj : j = k <;>
      simp [poissonHyperrectangleAxisFactor, hj, symmTridiagonalToeplitz_apply_self]
  simp only [hdiag]
  simp_rw [hyperrectangle_prod_split, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  unfold poissonHyperrectangleJacobiDenominator poissonHyperrectangleDirectionalWeight
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The mesh-independent damping of the inverse physical point diagonal. -/
def poissonHyperrectangleJacobiDamping (d : ℕ) : ℝ := (2 / 3 : ℝ) ^ (d - 1) / 2

/-- The damped point-Jacobi step on the assembled physical Dirichlet stiffness. -/
def poissonHyperrectangleJacobi (n : Fin d → ℕ) (w : Fin d → ℝ) :
    Matrix (Nodes[n]) (Nodes[n]) ℝ :=
  let A := poissonHyperrectanglePhysicalStiffness n w
  1 - poissonHyperrectangleJacobiDamping d • ((diagPart A)⁻¹ * A)

/-- One fixed damping makes point Jacobi identical to scalar relaxation
with the certified physical stiffness denominator. -/
theorem poissonHyperrectangleJacobi_eq (hd : 0 < d) (n : Fin d → ℕ)
    {w : Fin d → ℝ} (hw : ∀ k, 0 < w k) :
    poissonHyperrectangleJacobi n w =
      1 - (poissonHyperrectangleJacobiDenominator w)⁻¹ •
        poissonHyperrectanglePhysicalStiffness n w := by
  let A := poissonHyperrectanglePhysicalStiffness n w
  let θ := poissonHyperrectangleJacobiDenominator w
  let ω := poissonHyperrectangleJacobiDamping d
  have hω : 0 < ω := by dsimp [ω, poissonHyperrectangleJacobiDamping]; positivity
  have hθ : 0 < θ := poissonHyperrectangleJacobiDenominator_pos hd hw
  have hdiag : diagPart A = (ω * θ) • (1 : Matrix (Nodes[n]) (Nodes[n]) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [diagPart, A, ω, θ, poissonHyperrectangleJacobiDamping,
        poissonHyperrectanglePhysicalStiffness_diag n hw i]
    · simp [diagPart, hij]
  have hinv : (diagPart A)⁻¹ = (ω * θ)⁻¹ • (1 : Matrix (Nodes[n]) (Nodes[n]) ℝ) := by
    rw [hdiag]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (mul_pos hω hθ).ne', one_smul]
  change 1 - ω • ((diagPart A)⁻¹ * A) = 1 - θ⁻¹ • A
  rw [hinv, Matrix.smul_mul, Matrix.one_mul, smul_smul,
    show ω * (ω * θ)⁻¹ = θ⁻¹ by field_simp [hω.ne', hθ.ne']]

set_option maxHeartbeats 1900000 in
-- Use the Euclidean spectral bound at the assembled finite-dimensional matrix.
/-- The real eigenvalues of the actual damped point-Jacobi iteration lie in ([0,1)). -/
theorem poissonHyperrectangleJacobi_spectral (hd : 0 < d) (n : Fin d → ℕ)
    {w : Fin d → ℝ} (hw : ∀ k, 0 < w k) (t : ℝ)
    (ht : Module.End.HasEigenvalue (Matrix.toEuclideanLin (poissonHyperrectangleJacobi n w)) t) :
    t ∈ Set.Ico 0 1 := by
  let θ := poissonHyperrectangleJacobiDenominator w
  let A := poissonHyperrectanglePhysicalStiffness n w
  have hθ := poissonHyperrectangleJacobiDenominator_pos hd hw
  have hA := poissonHyperrectanglePhysicalStiffness_posDef hd n hw
  have hAnorm : ‖A‖ ≤ θ := poissonHyperrectanglePhysicalStiffness_norm_le n hw
  obtain ⟨v, hv⟩ := ht.exists_hasEigenvector
  have he := hv.apply_eq_smul
  rw [poissonHyperrectangleJacobi_eq hd n hw] at he
  change Matrix.toEuclideanLin (1 - θ⁻¹ • A) v = t • v at he
  rw [toEuclideanLin_sub_apply, toEuclideanLin_one_apply, toEuclideanLin_smul_apply] at he
  have hvA : A.toEuclideanLin v = (θ * (1 - t)) • v := calc
    _ = θ • (θ⁻¹ • A.toEuclideanLin v) := by rw [smul_smul, mul_inv_cancel₀ hθ.ne', one_smul]
    _ = θ • (v - t • v) := by rw [← he, sub_sub_cancel]
    _ = _ := by rw [smul_sub, smul_smul, mul_sub, mul_one, sub_smul]
  have hEV : Module.End.HasEigenvalue A.toEuclideanLin (θ * (1 - t)) :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr hvA, hv.2⟩
  have hp : 0 < θ * (1 - t) :=
    hA.isSymmetricCoercive_toEuclideanLin.re_pos_of_hasEigenvalue hEV
  have hn := (norm_toEuclideanLin_apply_le A v).trans
    (mul_le_mul_of_nonneg_right hAnorm (norm_nonneg v))
  rw [hvA, norm_smul, Real.norm_eq_abs, abs_of_pos hp] at hn
  have hh := le_of_mul_le_mul_right hn (norm_pos_iff.mpr hv.2)
  have ht₀ : 1 - t ≤ 1 := le_of_mul_le_mul_left (by simpa using hh) hθ
  have ht₁ : 0 < 1 - t := pos_of_mul_pos_right hp hθ.le
  exact ⟨by linarith, by linarith⟩

/-- Under common physical rescaling by `t`, each directional weight
has the transverse power `d - 1` and one inverse spacing. -/
theorem poissonHyperrectangleDirectionalWeight_scale (w : Fin d → ℝ) (t : ℝ) (k : Fin d) :
    poissonHyperrectangleDirectionalWeight (fun j => t * w j) k =
      (t ^ (d - 1) * t⁻¹) * poissonHyperrectangleDirectionalWeight w k := by
  simp only [poissonHyperrectangleDirectionalWeight, _root_.mul_inv_rev, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  ring

/-! ## The fixed-box hierarchy -/

/-- The fixed physical box covered by the tensor cells. -/
def poissonHyperrectangleDomain (n : Fin d → ℕ) (w : Fin d → ℝ) :=
  axisBox (fun _ => 0) (fun k => ((n k : ℝ) + 1) * w k)

/-- Simultaneous dyadic refinement preserves the physical domain. -/
theorem poissonHyperrectangleDomain_refine (n : Fin d → ℕ) (w : Fin d → ℝ) :
    poissonHyperrectangleDomain (poissonHyperrectangleFineCount n) (fun k => w k / 2) =
      poissonHyperrectangleDomain n w := by
  unfold poissonHyperrectangleDomain
  congr 1
  funext k
  exact poissonHyperrectangle_extent n w k

/-- Each global free nodal hat restricts to the physical local multilinear
combination determined by the same scatter used in assembly. -/
theorem poissonHyperrectangleNodalHat_on_cell (n : Fin d → ℕ) {w : Fin d → ℝ}
    (hw : ∀ k, 0 < w k) (a : (k : Fin d) → Fin (n k + 1)) (i : Nodes[n]) {x : V}
    (hx : x ∈ closure
      (poissonHyperrectangleCell (poissonHyperrectangleCellCenter n w a) w : Set V)) :
    poissonHyperrectangleNodalHat n w i x =
      ∑ p : Corner,
        (piKronecker fun k => poissonInteriorAxisScatter (n k) (a k)) i p *
          poissonHyperrectangleShape (poissonHyperrectangleCellCenter n w a) w p x := by
  let c := poissonHyperrectangleCellCenter n w a
  have hc (k : Fin d) : x k ∈ Icc (((a k : ℕ) : ℝ) * w k)
      ((((a k : ℕ) : ℝ) + 1) * w k) := by
    have hk := closure_axisBox_subset (fun k => c k - w k / 2) (fun k => c k + w k / 2) hx k
    change ((a k : ℕ) + (1 / 2 : ℝ)) * w k - w k / 2 ≤ x k ∧
      x k ≤ ((a k : ℕ) + (1 / 2 : ℝ)) * w k + w k / 2 at hk
    exact ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
  have haxis (k : Fin d) :=
    hyperrectangle_axis_hat_on_cell (hw k) (a k) (i k) (x k) (hc k)
  let f (k : Fin d) (p : Fin 2) :=
    poissonInteriorAxisScatter (n k) (a k) (i k) p * rectangleAxisHat p (c k) (w k) (x k)
  simp only [poissonHyperrectangleNodalHat, poissonHyperrectangleShape, piKronecker_apply,
    ← Finset.prod_mul_distrib]
  change _ = ∑ p : Corner, ∏ k, f k (p k)
  rw [← Fintype.prod_sum f]
  exact Finset.prod_congr rfl fun k _ => haxis k

/-- The physical free hats are continuous and vanish on the exterior of the box. -/
theorem poissonHyperrectangleNodalHat_boundary (n : Fin d → ℕ) {w : Fin d → ℝ}
    (hw : ∀ k, 0 < w k) (i : Nodes[n]) :
    Continuous (poissonHyperrectangleNodalHat n w i) ∧
      ∀ x ∈ frontier (poissonHyperrectangleDomain n w : Set V),
        poissonHyperrectangleNodalHat n w i x = 0 := by
  constructor
  · apply continuous_finsetProd
    intro k _
    have hcoord : Continuous (fun x : V => x k) :=
      (EuclideanSpace.proj k : V →L[ℝ] ℝ).continuous
    exact continuous_const.max
      (continuous_const.sub ((hcoord.div_const _).sub continuous_const).abs)
  · intro x hx
    have hcl (k : Fin d) :
        0 ≤ x k ∧ x k ≤ ((n k : ℝ) + 1) * w k :=
      closure_axisBox_subset (fun _ => 0) (fun k => ((n k : ℝ) + 1) * w k) hx.1 k
    have hn : x ∉ (poissonHyperrectangleDomain n w : Set V) :=
      fun ha => hx.2 ((poissonHyperrectangleDomain n w).isOpen.interior_eq.symm ▸ ha)
    obtain ⟨k, hk⟩ := not_forall.mp <| fun h => hn (mem_axisBox.mpr h)
    have hb : x k = 0 ∨ x k = ((n k : ℝ) + 1) * w k := by
      rcases hcl k with ⟨hlo, hhi⟩
      by_cases he : x k = 0
      · exact Or.inl he
      · exact Or.inr <| le_antisymm hhi <| le_of_not_gt fun hlt =>
          hk ⟨lt_of_le_of_ne hlo (Ne.symm he), hlt⟩
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    apply max_eq_left
    apply sub_nonpos.mpr
    rcases hb with h | h
    · rw [h, zero_div, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) (i k).val]
    · rw [h, mul_div_cancel_right₀ _ (hw k).ne']
      apply le_trans _ (le_abs_self _)
      have hi : ((i k : ℕ) : ℝ) + 1 ≤ (n k : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (i k).isLt)
      linarith

/-- Interior node counts of the dyadic box hierarchy, with independent seed counts. -/
abbrev poissonHyperrectangleLevelCount (m : Fin d → ℕ) (l : ℕ) (k : Fin d) : ℕ :=
  poissonSquareLevelSize (m k) l

/-- The physical spacings on a level of the fixed box with side lengths `s`. -/
def poissonHyperrectangleLevelWidth (s : Fin d → ℝ) (m : Fin d → ℕ) (l : ℕ) (k : Fin d) : ℝ :=
  s k / ((poissonHyperrectangleLevelCount m l k : ℝ) + 1)

theorem hyperrectangleLevelWidth_pos {s : Fin d → ℝ} (hs : ∀ k, 0 < s k)
    (m : Fin d → ℕ) (l : ℕ) (k : Fin d) : 0 < poissonHyperrectangleLevelWidth s m l k := by
  unfold poissonHyperrectangleLevelWidth
  exact div_pos (hs k) (by positivity)

theorem hyperrectangleLevelWidth_succ (s : Fin d → ℝ) (m : Fin d → ℕ) (l : ℕ) :
    poissonHyperrectangleLevelWidth s m (l + 1) =
      fun k => poissonHyperrectangleLevelWidth s m l k / 2 :=
  funext fun k => poissonSquareLevelSize_meshWidth (m k) l (s k)

/-- Every level is fitted to the same Cartesian box. -/
theorem poissonHyperrectangleLevel_domain (s : Fin d → ℝ) (m : Fin d → ℕ) (l : ℕ) :
    poissonHyperrectangleDomain (poissonHyperrectangleLevelCount m l)
        (poissonHyperrectangleLevelWidth s m l) = axisBox (fun _ => 0) s := by
  unfold poissonHyperrectangleDomain
  congr 1
  funext k
  have h : (poissonHyperrectangleLevelCount m l k : ℝ) + 1 ≠ 0 := by positivity
  rw [poissonHyperrectangleLevelWidth, mul_div_cancel₀ _ h]

/-- The actual assembled stiffness on every level of the physical box hierarchy. -/
def poissonHyperrectangleLevelMatrix (s : Fin d → ℝ) (m : Fin d → ℕ) (l : ℕ) :
    Matrix (Nodes[poissonHyperrectangleLevelCount m l])
      (Nodes[poissonHyperrectangleLevelCount m l]) ℝ :=
  poissonHyperrectanglePhysicalStiffness (poissonHyperrectangleLevelCount m l)
    (poissonHyperrectangleLevelWidth s m l)

/-- The coarse basis evaluated at the next level's physical interior vertices. -/
def poissonHyperrectangleLevelProlong (m : Fin d → ℕ) (l : ℕ) :
    Matrix (Nodes[poissonHyperrectangleLevelCount m (l + 1)])
      (Nodes[poissonHyperrectangleLevelCount m l]) ℝ :=
  poissonHyperrectangleProlong (poissonHyperrectangleLevelCount m l)

/-- The entire fixed-box hierarchy has exact physical Galerkin stiffness. -/
theorem poissonHyperrectangleLevel_galerkin {s : Fin d → ℝ} (hs : ∀ k, 0 < s k)
    (m : Fin d → ℕ) (l : ℕ) :
    poissonHyperrectangleLevelMatrix s m l =
      poissonCoarseMatrix (poissonHyperrectangleLevelMatrix s m (l + 1))
        (poissonHyperrectangleLevelProlong m l) := by
  simp only [poissonHyperrectangleLevelMatrix, poissonHyperrectangleLevelProlong]
  rw [hyperrectangleLevelWidth_succ]
  exact (poissonHyperrectanglePhysicalStiffness_galerkin _
    (hyperrectangleLevelWidth_pos hs m l)).symm

/-- The same damping on every level gives a real Jacobi spectrum in ([0,1)). -/
theorem poissonHyperrectangleLevelJacobi_spectral (hd : 0 < d) {s : Fin d → ℝ}
    (hs : ∀ k, 0 < s k) (m : Fin d → ℕ) (l : ℕ) (t : ℝ)
    (ht : Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (poissonHyperrectangleJacobi (poissonHyperrectangleLevelCount m l)
        (poissonHyperrectangleLevelWidth s m l))) t) : t ∈ Set.Ico 0 1 :=
  poissonHyperrectangleJacobi_spectral hd _ (hyperrectangleLevelWidth_pos hs m l) t ht

end
end ElmanSilvesterWathen.Chapter02
