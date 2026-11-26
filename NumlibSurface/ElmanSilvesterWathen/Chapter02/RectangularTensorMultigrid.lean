/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Kronecker.Spectral
import NumlibSurface.ElmanSilvesterWathen.Chapter02.DyadicSquareGeometry

/-!
# Dyadic tensor grids on an axis-aligned rectangle

On each level both directions have the same cell count and their physical
spacings can differ. Exact local Dirichlet energies assemble with the two
reciprocal aspect factors. The tensor transfer is physical bilinear
interpolation, gives Galerkin coarse matrices, and the actual stiffness
diagonal supplies a common point-Jacobi spectral interval.
-/

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Matrix Multigrid Set
open scoped Kronecker Matrix Matrix.Norms.L2Operator

noncomputable section

local notation "V" => FlowSpace 2
local notation "L" => Matrix.toEuclideanLin
local notation "Grid[" n "]" => Fin n × Fin n
local notation "K[" n "]" => symmTridiagonalToeplitz n (-1 : ℝ) 2
local notation "M[" n "]" => symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)

/-- A physical tensor-grid cell with independent positive spacings on
the horizontal and vertical axes. -/
def poissonRectangleTensorCell {n : ℕ} {hx hy : ℝ} (hₓ : 0 < hx) (hᵧ : 0 < hy)
    (e : Grid[n + 1]) : PoissonRectangle where
  center := WithLp.toLp 2 ![(((e.1 : ℕ) : ℝ) + 1 / 2) * hx, (((e.2 : ℕ) : ℝ) + 1 / 2) * hy]
  width := hx
  height := hy
  width_pos := hₓ
  height_pos := hᵧ

/-- The physical cell endpoints are consecutive axis knots in each direction. -/
theorem mem_poissonRectangleTensorCell {n : ℕ} {hx hy : ℝ} (hₓ : 0 < hx) (hᵧ : 0 < hy)
    (e : Grid[n + 1]) (x : V) :
    x ∈ ((poissonRectangleTensorCell hₓ hᵧ e).cell : Set V) ↔
      x 0 ∈ Ioo (((e.1 : ℕ) : ℝ) * hx) ((((e.1 : ℕ) : ℝ) + 1) * hx) ∧
      x 1 ∈ Ioo (((e.2 : ℕ) : ℝ) * hy) ((((e.2 : ℕ) : ℝ) + 1) * hy) := by
  rw [PoissonRectangle.cell, EuclideanSpace.mem_rect]
  have hlo (r h : ℝ) : (r + 1 / 2) * h - h / 2 = r * h := by ring
  have hhi (r h : ℝ) : (r + 1 / 2) * h + h / 2 = (r + 1) * h := by ring
  change (_ < x 0 ∧ x 0 < _ ∧ _ < x 1 ∧ x 1 < _) ↔ _
  simp only [show (poissonRectangleTensorCell hₓ hᵧ e).center 0 =
      (((e.1 : ℕ) : ℝ) + 1 / 2) * hx from rfl,
    show (poissonRectangleTensorCell hₓ hᵧ e).center 1 =
      (((e.2 : ℕ) : ℝ) + 1 / 2) * hy from rfl,
    show (poissonRectangleTensorCell hₓ hᵧ e).width = hx from rfl,
    show (poissonRectangleTensorCell hₓ hᵧ e).height = hy from rfl,
    hlo, hhi, mem_Ioo, and_assoc]

/-- Assemble the exact physical cell integrals in interior nodal order.
The tensor scatter imposes homogeneous Dirichlet data on all four sides. -/
def poissonRectangleTensorAssembled (n : ℕ) {hx hy : ℝ} (hₓ : 0 < hx) (hᵧ : 0 < hy) :
    Matrix (Grid[n]) (Grid[n]) ℝ :=
  ∑ e : Grid[n + 1],
    let S := poissonInteriorAxisScatter n e.1 ⊗ₖ poissonInteriorAxisScatter n e.2
    S * (rectangleQ1Stiffness (poissonRectangleTensorCell hₓ hᵧ e)).submatrix
      poissonSquareCorner.symm poissonSquareCorner.symm * Sᵀ

/-- The two directional terms carry the transverse length divided
by the length of the differentiated coordinate. -/
def poissonRectangleTensorStencil (n : ℕ) (hx hy : ℝ) : Matrix (Grid[n]) (Grid[n]) ℝ :=
  (hy / hx) • (K[n] ⊗ₖ M[n]) + (hx / hy) • (M[n] ⊗ₖ K[n])

/-- Physical rectangular cell integration and free-node scatter give
exactly the aspect-weighted tensor stencil. -/
theorem poissonRectangleTensorAssembled_eq (n : ℕ) {hx hy : ℝ} (hₓ : 0 < hx) (hᵧ : 0 < hy) :
    poissonRectangleTensorAssembled n hₓ hᵧ = poissonRectangleTensorStencil n hx hy := by
  let K := symmTridiagonalToeplitz 2 (-1 : ℝ) 1
  let M := symmTridiagonalToeplitz 2 (1 / 6 : ℝ) (1 / 3)
  have hcell (e : Grid[n + 1]) :
      (rectangleQ1Stiffness (poissonRectangleTensorCell hₓ hᵧ e)).submatrix
        poissonSquareCorner.symm poissonSquareCorner.symm =
      (hy / hx) • (K ⊗ₖ M) + (hx / hy) • (M ⊗ₖ K) := by
    ext i j
    rw [Matrix.submatrix_apply, rectangleQ1Stiffness_tensor]
    simp only [poissonRectangleTensorCell, K, M, Equiv.apply_symm_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
  simp only [poissonRectangleTensorAssembled, hcell, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, ← Finset.smul_sum,
    poissonSquareQ1Assemble_tensor, poissonAxisScatter_toeplitz,
    poissonRectangleTensorStencil, K, M]
  norm_num

/-- The homogeneous rectangular interior stencil is positive definite
for all positive physical spacings. -/
theorem poissonRectangleTensorStencil_posDef (n : ℕ) {hx hy : ℝ}
    (hₓ : 0 < hx) (hᵧ : 0 < hy) : (poissonRectangleTensorStencil n hx hy).PosDef := by
  have hK := posDef_symmTridiagonalToeplitz_neg_one_two n
  have hM : (M[n]).PosDef := posDef_symmTridiagonalToeplitz n (by norm_num)
  exact ((hK.kronecker hM).smul (div_pos hᵧ hₓ)).add
    ((hM.kronecker hK).smul (div_pos hₓ hᵧ))

private theorem rectangleTensorCell_mass (R : PoissonRectangle) :
    let Q := symmTridiagonalToeplitz 2 (1 / 6 : ℝ) (1 / 3)
    (rectangleQ1Mass R).submatrix poissonSquareCorner.symm poissonSquareCorner.symm =
      (R.width * R.height) • (Q ⊗ₖ Q) := by
  intro Q
  rw [rectangleQ1Mass_eq]
  ext i j
  obtain ⟨i, rfl⟩ := poissonSquareCorner.surjective i
  obtain ⟨j, rfl⟩ := poissonSquareCorner.surjective j
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul, Q, symmTridiagonalToeplitz_apply']
  fin_cases i <;> fin_cases j <;>
    norm_num [poissonSquareCorner, quadrilateralVertexIndex] <;> ring

/-- The physical consistent mass assembled with the same interior scatter. -/
def poissonRectangleTensorMass (n : ℕ) {hx hy : ℝ} (hₓ : 0 < hx) (hᵧ : 0 < hy) :
    Matrix (Grid[n]) (Grid[n]) ℝ :=
  ∑ e : Grid[n + 1],
    let S := poissonInteriorAxisScatter n e.1 ⊗ₖ poissonInteriorAxisScatter n e.2
    S * (rectangleQ1Mass (poissonRectangleTensorCell hₓ hᵧ e)).submatrix
      poissonSquareCorner.symm poissonSquareCorner.symm * Sᵀ

/-- The rectangular mass differs from the normalized square mass by
exactly the physical cell area. -/
theorem poissonRectangleTensorMass_eq (n : ℕ) {hx hy : ℝ} (hₓ : 0 < hx) (hᵧ : 0 < hy) :
    poissonRectangleTensorMass n hₓ hᵧ = (hx * hy) • poissonSquareQ1AssembledMass n 1 := by
  simp only [poissonRectangleTensorMass, rectangleTensorCell_mass, poissonRectangleTensorCell,
    Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, poissonSquareQ1AssembledMass,
    one_pow, one_smul]

/-- The consistent mass has the uniform lower coefficient bound of
one ninth of the physical cell area. -/
theorem poissonRectangleTensorMass_lower (n : ℕ) {hx hy : ℝ} (hₓ : 0 < hx) (hᵧ : 0 < hy)
    (x : Grid[n] → ℝ) :
    hx * hy / 9 * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Grid[n]))‖ ^ 2 ≤
      x ⬝ᵥ (poissonRectangleTensorMass n hₓ hᵧ *ᵥ x) := by
  rw [poissonRectangleTensorMass_eq, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h := poissonSquareQ1AssembledMass_lower n 1 x
  simp only [one_pow, mul_one] at h
  convert mul_le_mul_of_nonneg_left h (mul_nonneg hₓ.le hᵧ.le) using 1
  ring

/-- A common aspect bound converts the physical area mass bound to
the fine coefficient scaling required in the two-grid estimate (2.54). -/
theorem poissonRectangleTensorMass_scaled_lower (n : ℕ) {hx hy β : ℝ}
    (hₓ : 0 < hx) (hᵧ : 0 < hy) (hβ : max (hx / hy) (hy / hx) ≤ β)
    (x : Grid[n] → ℝ) :
    (max hx hy) ^ 2 / (9 * β) * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Grid[n]))‖ ^ 2 ≤
      x ⬝ᵥ (poissonRectangleTensorMass n hₓ hᵧ *ᵥ x) := by
  have hβ₀ : 0 < β := (div_pos hₓ hᵧ).trans_le ((le_max_left _ _).trans hβ)
  have harea : (max hx hy) ^ 2 / (9 * β) ≤ hx * hy / 9 := by
    apply (div_le_iff₀ (by positivity : 0 < 9 * β)).2
    rcases le_total hx hy with h | h
    · rw [max_eq_right h]
      have hr := (div_le_iff₀ hₓ).mp ((le_max_right _ _).trans hβ)
      nlinarith only [mul_le_mul_of_nonneg_right hr hᵧ.le]
    · rw [max_eq_left h]
      have hr := (div_le_iff₀ hᵧ).mp ((le_max_left _ _).trans hβ)
      nlinarith only [mul_le_mul_of_nonneg_right hr hₓ.le]
  exact (mul_le_mul_of_nonneg_right harea (sq_nonneg _)).trans
    (poissonRectangleTensorMass_lower n hₓ hᵧ x)

private theorem rectangleStencil_coarse (n : ℕ) (hx hy : ℝ) :
    poissonCoarseMatrix (poissonRectangleTensorStencil (2 * n + 1) hx hy)
      (poissonSquareQ1Prolong n) = poissonRectangleTensorStencil n hx hy := by
  have hK := poissonLinear_coarseStencil n
  have hM := poissonLinear_coarseMass n
  unfold poissonCoarseMatrix at hK hM ⊢
  simp only [poissonSquareQ1Prolong, poissonRectangleTensorStencil, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← Matrix.kroneckerMap_transpose, ← mul_kronecker_mul, hK, hM,
    smul_kronecker, kronecker_smul, smul_smul]
  norm_num

/-- A prolongation column evaluates a coarse free nodal hat at a fine
interior vertex. The right side interpolates its unit corner datum on
the physical parent, using the independent spacings in both directions. -/
theorem poissonRectangleTensorProlong_physical (n : ℕ) {hx hy : ℝ} (hₓ : 0 < hx) (hᵧ : 0 < hy)
    (i : Grid[2 * n + 1]) (j : Grid[n]) :
    let e := poissonDyadicSquareCellParent n (i.1.castSucc, i.2.castSucc)
    let R := poissonRectangleTensorCell hₓ hᵧ e
    let x : V := WithLp.toLp 2 ![(((i.1 : ℕ) : ℝ) + 1) * (hx / 2),
      (((i.2 : ℕ) : ℝ) + 1) * (hy / 2)]
    poissonSquareQ1Prolong n i j = ∑ k : Fin 4,
      (if (e.1 : ℕ) + ((poissonSquareCorner k).1 : ℕ) = (j.1 : ℕ) + 1 ∧
        (e.2 : ℕ) + ((poissonSquareCorner k).2 : ℕ) = (j.2 : ℕ) + 1 then (1 : ℝ) else 0) *
        rectangleQ1Shape R k x := by
  intro e R x
  let f₀ (p : Fin 2) :=
    (if (e.1 : ℕ) + (p : ℕ) = (j.1 : ℕ) + 1 then (1 : ℝ) else 0) *
      rectangleAxisHat p (R.center 0) hx (x 0)
  let f₁ (p : Fin 2) :=
    (if (e.2 : ℕ) + (p : ℕ) = (j.2 : ℕ) + 1 then (1 : ℝ) else 0) *
      rectangleAxisHat p (R.center 1) hy (x 1)
  have hs : (∑ k : Fin 4, f₀ (poissonSquareCorner k).1 * f₁ (poissonSquareCorner k).2) =
      ∑ k : Fin 4,
        (if (e.1 : ℕ) + ((poissonSquareCorner k).1 : ℕ) = (j.1 : ℕ) + 1 ∧
          (e.2 : ℕ) + ((poissonSquareCorner k).2 : ℕ) = (j.2 : ℕ) + 1 then (1 : ℝ) else 0) *
          rectangleQ1Shape R k x := by
    apply Finset.sum_congr rfl
    intro k _
    rw [rectangleQ1Shape_eq_product]
    dsimp only [f₀, f₁]
    change _ = _ * (rectangleAxisHat _ _ hx _ * rectangleAxisHat _ _ hy _)
    split_ifs <;> simp_all
  rw [← hs, poissonSquareQ1Prolong, Matrix.kroneckerMap_apply,
    poissonDyadicAxisInterpolation_eq hₓ i.1 j.1, poissonDyadicAxisInterpolation_eq hᵧ i.2 j.2]
  change (∑ k, f₀ k) * (∑ k, f₁ k) = _
  norm_num [Fin.sum_univ_two, Fin.sum_univ_four, poissonSquareCorner, quadrilateralVertexIndex]
  ring

section Levels

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)

private theorem rectangleLevelWidth_pos {s : ℝ} (hs : 0 < s) (m l : ℕ) :
    0 < poissonSquareLevelWidth m l s := by
  unfold poissonSquareLevelWidth
  positivity

private theorem rectangleLevelWidth_ratio (m l : ℕ) (x y : ℝ) :
    poissonSquareLevelWidth m l x / poissonSquareLevelWidth m l y = x / y := by
  unfold poissonSquareLevelWidth
  rw [div_div_div_cancel_right₀ (by positivity : (poissonSquareLevelSize m l : ℝ) + 1 ≠ 0)]

/-- The actual level on the fixed rectangle with side lengths `a`, `b`.
Each axis has `poissonSquareLevelSize m l + 1` equal cells. -/
def poissonRectangleTensorLevelMatrix (m l : ℕ) :
    Matrix (poissonSquareLevel m l) (poissonSquareLevel m l) ℝ :=
  poissonRectangleTensorAssembled (poissonSquareLevelSize m l)
    (rectangleLevelWidth_pos ha m l) (rectangleLevelWidth_pos hb m l)

/-- Every level has the same physical aspect ratio, equal to that of
the fixed domain and independent of the mesh size. -/
theorem poissonRectangleTensorLevelCell_aspect (m l : ℕ)
    (e : Grid[poissonSquareLevelSize m l + 1]) :
    (poissonRectangleTensorCell (rectangleLevelWidth_pos ha m l)
      (rectangleLevelWidth_pos hb m l) e).aspect = max (a / b) (b / a) := by
  change max (poissonSquareLevelWidth m l a / poissonSquareLevelWidth m l b)
    (poissonSquareLevelWidth m l b / poissonSquareLevelWidth m l a) = _
  rw [rectangleLevelWidth_ratio, rectangleLevelWidth_ratio]

/-- The physical level stiffness uses the fixed domain's aspect factors. -/
theorem poissonRectangleTensorLevelMatrix_eq (m l : ℕ) :
    poissonRectangleTensorLevelMatrix ha hb m l = poissonRectangleTensorStencil
      (poissonSquareLevelSize m l) a b := by
  rw [poissonRectangleTensorLevelMatrix, poissonRectangleTensorAssembled_eq]
  unfold poissonRectangleTensorStencil
  rw [rectangleLevelWidth_ratio, rectangleLevelWidth_ratio]

/-- Homogeneous Dirichlet stiffness is positive definite at every level. -/
theorem poissonRectangleTensorLevelMatrix_posDef (m l : ℕ) :
    (poissonRectangleTensorLevelMatrix ha hb m l).PosDef := by
  rw [poissonRectangleTensorLevelMatrix_eq ha hb]
  exact poissonRectangleTensorStencil_posDef _ ha hb

/-- The physical coarse stiffness equals the Galerkin matrix from the
physical fine stiffness and the exact bilinear transfer. -/
theorem poissonRectangleTensorLevel_galerkin (m l : ℕ) :
    poissonRectangleTensorLevelMatrix ha hb m l =
      poissonCoarseMatrix (poissonRectangleTensorLevelMatrix ha hb m (l + 1))
        (poissonSquareLevelProlong m l) := by
  rw [poissonRectangleTensorLevelMatrix_eq ha hb, poissonRectangleTensorLevelMatrix_eq ha hb]
  exact (rectangleStencil_coarse (poissonSquareLevelSize m l) a b).symm

/-- A common upper bound on the rectangular stiffness spectrum comes
from the two interval stiffness and mass operator norms. -/
theorem poissonRectangleTensorStencil_norm_le (n : ℕ) {hx hy : ℝ}
    (hₓ : 0 < hx) (hᵧ : 0 < hy) :
    ‖poissonRectangleTensorStencil n hx hy‖ ≤ 4 * (hy / hx + hx / hy) := by
  have hcos := Real.cos_le_one (Real.pi / ((n : ℝ) + 1))
  have hK : ‖K[n]‖ ≤ 4 := by
    rw [← l2_opNorm_toEuclideanCLM]
    apply norm_toEuclideanCLM_le_of_isSymmetricBoundedBy (by norm_num)
    apply (isSymmetricBoundedBy_symmTridiagonalToeplitz n (-1) 2).mono <;>
      norm_num <;> linarith
  have hM : ‖M[n]‖ ≤ 1 := by
    rw [← l2_opNorm_toEuclideanCLM]
    apply norm_toEuclideanCLM_le_of_isSymmetricBoundedBy (by norm_num)
    apply (isSymmetricBoundedBy_symmTridiagonalToeplitz n (1 / 6) (2 / 3)).mono <;>
      norm_num <;> linarith
  have hk : ‖K[n]‖ * ‖M[n]‖ ≤ 4 :=
    (mul_le_mul hK hM (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hm : ‖M[n]‖ * ‖K[n]‖ ≤ 4 := by rw [mul_comm]; exact hk
  unfold poissonRectangleTensorStencil
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos hᵧ hₓ), abs_of_pos (div_pos hₓ hᵧ),
    l2_opNorm_kronecker, l2_opNorm_kronecker]
  calc
    _ ≤ (hy / hx) * 4 + (hx / hy) * 4 :=
      add_le_add (mul_le_mul_of_nonneg_left hk (div_nonneg hᵧ.le hₓ.le))
        (mul_le_mul_of_nonneg_left hm (div_nonneg hₓ.le hᵧ.le))
    _ = _ := by ring

/-- The actual free-node diagonal is the constant (4(h_y/h_x+h_x/h_y)/3). -/
theorem poissonRectangleTensorLevel_diag (m l : ℕ) (i : poissonSquareLevel m l) :
    poissonRectangleTensorLevelMatrix ha hb m l i i = (4 / 3 : ℝ) * (b / a + a / b) := by
  rw [poissonRectangleTensorLevelMatrix_eq ha hb]
  norm_num [poissonRectangleTensorStencil, Matrix.kroneckerMap_apply,
    symmTridiagonalToeplitz_apply_self]
  ring

private theorem rectangleLevelJacobi_denominator (m l : ℕ) :
    (3 : ℝ) • diagPart (poissonRectangleTensorLevelMatrix ha hb m l) =
      (4 * (b / a + a / b)) • (1 : Matrix (poissonSquareLevel m l) (poissonSquareLevel m l) ℝ) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [diagPart, Matrix.smul_apply, diagonal_apply_eq, diag_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, poissonRectangleTensorLevel_diag ha hb]
    ring
  · simp [diagPart, Matrix.smul_apply, h]

set_option maxHeartbeats 1200000 in
-- Shift a Jacobi eigenvector to a physical stiffness eigenvector.
/-- Damped point Jacobi with damping one third on the exact assembled
rectangular stiffness has its spectrum in ([0,1)) at every level. -/
theorem poissonRectangleTensorLevelJacobi_spectral (m l : ℕ) {t : ℝ}
    (ht : Module.End.HasEigenvalue
      (L (1 - ((3 : ℝ) • diagPart (poissonRectangleTensorLevelMatrix ha hb m l))⁻¹ *
        poissonRectangleTensorLevelMatrix ha hb m l)) t) : t ∈ Set.Ico 0 1 := by
  let A := poissonRectangleTensorLevelMatrix ha hb m l
  let θ := 4 * (b / a + a / b)
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hAnorm : ‖A‖ ≤ θ := by
    change ‖poissonRectangleTensorLevelMatrix ha hb m l‖ ≤ θ
    rw [poissonRectangleTensorLevelMatrix_eq ha hb]
    exact poissonRectangleTensorStencil_norm_le _ ha hb
  have hA : A.PosDef := poissonRectangleTensorLevelMatrix_posDef ha hb m l
  rw [rectangleLevelJacobi_denominator ha hb] at ht
  change Module.End.HasEigenvalue (L (1 - (θ • (1 : Matrix _ _ ℝ))⁻¹ * A)) t at ht
  have hinv : (θ • (1 : Matrix (poissonSquareLevel m l) (poissonSquareLevel m l) ℝ))⁻¹ =
      θ⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hθ.ne', one_smul]
  rw [hinv, Matrix.smul_mul, Matrix.one_mul] at ht
  obtain ⟨v, hv⟩ := ht.exists_hasEigenvector
  have he := hv.apply_eq_smul
  rw [toEuclideanLin_sub_apply, toEuclideanLin_one_apply, toEuclideanLin_smul_apply] at he
  have hvA : L A v = (θ * (1 - t)) • v := calc
    _ = θ • (θ⁻¹ • L A v) := by rw [smul_smul, mul_inv_cancel₀ hθ.ne', one_smul]
    _ = θ • (v - t • v) := by rw [← he, sub_sub_cancel]
    _ = _ := by rw [smul_sub, smul_smul, mul_sub, mul_one, sub_smul]
  have hEV : Module.End.HasEigenvalue (L A) (θ * (1 - t)) :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr hvA, hv.2⟩
  have hpos : 0 < θ * (1 - t) :=
    hA.isSymmetricCoercive_toEuclideanLin.re_pos_of_hasEigenvalue hEV
  have hn := (norm_toEuclideanLin_apply_le A v).trans
    (mul_le_mul_of_nonneg_right hAnorm (norm_nonneg v))
  rw [hvA, norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at hn
  have hh := le_of_mul_le_mul_right hn (norm_pos_iff.mpr hv.2)
  have ht₀ : 1 - t ≤ 1 := le_of_mul_le_mul_left (by simpa using hh) hθ
  have ht₁ : 0 < 1 - t := pos_of_mul_pos_right hpos hθ.le
  exact ⟨by linarith, by linarith⟩

end Levels

end
end ElmanSilvesterWathen.Chapter02
