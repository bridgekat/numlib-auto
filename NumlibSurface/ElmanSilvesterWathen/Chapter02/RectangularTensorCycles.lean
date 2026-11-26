/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.KroneckerSum
import NumlibSurface.ElmanSilvesterWathen.Chapter02.RectangularTensorMultigrid
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareGeometricApproximation

/-!
# Multigrid convergence on fixed rectangular tensor grids

The rectangular and square stiffnesses have the same tensor sine modes.
Comparing their mode values transfers the square coarse-approximation
bound through the energy-minimizing rectangular Galerkin correction.
This proves the uniform point-Jacobi W- and V-cycle estimates for
rectangles with a common aspect bound.
-/

namespace ElmanSilvesterWathen.Chapter02

open Filter Matrix Multigrid Set
open scoped Kronecker Matrix InnerProductSpace

noncomputable section

local notation "L" => Matrix.toEuclideanLin
local notation "E[" n "]" => EuclideanSpace ℝ (Fin n × Fin n)
local notation "K[" n "]" => symmTridiagonalToeplitz n (-1 : ℝ) 2
local notation "M[" n "]" => symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)

private def tensorSineBasis (n : ℕ) : OrthonormalBasis (Fin n × Fin n) ℝ (E[n]) :=
  kroneckerOrthonormalBasis (sineOrthonormalBasis n) (sineOrthonormalBasis n)

private theorem tensorSine_mode {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (i : Fin n × Fin n) {s t : ℝ}
    (hu : L U (sineOrthonormalBasis n i.1) = s • sineOrthonormalBasis n i.1)
    (hv : L V (sineOrthonormalBasis n i.2) = t • sineOrthonormalBasis n i.2) :
    L (U ⊗ₖ V) (tensorSineBasis n i) = (s * t) • tensorSineBasis n i := by
  have h₁ := congrArg WithLp.ofLp hu
  have h₂ := congrArg WithLp.ofLp hv
  rw [tensorSineBasis, kroneckerOrthonormalBasis_apply]
  apply WithLp.ofLp_injective
  simp only [toEuclideanLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] at h₁ h₂ ⊢
  rw [kronecker_mulVec, h₁, h₂, kroneckerVec_smul_left, kroneckerVec_smul_right, smul_smul]

private def sineStiffness {n : ℕ} (i : Fin n) : ℝ := 2 + 2 * (-1) * poissonSineCos i
private def sineMass {n : ℕ} (i : Fin n) : ℝ := 2 / 3 + 2 * (1 / 6) * poissonSineCos i

private def rectangleMode {n : ℕ} (a b : ℝ) (i : Fin n × Fin n) : ℝ :=
  (b / a) * (sineStiffness i.1 * sineMass i.2) +
    (a / b) * (sineMass i.1 * sineStiffness i.2)

private theorem rectangleStencil_mode (n : ℕ) (a b : ℝ) (i : Fin n × Fin n) :
    L (poissonRectangleTensorStencil n a b) (tensorSineBasis n i) =
      rectangleMode a b i • tensorSineBasis n i := by
  have hk (j : Fin n) : L K[n] (sineOrthonormalBasis n j) =
      sineStiffness j • sineOrthonormalBasis n j :=
    toEuclideanLin_symmTridiagonalToeplitz_apply_sineOrthonormalBasis _ _ j
  have hm (j : Fin n) : L M[n] (sineOrthonormalBasis n j) =
      sineMass j • sineOrthonormalBasis n j :=
    toEuclideanLin_symmTridiagonalToeplitz_apply_sineOrthonormalBasis _ _ j
  rw [poissonRectangleTensorStencil, map_add, LinearMap.add_apply,
    toEuclideanLin_smul_apply, toEuclideanLin_smul_apply,
    tensorSine_mode i (hk i.1) (hm i.2), tensorSine_mode i (hm i.1) (hk i.2),
    smul_smul, smul_smul, ← add_smul]
  rfl

private theorem squareStencil_eq_rectangle (n : ℕ) :
    poissonSquareQ1Stencil n = poissonRectangleTensorStencil n 1 1 := by
  simp [poissonSquareQ1Stencil, poissonRectangleTensorStencil]

private theorem rectangleMode_comparison {n : ℕ} {a b β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hβ : max (a / b) (b / a) ≤ β) (i : Fin n × Fin n) :
    0 ≤ rectangleMode 1 1 i ∧
      rectangleMode a b i ≤ β * rectangleMode 1 1 i ∧
      rectangleMode 1 1 i ≤ β * rectangleMode a b i := by
  have hs (j : Fin n) : 0 ≤ sineStiffness j := by
    dsimp [sineStiffness, poissonSineCos]
    linarith [Real.cos_le_one ((((j : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))]
  have hm (j : Fin n) : 0 ≤ sineMass j := by
    dsimp [sineMass, poissonSineCos]
    linarith [Real.neg_one_le_cos ((((j : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))]
  have hab : a / b ≤ β := (le_max_left _ _).trans hβ
  have hba : b / a ≤ β := (le_max_right _ _).trans hβ
  have hprod : a / b * (b / a) = 1 := by field_simp
  have h₁ : 1 ≤ β * (b / a) :=
    hprod ▸ mul_le_mul_of_nonneg_right hab (div_nonneg hb.le ha.le)
  have h₂ : 1 ≤ β * (a / b) := by
    have hv := mul_le_mul_of_nonneg_right hba (div_nonneg ha.le hb.le)
    rwa [mul_comm (b / a) (a / b), hprod] at hv
  let x := sineStiffness i.1 * sineMass i.2
  let y := sineMass i.1 * sineStiffness i.2
  have hx : 0 ≤ x := mul_nonneg (hs _) (hm _)
  have hy : 0 ≤ y := mul_nonneg (hm _) (hs _)
  simp only [rectangleMode, div_self one_ne_zero, one_mul]
  change 0 ≤ x + y ∧ (b / a) * x + (a / b) * y ≤ β * (x + y) ∧
    x + y ≤ β * ((b / a) * x + (a / b) * y)
  constructor
  · positivity
  constructor
  · rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hba hx) (mul_le_mul_of_nonneg_right hab hy)
  · rw [mul_add, ← mul_assoc β, ← mul_assoc β]
    simpa only [one_mul] using
      add_le_add (mul_le_mul_of_nonneg_right h₁ hx) (mul_le_mul_of_nonneg_right h₂ hy)

private theorem stencil_norm_sq (n : ℕ) (a b : ℝ) (z : E[n]) :
    ‖L (poissonRectangleTensorStencil n a b) z‖ ^ 2 =
      ∑ i, rectangleMode a b i ^ 2 * ‖(tensorSineBasis n).repr z i‖ ^ 2 := by
  rw [← (tensorSineBasis n).repr.norm_map (L (poissonRectangleTensorStencil n a b) z),
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(tensorSineBasis n).repr_apply_of_apply_eq_smul (rectangleStencil_mode n a b),
    norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem stencil_energy_sq (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : E[n]) :
    energyNorm (L (poissonRectangleTensorStencil n a b)) z ^ 2 =
      ∑ i, rectangleMode a b i * ‖(tensorSineBasis n).repr z i‖ ^ 2 := by
  have hA := (poissonRectangleTensorStencil_posDef n ha hb).isSymmetricCoercive_toEuclideanLin
  rw [hA.energyNorm_sq]
  have h := (tensorSineBasis n).re_inner_apply_self_eq_sum (rectangleStencil_mode n a b) z
  exact h

private theorem rectangleStencil_compare (n : ℕ) {a b β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hβ : max (a / b) (b / a) ≤ β) (z : E[n]) :
    let A := L (poissonRectangleTensorStencil n a b)
    let S := L (poissonSquareQ1Stencil n)
    energyNorm A z ≤ Real.sqrt β * energyNorm S z ∧ ‖S z‖ ≤ β * ‖A z‖ := by
  intro A S
  have hβ₀ : 0 ≤ β := (div_nonneg ha.le hb.le).trans ((le_max_left _ _).trans hβ)
  change energyNorm (L (poissonRectangleTensorStencil n a b)) z ≤
    Real.sqrt β * energyNorm (L (poissonSquareQ1Stencil n)) z ∧
      ‖L (poissonSquareQ1Stencil n) z‖ ≤ β * ‖L (poissonRectangleTensorStencil n a b) z‖
  rw [squareStencil_eq_rectangle]
  constructor
  · apply (sq_le_sq₀ (energyNorm_nonneg _ _)
      (mul_nonneg (Real.sqrt_nonneg _) (energyNorm_nonneg _ _))).mp
    rw [mul_pow, Real.sq_sqrt hβ₀, stencil_energy_sq n ha hb,
      stencil_energy_sq n zero_lt_one zero_lt_one, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (rectangleMode_comparison ha hb hβ i).2.1 (sq_nonneg _)
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, stencil_norm_sq, stencil_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc, ← mul_pow β (rectangleMode a b i)]
    have h := rectangleMode_comparison ha hb hβ i
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 h.2.2 2) (sq_nonneg _)

section Transfer

variable {F C : Type*} [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]

private theorem residualError_matrix (A B : Matrix F F ℝ) :
    residualError (L A) (L B) = L (1 - B * A) := by
  rw [Multigrid.residualError, map_sub, toEuclideanLin_mul, toEuclideanLin_one]
  rfl

private theorem coarseDefect_eq_correction (A : Matrix F F ℝ) (P : Matrix F C ℝ)
    (hA : A.PosDef) (hP : IsUnit (poissonCoarseMatrix A P)) (x : EuclideanSpace ℝ F) :
    L (A⁻¹ - poissonCoarseResponse A P) (L A x) =
      coarseCorrection (L A) hA.isSymmetricCoercive_toEuclideanLin (L P) x := by
  rw [← toEuclideanLin_mul_apply, ← poissonCoarseCorrection_eq_coarseCorrection A P hA hP,
    Matrix.sub_mul, nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)]
  rfl

private theorem coarseCorrection_min_energy (A : Matrix F F ℝ) (P : Matrix F C ℝ)
    (hA : A.PosDef) (x z : EuclideanSpace ℝ F) (hz : z ∈ LinearMap.range (L P)) :
    energyNorm (L A) (coarseCorrection (L A) hA.isSymmetricCoercive_toEuclideanLin (L P) x) ≤
      energyNorm (L A) (x - z) := by
  let h := hA.isSymmetricCoercive_toEuclideanLin
  let U := WithEnergy.submoduleMap (L A) h (LinearMap.range (L P))
  let w := WithEnergy.equiv (L A) h x
  let v : U := ⟨WithEnergy.equiv (L A) h z, (WithEnergy.equiv_mem_submoduleMap_iff _ _).2 hz⟩
  rw [← WithEnergy.norm_equiv (L A) h, ← WithEnergy.norm_equiv (L A) h, coarseCorrection_apply,
    map_sub, map_sub, equiv_coarseProjection]
  change ‖w - U.starProjection w‖ ≤ ‖w - (v : WithEnergy (L A) h)‖
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, fun y ⟨u, hu⟩ => hu ▸ norm_nonneg (w - (u : WithEnergy (L A) h))⟩ v

end Transfer

section RectangularCycles

variable {a b β : ℝ} (ha : 0 < a) (hb : 0 < b)

local notation "Grid[" m "," l "]" => poissonSquareLevel m l
local notation "A[" m "]" => poissonRectangleTensorLevelMatrix ha hb m
local notation "P[" m "]" => poissonSquareLevelProlong m

set_option maxHeartbeats 2300000 in
-- Compare the actual Galerkin corrections of the two stiffnesses with common transfer.
/-- **Equation (2.54)** of [elman2014finite] for the physical fixed
rectangular hierarchy. If the square constant is $C$, any common
aspect bound $\beta$ gives the rectangular constant $\sqrt\beta\,\beta C$.
It is independent of the coarsest grid and the number of levels. -/
theorem poissonRectangleTensorQ1Approximation_of_square (hβ : max (a / b) (b / a) ≤ β)
    {C : ℝ} (hC : 0 ≤ C)
    (hSquare : ∀ m, poissonApproximationProperty (fun l => poissonSquareLevelMatrix m (l + 1))
      (P[m]) (fun _ => 1) C) :
    ∀ m, poissonApproximationProperty (fun l => A[m] (l + 1)) (P[m]) (fun _ => 1)
      (Real.sqrt β * β * C) := by
  intro m l r
  have hβ₀ : 0 ≤ β := (div_nonneg ha.le hb.le).trans ((le_max_left _ _).trans hβ)
  let A := A[m] (l + 1)
  let S := poissonSquareLevelMatrix m (l + 1)
  let P := P[m] l
  have hA : A.PosDef := poissonRectangleTensorLevelMatrix_posDef ha hb m (l + 1)
  have hS : S.PosDef := by
    change (poissonSquareQ1AssembledStiffness _).PosDef
    rw [poissonSquareQ1AssembledStiffness_eq]
    exact poissonSquareQ1Stencil_posDef _
  have hAc : IsUnit (poissonCoarseMatrix A P) := by
    change IsUnit (poissonCoarseMatrix (A[m] (l + 1)) (P[m] l))
    rw [← poissonRectangleTensorLevel_galerkin ha hb]
    exact (poissonRectangleTensorLevelMatrix_posDef ha hb m l).isUnit
  have hSc : IsUnit (poissonCoarseMatrix S P) := by
    change IsUnit (poissonCoarseMatrix (poissonSquareLevelMatrix m (l + 1)) (P[m] l))
    rw [← poissonSquareLevel_galerkin]
    change IsUnit (poissonSquareQ1AssembledStiffness _)
    rw [poissonSquareQ1AssembledStiffness_eq]
    exact (poissonSquareQ1Stencil_posDef _).isUnit
  have hcmp (z : EuclideanSpace ℝ (Grid[m,l + 1])) :
      energyNorm (L A) z ≤ Real.sqrt β * energyNorm (L S) z ∧
        ‖L S z‖ ≤ β * ‖L A z‖ := by
    change energyNorm (L (A[m] (l + 1))) z ≤
      Real.sqrt β * energyNorm (L (poissonSquareQ1AssembledStiffness _)) z ∧ _
    simp only [A, S, poissonRectangleTensorLevelMatrix_eq ha hb,
      poissonSquareLevelMatrix, poissonSquareQ1AssembledStiffness_eq]
    exact rectangleStencil_compare _ ha hb hβ z
  let x := L A⁻¹ r
  have hx : L A x = r := by
    dsimp only [x]
    rw [← toEuclideanLin_mul_apply,
      mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), toEuclideanLin_one_apply]
  let z := coarseProjection (L S) hS.isSymmetricCoercive_toEuclideanLin (L P) x
  have hz : z ∈ LinearMap.range (L P) := coarseProjection_apply_mem _ _ _ _
  have hsq : energyNorm (L S) (x - z) ≤ C * ‖L S x‖ := by
    have h := hSquare m l (L S x)
    change energyNorm (L S) (L (S⁻¹ - poissonCoarseResponse S P) (L S x)) ≤
      (C / 1) * ‖L S x‖ at h
    rw [coarseDefect_eq_correction S P hS hSc, coarseCorrection_apply, div_one] at h
    exact h
  change energyNorm (L A) (L (A⁻¹ - poissonCoarseResponse A P) r) ≤
    (Real.sqrt β * β * C / 1) * ‖r‖
  rw [div_one, ← hx, coarseDefect_eq_correction A P hA hAc]
  calc
    _ ≤ energyNorm (L A) (x - z) := coarseCorrection_min_energy A P hA x z hz
    _ ≤ Real.sqrt β * energyNorm (L S) (x - z) := (hcmp (x - z)).1
    _ ≤ Real.sqrt β * (C * ‖L S x‖) := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt β * (C * (β * ‖L A x‖)) := by gcongr; exact (hcmp x).2
    _ = _ := by ring

/-- A single constant in (2.54) applies to all coarsest grids and
levels of the fixed rectangular hierarchy. -/
theorem poissonRectangleTensorQ1Approximation_uniform (hβ : max (a / b) (b / a) ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m,
      poissonApproximationProperty (fun l => A[m] (l + 1)) (P[m]) (fun _ => 1) C := by
  obtain ⟨C, hC, hSquare⟩ := poissonSquareQ1Approximation_uniform
  have hβ₀ : 0 ≤ β := (div_nonneg ha.le hb.le).trans ((le_max_left _ _).trans hβ)
  exact ⟨Real.sqrt β * β * C, by positivity,
    poissonRectangleTensorQ1Approximation_of_square ha hb hβ hC hSquare⟩

private def rectangleJacobiDenominator (a b : ℝ) : ℝ := 4 * (b / a + a / b)

private theorem rectangleJacobiDenominator_pos (hₐ : 0 < a) (hᵦ : 0 < b) :
    0 < rectangleJacobiDenominator a b :=
  mul_pos (by norm_num) (add_pos (div_pos hᵦ hₐ) (div_pos hₐ hᵦ))

private theorem rectangleJacobiDenominator_le (hβ : max (a / b) (b / a) ≤ β) :
    rectangleJacobiDenominator a b ≤ 8 * β := by
  unfold rectangleJacobiDenominator
  linarith only [(le_max_left (a / b) (b / a)).trans hβ, (le_max_right (a / b) _).trans hβ]

private theorem rectangleJacobi_scalar_eq (m l : ℕ) :
    ((3 : ℝ) • diagPart (A[m] l))⁻¹ =
      (rectangleJacobiDenominator a b)⁻¹ • (1 : Matrix (Grid[m,l]) (Grid[m,l]) ℝ) := by
  let θ := rectangleJacobiDenominator a b
  have hθ := rectangleJacobiDenominator_pos ha hb
  have hd : (3 : ℝ) • diagPart (A[m] l) = θ • 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp only [diagPart, Matrix.smul_apply, diagonal_apply_eq, diag_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, poissonRectangleTensorLevel_diag ha hb, θ, rectangleJacobiDenominator]
      ring
    · simp [diagPart, Matrix.smul_apply, h]
  rw [hd]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ hθ.ne', one_smul]

private theorem rectangleJacobi_spectral (m l : ℕ) (t : ℝ)
    (ht : Module.End.HasEigenvalue (L (1 - (rectangleJacobiDenominator a b)⁻¹ • A[m] l)) t) :
    t ∈ Set.Icc (-(0 : ℝ)) 1 := by
  have h := poissonRectangleTensorLevelJacobi_spectral ha hb m l (t := t)
  rw [rectangleJacobi_scalar_eq ha hb, Matrix.smul_mul, Matrix.one_mul] at h
  simpa only [neg_zero] using Set.Ico_subset_Icc_self (h ht)

/-- The symmetric rectangular V-cycle with paired point-Jacobi sweeps,
physical bilinear transfer, and an exact coarsest solve. -/
def poissonRectangleTensorQ1VCycle (m k l : ℕ) : Module.End ℝ (EuclideanSpace ℝ (Grid[m,l])) :=
  let B (i : ℕ) := L ((3 : ℝ) • diagPart (A[m] i))⁻¹
  algorithm_2_7 (fun i => L (A[m] i)) B B (fun i => poissonEuclideanTransfer (P[m] i))
    k k (L (A[m] 0)⁻¹) l

/-- The rectangular W-cycle with point-Jacobi presweeps and postsweeps
and two successive recursive coarse corrections. -/
def poissonRectangleTensorQ1WCycle (m k s l : ℕ) : Module.End ℝ (EuclideanSpace ℝ (Grid[m,l])) :=
  let B (i : ℕ) := L ((3 : ℝ) • diagPart (A[m] i))⁻¹
  poissonWCycle (fun i => L (A[m] i)) B B (fun i => poissonEuclideanTransfer (P[m] i))
    k s (L (A[m] 0)⁻¹) l

/-- **Theorem 2.15** of [elman2014finite] on the physical rectangular
hierarchy. The V-cycle energy contraction $K/(K+k)$ is uniform in
the coarsest grid and the number of levels. -/
theorem theorem_2_15_physicalRectangleQ1 (hβ : max (a / b) (b / a) ≤ β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m k, 0 < k → ∀ l,
      ∀ u x f : EuclideanSpace ℝ (Grid[m,l]), L (A[m] l) u = f →
        let A := L (A[m] l)
        energyNorm A (u - residualCorrection A (poissonRectangleTensorQ1VCycle ha hb m k l) f x) ≤
          K / (K + (k : ℝ)) * energyNorm A (u - x) ∧ K / (K + (k : ℝ)) < 1 := by
  obtain ⟨C, _, hC⟩ := poissonRectangleTensorQ1Approximation_uniform ha hb hβ
  let θ := rectangleJacobiDenominator a b
  have hθ := rectangleJacobiDenominator_pos ha hb
  have hparam := rectangleJacobiDenominator_le hβ
  have hΘ : 0 ≤ 8 * β := hθ.le.trans hparam
  let K := (8 * β) * poissonJacobiLossConstant 0 * C ^ 2
  have hK : 0 ≤ K := by dsimp only [K, poissonJacobiLossConstant]; positivity
  refine ⟨K, hK, fun m k hk l u x f hu => ?_⟩
  have h := theorem_2_15 (A[m]) (P[m]) (fun _ => θ) (fun _ => 1)
    (poissonRectangleTensorLevelMatrix_posDef ha hb m)
    (poissonRectangleTensorLevel_galerkin ha hb m)
    (fun _ => hθ) (fun _ => zero_lt_one) hΘ (σ := 0) (by norm_num) (by norm_num)
    (fun _ => by simpa only [one_pow, mul_one] using hparam)
    (rectangleJacobi_spectral ha hb m) (hC m) k hk l (u - x)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨?_, (div_lt_one (by positivity)).2 (lt_add_of_pos_right _ hk')⟩
  dsimp only [poissonRectangleTensorQ1VCycle] at h ⊢
  simp only [rectangleJacobi_scalar_eq ha hb]
  rw [residualCorrection_error _ _ hu x]
  exact h

set_option maxHeartbeats 5500000 in
-- Use one small two-grid threshold for all choices of the initial grid.
/-- **Theorem 2.14** of [elman2014finite] on the physical rectangular
hierarchy. A single presweep threshold gives an energy contraction
at most one third for every grid, level and number of postsweeps. -/
theorem theorem_2_14_physicalRectangleQ1 (hβ : max (a / b) (b / a) ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ m s l : ℕ,
      ∀ x u f : EuclideanSpace ℝ (Grid[m,l]), L (A[m] l) u = f →
        let A := L (A[m] l)
        let q := 5 / 3 * (C * Real.sqrt ((8 * β) * poissonJacobiScalarBound 0 k))
        energyNorm A (u - residualCorrection A (poissonRectangleTensorQ1WCycle ha hb m k s l) f x) ≤
          q * energyNorm A (u - x) ∧ q ≤ 1 / 3 := by
  obtain ⟨C, hC₀, hC⟩ := poissonRectangleTensorQ1Approximation_uniform ha hb hβ
  let θ := rectangleJacobiDenominator a b
  have hθ := rectangleJacobiDenominator_pos ha hb
  have hparam := rectangleJacobiDenominator_le hβ
  have hΘ : 0 ≤ 8 * β := hθ.le.trans hparam
  let η (k : ℕ) := Real.sqrt ((8 * β) * poissonJacobiScalarBound 0 k)
  let B (m l : ℕ) : Matrix (Grid[m,l]) (Grid[m,l]) ℝ := θ⁻¹ • 1
  have hS (m : ℕ) :
      poissonSmoothingProperty (fun l => A[m] (l + 1)) (fun l => B m (l + 1)) (fun _ => 1) η :=
    theorem_2_10 _ _ _ (fun l => poissonRectangleTensorLevelMatrix_posDef ha hb m (l + 1))
      (fun _ => hθ) (fun _ => zero_le_one) hΘ (σ := 0) (by norm_num) (by norm_num)
      (fun _ => by simpa only [one_pow, mul_one] using hparam)
      (fun l => rectangleJacobi_spectral ha hb m (l + 1))
  have hlim : Tendsto (fun k => C * η k) atTop (nhds 0) := by
    simpa only [mul_zero] using (hS 0).1.const_mul C
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (1 / 5) (by norm_num))
  refine ⟨C, hC₀, k₀, fun k hk m s l x u f hu => ?_⟩
  let T (i : ℕ) := L (A[m] i)
  let S (i : ℕ) := L (B m i)
  let D (i : ℕ) := L (A[m] i)⁻¹
  let tr (i : ℕ) := poissonEuclideanTransfer (P[m] i)
  have hA := poissonRectangleTensorLevelMatrix_posDef ha hb m
  have hgal := poissonRectangleTensorLevel_galerkin ha hb m
  have hsweep (i j : ℕ) (y : EuclideanSpace ℝ (Grid[m,i])) :
      energyNorm (T i) ((residualError (T i) (S i) ^ j) y) ≤ energyNorm (T i) y := by
    change energyNorm (L (A[m] i)) ((residualError (L (A[m] i)) (L (B m i)) ^ j) y) ≤ _
    rw [residualError_matrix, ← toEuclideanLin_pow]
    dsimp only [B]
    rw [smul_mul_assoc, Matrix.one_mul]
    apply corollary_2_11_of_spectral_interval (A[m] i) (hA i) θ (by norm_num : (0 : ℝ) ≤ 1)
    exact rectangleJacobi_spectral ha hb m i
  have hTG (i : ℕ) (y : EuclideanSpace ℝ (Grid[m,i + 1])) :
      energyNorm (T (i + 1))
        (residualError (T (i + 1)) ((tr i).coarseResponse (D i) 1)
          ((residualError (T (i + 1)) (S (i + 1)) ^ k) y)) ≤
        (C * η k) * energyNorm (T (i + 1)) y := by
    have hd : (tr i).coarseResponse (D i) 1 =
        L (poissonCoarseResponse (A[m] (i + 1)) (P[m] i)) := by
      change (poissonEuclideanTransfer (P[m] i)).coarseResponse (L (A[m] i)⁻¹) 1 = _
      rw [hgal i]
      ext1 v
      simp only [TransferPair.coarseResponse_apply, poissonEuclideanTransfer, one_smul,
        poissonCoarseResponse, toEuclideanLin_mul_apply]
    rw [hd]
    change energyNorm (L (A[m] (i + 1)))
        (residualError (L (A[m] (i + 1))) (L (poissonCoarseResponse (A[m] (i + 1)) (P[m] i)))
          ((residualError (L (A[m] (i + 1))) (L (B m (i + 1))) ^ k) y)) ≤ _
    rw [residualError_matrix, residualError_matrix,
      ← toEuclideanLin_pow, ← toEuclideanLin_mul_apply]
    exact poissonTwoGrid_energy_le (fun i => A[m] (i + 1)) (fun i => B m (i + 1)) (P[m])
      (fun _ => 1) (fun i => (hA (i + 1)).isUnit) (fun _ => zero_lt_one) hC₀ (hS m) (hC m) i k y
  have hiso (i : ℕ) (v : EuclideanSpace ℝ (Grid[m,i])) :
      energyNorm (T (i + 1)) ((tr i).prolong v) = energyNorm (T i) v := by
    have he := poissonCoarseEnergy_eq (A[m] (i + 1)) (P[m] i) v
    simpa only [T, tr, poissonEuclideanTransfer, ← hgal i] using he
  have hnonneg : 0 ≤ C * η k := mul_nonneg hC₀ (Real.sqrt_nonneg _)
  obtain ⟨hw, hW, hthird⟩ := theorem_2_14 T S S D tr k s
    (fun i => (hA i).isSymmetricCoercive_toEuclideanLin)
    (fun i => toEuclideanLin_mul_nonsing_inv_apply (hA i).isUnit)
    hiso (fun i => hsweep (i + 1) k) (fun i => hsweep (i + 1) s)
    hnonneg (hk₀ k hk).le hTG l hu x
  simp only [poissonRectangleTensorQ1WCycle, rectangleJacobi_scalar_eq ha hb]
  exact ⟨hw.trans (mul_le_mul_of_nonneg_right hW (energyNorm_nonneg _ _)), hthird⟩

end RectangularCycles

end
end ElmanSilvesterWathen.Chapter02
