/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.KroneckerSum
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.BoxTensorMultigrid

/-!
# Elman, Silvester and Wathen, Chapter 2: Uniform approximation and cycles on fixed box grids

The cube and the rectangular box have the same three tensor sine factors. The directional weights
compare the load and energy norms, and Galerkin best approximation transfers the cubic scaled
inverse defect to the physical box. This material accompanies Chapter 2 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter02

open Filter Matrix Multigrid Set
open scoped Kronecker Matrix InnerProductSpace

noncomputable section

local notation "L" => Matrix.toEuclideanLin
local notation "E[" n "]" => EuclideanSpace ℝ (Fin n × Fin n × Fin n)
local notation "K[" n "]" => symmTridiagonalToeplitz n (-1 : ℝ) 2
local notation "M[" n "]" => symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)

private theorem kronecker_mode {F G : Type*} [Fintype F] [Fintype G]
    [DecidableEq F] [DecidableEq G] {U : Matrix F F ℝ} {V : Matrix G G ℝ}
    {x : EuclideanSpace ℝ F} {y : EuclideanSpace ℝ G} {u v : ℝ}
    (hx : L U x = u • x) (hy : L V y = v • y) :
    L (U ⊗ₖ V) (WithLp.toLp 2 (kroneckerVec x.ofLp y.ofLp)) =
      (u * v) • (WithLp.toLp 2 (kroneckerVec x.ofLp y.ofLp)) := by
  have h₁ := congrArg WithLp.ofLp hx
  have h₂ := congrArg WithLp.ofLp hy
  apply WithLp.ofLp_injective
  simp only [toEuclideanLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] at h₁ h₂ ⊢
  rw [kronecker_mulVec, h₁, h₂, kroneckerVec_smul_left, kroneckerVec_smul_right, smul_smul]

private def boxSineBasis (n : ℕ) :
    OrthonormalBasis (Fin n × Fin n × Fin n) ℝ (E[n]) :=
  kroneckerOrthonormalBasis (sineOrthonormalBasis n)
    (kroneckerOrthonormalBasis (sineOrthonormalBasis n) (sineOrthonormalBasis n))

private def sineStiffness {n : ℕ} (i : Fin n) : ℝ := 2 + 2 * (-1) * poissonSineCos i
private def sineMass {n : ℕ} (i : Fin n) : ℝ := 2 / 3 + 2 * (1 / 6) * poissonSineCos i

private def boxDirectionalMode {n : ℕ} (i : Fin n × Fin n × Fin n) : Fin 3 → ℝ :=
  ![sineStiffness i.1 * (sineMass i.2.1 * sineMass i.2.2),
    sineMass i.1 * (sineStiffness i.2.1 * sineMass i.2.2),
    sineMass i.1 * (sineMass i.2.1 * sineStiffness i.2.2)]

private theorem boxDirectionalMode_nonneg {n : ℕ} (i : Fin n × Fin n × Fin n) (j : Fin 3) :
    0 ≤ boxDirectionalMode i j := by
  have hk (i : Fin n) : 0 ≤ sineStiffness i := by
    dsimp [sineStiffness, poissonSineCos]
    linarith [Real.cos_le_one ((((i : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))]
  have hm (i : Fin n) : 0 ≤ sineMass i := by
    dsimp [sineMass, poissonSineCos]
    linarith [Real.neg_one_le_cos ((((i : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))]
  fin_cases j
  · exact mul_nonneg (hk _) (mul_nonneg (hm _) (hm _))
  · exact mul_nonneg (hm _) (mul_nonneg (hk _) (hm _))
  · exact mul_nonneg (hm _) (mul_nonneg (hm _) (hk _))

private def boxMode {n : ℕ} (r : Fin 3 → ℝ) (i : Fin n × Fin n × Fin n) : ℝ :=
  ∑ j, r j * boxDirectionalMode i j

private theorem boxStencil_mode (n : ℕ) (r : Fin 3 → ℝ) (i : Fin n × Fin n × Fin n) :
    L (poissonBoxTensorStencil n r) (boxSineBasis n i) = boxMode r i • boxSineBasis n i := by
  have hk (j : Fin n) : L K[n] (sineOrthonormalBasis n j) =
      sineStiffness j • sineOrthonormalBasis n j :=
    toEuclideanLin_symmTridiagonalToeplitz_apply_sineOrthonormalBasis _ _ j
  have hm (j : Fin n) : L M[n] (sineOrthonormalBasis n j) =
      sineMass j • sineOrthonormalBasis n j :=
    toEuclideanLin_symmTridiagonalToeplitz_apply_sineOrthonormalBasis _ _ j
  simp only [poissonBoxTensorStencil, map_add, LinearMap.add_apply, toEuclideanLin_smul_apply,
    boxSineBasis, kroneckerOrthonormalBasis_apply,
    kronecker_mode (hk i.1) (kronecker_mode (hm i.2.1) (hm i.2.2)),
    kronecker_mode (hm i.1) (kronecker_mode (hk i.2.1) (hm i.2.2)),
    kronecker_mode (hm i.1) (kronecker_mode (hm i.2.1) (hk i.2.2)),
    smul_smul, ← add_smul]
  simp [boxMode, Fin.sum_univ_three, boxDirectionalMode]

private theorem boxStencil_norm_sq (n : ℕ) (r : Fin 3 → ℝ) (z : E[n]) :
    ‖L (poissonBoxTensorStencil n r) z‖ ^ 2 =
      ∑ i, boxMode r i ^ 2 * ‖(boxSineBasis n).repr z i‖ ^ 2 := by
  rw [← (boxSineBasis n).repr.norm_map (L (poissonBoxTensorStencil n r) z),
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(boxSineBasis n).repr_apply_of_apply_eq_smul (boxStencil_mode n r),
    norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem boxStencil_energy_sq (n : ℕ) {r : Fin 3 → ℝ} (hr : ∀ k, 0 < r k) (z : E[n]) :
    energyNorm (L (poissonBoxTensorStencil n r)) z ^ 2 =
      ∑ i, boxMode r i * ‖(boxSineBasis n).repr z i‖ ^ 2 := by
  have hA := (poissonBoxTensorStencil_posDef n hr).isSymmetricCoercive_toEuclideanLin
  rw [hA.energyNorm_sq]
  exact (boxSineBasis n).re_inner_apply_self_eq_sum (boxStencil_mode n r) z

private theorem cubeStencil_eq (n : ℕ) {h : ℝ} :
    poissonBoxTensorStencil n (fun _ => h) = poissonBrickQ1Stencil n h := by
  simp [poissonBoxTensorStencil, poissonBrickQ1Stencil, smul_add]

private theorem boxStencil_compare (n : ℕ) {h α β : ℝ} (hh : 0 < h) (hα : 0 < α)
    {r : Fin 3 → ℝ} (hr : ∀ k, α ≤ r k ∧ r k ≤ β) (z : E[n]) :
    let A := L (poissonBoxTensorStencil n (h • r))
    let S := L (poissonBrickQ1Stencil n h)
    energyNorm A z ≤ Real.sqrt β * energyNorm S z ∧ ‖S z‖ ≤ α⁻¹ * ‖A z‖ := by
  intro A S
  have hrp (k : Fin 3) : 0 < (h • r) k := mul_pos hh (hα.trans_le (hr k).1)
  have hβ₀ : 0 ≤ β := hα.le.trans ((hr 0).1.trans (hr 0).2)
  have hcmp (i : Fin n × Fin n × Fin n) :
      boxMode (h • r) i ≤ β * boxMode (fun _ => h) i ∧
      boxMode (fun _ => h) i ≤ α⁻¹ * boxMode (h • r) i := by
    simp only [boxMode, Finset.mul_sum]
    constructor <;> apply Finset.sum_le_sum <;> intro k _
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [Pi.smul_apply, smul_eq_mul, mul_comm h β] using
          mul_le_mul_of_nonneg_left (hr k).2 hh.le) (boxDirectionalMode_nonneg i k)
    · rw [← mul_assoc]
      have hle : 1 ≤ α⁻¹ * r k := by
        rw [inv_mul_eq_div, one_le_div hα]
        exact (hr k).1
      have hv := mul_le_mul_of_nonneg_left hle hh.le
      apply mul_le_mul_of_nonneg_right _ (boxDirectionalMode_nonneg i k)
      simpa only [mul_one, Pi.smul_apply, smul_eq_mul, mul_left_comm h] using hv
  change energyNorm (L (poissonBoxTensorStencil n (h • r))) z ≤
    Real.sqrt β * energyNorm (L (poissonBrickQ1Stencil n h)) z ∧
      ‖L (poissonBrickQ1Stencil n h) z‖ ≤ α⁻¹ * ‖L (poissonBoxTensorStencil n (h • r)) z‖
  rw [← cubeStencil_eq n]
  constructor
  · apply (sq_le_sq₀ (energyNorm_nonneg _ _)
      (mul_nonneg (Real.sqrt_nonneg _) (energyNorm_nonneg _ _))).mp
    rw [mul_pow, Real.sq_sqrt hβ₀, boxStencil_energy_sq n hrp,
      boxStencil_energy_sq n (fun _ => hh), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcmp i).1 (sq_nonneg _)
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hα.le) (norm_nonneg _))).mp
    rw [mul_pow, boxStencil_norm_sq, boxStencil_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc, ← mul_pow α⁻¹ (boxMode (h • r) i)]
    have h₀ : 0 ≤ boxMode (fun _ => h) i :=
      Finset.sum_nonneg fun j _ => mul_nonneg hh.le (boxDirectionalMode_nonneg i j)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ (hcmp i).2 2) (sq_nonneg _)

section Transfer

variable {F C : Type*} [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]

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


section BoxCycles

variable {s : Fin 3 → ℝ} (hs : ∀ k, 0 < s k)

local notation "A[" m "]" => poissonBoxLevelMatrix s m
local notation "P[" m "]" => poissonBrickLevelProlong m
local notation "G[" m "," l "]" => poissonBrickLevel m l

set_option maxHeartbeats 2600000 in
-- Apply the cubic approximation to the square-root-scaled physical box correction.
/-- The physical box satisfies the three-dimensional coarse approximation
property at scale $sqrt{1/(n+1)}$. The constant is independent of
the grid and level for fixed positive directional weights. -/
theorem poissonBoxQ1Approximation_of_weights (hSide : ∀ k, 0 < s k)
    {α β : ℝ} (hα : 0 < α)
    (hr : ∀ k, α ≤ poissonBoxDirectionalWeights s k ∧ poissonBoxDirectionalWeights s k ≤ β) :
    ∀ m, poissonApproximationProperty (fun l => A[m] (l + 1)) (P[m])
      (fun l => poissonBoxLevelScale m (l + 1))
      (Real.sqrt β * α⁻¹ * poissonBrickQ1ApproximationConstant) := by
  intro m l y
  let A := A[m] (l + 1)
  let S := poissonBrickLevelMatrix m (l + 1)
  let P := P[m] l
  have hA : A.PosDef := poissonBoxLevelMatrix_posDef hSide m (l + 1)
  have hwidth (j : ℕ) : 0 < poissonSquareLevelWidth m j 1 := by
    unfold poissonSquareLevelWidth
    positivity
  have hS : S.PosDef := poissonBrickQ1Stencil_posDef _ (hwidth _)
  have hAc : IsUnit (poissonCoarseMatrix A P) := by
    change IsUnit (poissonCoarseMatrix (A[m] (l + 1)) (P[m] l))
    rw [← poissonBoxLevel_galerkin hSide]
    exact (poissonBoxLevelMatrix_posDef hSide m l).isUnit
  have hSc : IsUnit (poissonCoarseMatrix S P) := by
    change IsUnit (poissonCoarseMatrix (poissonBrickLevelMatrix m (l + 1)) (P[m] l))
    rw [← poissonBrickLevel_galerkin]
    exact (poissonBrickQ1Stencil_posDef _ (hwidth _)).isUnit
  have hcmp (z : EuclideanSpace ℝ (G[m,l + 1])) :
      energyNorm (L A) z ≤ Real.sqrt β * energyNorm (L S) z ∧
        ‖L S z‖ ≤ α⁻¹ * ‖L A z‖ := by
    simp only [A, S, poissonBoxLevelMatrix_eq hSide, poissonBrickLevelMatrix]
    exact boxStencil_compare _ (hwidth _) hα hr z
  let x := L A⁻¹ y
  have hx : L A x = y := by
    dsimp only [x]
    rw [← toEuclideanLin_mul_apply,
      mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), toEuclideanLin_one_apply]
  let z := coarseProjection (L S) hS.isSymmetricCoercive_toEuclideanLin (L P) x
  let C := poissonBrickQ1ApproximationConstant
  let scale := poissonBoxLevelScale m (l + 1)
  have hscale : 0 < scale := poissonBoxLevelScale_pos m (l + 1)
  have hz : z ∈ LinearMap.range (L P) := coarseProjection_apply_mem _ _ _ _
  have hsq : energyNorm (L S) (x - z) ≤ (C / scale) * ‖L S x‖ := by
    have h := poissonBrickLevel_approximation m l (L S x)
    change energyNorm (L S) (L (S⁻¹ - poissonCoarseResponse S P) (L S x)) ≤
      (C / scale) * ‖L S x‖ at h
    rw [coarseDefect_eq_correction S P hS hSc, coarseCorrection_apply] at h
    exact h
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  change energyNorm (L A) (L (A⁻¹ - poissonCoarseResponse A P) y) ≤
    (Real.sqrt β * α⁻¹ * C / scale) * ‖y‖
  rw [← hx, coarseDefect_eq_correction A P hA hAc]
  calc
    _ ≤ energyNorm (L A) (x - z) := coarseCorrection_min_energy A P hA x z hz
    _ ≤ Real.sqrt β * energyNorm (L S) (x - z) := (hcmp (x - z)).1
    _ ≤ Real.sqrt β * ((C / scale) * ‖L S x‖) :=
      mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt β * ((C / scale) * (α⁻¹ * ‖L A x‖)) := by gcongr; exact (hcmp x).2
    _ = _ := by ring

private def boxLowerWeight (s : Fin 3 → ℝ) : ℝ :=
  let r := poissonBoxDirectionalWeights s
  min (r 0) (min (r 1) (r 2))

private def boxUpperWeight (s : Fin 3 → ℝ) : ℝ :=
  let r := poissonBoxDirectionalWeights s
  max (r 0) (max (r 1) (r 2))

private theorem boxWeight_bounds (k : Fin 3) :
    boxLowerWeight s ≤ poissonBoxDirectionalWeights s k ∧
      poissonBoxDirectionalWeights s k ≤ boxUpperWeight s := by
  fin_cases k
  · exact ⟨min_le_left _ _, le_max_left _ _⟩
  · exact ⟨(min_le_right _ _).trans (min_le_left _ _),
      (le_max_left _ _).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (min_le_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩

private theorem boxLowerWeight_pos (h : ∀ k, 0 < s k) : 0 < boxLowerWeight s := by
  unfold boxLowerWeight
  exact lt_min (div_pos (mul_pos (h 1) (h 2)) (h 0))
    (lt_min (div_pos (mul_pos (h 0) (h 2)) (h 1)) (div_pos (mul_pos (h 0) (h 1)) (h 2)))

private def boxApproximationConstant (s : Fin 3 → ℝ) :=
  Real.sqrt (boxUpperWeight s) * (boxLowerWeight s)⁻¹ * poissonBrickQ1ApproximationConstant

include hs in
/-- Every fixed box of positive side lengths has one constant for
(2.58), uniform in the initial grid and the refinement level. -/
theorem poissonBoxQ1Approximation_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, poissonApproximationProperty (fun l => A[m] (l + 1))
      (P[m]) (fun l => poissonBoxLevelScale m (l + 1)) C := by
  have hpos := boxLowerWeight_pos hs
  refine ⟨boxApproximationConstant s, ?_,
    poissonBoxQ1Approximation_of_weights hs hpos boxWeight_bounds⟩
  unfold boxApproximationConstant poissonBrickQ1ApproximationConstant
  positivity

include hs in
private theorem boxJacobi_reciprocal (m l : ℕ) :
    ((9 / 2 : ℝ) • diagPart (A[m] l))⁻¹ =
      (poissonBoxJacobiDenominator s m l)⁻¹ • (1 : Matrix (G[m,l]) (G[m,l]) ℝ) := by
  rw [poissonBoxJacobiDenominator_eq hs]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ (poissonBoxJacobiDenominator_pos hs _ _).ne', one_smul]

private theorem boxJacobiConstant_nonneg (h : ∀ k, 0 < s k) :
    0 ≤ poissonBoxJacobiConstant s := by
  have hp := poissonBoxJacobiDenominator_pos h 0 0
  rw [poissonBoxJacobiDenominator] at hp
  have hw : 0 < poissonSquareLevelWidth 0 0 1 := by unfold poissonSquareLevelWidth; positivity
  exact (pos_of_mul_pos_right hp hw.le).le

private theorem boxJacobiDenominator_le (m l : ℕ) :
    poissonBoxJacobiDenominator s m l ≤
      poissonBoxJacobiConstant s * (poissonBoxLevelScale m l) ^ 2 := by
  unfold poissonBoxJacobiDenominator poissonBoxLevelScale
  have hw : 0 ≤ poissonSquareLevelWidth m l 1 := by unfold poissonSquareLevelWidth; positivity
  rw [Real.sq_sqrt hw, mul_comm]

include hs in
private theorem boxLevelSpectral (m l : ℕ) (t : ℝ)
    (ht : Module.End.HasEigenvalue
      (L (1 - (poissonBoxJacobiDenominator s m l)⁻¹ • A[m] l)) t) :
    t ∈ Set.Icc (-(0 : ℝ)) 1 := by
  simpa only [neg_zero] using Set.Ico_subset_Icc_self (poissonBoxLevelJacobi_spectral hs m l t ht)

/-- The physical symmetric point-Jacobi V-cycle on the fixed box. -/
def poissonBoxQ1VCycle (s : Fin 3 → ℝ) (m k l : ℕ) :
    Module.End ℝ (EuclideanSpace ℝ (G[m,l])) :=
  let A := poissonBoxLevelMatrix s m
  let B (i : ℕ) := L ((9 / 2 : ℝ) • diagPart (A i))⁻¹
  algorithm_2_7 (fun i => L (A i)) B B (fun i => poissonEuclideanTransfer (P[m] i))
    k k (L (A 0)⁻¹) l

/-- The physical W-cycle on the fixed box using the same Jacobi sweep
before and after the two recursive corrections. -/
def poissonBoxQ1WCycle (s : Fin 3 → ℝ) (m k j l : ℕ) :
    Module.End ℝ (EuclideanSpace ℝ (G[m,l])) :=
  let A := poissonBoxLevelMatrix s m
  let B (i : ℕ) := L ((9 / 2 : ℝ) • diagPart (A i))⁻¹
  poissonWCycle (fun i => L (A i)) B B (fun i => poissonEuclideanTransfer (P[m] i))
    k j (L (A 0)⁻¹) l

include hs in
/-- **Theorem 2.15** of [elman2014finite] on a fixed positive-side
box. The energy contraction is uniform in the initial grid and level. -/
theorem theorem_2_15_physicalBoxQ1 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m k, 0 < k → ∀ l,
      ∀ v : EuclideanSpace ℝ (G[m,l]),
        let A := L (A[m] l)
        energyNorm A (residualError A (poissonBoxQ1VCycle s m k l) v) ≤
          K / (K + (k : ℝ)) * energyNorm A v ∧ K / (K + (k : ℝ)) < 1 := by
  obtain ⟨C, _, hc⟩ := poissonBoxQ1Approximation_uniform hs
  have hΘ := boxJacobiConstant_nonneg hs
  let K := poissonBoxJacobiConstant s * poissonJacobiLossConstant 0 * C ^ 2
  have hK : 0 ≤ K := by dsimp only [K, poissonJacobiLossConstant]; positivity
  refine ⟨K, hK, fun m k hk l v => ?_⟩
  have h := theorem_2_15 (A[m]) (P[m]) (poissonBoxJacobiDenominator s m) (poissonBoxLevelScale m)
    (poissonBoxLevelMatrix_posDef hs m) (poissonBoxLevel_galerkin hs m)
    (poissonBoxJacobiDenominator_pos hs m) (poissonBoxLevelScale_pos m)
    hΘ (σ := 0) (by norm_num) (by norm_num) (boxJacobiDenominator_le m)
    (boxLevelSpectral hs m) (hc m) k hk l v
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨?_, (div_lt_one (add_pos_of_nonneg_of_pos hK hk')).2 (lt_add_of_pos_right _ hk')⟩
  simp only [poissonBoxQ1VCycle, boxJacobi_reciprocal hs]
  exact h

include hs in
/-- **Theorem 2.14** of [elman2014finite] on a fixed positive-side
box. For each starting grid, one presweep threshold suffices for all
refinement levels and all postsweep counts. -/
theorem theorem_2_14_physicalBoxQ1 (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ j l : ℕ,
      ∀ x u f : EuclideanSpace ℝ (G[m,l]), L (A[m] l) u = f →
        let A := L (A[m] l)
        let q := 5 / 3 * (C * Real.sqrt (poissonBoxJacobiConstant s * poissonJacobiScalarBound 0 k))
        energyNorm A (u - residualCorrection A (poissonBoxQ1WCycle s m k j l) f x) ≤
          q * energyNorm A (u - x) ∧ q ≤ 1 / 3 := by
  obtain ⟨C, hC, hc⟩ := poissonBoxQ1Approximation_uniform hs
  have hΘ := boxJacobiConstant_nonneg hs
  refine ⟨C, hC, ?_⟩
  have h := theorem_2_14_jacobi (A[m]) (P[m]) (poissonBoxJacobiDenominator s m)
    (poissonBoxLevelScale m) (poissonBoxLevelMatrix_posDef hs m)
    (poissonBoxLevel_galerkin hs m) (poissonBoxJacobiDenominator_pos hs m)
    (poissonBoxLevelScale_pos m) hΘ (σ := 0) (by norm_num) (by norm_num) hC
    (boxJacobiDenominator_le m) (boxLevelSpectral hs m) (hc m)
  simpa only [poissonBoxQ1WCycle, boxJacobi_reciprocal hs] using h

end BoxCycles

end
end ElmanSilvesterWathen.Chapter02
