/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.ConvectionMultigridGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquarePerturbationProjection

/-! # A quantitative convection–diffusion V-cycle on the dyadic square

The coarse grid is chosen in proportion to the diffusivity divided by
the wind speed. The square Poisson approximation estimate controls the
perturbed coarse projections. Dyadic halving makes the accumulated
perturbation independent of the number of levels.
-/

open Matrix Multigrid
open scoped InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter02 Chapter06

noncomputable section

local notation "L" => Matrix.toEuclideanLin
local notation "A[" m "," l "]" => poissonSquareLevelMatrix m l
local notation "N[" m "," l "]" => poissonSquareLevel m l
local notation "X[" m "," l "]" => EuclideanSpace ℝ N[m,l]
local notation "h[" m "," l "]" => poissonSquareLevelWidth m l 1

/-- The square-grid Jacobi response uses the physical diffusion diagonal
with the same $8/9$ damping as the reference Poisson cycle. The horizontal
convection diagonal vanishes. -/
def squarePerturbationJacobi (m l : ℕ) (ε : ℝ) : Module.End ℝ X[m,l] :=
  L ((3 * ε)⁻¹ • (1 : Matrix N[m,l] N[m,l] ℝ))

/-- The physical Galerkin V-cycle with one damped point Jacobi sweep
on each side of the recursive coarse correction and an exact base solve. -/
def squarePerturbationVCycle (m : ℕ) (ε speed : ℝ) (l : ℕ) : Module.End ℝ X[m,l] :=
  let F j := squareStreamlineLevelMatrix m j ε speed 0
  convectionDiffusionMultigridHierarchy (fun j => L (F j))
    (fun j => squarePerturbationJacobi m j ε) (fun j => squarePerturbationJacobi m j ε)
    (fun j => convectionDiffusionGridTransfer (poissonSquareLevelProlong m j))
    (fun _ => 1) (fun _ => 1) (L (F 0)⁻¹) l

/-- The V-cycle for a square matrix perturbation, using the diffusion
diagonal as the smoothing response on both sides. -/
def squarePerturbationMatrixVCycle (m : ℕ) (ε : ℝ) (wind : ∀ j, Matrix N[m,j] N[m,j] ℝ)
    (l : ℕ) : Module.End ℝ X[m,l] :=
  let F j := ε • A[m,j] + wind j
  convectionDiffusionMultigridHierarchy (fun j => L (F j))
    (fun j => squarePerturbationJacobi m j ε) (fun j => squarePerturbationJacobi m j ε)
    (fun j => convectionDiffusionGridTransfer (poissonSquareLevelProlong m j))
    (fun _ => 1) (fun _ => 1) (L (F 0)⁻¹) l

/-- The residual cycle on skew perturbations of square diffusion. -/
def squareSkewPerturbationVCycle (m : ℕ) (ε : ℝ) (wind : ∀ j, Matrix N[m,j] N[m,j] ℝ)
    (l : ℕ) : Module.End ℝ X[m,l] :=
  squarePerturbationMatrixVCycle m ε wind l

private theorem squarePerturbationVCycle_eq_skew (m : ℕ) (ε speed : ℝ) (l : ℕ) :
    squarePerturbationVCycle m ε speed l =
      squareSkewPerturbationVCycle m ε (fun j => squarePerturbationWindMatrix m j speed) l := by
  simp only [squarePerturbationVCycle, squareSkewPerturbationVCycle, squarePerturbationMatrixVCycle,
    ← squarePerturbation_matrix_split]

private theorem squarePerturbation_referenceSmooth_nonexpansive (m l : ℕ) :
    EnergyOperatorBound (L A[m,l]) (L A[m,l])
      (residualError (L A[m,l]) (squarePerturbationJacobi m l 1)) 1 := by
  intro x
  let A := A[m,l]
  have hs (t : ℝ) (ht : Module.End.HasEigenvalue (L (1 - (3 : ℝ)⁻¹ • A)) t) :
      t ∈ Set.Icc (-(1 / 3 : ℝ)) 1 := by
    change Module.End.HasEigenvalue (L (1 - (3 : ℝ)⁻¹ • A[m,l])) t at ht
    rw [poissonSquareLevelMatrix, poissonSquareQ1AssembledStiffness_eq] at ht
    exact Set.Ico_subset_Icc_self (poissonSquareQ1Jacobi_spectral_interval _ _ ht)
  have he := poissonJacobi_smoothing_loss A (squarePerturbation_stiffness_posDef m l)
    (θ := 3) (σ := 1 / 3) (by norm_num) (by norm_num) (by norm_num) hs 1 x
  let z := L (1 - (3 : ℝ)⁻¹ • A) x
  have he' : ‖L A z‖ ^ 2 ≤ 3 * (energyNorm (L A) x ^ 2 - energyNorm (L A) z ^ 2) := by
    have hl : poissonJacobiLossConstant (1 / 3) = 1 := by norm_num [poissonJacobiLossConstant]
    simpa only [Nat.cast_one, pow_one, one_mul, hl, mul_one] using he
  have hz : residualError (L A) (squarePerturbationJacobi m l 1) x = z := by
    simp only [z, residualError_apply, squarePerturbationJacobi, mul_one, map_sub,
      LinearMap.sub_apply, toEuclideanLin_one_apply, toEuclideanLin_smul_apply]
  change energyNorm (L A) (residualError (L A) (squarePerturbationJacobi m l 1) x) ≤ _
  rw [hz, one_mul]
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖L A z‖]) (energyNorm_nonneg _ _)

/-- If the skew load has coefficient bound `w h`, the energy change in
the scaled point Jacobi error map is at most `w h / ε`. -/
theorem squareSkewPerturbation_smoothing_difference (m l : ℕ) {ε w : ℝ} (hε : 0 < ε)
    (K : Matrix N[m,l] N[m,l] ℝ)
    (hwind : ∀ x : X[m,l], ‖L K x‖ ≤ (w * h[m,l]) * energyNorm (L A[m,l]) x) :
    let F := ε • A[m,l] + K
    EnergyOperatorBound (L A[m,l]) (L A[m,l])
      (residualError (L F) (squarePerturbationJacobi m l ε) -
        residualError (L A[m,l]) (squarePerturbationJacobi m l 1)) (w * h[m,l] / ε) := by
  intro F x
  let r := (3 * ε)⁻¹
  have hsplit : F = ε • A[m,l] + K := rfl
  have hr : r * ε = (3 : ℝ)⁻¹ := by
    dsimp only [r]
    field_simp
  have hdiff :
      (residualError (L F) (squarePerturbationJacobi m l ε) -
        residualError (L A[m,l]) (squarePerturbationJacobi m l 1)) x = -(r • L K x) := by
    simp only [residualError_apply, LinearMap.sub_apply, squarePerturbationJacobi, mul_one,
      toEuclideanLin_smul_apply, toEuclideanLin_one_apply]
    change x - r • L F x - (x - (3 : ℝ)⁻¹ • L A[m,l] x) = _
    rw [hsplit, map_add, LinearMap.add_apply, toEuclideanLin_smul_apply, smul_add,
      smul_smul, hr]
    abel
  rw [hdiff]
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  calc
    _ ≤ 3 * ‖-(r • L K x)‖ := squarePerturbation_energy_le m l _
    _ = 3 * (r * ‖L K x‖) := by rw [norm_neg, norm_smul, Real.norm_of_nonneg hr0]
    _ ≤ 3 * (r * ((w * h[m,l]) * energyNorm (L A[m,l]) x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hwind x) hr0) (by norm_num)
    _ = _ := by dsimp only [r]; field_simp

/-- The difference of the physical Jacobi error maps is bounded by
$|s|h/epsilon$ in the reference gradient energy. -/
theorem squarePerturbation_smoothing_difference (m l : ℕ) {ε : ℝ} (hε : 0 < ε) (speed : ℝ) :
    let F := squareStreamlineLevelMatrix m l ε speed 0
    EnergyOperatorBound (L A[m,l]) (L A[m,l])
      (residualError (L F) (squarePerturbationJacobi m l ε) -
        residualError (L A[m,l]) (squarePerturbationJacobi m l 1)) (|speed| * h[m,l] / ε) := by
  have h := squareSkewPerturbation_smoothing_difference m l hε
    (squarePerturbationWindMatrix m l speed) (squarePerturbationWindMatrix_l2_le m l speed)
  simpa only [← squarePerturbation_matrix_split] using h

private theorem squarePerturbation_width_le_base (m l : ℕ) : h[m,l] ≤ h[m,0] := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    have hstep : h[m,l + 1] = h[m,l] / 2 := poissonSquareLevelSize_meshWidth m l 1
    rw [hstep]
    linarith [poissonSquareLevelWidth_pos m l]

private theorem squarePerturbation_coarse_condition {C ε : ℝ} (hε : 0 < ε)
    {h₀ : ℝ} (w : ℝ)
    (hmesh : 40 * (C + 1) * (3 * C ^ 2 + 1) * w * h₀ ≤ ε) :
    20 * ((C + 1) * w / ε) * h₀ ≤ (1 - 3 * C ^ 2 / (3 * C ^ 2 + 1)) / 2 := by
  have hd : 0 < 3 * C ^ 2 + 1 := by positivity
  have hs : 1 - 3 * C ^ 2 / (3 * C ^ 2 + 1) = 1 / (3 * C ^ 2 + 1) := by
    field_simp
    ring
  rw [hs]
  calc
    _ = (40 * (C + 1) * (3 * C ^ 2 + 1) * w * h₀) /
          (2 * ε * (3 * C ^ 2 + 1)) := by field_simp; ring
    _ ≤ ε / (2 * ε * (3 * C ^ 2 + 1)) := div_le_div_of_nonneg_right hmesh (by positivity)
    _ = _ := by field_simp

set_option maxHeartbeats 1500000 in
-- Match the normalized Poisson cycle and perturbed inverse families to the recursion.
/-- A finite-depth V-cycle bound for a square Galerkin hierarchy with a positive
energy margin and coefficient bounds on the lower-order load and its adjoint. -/
theorem squareCoercivePerturbation_vCycle_oneStep (m : ℕ) {C ε κ w : ℝ} (hC : 0 ≤ C)
    (ha : poissonApproximationProperty (fun j => A[m,j + 1]) (poissonSquareLevelProlong m)
      (fun _ => 1) C)
    (hκ : 0 < κ) (hκε : κ ≤ ε) (hw : 0 ≤ w) (wind : ∀ j, Matrix N[m,j] N[m,j] ℝ)
    (hcoerc : ∀ j (z : X[m,j]), κ * energyNorm (L A[m,j]) z ^ 2 ≤
      ⟪L (ε • A[m,j] + wind j) z, z⟫_ℝ)
    (hwindAdj : ∀ j (x : X[m,j]), ‖L (wind j)ᵀ x‖ ≤ (w * h[m,j]) * energyNorm (L A[m,j]) x)
    (hwind : ∀ j (x : X[m,j]), ‖L (wind j) x‖ ≤ (w * h[m,j]) * energyNorm (L A[m,j]) x)
    (hgal : ∀ j, let P := poissonSquareLevelProlong m j
      ε • A[m,j] + wind j = Pᵀ * (ε • A[m,j + 1] + wind (j + 1)) * P)
    (hmesh : 40 * (C + 1) * (3 * C ^ 2 + 1) * w * h[m,0] ≤ κ) :
    ∀ l, EnergyOperatorBound (L A[m,l]) (L A[m,l])
      (residualError (L (ε • A[m,l] + wind l)) (squarePerturbationMatrixVCycle m ε wind l))
      (3 * C ^ 2 / (3 * C ^ 2 + 1) + 20 * ((C + 1) * w / κ) * (h[m,0] - h[m,l])) := by
  let A (j : ℕ) := L A[m,j]
  let F (j : ℕ) := L (ε • A[m,j] + wind j)
  let B₀ (j : ℕ) := squarePerturbationJacobi m j 1
  let B₁ (j : ℕ) := squarePerturbationJacobi m j ε
  let solve₀ (j : ℕ) := L A[m,j]⁻¹
  let solve₁ (j : ℕ) := L (ε • A[m,j] + wind j)⁻¹
  let tr (j : ℕ) := convectionDiffusionGridTransfer (poissonSquareLevelProlong m j)
  let a := (C + 1) * w / κ
  let q := 3 * C ^ 2 / (3 * C ^ 2 + 1)
  let e (j : ℕ) := a * h[m,j + 1]
  let d (j : ℕ) := 20 * a * (h[m,0] - h[m,j])
  have ha0 : 0 ≤ a := div_nonneg (mul_nonneg (by positivity) hw) hκ.le
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hq' : q ≤ 1 := (div_le_one₀ (by positivity)).2 (by linarith)
  have hbase : 20 * a * h[m,0] ≤ (1 - q) / 2 :=
    squarePerturbation_coarse_condition hκ w hmesh
  have hsmall (j : ℕ) : d j ≤ (1 - q) / 2 := by
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (poissonSquareLevelWidth_pos m j).le)
      (by positivity : 0 ≤ 20 * a)).trans hbase
  have hd₀ : d 0 = 0 := by simp [d]
  have he (j : ℕ) : 0 ≤ e j := mul_nonneg ha0 (poissonSquareLevelWidth_pos m (j + 1)).le
  have he' (j : ℕ) : e j ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (squarePerturbation_width_le_base m (j + 1)) ha0
    change e j ≤ a * h[m,0] at h
    linarith
  have hd (j : ℕ) : 0 ≤ d j :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (squarePerturbation_width_le_base m j))
  have hbudget (j : ℕ) : d j + 20 * e j ≤ d (j + 1) := by
    have hs : h[m,j + 1] = h[m,j] / 2 := poissonSquareLevelSize_meshWidth m j 1
    dsimp only [d, e]
    rw [hs]
    apply le_of_eq
    ring
  have hleftRight₀ (j : ℕ) : Function.LeftInverse (solve₀ j) (A j) ∧
      Function.RightInverse (solve₀ j) (A j) :=
    let h := (squarePerturbation_stiffness_posDef m j).isUnit
    ⟨toEuclideanLin_nonsing_inv_mul_apply h, toEuclideanLin_mul_nonsing_inv_apply h⟩
  have hleftRight₁ (j : ℕ) : Function.LeftInverse (solve₁ j) (F j) ∧
      Function.RightInverse (solve₁ j) (F j) :=
    let h := squareCoercivePerturbation_isUnit m j hκ (ε • A[m,j] + wind j) (hcoerc j)
    ⟨toEuclideanLin_nonsing_inv_mul_apply h, toEuclideanLin_mul_nonsing_inv_apply h⟩
  have hrDiff (j : ℕ) : EnergyOperatorBound (A (j + 1)) (A j)
      ((solve₁ j).comp ((tr j).restrict.comp (F (j + 1))) -
        (solve₀ j).comp ((tr j).restrict.comp (A (j + 1)))) (e j) := by
    intro x
    refine (squareCoercivePerturbation_restriction_difference m j hC ha hκ hw wind
      (hcoerc j) (hwindAdj (j + 1)) (hgal j) x).trans
      (mul_le_mul_of_nonneg_right ?_ (energyNorm_nonneg _ _))
    have h := mul_le_mul_of_nonneg_right (show C ≤ C + 1 by linarith)
      (show 0 ≤ w * h[m,j + 1] from
        mul_nonneg hw (poissonSquareLevelWidth_pos m (j + 1)).le)
    calc
      _ ≤ ((C + 1) * (w * h[m,j + 1])) / κ := by
        exact div_le_div_of_nonneg_right (by simpa only [mul_assoc] using h) hκ.le
      _ = e j := by dsimp only [e, a]; ring
  have hsDiff (j : ℕ) : EnergyOperatorBound (A (j + 1)) (A (j + 1))
      (residualError (F (j + 1)) (B₁ (j + 1)) -
        residualError (A (j + 1)) (B₀ (j + 1))) (e j) := by
    intro x
    have hh := squareSkewPerturbation_smoothing_difference m (j + 1) (hκ.trans_le hκε)
      (wind (j + 1)) (hwind (j + 1)) x
    refine hh.trans
      (mul_le_mul_of_nonneg_right ?_ (energyNorm_nonneg _ _))
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ C + 1 by linarith)
      (show 0 ≤ w * h[m,j + 1] from
        mul_nonneg hw (poissonSquareLevelWidth_pos m (j + 1)).le)
    calc
      _ ≤ (w * h[m,j + 1]) / κ := div_le_div_of_nonneg_left
        (mul_nonneg hw (poissonSquareLevelWidth_pos m (j + 1)).le) hκ hκε
      _ ≤ ((C + 1) * (w * h[m,j + 1])) / κ :=
        div_le_div_of_nonneg_right (by simpa only [one_mul] using h) hκ.le
      _ = e j := by dsimp only [e, a]; ring
  let V₀ := vCycleResponse A B₀ B₀ tr (fun _ => 1) (fun _ => 1) (fun _ => 1) (solve₀ 0)
  have hv (j : ℕ) : V₀ j = poissonSquareQ1VCycle m 1 j := by
    simp only [V₀, poissonSquareQ1VCycle, algorithm_2_7, A, B₀, squarePerturbationJacobi, mul_one,
      tr, convectionDiffusionGridTransfer, poissonEuclideanTransfer, solve₀]
  have hv₀ (j : ℕ) : EnergyOperatorBound (A j) (A j) (residualError (A j) (V₀ j)) q := by
    intro x
    rw [hv j]
    have h := (theorem_2_15_uniformSquareQ1 m ha 1 (by omega) j x 0 (A j x) rfl).1
    rw [residualCorrection_error _ _ rfl, sub_zero] at h
    simpa only [Nat.cast_one, A, q] using h
  intro l x
  have hstep := vCyclePerturbation_energyBound A F B₀ B₁ solve₀ solve₁ tr
    (fun j => (squarePerturbation_stiffness_posDef m j).isSymmetricCoercive_toEuclideanLin)
    hleftRight₀ hleftRight₁ e d hq hq' hd₀ he he' hd hbudget
    (fun j => by linarith [hsmall j])
    (fun j z => by
      rw [one_mul]
      exact (squarePerturbation_prolong_energy m j z).le)
    (squarePerturbation_referenceRestriction_bound m) hrDiff
    (fun j => squarePerturbation_referenceSmooth_nonexpansive m (j + 1)) hsDiff hv₀ l
  exact hstep.2 x

/-- A finite-depth bound for the V-cycle for any square skew load with
the stated coefficient estimate and exact Galerkin transfer. -/
theorem squareSkewPerturbation_vCycle_oneStep (m : ℕ) {C ε w : ℝ} (hC : 0 ≤ C)
    (ha : poissonApproximationProperty (fun j => A[m,j + 1]) (poissonSquareLevelProlong m)
      (fun _ => 1) C)
    (hε : 0 < ε) (hw : 0 ≤ w) (wind : ∀ j, Matrix N[m,j] N[m,j] ℝ)
    (hskew : ∀ j, (wind j)ᵀ = -wind j)
    (hwind : ∀ j (x : X[m,j]), ‖L (wind j) x‖ ≤ (w * h[m,j]) * energyNorm (L A[m,j]) x)
    (hgal : ∀ j, let P := poissonSquareLevelProlong m j
      ε • A[m,j] + wind j = Pᵀ * (ε • A[m,j + 1] + wind (j + 1)) * P)
    (hmesh : 40 * (C + 1) * (3 * C ^ 2 + 1) * w * h[m,0] ≤ ε) :
    ∀ l, EnergyOperatorBound (L A[m,l]) (L A[m,l])
      (residualError (L (ε • A[m,l] + wind l)) (squareSkewPerturbationVCycle m ε wind l))
      (3 * C ^ 2 / (3 * C ^ 2 + 1) + 20 * ((C + 1) * w / ε) * (h[m,0] - h[m,l])) := by
  exact squareCoercivePerturbation_vCycle_oneStep m hC ha hε le_rfl hw wind
    (fun j z => (squareSkewPerturbation_quadratic m j ε (wind j) (hskew j) z).ge)
    (fun j x => by
      rw [hskew j, map_neg, LinearMap.neg_apply, norm_neg]
      exact hwind j x) hwind hgal hmesh

/-- The one-cycle energy factor consists of the reference Poisson factor and
the accumulated perturbation over the levels through `l`. -/
theorem squarePerturbation_vCycle_oneStep (m : ℕ) {C ε : ℝ} (hC : 0 ≤ C)
    (ha : poissonApproximationProperty (fun j => A[m,j + 1]) (poissonSquareLevelProlong m)
      (fun _ => 1) C)
    (hε : 0 < ε) (speed : ℝ)
    (hmesh : 40 * (C + 1) * (3 * C ^ 2 + 1) * |speed| * h[m,0] ≤ ε) :
    ∀ l, EnergyOperatorBound (L A[m,l]) (L A[m,l])
      (residualError (L (squareStreamlineLevelMatrix m l ε speed 0))
        (squarePerturbationVCycle m ε speed l))
      (3 * C ^ 2 / (3 * C ^ 2 + 1) + 20 * ((C + 1) * |speed| / ε) * (h[m,0] - h[m,l])) := by
  have h := squareSkewPerturbation_vCycle_oneStep m hC ha hε (abs_nonneg speed)
    (fun j => squarePerturbationWindMatrix m j speed)
    (fun j => squarePerturbationWindMatrix_transpose m j speed)
    (fun j => squarePerturbationWindMatrix_l2_le m j speed) (by
      intro j
      simp only [← squarePerturbation_matrix_split]
      exact squareStreamlineLevelMatrix_galerkin m j ε speed 0) hmesh
  simpa only [← squarePerturbation_matrix_split, squarePerturbationVCycle_eq_skew] using h

/-- The response is point Jacobi with damping `8/9` for the diagonal
of a skew perturbation of the square diffusion matrix. -/
theorem squareSkewPerturbationJacobi_eq_weightedDiagonal (m l : ℕ) (ε : ℝ)
    (K : Matrix N[m,l] N[m,l] ℝ) (hK : Kᵀ = -K) :
    let F := ε • A[m,l] + K
    squarePerturbationJacobi m l ε =
      L ((8 / 9 : ℝ) • Matrix.diagonal fun i => (F i i)⁻¹) := by
  intro F
  have hdiag (i : N[m,l]) : F i i = ε * (8 / 3) := by
    have hk : K i i = 0 := by
      have he := congrArg (fun M : Matrix N[m,l] N[m,l] ℝ => M i i)
        hK
      change K i i = -K i i at he
      linarith
    have ha := poissonSquareLevel_damping_eq_diag m l i
    have hai : A[m,l] i i = 8 / 3 := by linarith
    rw [show F = ε • A[m,l] + K from rfl,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hk, add_zero, hai]
  unfold squarePerturbationJacobi
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, mul_one, smul_eq_mul,
      Matrix.diagonal_apply_eq, hdiag, _root_.mul_inv_rev]
    ring
  · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]

/-- The response is point Jacobi with damping $8/9$ for the diagonal
of the actual nonsymmetric matrix. -/
theorem squarePerturbationJacobi_eq_weightedDiagonal (m l : ℕ) (ε speed : ℝ) :
    let F := squareStreamlineLevelMatrix m l ε speed 0
    squarePerturbationJacobi m l ε =
      L ((8 / 9 : ℝ) • Matrix.diagonal fun i => (F i i)⁻¹) := by
  have h := squareSkewPerturbationJacobi_eq_weightedDiagonal m l ε
    (squarePerturbationWindMatrix m l speed) (squarePerturbationWindMatrix_transpose m l speed)
  simpa only [← squarePerturbation_matrix_split] using h

/-- The coarsest-width condition resolves every level of the clipped
physical streamline scheme, so its assembled matrices have weight zero. -/
theorem squarePerturbation_resolved (m l : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (speed : ℝ) (hmesh : 40 * (C + 1) * (3 * C ^ 2 + 1) * |speed| * h[m,0] ≤ ε) :
    squareStreamlineLevelWeight m l ε speed = 0 := by
  have ha : 1 ≤ 40 * (C + 1) * (3 * C ^ 2 + 1) := by
    have hb : 1 ≤ 40 * (C + 1) := by linarith
    have hc : 1 ≤ 3 * C ^ 2 + 1 := by linarith [sq_nonneg C]
    simpa only [one_mul] using mul_le_mul hb hc zero_le_one (by positivity)
  have hb : |speed| * h[m,l] ≤ ε := calc
    _ ≤ |speed| * h[m,0] :=
      mul_le_mul_of_nonneg_left (squarePerturbation_width_le_base m l) (abs_nonneg _)
    _ ≤ 40 * (C + 1) * (3 * C ^ 2 + 1) * |speed| * h[m,0] := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ha (abs_nonneg speed)) (poissonSquareLevelWidth_pos m 0).le
    _ ≤ ε := hmesh
  have hp : meshPecletNumber speed h[m,l] ε ≤ 1 := by
    unfold meshPecletNumber AdvectionDiffusion.localPeclet
    refine (div_le_iff₀ (by positivity)).2 ?_
    linarith
  exact ite_eq_right (not_lt_of_ge hp)

/-- For fixed positive diffusivity and fixed horizontal wind, some
coarsest square grid satisfies the quantitative mesh condition. -/
theorem squarePerturbation_exists_coarsest {C ε : ℝ} (hε : 0 < ε) (speed : ℝ) :
    ∃ m : ℕ, 40 * (C + 1) * (3 * C ^ 2 + 1) * |speed| * h[m,0] ≤ ε := by
  let a := 40 * (C + 1) * (3 * C ^ 2 + 1) * |speed|
  obtain ⟨m, hm⟩ := exists_nat_gt (a / ε)
  refine ⟨m, ?_⟩
  have ha := (div_lt_iff₀ hε).1 hm
  have hh : h[m,0] = 1 / ((m : ℝ) + 1 + 1) := by
    simp only [poissonSquareLevelWidth, poissonSquareLevelSize, Nat.cast_add, Nat.cast_one]
  change a * h[m,0] ≤ ε
  rw [hh, mul_one_div]
  refine (div_le_iff₀ (by positivity)).2 ?_
  linarith

/-- Iterated physical-energy convergence for a square hierarchy of
coercive Galerkin perturbations, with a coarse condition independent of the depth. -/
theorem squareCoercivePerturbation_vCycle_bound (m : ℕ) {C ε κ w : ℝ} (hC : 0 ≤ C)
    (ha : poissonApproximationProperty (fun j => A[m,j + 1]) (poissonSquareLevelProlong m)
      (fun _ => 1) C)
    (hκ : 0 < κ) (hκε : κ ≤ ε) (hw : 0 ≤ w) (wind : ∀ j, Matrix N[m,j] N[m,j] ℝ)
    (hcoerc : ∀ j (z : X[m,j]), κ * energyNorm (L A[m,j]) z ^ 2 ≤
      ⟪L (ε • A[m,j] + wind j) z, z⟫_ℝ)
    (hwindAdj : ∀ j (x : X[m,j]), ‖L (wind j)ᵀ x‖ ≤ (w * h[m,j]) * energyNorm (L A[m,j]) x)
    (hwind : ∀ j (x : X[m,j]), ‖L (wind j) x‖ ≤ (w * h[m,j]) * energyNorm (L A[m,j]) x)
    (hgal : ∀ j, let P := poissonSquareLevelProlong m j
      ε • A[m,j] + wind j = Pᵀ * (ε • A[m,j + 1] + wind (j + 1)) * P)
    (hmesh : 40 * (C + 1) * (3 * C ^ 2 + 1) * w * h[m,0] ≤ κ) :
    ∀ l k : ℕ, ∀ b u x : X[m,l],
      let F := L (ε • A[m,l] + wind l)
      let V := squarePerturbationMatrixVCycle m ε wind l
      let ρ := (1 + 3 * C ^ 2 / (3 * C ^ 2 + 1)) / 2
      F u = b →
      energyNorm (L A[m,l]) (u - ((residualCorrection F V b)^[k]) x) ≤
        ρ ^ k * energyNorm (L A[m,l]) (u - x) ∧ ρ < 1 := by
  intro l k b u x F V ρ hu
  have hρ₀ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρ₁ : ρ < 1 := by
    have h := (div_lt_one (by positivity : (0 : ℝ) < 3 * C ^ 2 + 1)).2
      (lt_add_one _)
    dsimp only [ρ]
    linarith
  refine ⟨?_, hρ₁⟩
  rw [residualCorrection_iterate_error F V hu]
  have hs (y : X[m,l]) : energyNorm (L A[m,l]) (residualError F V y) ≤
      ρ * energyNorm (L A[m,l]) y :=
    (squareCoercivePerturbation_vCycle_oneStep m hC ha hκ hκε hw
      wind hcoerc hwindAdj hwind hgal hmesh l y).trans
      (mul_le_mul_of_nonneg_right (by
        have hb := squarePerturbation_coarse_condition hκ w hmesh
        have ha : 0 ≤ 20 * ((C + 1) * w / κ) := by positivity
        have hl := mul_le_mul_of_nonneg_left
          (sub_le_self h[m,0] (poissonSquareLevelWidth_pos m l).le) ha
        dsimp only [ρ]
        linarith) (energyNorm_nonneg _ _))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (residualError F V), Module.End.mul_apply, pow_succ' ρ, mul_assoc]
    exact (hs _).trans (mul_le_mul_of_nonneg_left ih hρ₀)

/-- Iterated physical-energy convergence for a square hierarchy of
skew Galerkin perturbations, with a coarse condition independent of the depth. -/
theorem squareSkewPerturbation_vCycle_bound (m : ℕ) {C ε w : ℝ} (hC : 0 ≤ C)
    (ha : poissonApproximationProperty (fun j => A[m,j + 1]) (poissonSquareLevelProlong m)
      (fun _ => 1) C)
    (hε : 0 < ε) (hw : 0 ≤ w) (wind : ∀ j, Matrix N[m,j] N[m,j] ℝ)
    (hskew : ∀ j, (wind j)ᵀ = -wind j)
    (hwind : ∀ j (x : X[m,j]), ‖L (wind j) x‖ ≤ (w * h[m,j]) * energyNorm (L A[m,j]) x)
    (hgal : ∀ j, let P := poissonSquareLevelProlong m j
      ε • A[m,j] + wind j = Pᵀ * (ε • A[m,j + 1] + wind (j + 1)) * P)
    (hmesh : 40 * (C + 1) * (3 * C ^ 2 + 1) * w * h[m,0] ≤ ε) :
    ∀ l k : ℕ, ∀ b u x : X[m,l],
      let F := L (ε • A[m,l] + wind l)
      let V := squareSkewPerturbationVCycle m ε wind l
      let ρ := (1 + 3 * C ^ 2 / (3 * C ^ 2 + 1)) / 2
      F u = b →
      energyNorm (L A[m,l]) (u - ((residualCorrection F V b)^[k]) x) ≤
        ρ ^ k * energyNorm (L A[m,l]) (u - x) ∧ ρ < 1 := by
  exact squareCoercivePerturbation_vCycle_bound m hC ha hε le_rfl hw wind
    (fun j z => (squareSkewPerturbation_quadratic m j ε (wind j) (hskew j) z).ge)
    (fun j x => by
      rw [hskew j, map_neg, LinearMap.neg_apply, norm_neg]
      exact hwind j x) hwind hgal hmesh

/-- **Section 7.3.4** of [elman2014finite], for constant horizontal wind
and homogeneous Dirichlet data on the dyadic unit square. With the fixed
mesh condition stated below, the convergence factor is uniform over the
number of levels. The error is measured in physical gradient energy. -/
theorem convectionDiffusionPerturbation_vCycle_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m {ε : ℝ}, 0 < ε → ∀ speed : ℝ,
      40 * (C + 1) * (3 * C ^ 2 + 1) * |speed| * h[m,0] ≤ ε →
      ∀ l k : ℕ, ∀ b u x : X[m,l],
        let F := L (squareStreamlineLevelMatrix m l ε speed 0)
        let V := squarePerturbationVCycle m ε speed l
        let ρ := (1 + 3 * C ^ 2 / (3 * C ^ 2 + 1)) / 2
        F u = b →
        energyNorm (L A[m,l]) (u - ((residualCorrection F V b)^[k]) x) ≤
          ρ ^ k * energyNorm (L A[m,l]) (u - x) ∧ ρ < 1 := by
  obtain ⟨C, hC, ha⟩ := poissonSquareQ1Approximation_uniform
  refine ⟨C, hC, fun m ε hε speed hmesh => ?_⟩
  have h := squareSkewPerturbation_vCycle_bound m hC (ha m) hε (abs_nonneg speed)
    (fun j => squarePerturbationWindMatrix m j speed)
    (fun j => squarePerturbationWindMatrix_transpose m j speed)
    (fun j => squarePerturbationWindMatrix_l2_le m j speed) (by
      intro j
      simp only [← squarePerturbation_matrix_split]
      exact squareStreamlineLevelMatrix_galerkin m j ε speed 0) hmesh
  simpa only [← squarePerturbation_matrix_split, squarePerturbationVCycle_eq_skew] using h

end

end ElmanSilvesterWathen.Chapter07
