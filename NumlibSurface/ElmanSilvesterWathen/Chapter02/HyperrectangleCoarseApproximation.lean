/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.HyperrectangleTensorMultigrid
import Mathlib.Analysis.Matrix.Order

/-! # Scaled coarse approximation for physical tensor Q₁ boxes -/

namespace ElmanSilvesterWathen.Chapter02

open Matrix Multigrid
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

/-- Read the fine coordinates at the physical coarse nodes. -/
def poissonAxisCoarseSample (m : ℕ) : Matrix (Fin m) (Fin (2 * m + 1)) ℝ :=
  Matrix.of fun j i => if (i : ℕ) = 2 * (j : ℕ) + 1 then 1 else 0

/-- Keep the fine vertices inserted by the bisection. -/
def poissonAxisInsertedVertexMask (m : ℕ) : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
  diagonal fun i => if (i : ℕ) % 2 = 0 then 1 else 0

/-- Subtracting the interpolant of the coarse samples leaves half the
second difference at inserted vertices and zero at retained vertices. -/
theorem poissonAxisInterpolationDetail (m : ℕ) :
    1 - linearInterpolation m * poissonAxisCoarseSample m =
      (1 / 2 : ℝ) •
        (poissonAxisInsertedVertexMask m * symmTridiagonalToeplitz _ (-1) 2) := by
  ext i j
  have hentry : (linearInterpolation m * poissonAxisCoarseSample m) i j =
      if (j : ℕ) % 2 = 1 then
        if i = j then 1 else
          if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then (1 / 2 : ℝ) else 0
      else 0 := by
    by_cases hj : (j : ℕ) % 2 = 1
    · let a : Fin m := ⟨(j : ℕ) / 2, by have := j.isLt; omega⟩
      have ha : (j : ℕ) = 2 * (a : ℕ) + 1 := by dsimp [a]; omega
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · have hself : poissonAxisCoarseSample m a j = 1 := by
          simp [poissonAxisCoarseSample, ha]
        rw [hself, mul_one, ite_eq_left hj, linearInterpolation_apply]
        by_cases hij : i = j
        · subst i
          simp [ha]
        · have hij' : (i : ℕ) ≠ 2 * (a : ℕ) + 1 :=
            fun he => hij (Fin.ext (he.trans ha.symm))
          rw [ite_eq_right hij, ite_eq_right hij']
          split_ifs <;> first | rfl | omega
      · intro b _ hb
        have hne : (j : ℕ) ≠ 2 * (b : ℕ) + 1 := by
          intro h
          apply hb
          apply Fin.ext
          omega
        simp [poissonAxisCoarseSample, hne]
      · simp
    · simp only [ite_eq_right hj, Matrix.mul_apply, poissonAxisCoarseSample, Matrix.of_apply]
      apply Finset.sum_eq_zero
      intro a _
      have hne : (j : ℕ) ≠ 2 * (a : ℕ) + 1 := fun he => hj (by omega)
      simp [hne]
  rw [Matrix.sub_apply, hentry, Matrix.smul_apply, poissonAxisInsertedVertexMask,
    Matrix.diagonal_mul, symmTridiagonalToeplitz_apply']
  simp only [Matrix.one_apply, smul_eq_mul, Fin.ext_iff]
  split_ifs <;> first | omega | norm_num


variable {d : ℕ}

private abbrev BoxNodes (n : Fin d → ℕ) := (k : Fin d) → Fin (n k)

local notation "G[" n "]" => BoxNodes n
local notation "L" => Matrix.toEuclideanLin
local notation "K[" n "]" => symmTridiagonalToeplitz n (-1 : ℝ) 2
local notation "M[" n "]" => symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)
local notation "F[" n "]" => poissonHyperrectangleFineCount n

private theorem hyperrectangle_norm_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 :=
  l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one (by simp)

private theorem axisInsertedVertexMask_norm_le (n : ℕ) :
    ‖poissonAxisInsertedVertexMask n‖ ≤ 1 := by
  have h : IsStarProjection (poissonAxisInsertedVertexMask n) := by
    rw [isStarProjection_iff']
    unfold poissonAxisInsertedVertexMask
    constructor
    · rw [diagonal_mul_diagonal]
      congr 1
      funext i
      split_ifs <;> norm_num
    · simp [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact h.norm_le

private def axisInterpolant (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  linearInterpolation n * poissonAxisCoarseSample n

private theorem axisInterpolant_norm_le (n : ℕ) : ‖axisInterpolant n‖ ≤ 3 := by
  have h : axisInterpolant n =
      1 - (1 / 2 : ℝ) • (poissonAxisInsertedVertexMask n * K[2 * n + 1]) := by
    rw [← poissonAxisInterpolationDetail, sub_sub_cancel]
    rfl
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  have hm := (l2_opNorm_mul (poissonAxisInsertedVertexMask n) K[2 * n + 1]).trans
    (mul_le_mul (axisInsertedVertexMask_norm_le n) (hyperrectangleAxisStiffness_norm_le _)
      (norm_nonneg _) zero_le_one)
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [hyperrectangle_norm_one_le (ι := Fin (2 * n + 1))]

/-- The tensor sampler reads exactly the nodal coordinates common to both levels. -/
def poissonHyperrectangleCoarseSample (n : Fin d → ℕ) :
    Matrix (G[n]) (G[F[n]]) ℝ :=
  piKronecker fun k => poissonAxisCoarseSample (n k)

private def boxAxisLift (n : Fin d → ℕ) (k : Fin d) (B : Matrix (Fin (n k)) (Fin (n k)) ℝ) :
    Matrix (G[n]) (G[n]) ℝ :=
  piKronecker (Function.update (fun j => (1 : Matrix (Fin (n j)) (Fin (n j)) ℝ)) k B)

private theorem boxAxisLift_one (n : Fin d → ℕ) (k : Fin d) :
    boxAxisLift n k 1 = 1 := by
  unfold boxAxisLift
  rw [Function.update_eq_self, piKronecker_one]

private theorem boxAxisLift_mul (n : Fin d → ℕ) (k : Fin d)
    (B C : Matrix (Fin (n k)) (Fin (n k)) ℝ) :
    boxAxisLift n k (B * C) = boxAxisLift n k B * boxAxisLift n k C := by
  unfold boxAxisLift
  rw [piKronecker_mul_piKronecker]
  congr 1
  funext j
  by_cases h : j = k
  · subst j
    simp
  · simp [Function.update_of_ne h]

private theorem boxAxisLift_sub (n : Fin d → ℕ) (k : Fin d)
    (B C : Matrix (Fin (n k)) (Fin (n k)) ℝ) :
    boxAxisLift n k (B - C) = boxAxisLift n k B - boxAxisLift n k C := by
  ext i j
  simp only [boxAxisLift, piKronecker_apply, Matrix.sub_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hr (D : Matrix (Fin (n k)) (Fin (n k)) ℝ) :
      (∏ a ∈ Finset.univ.erase k, Function.update
        (fun j => (1 : Matrix (Fin (n j)) (Fin (n j)) ℝ)) k D a (i a) (j a)) =
        ∏ a ∈ Finset.univ.erase k, (1 : Matrix (Fin (n a)) (Fin (n a)) ℝ) (i a) (j a) := by
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  simp only [Function.update_self, hr, Matrix.sub_apply, sub_mul]

private theorem boxAxisLift_norm_le (n : Fin d → ℕ) (k : Fin d)
    (B : Matrix (Fin (n k)) (Fin (n k)) ℝ) :
    ‖boxAxisLift n k B‖ ≤ ‖B‖ := by
  refine (hyperrectangle_piKronecker_norm_le _).trans ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a ha => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
    exact hyperrectangle_norm_one_le

private def partialNodalInterpolant (n : Fin d → ℕ) (r : ℕ) :
    Matrix (G[F[n]]) (G[F[n]]) ℝ :=
  piKronecker fun k => if (k : ℕ) < r then axisInterpolant (n k) else 1

private theorem partialNodalInterpolant_zero (n : Fin d → ℕ) :
    partialNodalInterpolant n 0 = 1 := by
  simp [partialNodalInterpolant]

private theorem partialNodalInterpolant_full (n : Fin d → ℕ) :
    partialNodalInterpolant n d =
      poissonHyperrectangleProlong n * poissonHyperrectangleCoarseSample n := by
  simp only [partialNodalInterpolant, poissonHyperrectangleProlong,
    poissonHyperrectangleCoarseSample,
    piKronecker_mul_piKronecker, Fin.is_lt, ite_true, axisInterpolant]

private theorem partialNodalInterpolant_succ (n : Fin d → ℕ) (k : Fin d) :
    partialNodalInterpolant n ((k : ℕ) + 1) =
      partialNodalInterpolant n k * boxAxisLift F[n] k (axisInterpolant (n k)) := by
  simp only [partialNodalInterpolant, boxAxisLift, piKronecker_mul_piKronecker]
  congr 1
  funext j
  by_cases hj : j = k
  · subst j
    simp
  · have hiff : (j : ℕ) < (k : ℕ) + 1 ↔ (j : ℕ) < (k : ℕ) := by
      have hh : (j : ℕ) ≠ (k : ℕ) := fun h => hj (Fin.ext h)
      omega
    simp [Function.update_of_ne hj, hiff]

private theorem partialNodalInterpolant_norm_le (n : Fin d → ℕ) (r : ℕ) :
    ‖partialNodalInterpolant n r‖ ≤ (3 : ℝ) ^ d := by
  refine (hyperrectangle_piKronecker_norm_le _).trans ?_
  rw [← show (∏ _ : Fin d, (3 : ℝ)) = 3 ^ d by simp]
  apply Finset.prod_le_prod₀ (fun k _ => norm_nonneg _)
  intro k _
  by_cases hk : (k : ℕ) < r
  · simpa only [ite_eq_left hk] using axisInterpolant_norm_le (n k)
  · simp only [ite_eq_right hk]
    exact hyperrectangle_norm_one_le.trans (by norm_num)

private theorem tensorNodalInterpolation_detail (n : Fin d → ℕ) (k : Fin d) :
    partialNodalInterpolant n k - partialNodalInterpolant n ((k : ℕ) + 1) =
      partialNodalInterpolant n k *
        boxAxisLift F[n] k ((1 / 2 : ℝ) • poissonAxisInsertedVertexMask (n k)) *
          boxAxisLift F[n] k K[F[n] k] := by
  rw [partialNodalInterpolant_succ, ← mul_one_sub, ← boxAxisLift_one F[n] k,
    ← boxAxisLift_sub, show 1 - axisInterpolant (n k) =
      (1 / 2 : ℝ) • (poissonAxisInsertedVertexMask (n k) * K[F[n] k])
      from poissonAxisInterpolationDetail (n k), ← smul_mul_assoc, boxAxisLift_mul,
    Matrix.mul_assoc]

private theorem tensorDetail_norm_le (n : Fin d → ℕ) (k : Fin d)
    (x : EuclideanSpace ℝ (G[F[n]])) :
    ‖L (partialNodalInterpolant n k - partialNodalInterpolant n ((k : ℕ) + 1)) x‖ ≤
      ((3 : ℝ) ^ d / 2) * ‖L (boxAxisLift F[n] k K[F[n] k]) x‖ := by
  let B := partialNodalInterpolant n k
  let C := boxAxisLift F[n] k ((1 / 2 : ℝ) • poissonAxisInsertedVertexMask (n k))
  let z := L (boxAxisLift F[n] k K[F[n] k]) x
  rw [tensorNodalInterpolation_detail, toEuclideanLin_mul_apply]
  change ‖L (B * C) z‖ ≤ _
  have hC : ‖C‖ ≤ 1 / 2 := by
    refine (boxAxisLift_norm_le _ _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_of_le_one_right (by norm_num) (axisInsertedVertexMask_norm_le _)
  calc
    _ ≤ ‖B * C‖ * ‖z‖ := norm_toEuclideanLin_apply_le _ _
    _ ≤ (‖B‖ * ‖C‖) * ‖z‖ :=
      mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ _ := by
      rw [show (3 : ℝ) ^ d / 2 = (3 : ℝ) ^ d * (1 / 2) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (partialNodalInterpolant_norm_le n k) hC (norm_nonneg _) (by positivity))
        (norm_nonneg _)


/-! ## Directional residual bounds -/

private theorem axisMass_eq (n : ℕ) : M[n] = 1 - (1 / 6 : ℝ) • K[n] := by
  ext i j
  simp only [symmTridiagonalToeplitz_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul]
  split_ifs <;> norm_num

private theorem axisMass_inv_norm_le (n : ℕ) : ‖M[n]⁻¹‖ ≤ 3 := by
  have hM : M[n].PosDef :=
    posDef_symmTridiagonalToeplitz _ (by norm_num : 2 * |(1 / 6 : ℝ)| < 2 / 3)
  have hlow (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ≤ 3 * ‖L M[n] x‖ := by
    have he : L M[n] x + (1 / 6 : ℝ) • L K[n] x = x := by
      rw [axisMass_eq, toEuclideanLin_sub_apply, toEuclideanLin_one_apply,
        toEuclideanLin_smul_apply, sub_add_cancel]
    have h := norm_add_le (L M[n] x) ((1 / 6 : ℝ) • L K[n] x)
    rw [he, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)] at h
    have hk := (norm_toEuclideanLin_apply_le K[n] x).trans
      (mul_le_mul_of_nonneg_right (hyperrectangleAxisStiffness_norm_le _) (norm_nonneg _))
    linarith
  refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ (by norm_num) fun y => ?_
  have hp := hlow (L M[n]⁻¹ y)
  rwa [toEuclideanLin_mul_nonsing_inv_apply hM.isUnit] at hp

private def boxDirectional (n : Fin d → ℕ) (w : Fin d → ℝ) (k : Fin d) :
    Matrix (G[n]) (G[n]) ℝ :=
  piKronecker (poissonHyperrectangleAxisFactor n w k)

private theorem boxDirectional_posDef (n : Fin d → ℕ) {w : Fin d → ℝ}
    (hw : ∀ k, 0 < w k) (k : Fin d) : (boxDirectional n w k).PosDef := by
  apply hyperrectangle_piKronecker_posDef
  intro j
  by_cases hj : j = k
  · simp only [poissonHyperrectangleAxisFactor, ite_eq_left hj]
    exact (posDef_symmTridiagonalToeplitz_neg_one_two _).smul (inv_pos.mpr (hw j))
  · simp only [poissonHyperrectangleAxisFactor, ite_eq_right hj]
    exact (posDef_symmTridiagonalToeplitz _ (by norm_num :
      2 * |(1 / 6 : ℝ)| < 2 / 3)).smul (hw j)

private theorem boxDirectional_commute (n : Fin d → ℕ) (w : Fin d → ℝ) (i j : Fin d) :
    Commute (boxDirectional n w i) (boxDirectional n w j) := by
  change _ * _ = _ * _
  simp only [boxDirectional, piKronecker_mul_piKronecker]
  congr 1
  funext k
  have hKM : K[n k] * M[n k] = M[n k] * K[n k] := by
    rw [axisMass_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  simp only [poissonHyperrectangleAxisFactor]
  by_cases hki : k = i <;> by_cases hkj : k = j
  · simp only [ite_eq_left hki, ite_eq_left hkj]
  · simp only [ite_eq_left hki, ite_eq_right hkj, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [hKM, mul_comm (w k)⁻¹]
  · simp only [ite_eq_right hki, ite_eq_left hkj, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [hKM, mul_comm (w k)]
  · simp only [ite_eq_right hki, ite_eq_right hkj]

open scoped MatrixOrder in
private theorem boxDirectional_norm_le_residual (n : Fin d → ℕ) {w : Fin d → ℝ}
    (hw : ∀ k, 0 < w k) (k : Fin d) (x : EuclideanSpace ℝ (G[n])) :
    ‖L (boxDirectional n w k) x‖ ≤ ‖L (poissonHyperrectanglePhysicalStiffness n w) x‖ := by
  let B := boxDirectional n w k
  let S := Finset.univ.erase k
  let C := ∑ j ∈ S, boxDirectional n w j
  have hb := boxDirectional_posDef n hw k
  have hc : C.PosSemidef := posSemidef_sum _ fun j _ => (boxDirectional_posDef n hw j).posSemidef
  have hComm : Commute B C := Commute.sum_right _ _ _ fun j _ => boxDirectional_commute n w k j
  have hBC : (B * C).PosSemidef := (hComm.mul_nonneg hb.posSemidef.nonneg hc.nonneg).posSemidef
  have hn : 0 ≤ ⟪L B x, L C x⟫_ℝ := by
    have hbSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hb.isHermitian
    rw [hbSym x (L C x), ← toEuclideanLin_mul_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanLin_apply,
      dotProduct_comm]
    exact hBC.dotProduct_mulVec_nonneg x.ofLp
  have hsplit : B + C = poissonHyperrectanglePhysicalStiffness n w := by
    rw [poissonHyperrectanglePhysicalStiffness_eq n hw, add_comm]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ k)
  rw [← hsplit, map_add, LinearMap.add_apply]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real]
  linarith [sq_nonneg ‖L C x‖]

private def boxTransverseMassUndo (n : Fin d → ℕ) (w : Fin d → ℝ) (k : Fin d) :
    Matrix (G[n]) (G[n]) ℝ :=
  piKronecker fun j => if j = k then w j • 1 else (w j)⁻¹ • M[n j]⁻¹

private theorem boxTransverseMassUndo_mul (n : Fin d → ℕ) {w : Fin d → ℝ}
    (hw : ∀ k, 0 < w k) (k : Fin d) :
    boxTransverseMassUndo n w k * boxDirectional n w k = boxAxisLift n k K[n k] := by
  simp only [boxTransverseMassUndo, boxDirectional, boxAxisLift, piKronecker_mul_piKronecker]
  congr 1
  funext j
  by_cases hj : j = k
  · subst j
    simp only [ite_true, poissonHyperrectangleAxisFactor, Function.update_self,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    rw [inv_mul_cancel₀ (hw k).ne', one_smul]
  · have hM : M[n j].PosDef :=
      posDef_symmTridiagonalToeplitz _ (by norm_num : 2 * |(1 / 6 : ℝ)| < 2 / 3)
    simp only [poissonHyperrectangleAxisFactor, ite_eq_right hj, Function.update_of_ne hj,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [mul_inv_cancel₀ (hw j).ne', one_smul, nonsing_inv_mul _ (hM.isUnit.map Matrix.detMonoidHom)]

private theorem boxTransverseMassUndo_norm_le (n : Fin d → ℕ) {w : Fin d → ℝ}
    (hw : ∀ k, 0 < w k) (k : Fin d) :
    ‖boxTransverseMassUndo n w k‖ ≤
      (3 : ℝ) ^ (d - 1) / poissonHyperrectangleDirectionalWeight w k := by
  refine (hyperrectangle_piKronecker_norm_le _).trans ?_
  calc
    _ ≤ ∏ j, if j = k then w j else (w j)⁻¹ * 3 := by
      apply Finset.prod_le_prod₀ fun _ _ => norm_nonneg _
      intro j _
      by_cases hj : j = k
      · simp only [ite_eq_left hj, norm_smul, Real.norm_of_nonneg (hw j).le]
        exact mul_le_of_le_one_right (hw j).le hyperrectangle_norm_one_le
      · simp only [ite_eq_right hj, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hw j).le)]
        exact mul_le_mul_of_nonneg_left (axisMass_inv_norm_le _) (inv_nonneg.mpr (hw j).le)
    _ = _ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ite_eq_left rfl]
      have he : (∏ j ∈ Finset.univ.erase k, if j = k then w j else (w j)⁻¹ * 3) =
          ∏ j ∈ Finset.univ.erase k, (w j)⁻¹ * 3 := by
        exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
      rw [he, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
        Finset.prod_inv_distrib, poissonHyperrectangleDirectionalWeight, div_eq_mul_inv,
        _root_.mul_inv_rev, inv_inv]
      ring

private theorem boxAxisLift_secondDifference_norm_le (n : Fin d → ℕ) {w : Fin d → ℝ}
    (hw : ∀ k, 0 < w k) (k : Fin d) (x : EuclideanSpace ℝ (G[n])) :
    ‖L (boxAxisLift n k K[n k]) x‖ ≤
      ((3 : ℝ) ^ (d - 1) / poissonHyperrectangleDirectionalWeight w k) *
        ‖L (poissonHyperrectanglePhysicalStiffness n w) x‖ := by
  rw [← boxTransverseMassUndo_mul n hw, toEuclideanLin_mul_apply]
  refine (norm_toEuclideanLin_apply_le _ _).trans ?_
  exact mul_le_mul (boxTransverseMassUndo_norm_le n hw k) (boxDirectional_norm_le_residual n hw k x)
    (norm_nonneg _) (div_nonneg (by positivity) (hyperrectangleDirectionalWeight_pos hw k).le)

/-! ## The physical coarse approximation estimate -/

private theorem tensorInterpolation_telescopes (n : Fin d → ℕ) (r : ℕ) :
    1 - partialNodalInterpolant n r =
      ∑ k : Fin r, (partialNodalInterpolant n k - partialNodalInterpolant n ((k : ℕ) + 1)) := by
  induction r with
  | zero => simp [partialNodalInterpolant_zero]
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    abel

/-- The Euclidean error of interpolating actual coarse samples is bounded by the
assembled fine stiffness residual, with explicit physical directional weights. -/
theorem poissonHyperrectangleNodalInterpolation_norm_le (n : Fin d → ℕ) {w : Fin d → ℝ}
    (hw : ∀ k, 0 < w k) (x : EuclideanSpace ℝ (G[F[n]])) :
    ‖x - L (poissonHyperrectangleProlong n * poissonHyperrectangleCoarseSample n) x‖ ≤
      (((3 : ℝ) ^ d / 2) * (3 : ℝ) ^ (d - 1) *
        ∑ k, (poissonHyperrectangleDirectionalWeight w k)⁻¹) *
          ‖L (poissonHyperrectanglePhysicalStiffness F[n] w) x‖ := by
  let K := (3 : ℝ) ^ d / 2
  let A := poissonHyperrectanglePhysicalStiffness F[n] w
  let T (k : Fin d) := partialNodalInterpolant n k - partialNodalInterpolant n ((k : ℕ) + 1)
  have htel : 1 - poissonHyperrectangleProlong n * poissonHyperrectangleCoarseSample n =
      ∑ k, T k := by
    rw [← partialNodalInterpolant_full]
    exact tensorInterpolation_telescopes n d
  have hleft : x - L (poissonHyperrectangleProlong n * poissonHyperrectangleCoarseSample n) x =
      L (1 - poissonHyperrectangleProlong n * poissonHyperrectangleCoarseSample n) x := by
    simp only [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply]
  rw [hleft, htel, map_sum, LinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k, (K * ((3 : ℝ) ^ (d - 1) / poissonHyperrectangleDirectionalWeight w k)) * ‖L A x‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [mul_assoc]
      exact (tensorDetail_norm_le n k x).trans <|
        mul_le_mul_of_nonneg_left (boxAxisLift_secondDifference_norm_le F[n] hw k x) (by positivity)
    _ = _ := by
      simp only [← Finset.sum_mul, div_eq_mul_inv, ← mul_assoc, ← Finset.mul_sum, K, A]

/-- The scale is the square root of a physical upper bound on the fine spectrum. -/
def poissonHyperrectangleApproximationScale (w : Fin d → ℝ) : ℝ :=
  Real.sqrt (poissonHyperrectangleJacobiDenominator w)

/-- A dimension- and aspect-dependent constant for physical coarse approximation. -/
def poissonHyperrectangleApproximationConstant (w : Fin d → ℝ) : ℝ :=
  ((3 : ℝ) ^ d / 2) * (3 : ℝ) ^ (d - 1) *
    ∑ k, poissonHyperrectangleJacobiDenominator w / poissonHyperrectangleDirectionalWeight w k

private theorem hyperrectangleApproximationConstant_nonneg {w : Fin d → ℝ}
    (hd : 0 < d) (hw : ∀ k, 0 < w k) : 0 ≤ poissonHyperrectangleApproximationConstant w := by
  have hθ := poissonHyperrectangleJacobiDenominator_pos hd hw
  unfold poissonHyperrectangleApproximationConstant
  exact mul_nonneg (by positivity) <| Finset.sum_nonneg fun k _ =>
    div_nonneg hθ.le (hyperrectangleDirectionalWeight_pos hw k).le

private theorem hyperrectangleEnergyNorm_le (n : Fin d → ℕ) {w : Fin d → ℝ}
    (hd : 0 < d) (hw : ∀ k, 0 < w k) (x : EuclideanSpace ℝ (G[n])) :
    energyNorm (L (poissonHyperrectanglePhysicalStiffness n w)) x ≤
      poissonHyperrectangleApproximationScale w * ‖x‖ := by
  let A := poissonHyperrectanglePhysicalStiffness n w
  let θ := poissonHyperrectangleJacobiDenominator w
  have ht : 0 ≤ θ := (poissonHyperrectangleJacobiDenominator_pos hd hw).le
  have hAx : ‖L A x‖ ≤ θ * ‖x‖ := (norm_toEuclideanLin_apply_le _ _).trans
    (mul_le_mul_of_nonneg_right (poissonHyperrectanglePhysicalStiffness_norm_le n hw)
      (norm_nonneg _))
  have hh : ⟪L A x, x⟫_ℝ ≤ θ * ‖x‖ ^ 2 := calc
    _ ≤ ‖L A x‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ (θ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hAx (norm_nonneg _)
    _ = _ := by ring
  calc
    _ ≤ Real.sqrt (θ * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hh
    _ = _ := by rw [Real.sqrt_mul ht, Real.sqrt_sq (norm_nonneg _)]; rfl

section Transfer

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem coarseDefect_eq_correction (A : Matrix I I ℝ) (P : Matrix I J ℝ)
    (hA : A.PosDef) (hP : IsUnit (poissonCoarseMatrix A P)) (x : EuclideanSpace ℝ I) :
    L (A⁻¹ - poissonCoarseResponse A P) (L A x) =
      coarseCorrection (L A) hA.isSymmetricCoercive_toEuclideanLin (L P) x := by
  rw [← toEuclideanLin_mul_apply, ← poissonCoarseCorrection_eq_coarseCorrection A P hA hP,
    Matrix.sub_mul, nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)]
  rfl

private theorem coarseCorrection_min_energy (A : Matrix I I ℝ) (P : Matrix I J ℝ)
    (hA : A.PosDef) (x z : EuclideanSpace ℝ I) (hz : z ∈ LinearMap.range (L P)) :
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

/-- The physical two-grid inverse defect at the square-root stiffness scale. -/
theorem poissonHyperrectanglePhysical_approximation (hd : 0 < d) (n : Fin d → ℕ)
    {w : Fin d → ℝ} (hw : ∀ k, 0 < w k) (y : EuclideanSpace ℝ (G[F[n]])) :
    let A := poissonHyperrectanglePhysicalStiffness F[n] w
    let P := poissonHyperrectangleProlong n
    energyNorm (L A) (L (A⁻¹ - poissonCoarseResponse A P) y) ≤
      (poissonHyperrectangleApproximationConstant w / poissonHyperrectangleApproximationScale w) *
        ‖y‖ := by
  intro A P
  let x := L A⁻¹ y
  let z := L P (L (poissonHyperrectangleCoarseSample n) x)
  have hw' (k : Fin d) : 0 < 2 * w k := mul_pos (by norm_num) (hw k)
  have hdouble : (fun k => (2 * w k) / 2) = w := by funext k; ring
  have hA := poissonHyperrectanglePhysicalStiffness_posDef hd F[n] hw
  have hP : IsUnit (poissonCoarseMatrix A P) := by
    have he := poissonHyperrectanglePhysicalStiffness_galerkin n hw'
    rw [hdouble] at he
    change IsUnit (poissonCoarseMatrix (poissonHyperrectanglePhysicalStiffness F[n] w)
      (poissonHyperrectangleProlong n))
    rw [he]
    exact (poissonHyperrectanglePhysicalStiffness_posDef hd n hw').isUnit
  have hx : L A x = y := toEuclideanLin_mul_nonsing_inv_apply hA.isUnit y
  let θ := poissonHyperrectangleJacobiDenominator w
  have ht : 0 < θ := poissonHyperrectangleJacobiDenominator_pos hd hw
  let scale := poissonHyperrectangleApproximationScale w
  have hscale₂ : scale ^ 2 = θ := Real.sq_sqrt ht.le
  have hscale : 0 < scale := Real.sqrt_pos.2 ht
  let a := ((3 : ℝ) ^ d / 2) * (3 : ℝ) ^ (d - 1) *
    ∑ k, (poissonHyperrectangleDirectionalWeight w k)⁻¹
  have hc : poissonHyperrectangleApproximationConstant w = θ * a := by
    unfold poissonHyperrectangleApproximationConstant
    simp only [div_eq_mul_inv, ← Finset.mul_sum, θ, a]
    ring
  have hn : ‖x - z‖ ≤ a * ‖y‖ := by
    have h := poissonHyperrectangleNodalInterpolation_norm_le n hw x
    change ‖x - L (P * _) x‖ ≤ a * ‖L A x‖ at h
    rwa [toEuclideanLin_mul_apply, hx] at h
  rw [← hx, coarseDefect_eq_correction A P hA hP]
  calc
    _ ≤ energyNorm (L A) (x - z) :=
      coarseCorrection_min_energy A P hA x z ⟨_, rfl⟩
    _ ≤ scale * ‖x - z‖ := hyperrectangleEnergyNorm_le _ hd hw _
    _ ≤ scale * (a * ‖y‖) := mul_le_mul_of_nonneg_left hn hscale.le
    _ = _ := by
      rw [hc, ← hscale₂]
      change _ = (scale ^ 2 * a / scale) * ‖L A x‖
      rw [hx]
      field_simp [hscale.ne']

private theorem hyperrectangleDenominator_scale (w : Fin d → ℝ) (t : ℝ) :
    poissonHyperrectangleJacobiDenominator (fun k => t * w k) =
      (t ^ (d - 1) * t⁻¹) * poissonHyperrectangleJacobiDenominator w := by
  unfold poissonHyperrectangleJacobiDenominator
  simp_rw [poissonHyperrectangleDirectionalWeight_scale, ← Finset.mul_sum]
  ring

/-- Rescaling all physical widths by `t` multiplies the approximation scale
by the square root of `t ^ (d - 2)` in dimension at least two. -/
theorem poissonHyperrectangleApproximationScale_rescale (hd : 2 ≤ d)
    (w : Fin d → ℝ) {t : ℝ} (ht : 0 < t) :
    poissonHyperrectangleApproximationScale (fun k => t * w k) =
      Real.sqrt (t ^ (d - 2)) * poissonHyperrectangleApproximationScale w := by
  have hp : t ^ (d - 1) * t⁻¹ = t ^ (d - 2) := by
    rw [show d - 1 = d - 2 + 1 by omega, pow_succ, mul_assoc,
      mul_inv_cancel₀ ht.ne', mul_one]
  unfold poissonHyperrectangleApproximationScale
  rw [hyperrectangleDenominator_scale, hp, Real.sqrt_mul (by positivity)]

private theorem hyperrectangleApproximationConstant_scale (w : Fin d → ℝ) {t : ℝ}
    (ht : 0 < t) :
    poissonHyperrectangleApproximationConstant (fun k => t * w k) =
      poissonHyperrectangleApproximationConstant w := by
  unfold poissonHyperrectangleApproximationConstant
  simp_rw [hyperrectangleDenominator_scale, poissonHyperrectangleDirectionalWeight_scale,
    mul_div_mul_left _ _ (show t ^ (d - 1) * t⁻¹ ≠ 0 by positivity)]

/-- The physical Q₁ hierarchy has the scaled inverse-defect bound on every level.
One constant suffices for all levels of each fixed box and initial grid. -/
theorem poissonHyperrectangleLevel_approximation (hd : 0 < d) {s : Fin d → ℝ}
    (hs : ∀ k, 0 < s k) (m : Fin d → ℕ) :
    ∃ C ≥ 0,
      poissonApproximationProperty
        (fun l => poissonHyperrectangleLevelMatrix s m (l + 1))
        (poissonHyperrectangleLevelProlong m)
        (fun l => poissonHyperrectangleApproximationScale
          (poissonHyperrectangleLevelWidth s m (l + 1)))
        C := by
  let c (l : ℕ) :=
    poissonHyperrectangleApproximationConstant (poissonHyperrectangleLevelWidth s m l)
  have hconst (l : ℕ) : c l = c 0 := by
    induction l with
    | zero => rfl
    | succ l ih =>
      dsimp only [c] at ih ⊢
      rw [hyperrectangleLevelWidth_succ, ← ih]
      have he : (fun k => poissonHyperrectangleLevelWidth s m l k / 2) =
          (fun k => (1 / 2 : ℝ) * poissonHyperrectangleLevelWidth s m l k) := by
        funext k
        ring
      rw [he, hyperrectangleApproximationConstant_scale _ (by norm_num)]
  refine ⟨c 0, hyperrectangleApproximationConstant_nonneg hd (hyperrectangleLevelWidth_pos hs m 0),
    fun l y => ?_⟩
  rw [← hconst (l + 1)]
  exact poissonHyperrectanglePhysical_approximation hd (poissonHyperrectangleLevelCount m l)
    (hyperrectangleLevelWidth_pos hs m (l + 1)) y

end
end ElmanSilvesterWathen.Chapter02
