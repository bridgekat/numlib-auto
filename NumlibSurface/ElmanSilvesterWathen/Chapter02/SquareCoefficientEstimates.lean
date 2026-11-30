/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Kronecker.Spectral
import Numlib.LinearAlgebra.Matrix.Decomposition.SVD
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquarePhysicalStencil

/-!
# Elman, Silvester and Wathen, Chapter 2: Mass and nodal differences on the physical uniform square mesh

This module accompanies Chapter 2 of [elman2014finite]. The physical free-node mass on the uniform
fitted square grid is the Kronecker product of the two assembled interval masses.
-/

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Matrix
open scoped Matrix Kronecker

noncomputable section

private theorem rectangleQ1Mass_tensor (R : PoissonRectangle) :
    let Q := symmTridiagonalToeplitz 2 (1 / 6 : ℝ) (1 / 3)
    rectangleQ1Mass R = ((R.width * R.height) • (Q ⊗ₖ Q)).submatrix
      poissonSquareCorner poissonSquareCorner := by
  intro Q
  rw [rectangleQ1Mass_eq]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, Q,
    symmTridiagonalToeplitz_apply']
  fin_cases i <;> fin_cases j <;>
    norm_num [poissonSquareCorner, quadrilateralVertexIndex] <;> ring

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

/-- The physical free-node mass on the uniform fitted square grid is the
Kronecker product of the two assembled interval masses. -/
theorem PoissonUniformSquareMesh.poissonSquarePhysicalMass_eq {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) :
    poissonMassMatrix (poissonFreeNodalBasis (poissonQ1MassBasis M.mesh) M.interiorEmbedding) =
      poissonSquareQ1AssembledMass n h := by
  classical
  rw [poissonFreeNodalMass_eq_submatrix, poissonQ1Mass_assembly]
  let Q := symmTridiagonalToeplitz 2 (1 / 6 : ℝ) (1 / 3)
  have hA (e : Fin (n + 1) × Fin (n + 1)) :
      rectangleQ1Mass (M.mesh.cells e) =
        (h ^ 2 • (Q ⊗ₖ Q)).submatrix poissonSquareCorner poissonSquareCorner := by
    rw [M.cells_eq, rectangleQ1Mass_tensor]
    change ((h * h) • (Q ⊗ₖ Q)).submatrix poissonSquareCorner poissonSquareCorner = _
    rw [pow_two]
  simp_rw [hA]
  rw [M.submatrix_scatter_eq]
  simp only [poissonSquareQ1AssembledMass, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, Q]

end
end ElmanSilvesterWathen.Chapter02


namespace ElmanSilvesterWathen.Chapter02

open Matrix
open scoped Matrix Kronecker

noncomputable section

private theorem squareAxisMass_with_stiffness (n : ℕ) :
    let M := symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)
    let K := symmTridiagonalToeplitz n (-1 : ℝ) 2
    (1 : Matrix (Fin n) (Fin n) ℝ) = M + (1 / 6 : ℝ) • K := by
  intro M K
  ext i j
  simp only [M, K, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    symmTridiagonalToeplitz_apply', Fin.ext_iff]
  split_ifs <;> norm_num

private theorem squareAxisMass_sub_stiffness_posDef (n : ℕ) :
    (symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3) -
      (1 / 12 : ℝ) • symmTridiagonalToeplitz n (-1) 2).PosDef := by
  have h :
      symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3) -
        (1 / 12 : ℝ) • symmTridiagonalToeplitz n (-1) 2 =
      symmTridiagonalToeplitz n (1 / 4 : ℝ) (1 / 2) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, symmTridiagonalToeplitz_apply']
    split_ifs <;> norm_num
  rw [h, posDef_iff_isSymmetricCoercive]
  refine (isSymmetricBoundedBy_symmTridiagonalToeplitz n (1 / 4) (1 / 2)).isSymmetricCoercive ?_
  have harg : Real.pi / ((n : ℝ) + 1) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hc : Real.cos (Real.pi / ((n : ℝ) + 1)) < 1 := by
    calc
      _ < Real.cos 0 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl harg (by positivity)
      _ = 1 := Real.cos_zero
  have ha : |(1 / 4 : ℝ)| = 1 / 4 := abs_of_nonneg (by norm_num)
  rw [ha]
  linarith only [hc]

/-- The lumped-minus-consistent mass on the explicit square grid is
nonnegative and bounded by half the mesh width squared times the stiffness
matrix, in the order of quadratic forms. -/
theorem poissonSquareQ1MassDefect_posSemidef (n : ℕ) (h : ℝ) :
    let D := h ^ 2 • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) -
      poissonSquareQ1AssembledMass n h
    D.PosSemidef ∧ ((h ^ 2 / 2) • poissonSquareQ1Stencil n - D).PosSemidef := by
  intro D
  let M := symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)
  let K := symmTridiagonalToeplitz n (-1 : ℝ) 2
  let Q := M - (1 / 12 : ℝ) • K
  have hM : M.PosDef := posDef_symmTridiagonalToeplitz n (by norm_num)
  have hK : K.PosDef := posDef_symmTridiagonalToeplitz_neg_one_two n
  have hQ : Q.PosDef := squareAxisMass_sub_stiffness_posDef n
  have hMQ : M = Q + (1 / 12 : ℝ) • K := by
    dsimp only [Q]
    abel
  have hD : D = h ^ 2 • ((1 / 6 : ℝ) • (K ⊗ₖ M + M ⊗ₖ K) +
      (1 / 36 : ℝ) • (K ⊗ₖ K)) := by
    dsimp only [D]
    rw [poissonSquareQ1AssembledMass_eq, ← smul_sub]
    change h ^ 2 • ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) - M ⊗ₖ M) = _
    rw [← one_kronecker_one, squareAxisMass_with_stiffness n]
    simp only [add_kronecker, kronecker_add, smul_kronecker, kronecker_smul]
    module
  constructor
  · rw [hD]
    exact ((((hK.kronecker hM).posSemidef.add (hM.kronecker hK).posSemidef).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 6)).add ((hK.kronecker hK).posSemidef.smul
      (by norm_num : (0 : ℝ) ≤ 1 / 36))).smul (sq_nonneg h)
  · have he : (h ^ 2 / 2) • poissonSquareQ1Stencil n - D =
        h ^ 2 • ((1 / 3 : ℝ) • (K ⊗ₖ Q + M ⊗ₖ K)) := by
      rw [hD]
      change (h ^ 2 / 2) • (K ⊗ₖ M + M ⊗ₖ K) - _ = _
      rw [show h ^ 2 / 2 = h ^ 2 * (1 / 2 : ℝ) by ring, ← smul_smul, ← smul_sub]
      congr 1
      have hk : K ⊗ₖ M = K ⊗ₖ Q + (1 / 12 : ℝ) • (K ⊗ₖ K) := by
        rw [hMQ, kronecker_add, kronecker_smul]
      rw [hk]
      module
    rw [he]
    exact (((hK.kronecker hQ).posSemidef.add (hM.kronecker hK).posSemidef).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 3)).smul (sq_nonneg h)

end
end ElmanSilvesterWathen.Chapter02


namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Matrix MeasureTheory SobolevMultiIndex
open scoped Matrix RealInnerProductSpace

noncomputable section

private theorem squareMassDefect_bilinear_bound (n : ℕ) (h : ℝ) (a b : Fin n × Fin n → ℝ) :
    let D := h ^ 2 • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) -
      poissonSquareQ1AssembledMass n h
    |b ⬝ᵥ (D *ᵥ a)| ≤ (h ^ 2 / 4) *
      (a ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ a) +
        b ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ b)) := by
  intro D
  obtain ⟨hD, hE⟩ := poissonSquareQ1MassDefect_posSemidef n h
  change D.PosSemidef at hD
  change ((h ^ 2 / 2) • poissonSquareQ1Stencil n - D).PosSemidef at hE
  have hadd := hD.dotProduct_mulVec_nonneg (b + a)
  have hsub := hD.dotProduct_mulVec_nonneg (b - a)
  have hEa := hE.dotProduct_mulVec_nonneg a
  have hEb := hE.dotProduct_mulVec_nonneg b
  have hs : a ⬝ᵥ (D *ᵥ b) = b ⬝ᵥ (D *ᵥ a) := hD.1.isSymm.dotProduct_mulVec_comm
  simp only [star_trivial, mulVec_add, add_dotProduct, dotProduct_add, hs] at hadd
  simp only [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, hs] at hsub
  simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hEa hEb
  rw [abs_le]
  constructor <;>
    linarith only [hadd, hsub, hEa, hEb, show (h ^ 2 / 4) *
      (a ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ a) + b ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ b)) =
      ((h ^ 2 / 2) * (a ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ a)) +
        (h ^ 2 / 2) * (b ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ b))) / 2 by ring]

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

/-- **Equation (7.35)** of [elman2014finite]. The difference between the
lumped and physical square-grid mass pairings is bounded by the width squared
times the actual squared Sobolev gradient norms of the reconstructions. -/
theorem PoissonUniformSquareMesh.poissonSquarePhysicalMass_lumped_error {n : ℕ} {h : ℝ}
    {hh : 0 < h} (M : PoissonUniformSquareMesh n hh) (a b : Fin n × Fin n → ℝ) :
    let φ := poissonFreeNodalBasis (poissonQ1MassBasis M.mesh) M.interiorEmbedding
    let u := ∑ i, a i • (φ i : SobolevEuclidean 2 1 2 (poissonUniformSquareDomain n h))
    let v := ∑ i, b i • (φ i : SobolevEuclidean 2 1 2 (poissonUniformSquareDomain n h))
    |h ^ 2 * (a ⬝ᵥ b) - ∫ x in (poissonUniformSquareDomain n h : Set (FlowSpace 2)),
      fn u x * fn v x| ≤ (h ^ 2 / 4) * (gradNorm u ^ 2 + gradNorm v ^ 2) := by
  intro φ u v
  have hstiff : poissonStiffness φ = poissonSquareQ1Stencil n :=
    M.poissonSquarePhysicalStiffness_eq
  have hmass : poissonMassMatrix φ = poissonSquareQ1AssembledMass n h :=
    M.poissonSquarePhysicalMass_eq
  have hP : b ⬝ᵥ (poissonMassMatrix φ *ᵥ a) =
      ∫ x in (poissonUniformSquareDomain n h : Set (FlowSpace 2)), fn u x * fn v x :=
    (poissonMassMatrix_bilinear φ a b).trans (L2.inner_eq_integral_mul _ _)
  have ha : a ⬝ᵥ (poissonStiffness φ *ᵥ a) = gradNorm u ^ 2 :=
    poissonStiffness_quadratic φ a
  have hb : b ⬝ᵥ (poissonStiffness φ *ᵥ b) = gradNorm v ^ 2 :=
    poissonStiffness_quadratic φ b
  rw [← hP, ← ha, ← hb, hstiff, hmass]
  have he := squareMassDefect_bilinear_bound n h a b
  dsimp only at he
  simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_comm b a] at he
  exact he

end
end ElmanSilvesterWathen.Chapter02


namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Matrix SobolevMultiIndex
open scoped Matrix Kronecker Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section

private def oneSidedAxisShift (n : ℕ) (forward : Bool) : Matrix (Fin n) (Fin n) ℝ :=
  let S : Matrix (Fin n) (Fin n) ℝ := shiftedRectDiagonal 1 (fun _ => 1)
  if forward then S else Sᵀ

private theorem oneSidedAxisShift_norm_le_one (n : ℕ) (forward : Bool) :
    ‖oneSidedAxisShift n forward‖ ≤ 1 := by
  let S : Matrix (Fin n) (Fin n) ℝ := shiftedRectDiagonal 1 (fun _ => 1)
  have hS : ‖S‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).1
    rw [one_pow, pow_two, ← l2_opNorm_conjTranspose_mul_self]
    dsimp only [S]
    rw [conjTranspose_shiftedRectDiagonal_mul_self, l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    split_ifs <;> norm_num
  cases forward
  · change ‖Sᵀ‖ ≤ 1
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    exact hS
  · exact hS

private theorem oneSidedAxisShift_secondDifference (n : ℕ) (forward : Bool) :
    (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - oneSidedAxisShift n forward -
      (oneSidedAxisShift n forward)ᵀ = symmTridiagonalToeplitz n (-1) 2 := by
  let S : Matrix (Fin n) (Fin n) ℝ := shiftedRectDiagonal 1 (fun _ => 1)
  have he : (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - S - Sᵀ =
      symmTridiagonalToeplitz n (-1) 2 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.transpose_apply, S, shiftedRectDiagonal_apply, symmTridiagonalToeplitz_apply',
      Fin.ext_iff]
    split_ifs <;> norm_num <;> omega
  cases forward
  · change (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - Sᵀ - Sᵀᵀ = _
    rw [transpose_transpose, ← he]
    abel
  · exact he

/-- A single forward or backward horizontal or vertical unit shift on the
free coefficient grid, allowing zero values on the boundary. -/
def squareQ1AxisShift (n : ℕ) (axis : Fin 2) (forward : Bool) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  if axis = 0 then oneSidedAxisShift n forward ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  else (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ oneSidedAxisShift n forward

private theorem squareQ1AxisShift_norm_le_one (n : ℕ) (axis : Fin 2) (forward : Bool) :
    ‖squareQ1AxisShift n axis forward‖ ≤ 1 := by
  have hS := oneSidedAxisShift_norm_le_one n forward
  have hI : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
  unfold squareQ1AxisShift
  split_ifs <;> rw [l2_opNorm_kronecker]
  · exact (mul_le_mul hS hI (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · exact (mul_le_mul hI hS (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem shiftDifference_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : ‖S‖ ≤ 1) (a : ι → ℝ) :
    ‖(WithLp.toLp 2 (S *ᵥ a - a) : EuclideanSpace ℝ ι)‖ ^ 2 ≤
      a ⬝ᵥ (((2 : ℝ) • (1 : Matrix ι ι ℝ) - S - Sᵀ) *ᵥ a) := by
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 a
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (S *ᵥ a)
  have hb : ‖v‖ ≤ ‖u‖ := calc
    ‖v‖ ≤ ‖S‖ * ‖u‖ := l2_opNorm_mulVec S u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg u)
    _ = _ := one_mul _
  have he : ‖u‖ ^ 2 = a ⬝ᵥ a := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_inner_eq_sum]
    simp only [u, dotProduct]
  have hdot : inner ℝ v u = a ⬝ᵥ (S *ᵥ a) := by
    rw [EuclideanSpace.real_inner_eq_sum, dotProduct]
    simp only [u, v, mul_comm]
  have hT : a ⬝ᵥ (Sᵀ *ᵥ a) = a ⬝ᵥ (S *ᵥ a) := dotProduct_transpose_mulVec S a a
  change ‖v - u‖ ^ 2 ≤ _
  rw [norm_sub_sq_real, sub_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul, hT, ← he, hdot]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hb 2]

private theorem squareQ1AxisShift_secondDifference_bound (n : ℕ) (axis : Fin 2) (forward : Bool) :
    ((3 : ℝ) • poissonSquareQ1Stencil n -
      ((2 : ℝ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) -
        squareQ1AxisShift n axis forward - (squareQ1AxisShift n axis forward)ᵀ)).PosSemidef := by
  let M := symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)
  let K := symmTridiagonalToeplitz n (-1 : ℝ) 2
  let Q := M - (1 / 12 : ℝ) • K
  let I₀ : Matrix (Fin n) (Fin n) ℝ := 1
  let S := oneSidedAxisShift n forward
  have hM : M.PosDef := posDef_symmTridiagonalToeplitz n (by norm_num)
  have hK : K.PosDef := posDef_symmTridiagonalToeplitz_neg_one_two n
  have hQ : Q.PosDef := squareAxisMass_sub_stiffness_posDef n
  have hm : (3 : ℝ) • M - I₀ = (2 : ℝ) • Q := by
    rw [show I₀ = M + (1 / 6 : ℝ) • K from squareAxisMass_with_stiffness n]
    dsimp only [Q]
    module
  have hstiff : (2 : ℝ) • I₀ - S - Sᵀ = K := oneSidedAxisShift_secondDifference n forward
  have h₀ :
      (2 : ℝ) • (I₀ ⊗ₖ I₀) - (S ⊗ₖ I₀) - (S ⊗ₖ I₀)ᵀ = K ⊗ₖ I₀ := by
    have ht : (S ⊗ₖ I₀)ᵀ = Sᵀ ⊗ₖ I₀ := by
      rw [← Matrix.kroneckerMap_transpose, show I₀ᵀ = I₀ from transpose_one]
    rw [ht, ← hstiff]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    ring
  have h₁ :
      (2 : ℝ) • (I₀ ⊗ₖ I₀) - (I₀ ⊗ₖ S) - (I₀ ⊗ₖ S)ᵀ = I₀ ⊗ₖ K := by
    have ht : (I₀ ⊗ₖ S)ᵀ = I₀ ⊗ₖ Sᵀ := by
      rw [← Matrix.kroneckerMap_transpose, show I₀ᵀ = I₀ from transpose_one]
    rw [ht, ← hstiff]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    ring
  by_cases ha : axis = 0
  · simp only [squareQ1AxisShift, ha, ite_true]
    change ((3 : ℝ) • (K ⊗ₖ M + M ⊗ₖ K) -
      ((2 : ℝ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) -
        (S ⊗ₖ I₀) - (S ⊗ₖ I₀)ᵀ)).PosSemidef
    rw [show (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) = I₀ ⊗ₖ I₀ from
      one_kronecker_one.symm, h₀]
    have he : (3 : ℝ) • (K ⊗ₖ M + M ⊗ₖ K) - K ⊗ₖ I₀ =
        (2 : ℝ) • (K ⊗ₖ Q) + (3 : ℝ) • (M ⊗ₖ K) := by
      have hsplit : (2 : ℝ) • (K ⊗ₖ Q) = (3 : ℝ) • (K ⊗ₖ M) - K ⊗ₖ I₀ := by
        ext i j
        have hentry := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i.2 j.2) hm
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
          at hentry ⊢
        linear_combination -(K i.1 j.1) * hentry
      rw [hsplit]
      module
    rw [he]
    exact ((hK.kronecker hQ).posSemidef.smul (by norm_num : (0 : ℝ) ≤ 2)).add
      ((hM.kronecker hK).posSemidef.smul (by norm_num : (0 : ℝ) ≤ 3))
  · simp only [squareQ1AxisShift, ha, ite_false]
    change ((3 : ℝ) • (K ⊗ₖ M + M ⊗ₖ K) -
      ((2 : ℝ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) -
        (I₀ ⊗ₖ S) - (I₀ ⊗ₖ S)ᵀ)).PosSemidef
    rw [show (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) = I₀ ⊗ₖ I₀ from
      one_kronecker_one.symm, h₁]
    have he : (3 : ℝ) • (K ⊗ₖ M + M ⊗ₖ K) - I₀ ⊗ₖ K =
        (3 : ℝ) • (K ⊗ₖ M) + (2 : ℝ) • (Q ⊗ₖ K) := by
      have hsplit : (2 : ℝ) • (Q ⊗ₖ K) = (3 : ℝ) • (M ⊗ₖ K) - I₀ ⊗ₖ K := by
        ext i j
        have hentry := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i.1 j.1) hm
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
          at hentry ⊢
        linear_combination -(K i.2 j.2) * hentry
      rw [hsplit]
      module
    rw [he]
    exact ((hK.kronecker hM).posSemidef.smul (by norm_num : (0 : ℝ) ≤ 3)).add
      ((hQ.kronecker hK).posSemidef.smul (by norm_num : (0 : ℝ) ≤ 2))

/-- The unscaled forward or backward difference is controlled by three times
the square-grid stiffness in squared coefficient norm. -/
theorem squareQ1AxisShift_difference_le (n : ℕ) (axis : Fin 2) (forward : Bool)
    (a : Fin n × Fin n → ℝ) :
    ‖(WithLp.toLp 2 (squareQ1AxisShift n axis forward *ᵥ a - a) :
      EuclideanSpace ℝ (Fin n × Fin n))‖ ^ 2 ≤
        3 * (a ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ a)) := by
  let S := squareQ1AxisShift n axis forward
  have hb := shiftDifference_quadratic S (squareQ1AxisShift_norm_le_one n axis forward) a
  have hs := (squareQ1AxisShift_secondDifference_bound n axis forward).dotProduct_mulVec_nonneg a
  change 0 ≤ star a ⬝ᵥ (((3 : ℝ) • poissonSquareQ1Stencil n -
    ((2 : ℝ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) - S - Sᵀ)) *ᵥ a) at hs
  simp only [star_trivial, sub_mulVec, dotProduct_sub,
    smul_mulVec, dotProduct_smul, smul_eq_mul] at hs hb
  linarith only [hb, hs]

end
end ElmanSilvesterWathen.Chapter02


namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Matrix SobolevMultiIndex
open scoped Matrix Kronecker Matrix.Norms.L2Operator

noncomputable section

private def axisOffsetShift (n : ℕ) (d : Fin 3) : Matrix (Fin n) (Fin n) ℝ :=
  if d = 1 then 1 else oneSidedAxisShift n (decide (d = 2))

private theorem axisOffsetShift_apply {n : ℕ} (d : Fin 3) (i j : Fin n) :
    axisOffsetShift n d i j = if (i : ℕ) + (d : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  fin_cases d
  · change oneSidedAxisShift n false i j = if (i : ℕ) + 0 = (j : ℕ) + 1 then 1 else 0
    simp [oneSidedAxisShift, shiftedRectDiagonal_apply]
  · change (1 : Matrix (Fin n) (Fin n) ℝ) i j =
      if (i : ℕ) + 1 = (j : ℕ) + 1 then 1 else 0
    simp [Matrix.one_apply, Fin.ext_iff]
  · change oneSidedAxisShift n true i j = if (i : ℕ) + 2 = (j : ℕ) + 1 then 1 else 0
    simp only [oneSidedAxisShift, ite_true, shiftedRectDiagonal_apply]
    split_ifs <;> first | rfl | omega

/-- The matrix for a displacement by at most one mesh interval on each
axis. A sample outside the free grid is zero. -/
def squareQ1OffsetShift (n : ℕ) (x y : Fin 3) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  axisOffsetShift n x ⊗ₖ axisOffsetShift n y

/-- The displaced trial entry is a single free node exactly when both
integer offset conditions are satisfied. -/
theorem squareQ1OffsetShift_apply {n : ℕ} (x y : Fin 3) (i j : Fin n × Fin n) :
    squareQ1OffsetShift n x y i j =
      if (i.1 : ℕ) + (x : ℕ) = (j.1 : ℕ) + 1 ∧
        (i.2 : ℕ) + (y : ℕ) = (j.2 : ℕ) + 1 then 1 else 0 := by
  simp only [squareQ1OffsetShift, Matrix.kroneckerMap_apply, axisOffsetShift_apply]
  by_cases hx : (i.1 : ℕ) + (x : ℕ) = (j.1 : ℕ) + 1 <;>
    by_cases hy : (i.2 : ℕ) + (y : ℕ) = (j.2 : ℕ) + 1 <;> simp [hx, hy]

private def offsetOnAxis (n : ℕ) (a : Fin 2) (d : Fin 3) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  if d = 1 then 1 else squareQ1AxisShift n a (decide (d = 2))

private theorem matrix_l2_opNorm_one_le (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp

private theorem offsetOnAxis_norm_le (n : ℕ) (a : Fin 2) (d : Fin 3) :
    ‖offsetOnAxis n a d‖ ≤ 1 := by
  unfold offsetOnAxis
  split_ifs
  · exact matrix_l2_opNorm_one_le _
  · exact squareQ1AxisShift_norm_le_one _ _ _

private theorem offsetOnAxis_difference_le (n : ℕ) (a : Fin 2) (d : Fin 3)
    (v : Fin n × Fin n → ℝ) :
    ‖(WithLp.toLp 2 (offsetOnAxis n a d *ᵥ v - v) : EuclideanSpace ℝ (Fin n × Fin n))‖ ≤
      Real.sqrt (3 * (v ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ v))) := by
  by_cases h : d = 1
  · simp [offsetOnAxis, h, Real.sqrt_nonneg]
  · simp only [offsetOnAxis, h, ite_false]
    have hn := squareQ1AxisShift_difference_le n a (decide (d = 2)) v
    have hpos : 0 ≤ 3 * (v ⬝ᵥ poissonSquareQ1Stencil n *ᵥ v) := (sq_nonneg _).trans hn
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
      (by rwa [Real.sq_sqrt hpos])

private theorem offsetOnAxis_zero (n : ℕ) (d : Fin 3) :
    offsetOnAxis n 0 d = axisOffsetShift n d ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  by_cases h : d = 1 <;>
    simp [offsetOnAxis, axisOffsetShift, squareQ1AxisShift, h]

private theorem offsetOnAxis_one (n : ℕ) (d : Fin 3) :
    offsetOnAxis n 1 d = (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ axisOffsetShift n d := by
  by_cases h : d = 1 <;>
    simp [offsetOnAxis, axisOffsetShift, squareQ1AxisShift, h]

/-- Both coordinate differences of a shifted sample are bounded by the
same discrete energy. This includes the diagonal shifts in (7.31). -/
theorem squareQ1OffsetShift_difference_le (n : ℕ) (x y : Fin 3) (v : Fin n × Fin n → ℝ) :
    ‖(WithLp.toLp 2 (squareQ1OffsetShift n x y *ᵥ v - v) :
      EuclideanSpace ℝ (Fin n × Fin n))‖ ≤
      2 * Real.sqrt (3 * (v ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ v))) := by
  let A := offsetOnAxis n 0 x
  let B := offsetOnAxis n 1 y
  have he : squareQ1OffsetShift n x y = A * B := by
    dsimp only [A, B]
    rw [offsetOnAxis_zero, offsetOnAxis_one, ← mul_kronecker_mul, mul_one, one_mul]
    rfl
  let u := WithLp.toLp 2 (B *ᵥ v - v)
  have hsplit : (WithLp.toLp 2 (squareQ1OffsetShift n x y *ᵥ v - v) :
      EuclideanSpace ℝ (Fin n × Fin n)) =
      WithLp.toLp 2 (A *ᵥ u.ofLp) + WithLp.toLp 2 (A *ᵥ v - v) := by
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_add, u, mulVec_sub, he, ← mulVec_mulVec]
    abel
  rw [hsplit]
  calc
    _ ≤ ‖(WithLp.toLp 2 (A *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin n × Fin n))‖ +
        ‖(WithLp.toLp 2 (A *ᵥ v - v) : EuclideanSpace ℝ (Fin n × Fin n))‖ :=
      norm_add_le _ _
    _ ≤ ‖u‖ + ‖(WithLp.toLp 2 (A *ᵥ v - v) : EuclideanSpace ℝ (Fin n × Fin n))‖ := by
      refine add_le_add ((l2_opNorm_mulVec A u).trans ?_) le_rfl
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (offsetOnAxis_norm_le n 0 x) (norm_nonneg u)
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add (offsetOnAxis_difference_le n 1 y v) (offsetOnAxis_difference_le n 0 x v)


attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

/-- **Equation (7.36)** of [elman2014finite]. The unscaled physical-grid
forward and backward differences are bounded by the reconstructed gradient. -/
theorem PoissonUniformSquareMesh.squareAxisDifference_norm_le {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) (axis : Fin 2) (forward : Bool)
    (a : Fin n × Fin n → ℝ) :
    let φ := poissonFreeNodalBasis (poissonQ1MassBasis M.mesh) M.interiorEmbedding
    let u := ∑ i, a i • (φ i : SobolevEuclidean 2 1 2 (poissonUniformSquareDomain n h))
    ‖(WithLp.toLp 2 (squareQ1AxisShift n axis forward *ᵥ a - a) :
      EuclideanSpace ℝ (Fin n × Fin n))‖ ≤ Real.sqrt 3 * gradNorm u := by
  intro φ u
  have hstiff : poissonStiffness φ = poissonSquareQ1Stencil n :=
    M.poissonSquarePhysicalStiffness_eq
  have he : a ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ a) = gradNorm u ^ 2 := by
    rw [← hstiff]
    exact poissonStiffness_quadratic φ a
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (gradNorm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), ← he]
  exact squareQ1AxisShift_difference_le n axis forward a

end
end ElmanSilvesterWathen.Chapter02
