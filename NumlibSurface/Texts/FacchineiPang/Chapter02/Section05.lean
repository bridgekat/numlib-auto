/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.AffineKernel
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# The affine VI and copositivity

Section 2.5 of [facchinei2003finite] introduces copositivity and its variants,
the affine VI range, domain and kernel, and the $R_0$ property.
-/

open Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- **Definition 2.5.1(a)** of [facchinei2003finite]. The matrix is copositive on
$C$ when $x^\mathsf{T}Mx\ge 0$ for every $x\in C$. -/
abbrev definition_2_5_1_a (C : Set E) (M : Mat) : Prop :=
  M.toEuclideanLin.IsCopositiveOn C

/-- **Definition 2.5.1(b)** of [facchinei2003finite]. The matrix is copositive star
on $C$ when it is copositive and $-M^\mathsf{T}x\in C^*$ for all homogeneous
complementarity solutions $x$. -/
abbrev definition_2_5_1_b (C : Set E) (M : Mat) : Prop :=
  M.toEuclideanLin.IsCopositiveStarOn C

/-- **Definition 2.5.1(c)** of [facchinei2003finite]. The matrix is copositive plus
on $C$ when it is copositive and $(M+M^\mathsf{T})x=0$ whenever
$x\in C$ and $x^\mathsf{T}Mx=0$. -/
abbrev definition_2_5_1_c (C : Set E) (M : Mat) : Prop :=
  M.toEuclideanLin.IsCopositivePlusOn C

/-- **Definition 2.5.1(d)** of [facchinei2003finite]. The matrix is strictly copositive on
$C$ when $x^\mathsf{T}Mx>0$ for every nonzero $x\in C$. -/
abbrev definition_2_5_1_d (C : Set E) (M : Mat) : Prop :=
  M.toEuclideanLin.IsStrictlyCopositiveOn C

/-- The range $\mathcal R(K,M)$ from §2.5 of [facchinei2003finite]. -/
noncomputable abbrev viRange (K : Set E) (M : Mat) : Set E := AffineVI.range K M.toEuclideanLin

/-- The domain $\mathcal D(K,M)$ from §2.5 of [facchinei2003finite]. -/
noncomputable abbrev viDomain (K : Set E) (M : Mat) : Set E :=
  AffineVI.domain K M.toEuclideanLin

/-- The kernel $\mathcal K(K,M)$ from §2.5 of [facchinei2003finite]. -/
noncomputable abbrev viKernel (K : Set E) (M : Mat) : Set E := AffineVI.kernel K M.toEuclideanLin

/-- Equation (2.5.1) of [facchinei2003finite]. The negative image of the feasible set
is contained in the range. -/
theorem equation_2_5_1 (K : Set E) (M : Mat) :
    (fun x => -M.toEuclideanLin x) '' K ⊆ viRange K M :=
  AffineVI.neg_image_subset_range

/-- **Lemma 2.5.2** of [facchinei2003finite]. The homogeneous complementarity kernel
contains the points in $K$ whose image under $-M^\mathsf{T}$ lies in $K^*$, equivalently
the points of $K\cap(-MK)^*$. Equality holds precisely for copositive-star matrices.
For a closed convex cone, the homogeneous complementarity kernel equals the VI kernel.
The CP formulation applies to nonclosed convex cones as well. -/
theorem lemma_2_5_2 (K : PointedCone ℝ E) (M : Mat) (hM : definition_2_5_1_a K M) :
    {x ∈ (K : Set E) | -M.transpose.toEuclideanLin x ∈ PointedCone.dual (innerₗ E) (K : Set E)} ⊆
      {x | definition_1_1_2 (K : Set E) M.toEuclideanLin x} ∧
    {x ∈ (K : Set E) | -M.transpose.toEuclideanLin x ∈ PointedCone.dual (innerₗ E) (K : Set E)} =
      (K : Set E) ∩
        (PointedCone.dual (innerₗ E) ((fun y => -M.toEuclideanLin y) '' (K : Set E)) : Set E) ∧
    ({x | definition_1_1_2 (K : Set E) M.toEuclideanLin x} =
      {x ∈ (K : Set E) | -M.transpose.toEuclideanLin x ∈ PointedCone.dual (innerₗ E) (K : Set E)} ↔
      definition_2_5_1_b (K : Set E) M) := by
  rw [M.toEuclideanLin_transpose_eq_adjoint]
  exact AffineVI.cpKernel_characterization_of_isCopositiveOn K hM

/-- The $R_0$ property of a pair $(K,M)$ in §2.5 of [facchinei2003finite]. -/
abbrev isRZeroPair (K : Set E) (M : Mat) : Prop := AffineVI.IsRZero K M.toEuclideanLin

/-- **Proposition 2.5.7** of [facchinei2003finite]. A symmetric copositive matrix on a closed
convex cone gives an $R_0$ pair exactly when it is strictly copositive. Closedness makes
the VI kernel agree with the homogeneous complementarity kernel, as used in the source.
The homogeneous complementarity characterization holds for every convex cone. -/
theorem proposition_2_5_7 (K : PointedCone ℝ E) (hcl : IsClosed (K : Set E)) (M : Mat)
    (hS : M.IsSymm) (hM : definition_2_5_1_a K M) :
    isRZeroPair (K : Set E) M ↔ definition_2_5_1_d (K : Set E) M := by
  change AffineVI.kernel (K : Set E) M.toEuclideanLin = {0} ↔ _
  rw [AffineVI.kernel_eq_cpKernel K hcl]
  exact AffineVI.cpKernel_eq_singleton_iff_of_isSymmetric K hS.isSymmetric_toEuclideanLin hM

/-- **Remark 2.5.8** of [facchinei2003finite]. The displayed nonsymmetric matrix
is copositive and has trivial homogeneous kernel on the nonnegative orthant.
Its quadratic form vanishes at the second unit vector. -/
theorem remark_2_5_8 :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, 0]
    let K := Complementarity.nonnegOrthant (Fin 2)
    definition_2_5_1_a K M ∧ ¬ definition_2_5_1_d K M ∧ isRZeroPair K M := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, 0]
  let K := Complementarity.nonnegOrthant (Fin 2)
  change definition_2_5_1_a K M ∧ ¬ definition_2_5_1_d K M ∧ isRZeroPair K M
  have hM₀ (x : E₂) : M.toEuclideanLin x 0 = x 0 - x 1 := by
    simp [M, Matrix.toEuclideanLin_apply, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  have hM₁ (x : E₂) : M.toEuclideanLin x 1 = x 0 := by
    simp [M, Matrix.toEuclideanLin_apply, dotProduct, Fin.sum_univ_two]
  have hform (x : E₂) : inner ℝ (M.toEuclideanLin x) x = (x 0) ^ 2 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      starRingEnd_apply, star_trivial]
    rw [hM₀, hM₁]
    ring
  refine ⟨fun x _ => by rw [hform]; positivity, ?_, ?_⟩
  · intro h
    let e : E₂ := WithLp.toLp 2 ![0, 1]
    have he : e ∈ K := Complementarity.mem_nonnegOrthant_iff.mpr (by
      intro i
      fin_cases i <;> norm_num [e])
    have hne : e ≠ 0 := by
      intro hzero
      have hcoord := congrArg (fun x : E₂ => x 1) hzero
      norm_num [e] at hcoord
    have hpos := h e he hne
    rw [hform] at hpos
    norm_num [e] at hpos
  · let C : PointedCone ℝ E₂ :=
      { carrier := K
        zero_mem' := fun i => by simp
        add_mem' := by
          intro a b ha hb i
          change 0 ≤ (a + b) i
          rw [PiLp.add_apply]
          exact add_nonneg (ha i) (hb i)
        smul_mem' := fun c x hx i => by
          change 0 ≤ ((c : ℝ) • x) i
          rw [PiLp.smul_apply, smul_eq_mul]
          exact mul_nonneg c.2 (hx i) }
    have hc : IsClosed (C : Set E₂) := by
      have heq : (C : Set E₂) = ⋂ i : Fin 2, {x : E₂ | 0 ≤ x i} := by
        ext x
        change (∀ i, 0 ≤ x i) ↔ _
        simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
    change AffineVI.kernel (C : Set E₂) M.toEuclideanLin = {0}
    rw [AffineVI.kernel_eq_cpKernel C hc]
    refine subset_antisymm (fun x hx => mem_singleton_iff.mpr ?_) ?_
    · have hs : Complementarity.IsNonlinearSolution M.toEuclideanLin x := hx
      have hi := Complementarity.isNonlinearSolution_iff.mp hs
      have hp := (hi 0).2.1
      have hp₀ := (hi 0).2.2
      have hp₁ := (hi 1).2.2
      rw [hM₀] at hp hp₀
      rw [hM₁] at hp₁
      have hx₀ : x 0 = 0 := by nlinarith only [hp₀, hp₁, sq_nonneg (x 0)]
      have hx₁ : x 1 = 0 := by linarith only [hp, hx₀, (hi 1).1]
      ext i
      fin_cases i <;> simp [hx₀, hx₁]
    · rw [singleton_subset_iff]
      exact Complementarity.isNonlinearSolution_iff.mpr (by simp)

end FacchineiPang.Chapter02
