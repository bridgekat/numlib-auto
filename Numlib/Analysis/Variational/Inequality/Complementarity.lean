/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Numlib.Analysis.Convex.Duality.Polar
import Numlib.Analysis.Variational.Inequality.Standard

/-!
# Conic complementarity

For a cone $K$ in a real inner product space, conic complementarity asks for a feasible point
$x \in K$ with $F(x) \in K^*$ that is orthogonal to $F(x)$. It is equivalent to the standard
variational inequality on $K$. On the nonnegative orthant it is equivalent to scalar
complementarity in every coordinate. A product with a free factor gives mixed complementarity.
-/

open Set
open scoped Pointwise

namespace Complementarity

section Cone

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {K : Set V} {F : V → V} {x : V}

/-- The feasible set of the complementarity problem consists of the points of $K$ whose images
under $F$ lie in the dual cone of $K$. -/
noncomputable def feasibleSet (K : Set V) (F : V → V) : Set V :=
  K ∩ F ⁻¹' (PointedCone.dual (innerₗ V) K : Set V)

/-- Feasibility requires a point in the cone whose image belongs to its dual. -/
@[simp]
theorem mem_feasibleSet_iff :
    x ∈ feasibleSet K F ↔ x ∈ K ∧ F x ∈ PointedCone.dual (innerₗ V) K :=
  Iff.rfl

/-- A point solves conic complementarity when it is feasible and orthogonal to its image. -/
def IsSolution (K : Set V) (F : V → V) (x : V) : Prop :=
  x ∈ feasibleSet K F ∧ inner ℝ x (F x) = 0

/-- Conic complementarity consists of primal feasibility, dual feasibility and orthogonality. -/
theorem isSolution_iff :
    IsSolution K F x ↔ x ∈ K ∧ F x ∈ PointedCone.dual (innerₗ V) K ∧ inner ℝ x (F x) = 0 := by
  rw [IsSolution, mem_feasibleSet_iff, and_assoc]

/-- On a cone containing zero, the standard variational inequality is equivalent to
conic complementarity. -/
theorem isVariationalInequalitySolution_iff (hK : ConvexAnalysis.IsCone K) (h₀ : 0 ∈ K) :
    IsVariationalInequalitySolution F 0 0 K x ↔ IsSolution K F x := by
  rw [isVariationalInequalitySolution_zero_zero_iff, isSolution_iff]
  constructor
  · rintro ⟨hx, h⟩
    have hneg := h 0 h₀
    rw [zero_sub, inner_neg_right, neg_nonneg] at hneg
    have hpos := h ((2 : ℝ) • x) (hK.smul_mem (by norm_num) hx)
    rw [two_smul, add_sub_cancel_right] at hpos
    have hzero := le_antisymm hneg hpos
    refine ⟨hx, PointedCone.mem_dual.mpr (fun {y} hy => ?_), ?_⟩
    · simpa only [innerₗ_apply_apply, real_inner_comm y (F x)] using
        (show 0 ≤ inner ℝ (F x) y by
          simpa only [inner_sub_right, hzero, sub_zero] using h y hy)
    · rwa [real_inner_comm]
  · rintro ⟨hx, hd, ho⟩
    refine ⟨hx, fun y hy => ?_⟩
    have h := PointedCone.mem_dual.mp hd hy
    rw [innerₗ_apply_apply, real_inner_comm (F x) y] at h
    simpa only [inner_sub_right, real_inner_comm x (F x), ho, sub_zero] using h

end Cone

section Orthant

variable {ι : Type*} [Fintype ι]

/-- The nonnegative orthant is the set of Euclidean vectors with all coordinates nonnegative. -/
def nonnegOrthant (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, 0 ≤ x i}

/-- Membership in the nonnegative orthant is coordinatewise nonnegativity. -/
@[simp]
theorem mem_nonnegOrthant_iff {x : EuclideanSpace ℝ ι} :
    x ∈ nonnegOrthant ι ↔ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- The Euclidean dual cone of the nonnegative orthant is the nonnegative orthant. -/
theorem dual_nonnegOrthant :
    (PointedCone.dual (innerₗ (EuclideanSpace ℝ ι)) (nonnegOrthant ι) : Set _) =
      nonnegOrthant ι := by
  calc
    _ = -ConvexAnalysis.polarCone (innerₗ (EuclideanSpace ℝ ι)) (nonnegOrthant ι) := by
      rw [ConvexAnalysis.polarCone_eq_neg_dual, neg_neg]
    _ = nonnegOrthant ι := by
      change -ConvexAnalysis.polarCone (innerₗ (EuclideanSpace ℝ ι))
        {x : EuclideanSpace ℝ ι | ∀ i, 0 ≤ x i} = _
      rw [ConvexAnalysis.polarCone_nonnegOrthant]
      ext x
      simp only [Set.mem_neg, Set.mem_ofPred_eq, PiLp.neg_apply, neg_nonpos, mem_nonnegOrthant_iff]

/-- Orthogonality of two nonnegative Euclidean vectors is equivalent to vanishing of every
coordinate product. -/
theorem inner_eq_zero_iff_forall_mul_eq_zero_of_nonneg {x y : EuclideanSpace ℝ ι}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    inner ℝ x y = 0 ↔ ∀ i, x i * y i = 0 := by
  have hinner : inner ℝ x y = ∑ i, x i * y i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    exact Finset.sum_congr rfl (fun i _ => mul_comm (y i) (x i))
  rw [hinner]
  simpa only [funext_iff, Pi.zero_apply] using
    Fintype.sum_eq_zero_iff_of_nonneg (f := fun i => x i * y i)
    (fun i => mul_nonneg (hx i) (hy i))

variable {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}

/-- Nonlinear complementarity is conic complementarity on the nonnegative orthant. -/
def IsNonlinearSolution (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : Prop :=
  IsSolution (nonnegOrthant ι) F x

/-- A solution of nonlinear complementarity has nonnegative primal and dual vectors and
a zero product in each coordinate pair, and these conditions suffice. -/
theorem isNonlinearSolution_iff :
    IsNonlinearSolution F x ↔ ∀ i, 0 ≤ x i ∧ 0 ≤ F x i ∧ x i * F x i = 0 := by
  change IsSolution (nonnegOrthant ι) F x ↔ _
  rw [isSolution_iff]
  change (x ∈ nonnegOrthant ι ∧
    F x ∈ (PointedCone.dual (innerₗ (EuclideanSpace ℝ ι)) (nonnegOrthant ι) : Set _) ∧
    inner ℝ x (F x) = 0) ↔ _
  rw [dual_nonnegOrthant]
  simp only [mem_nonnegOrthant_iff]
  constructor
  · rintro ⟨hx, hf, ho⟩ i
    exact ⟨hx i, hf i, (inner_eq_zero_iff_forall_mul_eq_zero_of_nonneg hx hf).1 ho i⟩
  · intro h
    refine ⟨fun i => (h i).1, fun i => (h i).2.1, ?_⟩
    exact (inner_eq_zero_iff_forall_mul_eq_zero_of_nonneg
      (fun i => (h i).1) (fun i => (h i).2.1)).2 fun i => (h i).2.2

end Orthant

section Mixed

variable {E ι : Type*} [Fintype ι]

/-- In mixed complementarity, the free block satisfies $G(u,v)=0$ and the remaining block
satisfies nonlinear complementarity for $H(u,\cdot)$. -/
def IsMixedSolution [Zero E] (G : E × EuclideanSpace ℝ ι → E)
    (H : E × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : E × EuclideanSpace ℝ ι) : Prop :=
  G x = 0 ∧ IsNonlinearSolution (fun v => H (x.1, v)) x.2

/-- Mixed complementarity consists of the free equation and the coordinatewise conditions in
the constrained block. -/
theorem isMixedSolution_iff [Zero E] {G : E × EuclideanSpace ℝ ι → E}
    {H : E × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : E × EuclideanSpace ℝ ι} :
    IsMixedSolution G H x ↔ G x = 0 ∧ ∀ i, 0 ≤ x.2 i ∧ 0 ≤ H x i ∧ x.2 i * H x i = 0 := by
  rw [IsMixedSolution, isNonlinearSolution_iff]

/-- Mixed complementarity is conic complementarity on the product of a free real inner
product space with the nonnegative orthant. -/
theorem isMixedSolution_iff_isSolution [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E × EuclideanSpace ℝ ι → E) (H : E × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : E × EuclideanSpace ℝ ι) :
    IsMixedSolution G H x ↔
      IsSolution (WithLp.ofLp ⁻¹' (univ ×ˢ nonnegOrthant ι))
        (fun y => WithLp.toLp 2 (G (WithLp.ofLp y), H (WithLp.ofLp y))) (WithLp.toLp 2 x) := by
  rw [IsMixedSolution, IsNonlinearSolution, isSolution_iff, isSolution_iff]
  have hdual :
      WithLp.toLp 2 (G x, H x) ∈
          PointedCone.dual (innerₗ (WithLp 2 (E × EuclideanSpace ℝ ι)))
            (WithLp.ofLp ⁻¹' (univ ×ˢ nonnegOrthant ι)) ↔
        G x = 0 ∧ H x ∈ PointedCone.dual (innerₗ (EuclideanSpace ℝ ι)) (nonnegOrthant ι) := by
    simp only [PointedCone.mem_dual, innerₗ_apply_apply, WithLp.prod_inner_apply]
    constructor
    · intro h
      have ht := h (x := WithLp.toLp 2 (-G x, 0))
        ⟨mem_univ _, fun i => by simp⟩
      change 0 ≤ inner ℝ (-G x) (G x) + inner ℝ (0 : EuclideanSpace ℝ ι) (H x) at ht
      rw [inner_neg_left, inner_zero_left, add_zero, neg_nonneg] at ht
      refine ⟨inner_self_eq_zero.mp (le_antisymm ht real_inner_self_nonneg), fun y hy => ?_⟩
      have h' := h (x := WithLp.toLp 2 (0, y)) ⟨mem_univ _, hy⟩
      change 0 ≤ inner ℝ (0 : E) (G x) + inner ℝ y (H x) at h'
      simpa only [inner_zero_left, zero_add] using h'
    · rintro ⟨hg, hh⟩ y hy
      simpa only [hg, inner_zero_right, zero_add] using hh hy.2
  simp only [WithLp.prod_inner_apply, mem_preimage, mem_prod, mem_univ,
    true_and, hdual]
  constructor
  · rintro ⟨hg, hx, hh, hinner⟩
    exact ⟨hx, ⟨hg, hh⟩, by simpa only [hg, inner_zero_right, zero_add] using hinner⟩
  · rintro ⟨hx, ⟨hg, hh⟩, hinner⟩
    exact ⟨hg, hx, hh, by simpa only [hg, inner_zero_right, zero_add] using hinner⟩

end Mixed

end Complementarity
