/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Recession.Cone
import Numlib.Analysis.InnerProductSpace.Copositive
import Numlib.Analysis.Variational.Inequality.Complementarity

/-!
# Affine variational inequality kernels

For a fixed feasible set and a fixed linear map, the range and domain describe
constant shifts associated with solvability and feasibility. The kernel is the
homogeneous problem on feasible ray directions. A closed convex cone has its
own points as ray directions, so its VI kernel is its homogeneous CP kernel.
-/

open Set ConvexAnalysis
open scoped Pointwise

namespace AffineVI

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {K : Set V} {A : V →ₗ[ℝ] V} {q : V}

/-- The shifts for which the corresponding affine variational inequality has a solution. -/
def range (K : Set V) (A : V →ₗ[ℝ] V) : Set V :=
  {q | ∃ x, IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x}

/-- A direction belongs to this set if some entire ray in that direction lies in the set.
The base point may depend on the direction. This agrees with the universal recession cone
for nonempty closed convex sets. -/
def rayDirections (K : Set V) : Set V :=
  {d | ∃ x, ∀ t : ℝ, 0 ≤ t → x + t • d ∈ K}

/-- The affine VI domain is the dual cone of the feasible ray directions minus the linear
image of the feasible set. -/
noncomputable def domain (K : Set V) (A : V →ₗ[ℝ] V) : Set V :=
  (PointedCone.dual (innerₗ V) (rayDirections K) : Set V) - (A '' K)

/-- The affine VI kernel solves the homogeneous VI on the feasible ray directions. -/
def kernel (K : Set V) (A : V →ₗ[ℝ] V) : Set V :=
  {d | IsVariationalInequalitySolution A 0 0 (rayDirections K) d}

/-- The homogeneous conic complementarity kernel on a cone. -/
def cpKernel (K : Set V) (A : V →ₗ[ℝ] V) : Set V :=
  {d | Complementarity.IsSolution K A d}

/-- A pair is an $R_0$ pair if the only member of its VI kernel is zero. -/
def IsRZero (K : Set V) (A : V →ₗ[ℝ] V) : Prop := kernel K A = {0}

/-- On a nonempty closed convex set, existence of a ray and the universal recession
condition give the same directions. -/
theorem rayDirections_eq_recessionCone (hK : Convex ℝ K) (hcl : IsClosed K) (hne : K.Nonempty) :
    rayDirections K = recessionCone K := by
  refine subset_antisymm (fun d hd => mem_recessionCone_of_exists_ray hK hcl hd) ?_
  obtain ⟨x, hx⟩ := hne
  exact fun d hd => ⟨x, fun t ht => hd x hx t ht⟩

/-- A closed convex cone has its own points as ray directions. -/
theorem rayDirections_coe_pointedCone (K : PointedCone ℝ V) (hcl : IsClosed (K : Set V)) :
    rayDirections (K : Set V) = K := by
  have hconv : Convex ℝ (K : Set V) := (K : ConvexCone ℝ V).convex
  rw [rayDirections_eq_recessionCone hconv hcl ⟨0, K.zero_mem⟩,
    recessionCone_coe_pointedCone]

/-- The kernel of the affine VI on a closed convex cone is the homogeneous CP kernel. -/
theorem kernel_eq_cpKernel (K : PointedCone ℝ V) (hcl : IsClosed (K : Set V)) :
    kernel (K : Set V) A = cpKernel (K : Set V) A := by
  ext x
  simp only [kernel, cpKernel, mem_ofPred_eq, rayDirections_coe_pointedCone K hcl]
  exact Complementarity.isVariationalInequalitySolution_iff (isCone_coe_pointedCone K) K.zero_mem

/-- A shift that cancels the field at a feasible point has that point as a solution. -/
theorem neg_image_subset_range : (fun x => -A x) '' K ⊆ range K A := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hx, fun y _ => by simp⟩⟩

/-- On a closed convex cone, the domain consists of exactly those shifts for which
the affine complementarity problem has a feasible point. -/
theorem mem_domain_iff_feasibleSet_nonempty (K : PointedCone ℝ V) (hcl : IsClosed (K : Set V)) :
    q ∈ domain (K : Set V) A ↔
      (Complementarity.feasibleSet (K : Set V) (fun y => q + A y)).Nonempty := by
  rw [domain, rayDirections_coe_pointedCone K hcl]
  constructor
  · rintro ⟨v, hv, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, Complementarity.mem_feasibleSet_iff.mpr ⟨hx, ?_⟩⟩
    change v ∈ PointedCone.dual (innerₗ V) (K : Set V) at hv
    simpa only [sub_add_cancel] using hv
  · rintro ⟨x, hx⟩
    obtain ⟨hxK, hdual⟩ := Complementarity.mem_feasibleSet_iff.mp hx
    exact ⟨q + A x, hdual, A x, ⟨x, hxK, rfl⟩, add_sub_cancel_right _ _⟩

variable [FiniteDimensional ℝ V]

/-- For a copositive map, the complementarity kernel contains the points in the cone
whose negative adjoint image belongs to the dual. This test set equals the intersection
with the dual of the image under the negative map. The kernel equals the test set
if and only if the map is copositive star. -/
theorem cpKernel_characterization_of_isCopositiveOn (K : PointedCone ℝ V)
    (hA : A.IsCopositiveOn (K : Set V)) :
    {x ∈ (K : Set V) | -A.adjoint x ∈ PointedCone.dual (innerₗ V) (K : Set V)} ⊆
      cpKernel (K : Set V) A ∧
    {x ∈ (K : Set V) | -A.adjoint x ∈ PointedCone.dual (innerₗ V) (K : Set V)} =
      (K : Set V) ∩ (PointedCone.dual (innerₗ V) ((fun y => -A y) '' (K : Set V)) : Set V) ∧
    (cpKernel (K : Set V) A =
      {x ∈ (K : Set V) | -A.adjoint x ∈ PointedCone.dual (innerₗ V) (K : Set V)} ↔
      A.IsCopositiveStarOn (K : Set V)) := by
  have hincl : {x ∈ (K : Set V) | -A.adjoint x ∈ PointedCone.dual (innerₗ V) (K : Set V)} ⊆
        cpKernel (K : Set V) A := by
    rintro x ⟨hx, hn⟩
    have hquad := PointedCone.mem_dual.mp hn hx
    rw [innerₗ_apply_apply, inner_neg_right, A.adjoint_inner_right, neg_nonneg] at hquad
    have hz := le_antisymm hquad (hA x hx)
    have hd := hA.add_adjoint_mem_dual_of_inner_eq_zero K hx hz
    have hd' := (PointedCone.dual (innerₗ V) (K : Set V)).add_mem hn hd
    rw [LinearMap.add_apply, ← add_assoc, neg_add_cancel_comm] at hd'
    exact Complementarity.isSolution_iff.mpr ⟨hx, hd', (real_inner_comm (A x) x).trans hz⟩
  refine ⟨hincl, ?_, ?_⟩
  · ext x
    change (x ∈ (K : Set V) ∧ -A.adjoint x ∈ PointedCone.dual (innerₗ V) (K : Set V)) ↔
      x ∈ (K : Set V) ∧
        x ∈ PointedCone.dual (innerₗ V) ((fun y => -A y) '' (K : Set V))
    simp only [PointedCone.mem_dual, innerₗ_apply_apply, forall_mem_image, inner_neg_right,
      inner_neg_left, A.adjoint_inner_right]
  · constructor
    · intro h
      refine ⟨hA, fun x hx hd hz => ?_⟩
      have hcp : x ∈ cpKernel (K : Set V) A :=
        Complementarity.isSolution_iff.mpr ⟨hx, hd, (real_inner_comm (A x) x).trans hz⟩
      rw [h] at hcp
      exact hcp.2
    · intro h
      refine subset_antisymm (fun x hx => ?_) hincl
      obtain ⟨hK, hd, hz⟩ := Complementarity.isSolution_iff.mp hx
      exact ⟨hK, h.2 x hK hd ((real_inner_comm x (A x)).trans hz)⟩

/-- For a symmetric copositive linear map on a convex cone, the homogeneous
complementarity kernel is trivial exactly when the map is strictly copositive. -/
theorem cpKernel_eq_singleton_iff_of_isSymmetric (K : PointedCone ℝ V)
    (hS : A.IsSymmetric) (hA : A.IsCopositiveOn (K : Set V)) :
    cpKernel (K : Set V) A = {0} ↔ A.IsStrictlyCopositiveOn (K : Set V) := by
  constructor
  · intro h x hx hn
    by_contra! hnot
    have hz := le_antisymm hnot (hA x hx)
    have hd := hA.add_adjoint_mem_dual_of_inner_eq_zero K hx hz
    have hadj : A.adjoint = A := (LinearMap.isSymmetric_iff_isSelfAdjoint A).mp hS
    rw [hadj, LinearMap.add_apply, ← two_smul ℝ] at hd
    have hdx : A x ∈ PointedCone.dual (innerₗ V) (K : Set V) := by
      have hd' := (PointedCone.dual (innerₗ V) (K : Set V)).smul_mem
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) hd
      simpa only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] using hd'
    have hcp : x ∈ cpKernel (K : Set V) A :=
      Complementarity.isSolution_iff.mpr ⟨hx, hdx, (real_inner_comm (A x) x).trans hz⟩
    exact hn (mem_singleton_iff.mp (show x ∈ ({0} : Set V) from h ▸ hcp))
  · intro h
    refine subset_antisymm (fun x hx => mem_singleton_iff.mpr ?_) ?_
    · obtain ⟨hxK, _, hz⟩ := Complementarity.isSolution_iff.mp hx
      rw [real_inner_comm] at hz
      by_contra hn
      exact (h x hxK hn).ne' hz
    · rw [singleton_subset_iff]
      exact Complementarity.isSolution_iff.mpr ⟨K.zero_mem, by simp, by simp⟩

end AffineVI
