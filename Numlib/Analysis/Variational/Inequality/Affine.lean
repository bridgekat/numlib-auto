/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.Calculus
import Numlib.Analysis.InnerProductSpace.Coercive
import Numlib.Analysis.Variational.Inequality.Complementarity
import Numlib.Analysis.Variational.Inequality.Monotonicity

/-!
# Monotone affine variational inequalities

The symmetric part and the quadratic form of the linear operator are constant on
the solution set. Fixing these values reduces the variational inequality to a
system of linear equations and inequalities.
-/

open Set ConvexAnalysis
open scoped Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {K : Set V} {A : V →ₗ[ℝ] V} {q x u : V}

/-- An affine field whose linear part has a nonnegative quadratic form is monotone. -/
theorem isMonotoneOperatorOn_add_linearMap
    (hA : ∀ z, 0 ≤ inner ℝ (A z) z) :
    IsMonotoneOperatorOn (fun z => q + A z) K := by
  rw [isMonotoneOperatorOn_iff]
  intro x _ y _
  rw [add_sub_add_left_eq_sub, ← map_sub]
  exact hA (x - y)

variable [FiniteDimensional ℝ V]

/-- The quadratic form of the sum with the adjoint is twice the original form. -/
private theorem inner_add_adjoint_apply (A : V →ₗ[ℝ] V) (x : V) :
    inner ℝ ((A + A.adjoint) x) x = 2 * inner ℝ (A x) x := by
  rw [LinearMap.add_apply, inner_add_left, A.adjoint_inner_left, real_inner_comm x (A x)]
  ring

/-- The symmetric part of a monotone affine field is constant across VI solutions. -/
theorem affine_solution_symm_eq (hA : ∀ z, 0 ≤ inner ℝ (A z) z)
    (hx : IsVariationalInequalitySolution (fun z => q + A z) 0 0 K x)
    (hu : IsVariationalInequalitySolution (fun z => q + A z) 0 0 K u) :
    (A + A.adjoint) x = (A + A.adjoint) u := by
  have hmono : IsMonotoneOperatorOn (fun z => q + A z) K :=
    isMonotoneOperatorOn_add_linearMap hA
  have ⟨hx0, hu0⟩ := inner_solution_sub_eq_zero_of_pseudoMonotoneOn hmono.isPseudoMonotoneOn hx hu
  have hzero : inner ℝ (A (x - u)) (x - u) = 0 := by
    rw [map_sub, show A x - A u = (q + A x) - (q + A u) by abel,
      inner_sub_left, hx0, hu0, sub_zero]
  have hpos : (A + A.adjoint).IsPositive := by
    refine ⟨?_, fun z => ?_⟩
    · intro y z
      rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right,
        A.adjoint_inner_left, A.adjoint_inner_right, add_comm]
    · change 0 ≤ inner ℝ ((A + A.adjoint) z) z
      rw [inner_add_adjoint_apply]
      exact mul_nonneg (by norm_num) (hA z)
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hpos.apply_eq_zero_of_inner_eq_zero
  rw [inner_add_adjoint_apply, hzero, mul_zero]

/-- The quadratic form is constant on each fiber of the symmetric part. -/
theorem affine_quadratic_eq_of_symm_eq (h : (A + A.adjoint) x = (A + A.adjoint) u) :
    inner ℝ (A x) x = inner ℝ (A u) u := by
  have hxy : inner ℝ ((A + A.adjoint) x) x = inner ℝ ((A + A.adjoint) u) u := by
    calc
      _ = inner ℝ ((A + A.adjoint) u) x := by rw [h]
      _ = inner ℝ u ((A + A.adjoint) x) := by
        rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right,
          A.adjoint_inner_left, A.adjoint_inner_right, add_comm]
      _ = inner ℝ ((A + A.adjoint) u) u := by rw [h, real_inner_comm]
  rw [inner_add_adjoint_apply, inner_add_adjoint_apply] at hxy
  linarith

/-- Relative to one solution, the affine VI consists of a symmetric fiber and linear
inequalities obtained by freezing the quadratic term. -/
theorem isVariationalInequalitySolution_affine_iff (hA : ∀ z, 0 ≤ inner ℝ (A z) z)
    (hu : IsVariationalInequalitySolution (fun z => q + A z) 0 0 K u) :
    IsVariationalInequalitySolution (fun z => q + A z) 0 0 K x ↔
      x ∈ K ∧ (A + A.adjoint) x = (A + A.adjoint) u ∧
      ∀ y ∈ K, inner ℝ q x + inner ℝ (A u) u ≤ inner ℝ (q + A x) y := by
  have hrewrite (h : (A + A.adjoint) x = (A + A.adjoint) u) (y : V) :
      0 ≤ inner ℝ (q + A x) (y - x) ↔
        inner ℝ q x + inner ℝ (A u) u ≤ inner ℝ (q + A x) y := by
    rw [inner_sub_right, sub_nonneg, inner_add_left q (A x) x,
      affine_quadratic_eq_of_symm_eq h]
  constructor
  · intro hx
    have h := affine_solution_symm_eq hA hx hu
    obtain ⟨hxK, hxvi⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
    exact ⟨hxK, h, fun y hy => (hrewrite h y).mp (hxvi y hy)⟩
  · rintro ⟨hxK, h, hineq⟩
    exact isVariationalInequalitySolution_zero_zero_iff.mpr
      ⟨hxK, fun y hy => (hrewrite h y).mpr (hineq y hy)⟩

omit [FiniteDimensional ℝ V] in
/-- A linear lower bound on a nonempty finitely generated convex set can be tested on its
generating points and by nonnegativity on its generating directions. -/
private theorem lowerBound_finitelyGenerated_iff (P D : Finset V) (hP : P.Nonempty)
    (L : V →ₗ[ℝ] ℝ) (c : ℝ) :
    (∀ y ∈ convexHull ℝ (P : Set V) + (PointedCone.hull ℝ (D : Set V) : Set V), c ≤ L y) ↔
      (∀ p ∈ P, c ≤ L p) ∧ (∀ d ∈ D, 0 ≤ L d) := by
  constructor
  · intro h
    have hpoints (p : V) (hp : p ∈ P) : c ≤ L p := by
      apply h
      exact ⟨p, subset_convexHull ℝ _ hp, 0, (PointedCone.hull ℝ (D : Set V)).zero_mem, add_zero p⟩
    refine ⟨hpoints, fun d hd => ?_⟩
    obtain ⟨p, hp⟩ := hP
    by_contra! hneg
    let t := (c - L p - 1) / L d
    have ht : 0 ≤ t := div_nonneg_of_nonpos (by linarith [hpoints p hp]) hneg.le
    have htd : t • d ∈ PointedCone.hull ℝ (D : Set V) :=
      (PointedCone.hull ℝ (D : Set V)).smul_mem ht (PointedCone.subset_hull hd)
    have hbd := h _ ⟨p, subset_convexHull ℝ _ hp, t • d, htd, rfl⟩
    rw [map_add, map_smul, smul_eq_mul] at hbd
    dsimp only [t] at hbd
    rw [div_mul_cancel₀ _ hneg.ne] at hbd
    linarith
  · rintro ⟨hP, hD⟩ y ⟨p, hp, d, hd, rfl⟩
    have hp' : c ≤ L p := convexHull_min (fun p hp => hP p hp)
      (convex_halfSpace_ge L.isLinear c) hp
    have hD' : PointedCone.hull ℝ (D : Set V) ≤ (PointedCone.positive ℝ ℝ).comap L :=
      Submodule.span_le.mpr (fun v hv => hD v hv)
    have hd' : 0 ≤ L d := hD' hd
    rw [map_add]
    linarith

/-- A monotone affine variational inequality on a polyhedral set has a polyhedral
solution set, including when it is empty. -/
theorem polyhedral_setOf_isVariationalInequalitySolution_affine
    (hA : ∀ z, 0 ≤ inner ℝ (A z) z) (hK : Polyhedral K) :
    Polyhedral {x | IsVariationalInequalitySolution (fun z => q + A z) 0 0 K x} := by
  classical
  by_cases hS : {x | IsVariationalInequalitySolution (fun z => q + A z) 0 0 K x}.Nonempty
  · obtain ⟨u, hu⟩ := hS
    change IsVariationalInequalitySolution (fun z => q + A z) 0 0 K u at hu
    obtain ⟨P, D, hPD⟩ := hK.finitelyGenerated
    have hP : P.Nonempty := by
      by_contra! hP
      have huK := (isVariationalInequalitySolution_zero_zero_iff.mp hu).1
      rw [hPD, hP, Finset.coe_empty, convexHull_empty,
        empty_add] at huK
      exact huK
    let S := A + A.adjoint
    let L (v : V) := (innerSL ℝ v).toLinearMap
    let c := inner ℝ (A u) u
    let points := ⋂ p ∈ P, {x | (L q - (L p).comp A) x ≤ inner ℝ q p - c}
    let rays := ⋂ d ∈ D, {x | (-(L d).comp A) x ≤ inner ℝ q d}
    have heq :
        {x | IsVariationalInequalitySolution (fun z => q + A z) 0 0 K x} =
          K ∩ (S ⁻¹' {S u} ∩ (points ∩ rays)) := by
      ext x
      rw [mem_ofPred_eq, isVariationalInequalitySolution_affine_iff hA hu]
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, S]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      rw [hPD]
      change (∀ y ∈ _, inner ℝ q x + c ≤ L (q + A x) y) ↔ x ∈ points ∧ x ∈ rays
      rw [lowerBound_finitelyGenerated_iff P D hP]
      dsimp only [points, rays]
      simp only [mem_iInter, mem_ofPred_eq, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, L, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_add_left]
      constructor
      · rintro ⟨hp, hd⟩
        exact ⟨fun p hpP => by linarith [hp p hpP, real_inner_comm (A x) p],
          fun d hdD => by linarith [hd d hdD, real_inner_comm (A x) d]⟩
      · rintro ⟨hp, hd⟩
        exact ⟨fun p hpP => by linarith [hp p hpP, real_inner_comm (A x) p],
          fun d hdD => by linarith [hd d hdD, real_inner_comm (A x) d]⟩
    rw [heq]
    exact hK.inter (((polyhedral_singleton (S u)).comap S).inter
      ((polyhedral_biInter (fun _ => polyhedral_halfSpace _ _) P).inter
        (polyhedral_biInter (fun _ => polyhedral_halfSpace _ _) D)))
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    have hempty : (∅ : Set V) = {x | (0 : V →ₗ[ℝ] ℝ) x ≤ -1} := by
      ext x
      norm_num
    rw [hempty]
    exact polyhedral_halfSpace 0 (-1)

namespace Complementarity

variable {F : V → V} {y : V}

omit [FiniteDimensional ℝ V] in
/-- Solutions of a pseudomonotone conic complementarity problem are cross-orthogonal. -/
theorem inner_solution_eq_zero_of_pseudoMonotoneOn
    (hK : IsCone K) (h₀ : 0 ∈ K) (hF : IsPseudoMonotoneOn F K)
    (hx : IsSolution K F x) (hy : IsSolution K F y) : inner ℝ x (F y) = 0 := by
  have hz := (inner_solution_sub_eq_zero_of_pseudoMonotoneOn hF
    ((isVariationalInequalitySolution_iff hK h₀).mpr hx)
    ((isVariationalInequalitySolution_iff hK h₀).mpr hy)).2
  rw [inner_sub_right, real_inner_comm y (F y), hy.2, sub_zero, real_inner_comm x (F y)] at hz
  exact hz

omit [FiniteDimensional ℝ V] in
/-- The solution set of an affine conic complementarity problem is convex exactly when
all pairs of solutions are cross-orthogonal. -/
theorem convex_setOf_isSolution_add_linearMap_iff (hK : Convex ℝ K) :
    Convex ℝ {x | IsSolution K (fun z => q + A z) x} ↔
      ∀ x y, IsSolution K (fun z => q + A z) x →
        IsSolution K (fun z => q + A z) y → inner ℝ x (q + A y) = 0 := by
  let F : V → V := fun z => q + A z
  have hF (x y : V) (a b : ℝ) (hab : a + b = 1) :
      F (a • x + b • y) = a • F x + b • F y := by
    have hq : a • q + b • q = q := by rw [← add_smul, hab, one_smul]
    dsimp only [F]
    simp only [map_add, map_smul, smul_add]
    rw [show a • q + a • A x + (b • q + b • A y) =
      (a • q + b • q) + (a • A x + b • A y) by abel, hq]
  have cross_nonneg {x y : V} (hx : IsSolution K F x) (hy : IsSolution K F y) :
      0 ≤ inner ℝ x (F y) :=
    PointedCone.mem_dual.mp (mem_feasibleSet_iff.mp hy.1).2 (mem_feasibleSet_iff.mp hx.1).1
  change Convex ℝ {x | IsSolution K F x} ↔
    ∀ x y, IsSolution K F x → IsSolution K F y → inner ℝ x (F y) = 0
  constructor
  · intro h x y hx hy
    have hz : IsSolution K F ((1/2 : ℝ) • x + (1/2 : ℝ) • y) :=
      h (show x ∈ {x | IsSolution K F x} from hx) (show y ∈ {x | IsSolution K F x} from hy)
        (by norm_num) (by norm_num) (by norm_num)
    have he := hz.2
    rw [hF x y _ _ (by norm_num)] at he
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hx.2, hy.2] at he
    linarith [cross_nonneg hx hy, cross_nonneg hy hx]
  · intro h x hx y hy a b ha hb hab
    change IsSolution K F x at hx
    change IsSolution K F y at hy
    obtain ⟨hxK, hxD⟩ := mem_feasibleSet_iff.mp hx.1
    obtain ⟨hyK, hyD⟩ := mem_feasibleSet_iff.mp hy.1
    change IsSolution K F (a • x + b • y)
    apply isSolution_iff.mpr
    refine ⟨hK hxK hyK ha hb hab, ?_, ?_⟩
    · rw [hF x y a b hab]
      exact (PointedCone.dual (innerₗ V) K).add_mem
        ((PointedCone.dual (innerₗ V) K).smul_mem ha hxD)
        ((PointedCone.dual (innerₗ V) K).smul_mem hb hyD)
    · rw [hF x y a b hab]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hx.2, hy.2, h x y hx hy, h y x hy hx, mul_zero, add_zero]

end Complementarity
