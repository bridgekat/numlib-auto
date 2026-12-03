/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Numlib.Analysis.Convex.Polyhedral.NormalCone
import Numlib.Analysis.Convex.Polyhedral.Quadratic
import Numlib.Analysis.Variational.Inequality.Complementarity

/-!
# Solvability of monotone affine conic complementarity

If the cone is polyhedral, feasibility of a monotone affine complementarity problem suffices
for solvability. The complementarity gap is a bounded-below convex quadratic on a polyhedron.
The normal-cone multiplier formula at its minimizer forces the gap to vanish.
-/

open ConvexAnalysis Set

namespace Complementarity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem affineGap_hasFDerivAt [CompleteSpace V] (q : V) (A : V →L[ℝ] V) (x : V) :
    HasFDerivAt (fun y => inner ℝ (q + A y) y)
      (innerSL ℝ (q + A x + A.adjoint x)) x := by
  have h := (A.hasFDerivAt (x := x)).const_add q
  have heq : innerSL ℝ (q + A x + A.adjoint x) =
      (fderivInnerCLM ℝ (q + A x, x)).comp (A.prod (ContinuousLinearMap.id ℝ V)) := by
    ext y
    simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left]
    rw [real_inner_comm x (A y)]
  rw [heq]
  exact h.inner ℝ (hasFDerivAt_id x)

variable [FiniteDimensional ℝ V]

/-- For a polyhedral cone $K$ in a finite-dimensional real inner product space, the
complementarity problem with field $x\mapsto q+Ax$ and $\langle Ax,x\rangle\ge 0$ for every
$x$ has a solution if and only if it has a feasible point. -/
theorem exists_isSolution_add_linearMap_iff {K : Set V} (hK : PolyhedralCone K)
    (q : V) (A : V →ₗ[ℝ] V) (hA : ∀ z, 0 ≤ inner ℝ (A z) z) :
    (∃ x, IsSolution K (fun y => q + A y) x) ↔ (feasibleSet K (fun y => q + A y)).Nonempty := by
  refine ⟨fun ⟨x, hx⟩ => ⟨x, hx.1⟩, ?_⟩
  intro hne
  let := FiniteDimensional.complete ℝ V
  let : IsCompatiblePairing (innerₗ V).flip := by rw [flip_innerₗ]; infer_instance
  classical
  let F (y : V) := q + A y
  let P := feasibleSet K F
  have hgen := hK.finitelyGeneratedCone
  obtain ⟨s, hs⟩ := hK
  obtain ⟨t, ht⟩ := hgen
  let a (i : s) := (InnerProductSpace.toDual ℝ V).symm i.1.toContinuousLinearMap
  let g (j : t) := j.1
  let r : s ⊕ t → V := Sum.elim a (fun j => -A.adjoint (g j))
  let b : s ⊕ t → ℝ := Sum.elim (fun _ => 0) (fun j => inner ℝ q (g j))
  have ha (y : V) (i : s) : inner ℝ y (a i) = i.1 y := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hKrows (y : V) : y ∈ K ↔ ∀ i : s, inner ℝ y (a i) ≤ 0 := by
    rw [hs]
    simp only [Set.mem_ofPred_eq, ha, Subtype.forall]
  have hdual (y : V) : y ∈ PointedCone.dual (innerₗ V) K ↔
      ∀ j : t, 0 ≤ inner ℝ (g j) y := by
    rw [ht, PointedCone.dual_hull, PointedCone.mem_dual]
    exact ⟨fun h j => h j.2, fun h _ hy => h ⟨_, hy⟩⟩
  have hProws : P = {y | ∀ i, (innerₗ V) y (r i) ≤ b i} := by
    ext y
    simp only [P, mem_feasibleSet_iff, Set.mem_ofPred_eq, hKrows, hdual, r, b, Sum.forall,
      Sum.elim_inl, Sum.elim_inr, innerₗ_apply_apply]
    refine and_congr_right fun _ => forall_congr' fun j => ?_
    rw [inner_neg_right, LinearMap.adjoint_inner_right]
    simp only [F, inner_add_right, real_inner_comm (g j)]
    constructor <;> intro h <;> linarith only [h]
  have hP : Polyhedral P := by
    rw [hProws]
    have heq : {y | ∀ i, (innerₗ V) y (r i) ≤ b i} =
        ⋂ i, {y | (innerₗ V) y (r i) ≤ b i} := by ext; simp
    rw [heq]
    exact polyhedral_iInter fun i => polyhedral_halfSpace ((innerₗ V).flip (r i)) (b i)
  have hgap (y : V) (hy : y ∈ P) : 0 ≤ inner ℝ (F y) y := by
    have h := PointedCone.mem_dual.mp hy.2 hy.1
    simpa only [innerₗ_apply_apply, real_inner_comm y] using h
  have hB : BddBelow ((fun y => inner ℝ (A y) y + (innerₗ V q) y) '' P) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    simpa only [F, inner_add_left, innerₗ_apply_apply, add_comm] using hgap y hy
  obtain ⟨x, hx, hmin⟩ := hP.exists_isMinOn_inner_linearMap_add hne A hA (innerₗ V q) hB
  have hmin' : IsMinOn (fun y => inner ℝ (F y) y) P x := by
    simpa only [F, inner_add_left, innerₗ_apply_apply, add_comm] using hmin
  have hn : -(F x + A.adjoint x) ∈ normalCone (innerₗ V) P x := by
    rw [mem_normalCone]
    intro y hy
    have h := hmin'.isLocalMinOn.hasFDerivWithinAt_nonneg
      (affineGap_hasFDerivAt q A.toContinuousLinearMap x).hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (hP.convex.segment_subset hx hy))
    rw [innerₗ_apply_apply, inner_neg_right, neg_nonpos, real_inner_comm]
    exact h
  have hxrows : ∀ i, (innerₗ V) x (r i) ≤ b i := by
    rwa [hProws] at hx
  rw [hProws, mem_normalCone_halfspaces_iff hxrows] at hn
  obtain ⟨l, hl, hstation, hslack⟩ := hn
  let v := -(∑ i : s, l (Sum.inl i) • a i)
  let w := ∑ j : t, l (Sum.inr j) • g j
  have hw : w ∈ K := by
    rw [ht]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ (⟨l (Sum.inr j), hl _⟩ : {c : ℝ // 0 ≤ c})
      (Submodule.subset_span j.2)
  have hv : v ∈ PointedCone.dual (innerₗ V) K := by
    refine PointedCone.mem_dual.mpr fun {y} hy => ?_
    simp only [v, innerₗ_apply_apply, inner_neg_right, neg_nonneg, inner_sum, real_inner_smul_right]
    exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hl _) ((hKrows y).mp hy i)
  have hvx : inner ℝ x v = 0 := by
    simp only [v, inner_neg_right, inner_sum, real_inner_smul_right, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro i _
    simpa only [b, r, Sum.elim_inl, innerₗ_apply_apply, zero_sub, mul_neg, neg_eq_zero]
      using hslack (Sum.inl i)
  have hFw : inner ℝ (F x) w = 0 := by
    simp only [w, inner_sum, real_inner_smul_right]
    apply Finset.sum_eq_zero
    intro j _
    simpa only [b, r, Sum.elim_inr, innerₗ_apply_apply, inner_neg_right,
      LinearMap.adjoint_inner_right, sub_neg_eq_add, F, inner_add_left] using hslack (Sum.inr j)
  have hveq : v = F x + A.adjoint (x - w) := by
    rw [Fintype.sum_sum_type] at hstation
    simp only [r, Sum.elim_inl, Sum.elim_inr, smul_neg, Finset.sum_neg_distrib] at hstation
    have hsum : -v - A.adjoint w = -(F x + A.adjoint x) := by
      simpa only [v, w, neg_neg, map_sum, map_smul, sub_eq_add_neg] using hstation
    calc
      v = -(-v - A.adjoint w) - A.adjoint w := by abel
      _ = _ := by rw [hsum, neg_neg, map_sub]; abel
  have hnonpos : inner ℝ v (x - w) ≤ 0 := by
    have h := PointedCone.mem_dual.mp hv hw
    rw [innerₗ_apply_apply] at h
    rw [inner_sub_right, real_inner_comm x v, real_inner_comm w v, hvx, zero_sub, neg_nonpos]
    exact h
  have hnonneg : inner ℝ (F x) x ≤ inner ℝ v (x - w) := by
    calc
      inner ℝ (F x) x ≤ inner ℝ (F x) x + inner ℝ (A (x - w)) (x - w) :=
        le_add_of_nonneg_right (hA (x - w))
      _ = inner ℝ v (x - w) := by
        rw [hveq, inner_add_left (F x), inner_sub_right (F x), hFw, sub_zero,
          LinearMap.adjoint_inner_left, real_inner_comm (A (x - w)) (x - w)]
  exact ⟨x, hx, (real_inner_comm (F x) x).trans
    (le_antisymm (hnonneg.trans hnonpos) (hgap x hx))⟩

end Complementarity
