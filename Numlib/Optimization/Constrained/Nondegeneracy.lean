/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.NormalCone
import Numlib.Analysis.Variational.Inequality.CriticalCone
import Numlib.Optimization.Constrained.VariationalInequality
import Numlib.Optimization.LogBarrier

/-!
# Nondegeneracy and strict complementarity

For a convex set described by inequalities, Abadie's constraint qualification
represents the normal cone as the image of the nonnegative orthant under the
linear map whose columns are the active gradients. The relative interior is
the image of the strictly positive orthant.
-/

open ConvexAnalysis InnerProductSpace Set

namespace Constrained

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [CompleteSpace E]

/-- A vector in the relative interior of the polar of homogeneous halfspaces is a
linear combination of their normals with strictly positive coefficients. -/
private theorem mem_intrinsicInterior_polarCone_halfspaces_iff (a : ι → E) (v : E) :
    v ∈ intrinsicInterior ℝ (polarCone (innerₗ E) {d | ∀ i, inner ℝ d (a i) ≤ 0}) ↔
      ∃ l : ι → ℝ, (∀ i, 0 < l i) ∧ (∑ i, l i • a i) = v := by
  let C := Optimization.nonnegativeOrthant ι
  let A : (ι → ℝ) →ₗ[ℝ] E :=
    { toFun := fun l => ∑ i, l i • a i
      map_add' := fun l m => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun t l => by simp [Finset.smul_sum, mul_smul] }
  have hC : Convex ℝ C := convex_pi (fun _ _ => convex_Ici 0)
  have hi : interior C = (univ : Set ι).pi fun _ => Ioi (0 : ℝ) := by
    change interior ((univ : Set ι).pi fun _ => Ici (0 : ℝ)) = _
    rw [interior_pi_set finite_univ]
    simp only [interior_Ici]
  have hcne : (interior C).Nonempty := by
    rw [hi]
    exact ⟨fun _ => 1, fun _ _ => show (0 : ℝ) < 1 from zero_lt_one⟩
  have hri := intrinsicInterior_eq_interior (hC.interior_nonempty_iff_affineSpan_eq_top.mp hcne)
  have hEq : polarCone (innerₗ E) {d | ∀ i, inner ℝ d (a i) ≤ 0} = A '' C := by
    have hN : normalCone (innerₗ E) {d | ∀ i, inner ℝ d (a i) ≤ 0} 0 =
        polarCone (innerₗ E) {d | ∀ i, inner ℝ d (a i) ≤ 0} := by
      ext w
      simp only [mem_normalCone, mem_polarCone, sub_zero]
    rw [← hN]
    ext w
    have : IsCompatiblePairing (innerₗ E).flip := by rw [flip_innerₗ]; infer_instance
    change w ∈ normalCone (innerₗ E) {d | ∀ i, innerₗ E d (a i) ≤ (fun _ => 0) i} 0 ↔ _
    rw [mem_normalCone_halfspaces_iff (fun _ => by simp)]
    simp only [innerₗ_apply_apply, inner_zero_left, sub_self, mul_zero,
      forall_true_iff, and_true, mem_image, C, Optimization.nonnegativeOrthant, mem_pi,
      mem_univ, true_implies, mem_Ici]
    rfl
  rw [hEq, hC.relint_image, hri, hi, mem_image]
  simp only [mem_pi, mem_univ, true_implies, mem_Ioi]
  rfl

/-- At a solution of a convex inequality-constrained VI satisfying Abadie's constraint
qualification, nondegeneracy is equivalent to existence of a strictly complementary
KKT multiplier. -/
theorem isNondegenerateVISolution_iff_exists_strictComplementarity
    {g : ι → E → ℝ} {F : E → E} {x : E}
    (hA : IsAbadiePoint (fun (_ : Fin 0) _ => 0) (fun _ _ => 0)
      g (fun j => fderiv ℝ (g j)) x)
    (hC : Convex ℝ (feasible (fun (_ : Fin 0) _ => 0) g))
    (hx : IsVariationalInequalitySolution F 0 0 (feasible (fun (_ : Fin 0) _ => 0) g) x) :
    IsNondegenerateVISolution (feasible (fun (_ : Fin 0) _ => 0) g) F x ↔
      ∃ l : ι → ℝ, IsVIKKTPoint F (fun (_ : Fin 0) _ => 0) g x (fun _ => 0) l ∧
        ∀ j, 0 < l j - g j x := by
  classical
  let I := {j : ι // j ∈ activeSet g x}
  let a (j : I) := gradient (g j) x
  let K := feasible (fun (_ : Fin 0) _ => (0 : ℝ)) g
  have hxK : x ∈ K := (isVariationalInequalitySolution_zero_zero_iff.mp hx).1
  have hT : posTangentConeAt K x = {d | ∀ j, inner ℝ d (a j) ≤ 0} := by
    rw [hA.2]
    ext d
    simp only [mem_linearizationCone_iff, mem_ofPred_eq, Subtype.forall, a, I,
      ← toDual_gradient, toDual_apply_apply]
    constructor
    · rintro ⟨_, hd⟩ j hj
      rw [real_inner_comm]
      exact hd j hj
    · intro hd
      refine ⟨fun i => i.elim0, fun j hj => ?_⟩
      rw [real_inner_comm]
      exact hd j hj
  have hre : IsNondegenerateVISolution K F x ↔
      ∃ l : I → ℝ, (∀ j, 0 < l j) ∧ (∑ j, l j • a j) = -F x := by
    have hsol : IsVariationalInequalitySolution F 0 0 K x := hx
    have hnormal : normalCone (innerₗ E) K x = polarCone (innerₗ E) (posTangentConeAt K x) :=
      normalCone_eq_polarCone_posTangentConeAt hC hxK
    rw [IsNondegenerateVISolution, hnormal, hT]
    exact (and_iff_right hsol).trans (mem_intrinsicInterior_polarCone_halfspaces_iff a (-F x))
  change IsNondegenerateVISolution K F x ↔ _
  rw [hre]
  have hs (l : ι → ℝ) (hzero : ∀ j ∉ activeSet g x, l j = 0) :
      ∑ j : I, l j • a j = ∑ j, l j • gradient (g j) x := by
    exact (sum_eq_sum_activeSet (g := g) (x := x) (F := fun j => l j • gradient (g j) x)
      (fun j hj => by rw [hzero j hj, zero_smul])).symm
  constructor
  · rintro ⟨l, hp, hstat⟩
    let w (j : ι) : ℝ := if hj : j ∈ activeSet g x then l ⟨j, hj⟩ else 0
    have hzero (j : ι) (hj : j ∉ activeSet g x) : w j = 0 := dite_eq_right hj
    have hw (j : I) : w j = l j := dite_eq_left j.property
    have hstat' : ∑ j, w j • gradient (g j) x = -F x := by
      rw [← hs w hzero]
      simpa only [hw] using hstat
    refine ⟨w, isVIKKTPoint_iff.mpr ⟨hxK, ?_, ?_, ?_⟩, ?_⟩
    · dsimp only [vectorLagrangian]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, hstat', add_neg_cancel]
    · intro j
      by_cases hj : j ∈ activeSet g x
      · exact (hp ⟨j, hj⟩).le.trans_eq (hw ⟨j, hj⟩).symm
      · rw [hzero j hj]
    · intro j
      by_cases hj : j ∈ activeSet g x
      · rw [mem_activeSet.mp hj, mul_zero]
      · rw [hzero j hj, zero_mul]
    · intro j
      by_cases hj : j ∈ activeSet g x
      · rw [mem_activeSet.mp hj, sub_zero]
        exact (hw ⟨j, hj⟩).symm ▸ hp ⟨j, hj⟩
      · rw [hzero j hj, zero_sub, neg_pos]
        exact lt_of_le_of_ne ((mem_feasible.mp hxK).2 j) (mt mem_activeSet.mpr hj)
  · rintro ⟨l, hk, hspos⟩
    refine ⟨fun j => l j, fun j => ?_, ?_⟩
    · simpa only [mem_activeSet.mp j.property, sub_zero] using hspos j
    · rw [hs l (fun _ => hk.eq_zero_of_notMem_activeSet)]
      have hh := (isVIKKTPoint_iff.mp hk).2.1
      simp only [vectorLagrangian, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hh
      exact eq_neg_of_add_eq_zero_right hh

end Constrained
