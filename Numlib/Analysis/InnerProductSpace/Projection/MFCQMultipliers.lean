/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.RelaxedMultipliers
import Numlib.Analysis.Variational.Inequality.Gap.Linearized
import Numlib.Optimization.Constrained.ConstraintQualification

/-!
# MFCQ and Euclidean projection multipliers

A strict feasible point supplies an MFCQ direction at every point of a
convex inequality system. In particular all Euclidean projections have
multipliers, and at a base MFCQ point the tangent cone is linearized.
-/

open ConvexAnalysis Filter Set
open scoped Topology

namespace Constrained

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ι] {g : ι → E → ℝ} {x : E}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι] in
private theorem feasible_empty_eq_inequalityFeasible (g : ι → E → ℝ) :
    feasible (fun (_ : Fin 0) (_ : E) => 0) g = inequalityFeasible g := by
  ext y
  simp only [mem_feasible, inequalityFeasible, mem_ofPred_eq, IsEmpty.forall_iff, true_and]

omit [Fintype ι] in
/-- Inequality-only MFCQ gives a point where every inequality is strict. -/
theorem exists_strictlyFeasible_of_isMFCQPoint [Finite ι]
    (hg : ∀ j, DifferentiableAt ℝ (g j) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x) :
    ∃ y : E, ∀ j, g j y < 0 := by
  obtain ⟨hx, hi, d, he, hd⟩ := isMFCQPoint_iff_direction.mp hM
  obtain ⟨γ, _, _, hγ⟩ := exists_strict_feasible_arc hx (fun j => Fin.elim0 j) hg hi he hd
  obtain ⟨t, ht⟩ := hγ.exists
  exact ⟨γ t, ht.2⟩

/-- Slater gives projection multipliers when the differentiability and convexity
conditions hold on a region containing the entire closed feasible set. -/
theorem hasProjectionMultiplier_of_exists_strictlyFeasible_on [FiniteDimensional ℝ E]
    {V : Set E} (hg : ∀ j x, x ∈ V → DifferentiableAt ℝ (g j) x)
    (hcv : ∀ j, ConvexOn ℝ V (g j)) (hKV : inequalityFeasible g ⊆ V)
    (hcl : IsClosed (inequalityFeasible g)) (hconv : Convex ℝ (inequalityFeasible g))
    (hslater : ∃ p : E, ∀ j, g j p < 0) (z : E) :
    HasProjectionMultiplier g z := by
  obtain ⟨w, hw⟩ := hslater
  let K := inequalityFeasible g
  let p := bestApprox K z
  have hwK : w ∈ K := fun j => (hw j).le
  have hne : K.Nonempty := ⟨w, hwK⟩
  have hp : p ∈ K := bestApprox_mem hne hcl hconv z
  have hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g p := by
    apply isMFCQPoint_iff_direction.mpr
    refine ⟨by rwa [feasible_empty_eq_inequalityFeasible], linearIndependent_empty_type,
      w - p, fun j => Fin.elim0 j, fun j hj => ?_⟩
    have h := LinearizedGap.affine_le_of_convexOn (hcv j) (hKV hp) (hKV hwK)
      (hg j p (hKV hp)).hasFDerivAt
    rw [mem_activeSet.mp hj, zero_add] at h
    exact h.trans_lt (hw j)
  have habadie := hM.isAbadiePoint (fun j => Fin.elim0 j) fun j => hg j p (hKV hp)
  have hpVI : IsVariationalInequalitySolution (fun q => q - z) 0 0 K p := by
    apply isVariationalInequalitySolution_zero_zero_iff.mpr
    refine ⟨hp, fun q hq => ?_⟩
    rw [← neg_sub, inner_neg_left, neg_nonneg]
    exact inner_sub_bestApprox_le_zero hne hcl hconv z q hq
  have hpVI' : IsVariationalInequalitySolution (fun q => q - z) 0 0
      (feasible (fun (_ : Fin 0) (_ : E) => 0) g) p := by
    rw [feasible_empty_eq_inequalityFeasible]
    exact hpVI
  obtain ⟨μ, l, hk⟩ := exists_viKKTPoint_of_isAbadiePoint hpVI' habadie
  have hstat := (isVIKKTPoint_iff.mp hk).2.1
  simp only [vectorLagrangian, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hstat
  refine ⟨l, hk.nonneg, fun j hj => hk.eq_zero_of_notMem_activeSet hj, ?_⟩
  change p - z + ∑ j, l j • gradient (g j) p = 0 at hstat
  simpa only [neg_sub] using eq_neg_of_add_eq_zero_right hstat

/-- A strict feasible point of a smooth convex inequality problem gives
projection multipliers at every input. -/
theorem hasProjectionMultiplier_of_exists_strictlyFeasible [FiniteDimensional ℝ E]
    (hg : ∀ j, Differentiable ℝ (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hslater : ∃ p : E, ∀ j, g j p < 0) (z : E) :
    HasProjectionMultiplier g z := by
  have hK : inequalityFeasible g = ⋂ i, {q | g i q ≤ 0} := by
    ext q
    simp [inequalityFeasible]
  have hcl : IsClosed (inequalityFeasible g) := hK ▸
    isClosed_iInter fun j => isClosed_le (hg j).continuous continuous_const
  have hc : Convex ℝ (inequalityFeasible g) := hK ▸
    convex_iInter fun j => by simpa using (hcv j).convex_le 0
  exact hasProjectionMultiplier_of_exists_strictlyFeasible_on (fun j x _ => hg j x)
    hcv (subset_univ _) hcl hc hslater z

omit [Fintype ι] in
/-- Under MFCQ the tangent cone of an inequality system is the set
of directions satisfying the active derivative inequalities. -/
theorem posTangentConeAt_inequalityFeasible_eq_of_isMFCQPoint [Finite ι]
    (hg : ∀ j, DifferentiableAt ℝ (g j) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x) :
    posTangentConeAt (inequalityFeasible g) x =
      {d | ∀ j ∈ activeSet g x, fderiv ℝ (g j) x d ≤ 0} := by
  have habadie := hM.isAbadiePoint (fun j => Fin.elim0 j) hg
  have he := (isAbadiePoint_iff.mp habadie).2
  rw [feasible_empty_eq_inequalityFeasible] at he
  rw [he]
  ext d
  rw [mem_linearizationCone_iff]
  simp

end Constrained
