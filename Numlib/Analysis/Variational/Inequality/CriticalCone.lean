/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.TangentCone.Real
import Numlib.Analysis.Convex.Cone.DualRelativeInterior
import Numlib.Analysis.Convex.Recession.Cone
import Numlib.Analysis.Variational.Inequality.NormalCone
import Numlib.Analysis.Variational.Inequality.Tangent

/-!
# Critical cones of variational inequalities

At a point with an associated normal vector, the critical cone consists of the tangent directions
orthogonal to that normal. Nondegeneracy of a variational inequality solution is expressed by the
normal belonging to the relative interior of the normal cone.
-/

open Filter Set
open scoped NNReal Pointwise Topology

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **critical cone** at $x$ of a set $K$ with normal vector $v$ consists of the positive
tangent directions $d$ with $\langle d,v\rangle = 0$. -/
def criticalConeAt (K : Set E) (x v : E) : Set E :=
  posTangentConeAt K x ∩ {d | inner ℝ d v = 0}

/-- Membership in the critical cone means both tangency and orthogonality to the given normal. -/
@[simp]
theorem mem_criticalConeAt {K : Set E} {x v d : E} :
    d ∈ criticalConeAt K x v ↔ d ∈ posTangentConeAt K x ∧ inner ℝ d v = 0 :=
  Iff.rfl

/-- For the zero normal, the critical cone is the positive tangent cone. -/
@[simp]
theorem criticalConeAt_zero (K : Set E) (x : E) :
    criticalConeAt K x 0 = posTangentConeAt K x := by
  ext d
  simp

/-- A **nondegenerate solution** of the variational inequality for $F$ on $K$ is a solution $x$
such that $-F(x)$ belongs to the relative interior of the normal cone to $K$ at $x$. -/
def IsNondegenerateVISolution (K : Set E) (F : E → E) (x : E) : Prop :=
  IsVariationalInequalitySolution F 0 0 K x ∧ -F x ∈ intrinsicInterior ℝ (normalCone (innerₗ E) K x)

/-- On a convex set, the normal cone at a feasible point is the nonpositive polar of the
positive tangent cone there. -/
theorem normalCone_eq_polarCone_posTangentConeAt {K : Set E} {x : E}
    (hK : Convex ℝ K) (hx : x ∈ K) :
    normalCone (innerₗ E) K x = polarCone (innerₗ E) (posTangentConeAt K x) := by
  ext w
  simp only [mem_normalCone, mem_polarCone, innerₗ_apply_apply]
  constructor
  · intro hw d hd
    have hn := inner_nonneg_on_posTangentConeAt (v := -w) (fun y hy ↦ ?_) hd
    · rwa [inner_neg_left, neg_nonneg, real_inner_comm] at hn
    · rw [inner_neg_left, neg_nonneg, real_inner_comm]
      exact hw y hy
  · intro hw y hy
    exact hw _ (sub_mem_posTangentConeAt_of_segment_subset (hK.segment_subset hx hy))

/-- At a point of a convex set, the positive tangent cone is the closure of the cone
of nonnegative multiples of displacements to the set. -/
theorem exists_isClosed_pointedCone_eq_posTangentConeAt {K : Set E} {x : E}
    (hK : Convex ℝ K) (hx : x ∈ K) :
    ∃ C : PointedCone ℝ E, IsClosed (C : Set E) ∧ posTangentConeAt K x = (C : Set E) := by
  let A : Set E := (x + ·) ⁻¹' K
  have hA : Convex ℝ A := hK.translate_preimage_right x
  have hA0 : 0 ∈ A := by simpa [A] using hx
  let C : PointedCone ℝ E :=
    { carrier := (univ : Set ℝ≥0) • A
      zero_mem' := ⟨0, mem_univ _, 0, hA0, zero_smul _ _⟩
      add_mem' := by
        rintro _ _ ⟨a, -, u, hu, rfl⟩ ⟨b, -, v, hv, rfl⟩
        obtain ⟨z, hz, he⟩ := hA.exists_mem_add_smul_eq hu hv a.coe_nonneg b.coe_nonneg
        exact ⟨a + b, mem_univ _, z, hz, he⟩
      smul_mem' := by
        rintro a _ ⟨b, -, u, hu, rfl⟩
        change ℝ≥0 at a
        exact ⟨a * b, mem_univ _, u, hu, mul_smul _ _ _⟩ }
  have ht : posTangentConeAt K x =
      ⋂ U ∈ 𝓝 (0 : E), closure ((univ : Set ℝ≥0) • (U ∩ A)) :=
    tangentConeAt_eq_biInter_closure
  refine ⟨C.closure, ?_, ?_⟩
  · rw [PointedCone.coe_closure]
    exact isClosed_closure
  rw [PointedCone.coe_closure]
  refine subset_antisymm (fun d hd => ?_) (closure_minimal ?_ ?_)
  · rw [ht] at hd
    change d ∈ closure ((univ : Set ℝ≥0) • A)
    simpa only [univ_inter] using mem_iInter₂.mp hd univ univ_mem
  · rintro _ ⟨a, -, u, hu, rfl⟩
    have hid : Tendsto (fun t : ℝ≥0 => t) (𝓝[≠] (0 : ℝ≥0)) (𝓝[≠] 0) := tendsto_id
    apply mem_tangentConeAt_of_add_smul_mem hid
    have hcont : Continuous (fun t : ℝ≥0 => (t : ℝ) * (a : ℝ)) :=
      NNReal.continuous_coe.mul continuous_const
    have hsmall : ∀ᶠ t : ℝ≥0 in 𝓝 0, (t : ℝ) * (a : ℝ) < 1 :=
      hcont.continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds] with t ht
    change x + (t : ℝ) • ((a : ℝ) • u) ∈ K
    rw [smul_smul]
    exact hK.add_smul_mem hx hu ⟨mul_nonneg t.coe_nonneg a.coe_nonneg, ht.le⟩
  · rw [ht]
    exact isClosed_iInter fun U => isClosed_iInter fun _ => isClosed_closure

/-- A VI solution is nondegenerate exactly when its critical cone is a subspace. If this
holds, the critical cone is the lineality space of the positive tangent cone. -/
theorem isNondegenerateVISolution_iff_criticalConeAt_submodule [FiniteDimensional ℝ E]
    {K : Set E} {F : E → E} {x : E} (hK : Convex ℝ K)
    (hx : IsVariationalInequalitySolution F 0 0 K x) :
    (IsNondegenerateVISolution K F x ↔
      ∃ S : Submodule ℝ E, criticalConeAt K x (-F x) = (S : Set E)) ∧
    (IsNondegenerateVISolution K F x →
      criticalConeAt K x (-F x) = linealitySpace (posTangentConeAt K x)) := by
  obtain ⟨hxK, hv⟩ := isVariationalInequalitySolution_zero_zero_iff_neg_mem_normalCone.mp hx
  obtain ⟨C, hC, hT⟩ := exists_isClosed_pointedCone_eq_posTangentConeAt hK hxK
  have hN := normalCone_eq_polarCone_posTangentConeAt hK hxK
  rw [hT] at hN
  have hmain := mem_intrinsicInterior_polarCone_iff_exists_submodule C hC (hN ▸ hv)
  have hface : criticalConeAt K x (-F x) = (C : Set E) ∩ {d | inner ℝ d (-F x) = 0} := by
    rw [criticalConeAt, hT]
  have hiff : IsNondegenerateVISolution K F x ↔
      ∃ S : Submodule ℝ E, criticalConeAt K x (-F x) = (S : Set E) := by
    simp only [IsNondegenerateVISolution, hx, true_and, hN, hface]
    exact hmain
  refine ⟨hiff, fun h => ?_⟩
  have hdual := dual_posTangentConeAt_eq_neg_normalCone hK hxK
  rw [hT] at hdual
  have hd : F x ∈ PointedCone.dual (innerₗ E) (C : Set E) := by
    change F x ∈ (PointedCone.dual (innerₗ E) (C : Set E) : Set E)
    rw [hdual, Set.mem_neg]
    exact hv
  have hf : criticalConeAt K x (-F x) = (C : Set E) ∩ {d | inner ℝ d (F x) = 0} := by
    rw [hface]
    simp only [inner_neg_right, neg_eq_zero]
  have he : (C : Set E) ∩ {d | inner ℝ d (F x) = 0} = (C.lineal : Set E) := by
    apply (PointedCone.innerDual_vanishingFace_eq_lineal_iff hd).mpr
    rw [← hf]
    exact hiff.mp h
  rw [hf, he, hT, linealitySpace, recessionCone_coe_pointedCone]
  rfl

end ConvexAnalysis
