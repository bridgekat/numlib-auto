/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Extremum.Projection
import Numlib.Analysis.InnerProductSpace.Projection.Convex
import Numlib.Analysis.Variational.Inequality.Standard

/-!
# Natural and normal maps of a variational inequality

On a nonempty closed convex feasible set, the natural map is the residual of the projected
step. The normal map is defined throughout the ambient space and evaluates the original
operator only at projected points. Projection maps the zeros of the normal map bijectively
onto the solutions of the variational inequality.
-/

variable {V : Type*} [NormedAddCommGroup V]
  {K : Set V} {F : V → V} {x : V}

/-- The natural map of the standard variational inequality is $x \mapsto x-P_K(x-F(x))$. -/
noncomputable def variationalInequalityNaturalMap (K : Set V) (F : V → V) (x : V) : V :=
  x - bestApprox K (x - F x)

/-- The normal map of the standard variational inequality is $z \mapsto F(P_K(z))+z-P_K(z)$. -/
noncomputable def variationalInequalityNormalMap (K : Set V) (F : V → V) (z : V) : V :=
  F (bestApprox K z) + z - bestApprox K z

/-- The normal map commutes with adding a constant to the defining operator. -/
theorem variationalInequalityNormalMap_add_const (q z : V) :
    variationalInequalityNormalMap K (fun y => q + F y) z =
      q + variationalInequalityNormalMap K F z := by
  simp only [variationalInequalityNormalMap, add_assoc, add_sub_assoc]

variable [InnerProductSpace ℝ V] [CompleteSpace V]
  (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K)
include hne hcl hK

/-- The natural map vanishes precisely at points that solve the standard variational
inequality. -/
theorem isVariationalInequalitySolution_iff_naturalMap_eq_zero :
    IsVariationalInequalitySolution F 0 0 K x ↔ variationalInequalityNaturalMap K F x = 0 := by
  rw [variationalInequalityNaturalMap, sub_eq_zero, eq_comm, bestApprox_eq_iff hne hcl hK,
    isVariationalInequalitySolution_zero_zero_iff]
  simp only [sub_sub_cancel_left, inner_neg_left, neg_nonpos]

/-- A zero $z$ of the normal map projects to the solution $x$, and the corresponding
preimage is $z=x-F(x)$. -/
theorem variationalInequalityNormalMap_eq_zero_iff {z : V} :
    variationalInequalityNormalMap K F z = 0 ↔
      IsVariationalInequalitySolution F 0 0 K (bestApprox K z) ∧
        z = bestApprox K z - F (bestApprox K z) := by
  constructor
  · intro h
    have hz : z = bestApprox K z - F (bestApprox K z) := by
      rw [variationalInequalityNormalMap, sub_eq_zero] at h
      rw [eq_sub_iff_add_eq]
      rwa [add_comm]
    refine ⟨(isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mpr ?_, hz⟩
    rw [variationalInequalityNaturalMap, ← hz, sub_self]
  · rintro ⟨_, hz⟩
    rw [variationalInequalityNormalMap, sub_eq_zero, ← eq_sub_iff_add_eq']
    exact hz

/-- The solutions of the variational inequality are exactly the projections of the zeros
of the normal map. -/
theorem isVariationalInequalitySolution_iff_exists_normalMap_eq_zero :
    IsVariationalInequalitySolution F 0 0 K x ↔
      ∃ z, x = bestApprox K z ∧ variationalInequalityNormalMap K F z = 0 := by
  constructor
  · intro h
    have hp : x = bestApprox K (x - F x) :=
      sub_eq_zero.mp ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).1 h)
    refine ⟨x - F x, hp, (variationalInequalityNormalMap_eq_zero_iff hne hcl hK).2 ?_⟩
    rw [← hp]
    exact ⟨h, rfl⟩
  · rintro ⟨z, rfl, hz⟩
    exact ((variationalInequalityNormalMap_eq_zero_iff hne hcl hK).1 hz).1

/-- The fiber of the metric projection over a feasible point is its translate of the normal
cone: $P_K(z)=x$ holds exactly when $z-x$ is normal at $x$. -/
theorem bestApprox_eq_iff_sub_mem_normalCone (hx : x ∈ K) {z : V} :
    bestApprox K z = x ↔ z - x ∈ ConvexAnalysis.normalCone (innerₗ V) K x := by
  constructor
  · rintro rfl
    exact ((isBestApprox_iff_sub_mem_normalCone hK).1
      (isBestApprox_bestApprox_of_isClosed hne hcl hK z)).2
  · intro h
    exact ((isBestApprox_iff_sub_mem_normalCone hK).2 ⟨hx, h⟩).bestApprox_eq hK

/-- At a feasible point, the natural residual norm is bounded by the distance from $-F(x)$
to the normal cone, which equals the infimum of normal residual norms in the projection fiber. -/
theorem variationalInequalityNaturalMap_norm_le_infDist (hx : x ∈ K) :
    ‖variationalInequalityNaturalMap K F x‖ ≤
        Metric.infDist (-F x) (ConvexAnalysis.normalCone (innerₗ V) K x) ∧
      Metric.infDist (-F x) (ConvexAnalysis.normalCone (innerₗ V) K x) =
        ⨅ z : {z // bestApprox K z = x}, ‖variationalInequalityNormalMap K F z‖ := by
  let N := ConvexAnalysis.normalCone (innerₗ V) K x
  have hN : N.Nonempty := ⟨0, ConvexAnalysis.mem_normalCone.2 (by simp)⟩
  have hfiber (v : V) : bestApprox K (x + v) = x ↔ v ∈ N := by
    rw [bestApprox_eq_iff_sub_mem_normalCone hne hcl hK hx]
    simp only [add_sub_cancel_left, N]
  have hdist (v : V) (hv : v ∈ N) :
      dist (-F x) v = ‖variationalInequalityNormalMap K F (x + v)‖ := by
    rw [dist_eq_norm, variationalInequalityNormalMap, (hfiber v).2 hv]
    rw [show F x + (x + v) - x = -(-F x - v) by abel, norm_neg]
  constructor
  · apply (Metric.isGLB_infDist hN).2
    rintro _ ⟨v, hv, rfl⟩
    have h := norm_bestApprox_sub_bestApprox_le hne hcl hK (x + v) (x - F x)
    change ‖x - bestApprox K (x - F x)‖ ≤ dist (-F x) v
    rw [dist_eq_norm]
    rwa [(hfiber v).2 hv, show x + v - (x - F x) = -(-F x - v) by abel, norm_neg] at h
  · rw [Metric.infDist_eq_iInf]
    change sInf (Set.range _) = sInf (Set.range _)
    congr 1
    ext r
    constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      exact ⟨⟨x + v, (hfiber v).2 hv⟩, (hdist v hv).symm⟩
    · rintro ⟨⟨z, hz⟩, rfl⟩
      have hv := (bestApprox_eq_iff_sub_mem_normalCone hne hcl hK hx).1 hz
      refine ⟨⟨z - x, hv⟩, ?_⟩
      simpa only [show x + (z - x) = z by abel] using hdist (z - x) hv

/-- The normal map is bijective exactly when each constant translation of the operator
has a unique variational inequality solution. -/
theorem variationalInequalityNormalMap_bijective_iff :
    Function.Bijective (variationalInequalityNormalMap K F) ↔
      ∀ q : V, ∃! x, IsVariationalInequalitySolution (fun y => q + F y) 0 0 K x := by
  constructor
  · intro hb q
    obtain ⟨z, hz⟩ := hb.2 (-q)
    have hz' : variationalInequalityNormalMap K (fun y => q + F y) z = 0 := by
      rw [variationalInequalityNormalMap_add_const, hz, add_neg_cancel]
    refine ⟨bestApprox K z, ((variationalInequalityNormalMap_eq_zero_iff hne hcl hK).1 hz').1,
      fun x hx => ?_⟩
    obtain ⟨w, hw, hw₀⟩ :=
      (isVariationalInequalitySolution_iff_exists_normalMap_eq_zero hne hcl hK).1 hx
    rw [variationalInequalityNormalMap_add_const, add_eq_zero_iff_eq_neg'] at hw₀
    rw [hw, hb.1 (hw₀.trans hz.symm)]
  · intro h
    constructor
    · intro z w hzw
      let q := -variationalInequalityNormalMap K F z
      have hz : variationalInequalityNormalMap K (fun y => q + F y) z = 0 := by
        rw [variationalInequalityNormalMap_add_const, neg_add_cancel]
      have hw : variationalInequalityNormalMap K (fun y => q + F y) w = 0 := by
        rw [variationalInequalityNormalMap_add_const, ← hzw, neg_add_cancel]
      obtain ⟨_, _, huniq⟩ := h q
      obtain ⟨hzVI, hzEq⟩ := (variationalInequalityNormalMap_eq_zero_iff hne hcl hK).1 hz
      obtain ⟨hwVI, hwEq⟩ := (variationalInequalityNormalMap_eq_zero_iff hne hcl hK).1 hw
      rw [hzEq, hwEq, (huniq _ hzVI).trans (huniq _ hwVI).symm]
    · intro p
      obtain ⟨x, hx, _⟩ := h (-p)
      obtain ⟨z, _, hz⟩ :=
        (isVariationalInequalitySolution_iff_exists_normalMap_eq_zero hne hcl hK).1 hx
      rw [variationalInequalityNormalMap_add_const, add_eq_zero_iff_eq_neg', neg_neg] at hz
      exact ⟨z, hz⟩
