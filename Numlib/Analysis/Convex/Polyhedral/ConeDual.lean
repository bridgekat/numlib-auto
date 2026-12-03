/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.Calculus

/-!
# Duality of polyhedral cones

A finite set of generators for a cone gives a finite system of inequalities
for its inner dual. The sum of two polyhedral inner duals is closed, allowing
the bipolar theorem to identify it with the dual of the intersection.
-/

open Set
open scoped Pointwise

namespace ConvexAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
local notation:max "D" s:max => (PointedCone.dual (innerₗ V) s : Set V)

/-- The inner dual of a polyhedral cone is a polyhedral set. -/
theorem polyhedral_dual_of_polyhedralCone {C : Set V} (hC : PolyhedralCone C) :
    Polyhedral (D C) := by
  obtain ⟨s, rfl⟩ := hC.finitelyGeneratedCone
  rw [PointedCone.dual_hull]
  let f (v : V) : V →ₗ[ℝ] ℝ := -(innerₗ V v)
  have h : D (s : Set V) = ⋂ v ∈ s, {x | f v x ≤ 0} := by
    ext x
    simp only [SetLike.mem_coe, PointedCone.mem_dual, mem_iInter,
      mem_ofPred_eq, f, LinearMap.neg_apply, neg_nonpos]
  rw [h]
  exact polyhedral_biInter (fun v => polyhedral_halfSpace (f v) 0) s

private theorem dual_dual_eq {C : Set V} (hc : Convex ℝ C) (hcone : IsCone C)
    (hne : C.Nonempty) (hcl : IsClosed C) : D (D C) = C := by
  have h := neg_polarCone_neg_polarCone (B := innerₗ V) hc hcone hne hcl
  simpa only [flip_innerₗ, polarCone_eq_neg_dual, neg_neg] using h

omit [FiniteDimensional ℝ V] in
private theorem dual_add_eq_inter {C E : Set V} (hC : (0 : V) ∈ C) (hE : (0 : V) ∈ E) :
    D (C + E) = D C ∩ D E := by
  ext x
  change (∀ y ∈ C + E, 0 ≤ inner ℝ y x) ↔
    (∀ y ∈ C, 0 ≤ inner ℝ y x) ∧ (∀ y ∈ E, 0 ≤ inner ℝ y x)
  constructor
  · intro h
    exact ⟨fun y hy => h y ⟨y, hy, 0, hE, add_zero y⟩,
      fun y hy => h y ⟨0, hC, y, hy, zero_add y⟩⟩
  · rintro ⟨h₁, h₂⟩ _ ⟨y, hy, z, hz, rfl⟩
    rw [inner_add_left]
    exact add_nonneg (h₁ y hy) (h₂ z hz)

/-- Taking the inner dual of the intersection of two polyhedral cones gives the
sum of their inner duals. -/
theorem dual_inter_eq_add_of_polyhedralCone (C E : PointedCone ℝ V)
    (hC : PolyhedralCone (C : Set V)) (hE : PolyhedralCone (E : Set V)) :
    D ((C : Set V) ∩ (E : Set V)) = D (C : Set V) + D (E : Set V) := by
  let U := PointedCone.dual (innerₗ V) (C : Set V)
  let W := PointedCone.dual (innerₗ V) (E : Set V)
  have hCU : D (U : Set V) = C :=
    dual_dual_eq (C : ConvexCone ℝ V).convex (isCone_coe_pointedCone C) ⟨0, C.zero_mem⟩
      hC.polyhedral.isClosed
  have hEW : D (W : Set V) = E :=
    dual_dual_eq (E : ConvexCone ℝ V).convex (isCone_coe_pointedCone E) ⟨0, E.zero_mem⟩
      hE.polyhedral.isClosed
  have hadd : D ((U : Set V) + (W : Set V)) = (C : Set V) ∩ (E : Set V) := by
    rw [dual_add_eq_inter U.zero_mem W.zero_mem, hCU, hEW]
  have hcone : IsCone ((U : Set V) + (W : Set V)) := by
    intro a ha x hx
    obtain ⟨v, hv, w, hw, hvw⟩ := Set.mem_add.mp hx
    rw [← hvw]
    exact ⟨a • v, U.smul_mem ha.le hv, a • w, W.smul_mem ha.le hw, (smul_add a v w).symm⟩
  have hcl : IsClosed ((U : Set V) + (W : Set V)) :=
    ((polyhedral_dual_of_polyhedralCone hC).add (polyhedral_dual_of_polyhedralCone hE)).isClosed
  have h := dual_dual_eq ((U : ConvexCone ℝ V).convex.add (W : ConvexCone ℝ V).convex) hcone
    ⟨0, 0, U.zero_mem, 0, W.zero_mem, add_zero 0⟩ hcl
  change D (D ((U : Set V) + (W : Set V))) = (U : Set V) + (W : Set V) at h
  rwa [hadd] at h

end ConvexAnalysis
