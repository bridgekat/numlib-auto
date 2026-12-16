/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Numlib.Analysis.Calculus.PiecewiseAffine

/-!
# Generic finite fibers of piecewise affine maps

For a piecewise affine self-map, the values of the singular pieces lie
in finitely many proper closed affine subspaces. Outside them every
piece contributes at most one point to a fiber.
-/

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem isOpen_dense_compl_range_affine_of_not_injective (a : E →ᴬ[ℝ] E)
    (ha : ¬ Function.Injective a) : IsOpen (range a)ᶜ ∧ Dense (range a)ᶜ := by
  let M := a.toAffineMap.linear.range
  let e := Homeomorph.subRight (a 0)
  have ha' (x : E) : a x = a.toAffineMap.linear x + a 0 := congrFun a.decomp x
  have hR : range a = e ⁻¹' (M : Set E) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x, ?_⟩
      change a.toAffineMap.linear x = a x - a 0
      rw [ha' x, add_sub_cancel_right]
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      change a.toAffineMap.linear x = z - a 0 at hx
      rw [ha' x, hx, sub_add_cancel]
  have hM : M ≠ ⊤ := fun h =>
    ha (a.toAffineMap.linear_injective_iff.mp (LinearMap.injective_iff_surjective.mpr
      (LinearMap.range_eq_top.mp h)))
  have hI : interior (M : Set E) = ∅ := not_nonempty_iff_eq_empty.mp fun h =>
    hM (M.eq_top_of_nonempty_interior' h)
  rw [hR, ← preimage_compl]
  exact ⟨M.isClosed_of_finiteDimensional.isOpen_compl.preimage e.continuous,
    (interior_eq_empty_iff_dense_compl.mp hI).preimage e.isOpenMap⟩

/-- A piecewise affine self-map has finite fibers on a dense open set of target values. -/
theorem IsPiecewiseAffine.exists_isOpen_dense_finite_fiber {f : E → E}
    (hf : IsPiecewiseAffine f) :
    ∃ U : Set E, IsOpen U ∧ Dense U ∧ ∀ y ∈ U, (f ⁻¹' {y}).Finite := by
  classical
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨_, S, hS⟩ := hf
  let I := {a : S // ¬ Function.Injective a.1}
  let U := ⋂ a : I, (range a.1.1)ᶜ
  have hU (a : I) : IsOpen (range a.1.1)ᶜ ∧ Dense (range a.1.1)ᶜ :=
    isOpen_dense_compl_range_affine_of_not_injective a.1.1 a.2
  refine ⟨U, isOpen_iInter_of_finite fun a => (hU a).1,
    dense_iInter_of_isOpen (fun a => (hU a).1) (fun a => (hU a).2), ?_⟩
  intro y hy
  have hF (a : S) : ((a : E →ᴬ[ℝ] E) ⁻¹' {y}).Finite := by
    by_cases hi : Function.Injective (a : E →ᴬ[ℝ] E)
    · exact (finite_singleton y).preimage hi.injOn
    · have h' : y ∉ range (a : E →ᴬ[ℝ] E) := mem_iInter.mp hy ⟨a, hi⟩
      refine finite_empty.subset fun x hx => (h' ?_).elim
      exact ⟨x, mem_singleton_iff.mp hx⟩
  refine (finite_iUnion hF).subset fun x hx => ?_
  obtain ⟨a, ha, he⟩ := hS x
  change f x = y at hx
  exact mem_iUnion.mpr ⟨⟨a, ha⟩, he.symm.trans hx⟩
