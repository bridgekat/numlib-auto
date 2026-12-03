/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity

/-!
# Implicit and multi-vertical complementarity

Implicit complementarity adds an equation in the two complementary vectors and additional
free variables. Multi-vertical complementarity uses a finite family of field values with
at least one zero in each coordinate.
-/

namespace Complementarity

/-- Implicit conic complementarity requires the field equation and an orthogonal pair in
the cone and its dual. -/
def IsImplicitSolution {V Z W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Zero W]
    (K : Set V) (F : V × V × Z → W) (x y : V) (z : Z) : Prop :=
  F (x, y, z) = 0 ∧ IsSolution K (fun _ => y) x

/-- A multi-vertical complementarity solution is in the domain, all values are nonnegative,
and at each coordinate some field value vanishes. -/
def IsMultiVerticalSolution {X I J : Type*} (D : Set X) (F : I → X → J → ℝ) (x : X) : Prop :=
  x ∈ D ∧ ∀ j, (∀ i, 0 ≤ F i x j) ∧ ∃ i, F i x j = 0

/-- The multi-vertical problem is the zero equation of the coordinatewise minimum over
the nonempty finite family. -/
theorem isMultiVerticalSolution_iff_inf'_eq_zero {X I J : Type*} [Fintype I] [Nonempty I]
    {D : Set X} {F : I → X → J → ℝ} {x : X} :
    IsMultiVerticalSolution D F x ↔
      x ∈ D ∧ ∀ j, Finset.univ.inf' Finset.univ_nonempty (fun i => F i x j) = 0 := by
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  constructor
  · rintro ⟨hpos, i, hi⟩
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ i)).trans_eq hi
    · rw [Finset.le_inf'_iff]
      exact fun k _ => hpos k
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => F i x j)
    exact ⟨fun k => h ▸ Finset.inf'_le _ (Finset.mem_univ k), ⟨i, hi.symm.trans h⟩⟩

end Complementarity
