/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.PiecewiseAffine.Lipschitz
import Numlib.Analysis.Calculus.PiecewiseAffine.Polyhedral

/-!
# Polyhedral representation of piecewise affine maps

Section 4.2 of [facchinei2003finite] characterizes piecewise affine maps by polyhedral
subdivisions and derives global Lipschitz continuity and the polyhedral structure of
their ranges and fibers.
-/

open Set ConvexAnalysis
open scoped NNReal

namespace FacchineiPang.Chapter04

variable {n m : ℕ}

local notation "Rⁿ" => EuclideanSpace ℝ (Fin n)
local notation "Rᵐ" => EuclideanSpace ℝ (Fin m)

/-- **Proposition 4.2.1** of [facchinei2003finite]. A continuous map is piecewise affine
exactly when it agrees on each cell of a polyhedral subdivision with one of a finite
family of affine maps. -/
theorem proposition_4_2_1 {f : Rⁿ → Rᵐ} (hf : Continuous f) :
    IsPiecewiseAffine f ↔ ∃ (P : Finset (Set Rⁿ)) (S : Finset (Rⁿ →ᴬ[ℝ] Rᵐ)),
      IsPolyhedralSubdivision P ∧ ∀ C ∈ P, ∃ g ∈ S, EqOn f g C :=
  isPiecewiseAffine_iff_exists_polyhedralSubdivision hf

/-- **Proposition 4.2.2** of [facchinei2003finite]. The range and every fiber of a
piecewise affine map are finite unions of polyhedra and therefore closed. The map is
globally Lipschitz. In (b), the point indexing the fiber lies in the codomain. -/
theorem proposition_4_2_2 {f : Rⁿ → Rᵐ} (hf : IsPiecewiseAffine f) :
    (PiecewisePolyhedral (range f) ∧ IsClosed (range f)) ∧
    (∀ q : Rᵐ, PiecewisePolyhedral (f ⁻¹' {q}) ∧ IsClosed (f ⁻¹' {q})) ∧
    ∃ L : ℝ≥0, LipschitzWith L f :=
  ⟨⟨hf.piecewisePolyhedral_range, hf.piecewisePolyhedral_range.isClosed⟩,
    fun q => ⟨hf.piecewisePolyhedral_preimage_singleton q,
      (hf.piecewisePolyhedral_preimage_singleton q).isClosed⟩,
    hf.exists_lipschitzWith⟩

end FacchineiPang.Chapter04
