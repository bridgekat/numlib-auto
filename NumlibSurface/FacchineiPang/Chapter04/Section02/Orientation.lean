/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coherent orientation

Section 4.2.1 of [facchinei2003finite] gives the determinant-sign condition for a
piecewise affine map and derives norm-coercivity and finiteness of its fibers.
-/

open Set Filter Bornology

namespace FacchineiPang.Chapter04

variable {n : ℕ}

local notation "Rⁿ" => EuclideanSpace ℝ (Fin n)

/-- **Definition 4.2.3** of [facchinei2003finite]. A piecewise affine map is coherently
oriented when its affine pieces can be chosen to have the same nonzero determinant sign. -/
abbrev definition_4_2_3 (f : Rⁿ → Rⁿ) : Prop := IsCoherentlyOriented f

/-- **Proposition 4.2.6** of [facchinei2003finite]. A coherently oriented map is
norm-coercive and has finite fibers. -/
theorem proposition_4_2_6 {f : Rⁿ → Rⁿ} (hf : definition_4_2_3 f) :
    Tendsto (fun x => ‖f x‖) (cobounded Rⁿ) atTop ∧
      ∀ q : Rⁿ, (f ⁻¹' {q}).Finite :=
  ⟨hf.tendsto_norm_cobounded_atTop, hf.finite_preimage_singleton⟩

end FacchineiPang.Chapter04
