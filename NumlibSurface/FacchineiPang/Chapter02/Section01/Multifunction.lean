/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Topology.Semicontinuity.SetLimits

/-!
# Set-valued maps

Section 2.1.3 of [facchinei2003finite] relates closedness and hemicontinuity to the inner
and outer limits of a multifunction. The limits use extended distances, so the empty value
has infinite distance from every point.
-/

namespace FacchineiPang.Chapter02

open Multifunction

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Definition 2.1.16(a)** of [facchinei2003finite]. A limit of graph points whose first
coordinate converges to $x$ must have its second coordinate in the value at $x$. -/
abbrev definition_2_1_16_a (Φ : E → Set E) (x : E) : Prop := IsClosedAt Φ x

/-- **Definition 2.1.16(b)** of [facchinei2003finite]. Near $x$, the union of the values of
the multifunction is bounded. -/
abbrev definition_2_1_16_b (Φ : E → Set E) (x : E) : Prop := LocallyBoundedAt Φ x

/-- **Definition 2.1.16(c)** of [facchinei2003finite]. Lower semicontinuity of a multifunction
is lower hemicontinuity in Mathlib's terminology. -/
abbrev definition_2_1_16_c (Φ : E → Set E) (x : E) : Prop := LowerHemicontinuousAt Φ x

/-- **Definition 2.1.16(d)** of [facchinei2003finite]. Upper semicontinuity of a multifunction
is upper hemicontinuity in Mathlib's terminology. -/
abbrev definition_2_1_16_d (Φ : E → Set E) (x : E) : Prop := UpperHemicontinuousAt Φ x

/-- **Definition 2.1.16(e)** of [facchinei2003finite]. Continuity at a point comprises both
hemicontinuity conditions there. -/
def definition_2_1_16_e (Φ : E → Set E) (x : E) : Prop :=
  LowerHemicontinuousAt Φ x ∧ UpperHemicontinuousAt Φ x

/-- **Definition 2.1.16(f)** of [facchinei2003finite]. Closedness on a set requires the ambient
closedness condition at each point of the set. -/
def definition_2_1_16_f (Φ : E → Set E) (S : Set E) : Prop :=
  ∀ x ∈ S, IsClosedAt Φ x

/-- **Definition 2.1.16(g)** of [facchinei2003finite]. Continuity on a set requires the ambient
continuity condition at each point of the set. -/
def definition_2_1_16_g (Φ : E → Set E) (S : Set E) : Prop :=
  ∀ x ∈ S, definition_2_1_16_e Φ x

/-- Lower semicontinuity on a set in **Definition 2.1.16(g)** of [facchinei2003finite]. -/
def definition_2_1_16_g_lower (Φ : E → Set E) (S : Set E) : Prop :=
  ∀ x ∈ S, LowerHemicontinuousAt Φ x

/-- Upper semicontinuity on a set in **Definition 2.1.16(g)** of [facchinei2003finite]. -/
def definition_2_1_16_g_upper (Φ : E → Set E) (S : Set E) : Prop :=
  ∀ x ∈ S, UpperHemicontinuousAt Φ x

variable {Φ : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
  {x : EuclideanSpace ℝ (Fin n)}

/-- **Proposition 2.1.17(a)** of [facchinei2003finite]. Lower hemicontinuity is equality
of the inner limit and the value. It suffices that the value at the base point is closed. -/
theorem proposition_2_1_17_a (hc : ∀ z, IsClosed (Φ z)) :
    definition_2_1_16_c Φ x ↔ innerLimit Φ x = Φ x :=
  lowerHemicontinuousAt_iff_innerLimit_eq (hc x)

/-- **Proposition 2.1.17(b)** of [facchinei2003finite]. Closedness is equality of the outer
limit and the value. -/
theorem proposition_2_1_17_b (_hc : ∀ z, IsClosed (Φ z)) :
    definition_2_1_16_a Φ x ↔ outerLimit Φ x = Φ x :=
  isClosedAt_iff_outerLimit_eq

/-- **Proposition 2.1.17(c)** of [facchinei2003finite]. A continuous closed-valued
multifunction has a limit. Local boundedness suffices for the converse. -/
theorem proposition_2_1_17_c (hc : ∀ z, IsClosed (Φ z)) :
    (definition_2_1_16_e Φ x → innerLimit Φ x = outerLimit Φ x) ∧
      (definition_2_1_16_b Φ x → innerLimit Φ x = outerLimit Φ x → definition_2_1_16_e Φ x) :=
  ⟨fun h => innerLimit_eq_outerLimit_of_hemicontinuousAt (hc x) h.1 h.2,
    hemicontinuousAt_of_innerLimit_eq_outerLimit (hc x)⟩

end FacchineiPang.Chapter02
