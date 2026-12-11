/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.FDeriv.LocalHomeomorphism

/-!
# Local homeomorphisms and Lipschitz inverses

Section 2.1.2 of [facchinei2003finite] characterizes local Lipschitz inverses
by distance bounds, differentiability, and limits of normalized secants.
-/

open Set Filter Metric
open scoped Topology NNReal

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Definition 2.1.9(a)** of [facchinei2003finite]. Some open neighborhood of the point
in the domain is mapped homeomorphically onto its image. -/
abbrev definition_2_1_9_a (D : Set E) (f : E → E) (x : E) : Prop :=
  IsLocalHomeomorphAtOn D f x

/-- **Definition 2.1.9(b)** of [facchinei2003finite]. Both the local homeomorphism and
its inverse on the image are Lipschitz. -/
abbrev definition_2_1_9_b (D : Set E) (f : E → E) (x : E) : Prop :=
  IsLocallyLipschitzHomeomorphAtOn D f x

/-- **Definition 2.1.9(c)** of [facchinei2003finite]. A global Lipschitz homeomorphism
is a homeomorphism of the entire Euclidean space with both directions Lipschitz. -/
abbrev definition_2_1_9_c (f : E → E) : Prop :=
  IsGloballyLipschitzHomeomorphism f

/-- **Proposition 2.1.12** of [facchinei2003finite]. A continuous injection on an open
domain is locally a homeomorphism onto its image. -/
theorem proposition_2_1_12 {D : Set E} {f : E → E} (hD : IsOpen D)
    (hF : ContinuousOn f D) (hI : InjOn f D) {x : E} (hx : x ∈ D) :
    definition_2_1_9_a D f x :=
  isLocalHomeomorphAtOn_of_continuousOn_injOn hD hF hI hx

/-- **Corollary 2.1.13** of [facchinei2003finite]. A locally Lipschitz map has a locally
Lipschitz inverse on its image exactly when a positive lower Lipschitz bound holds. -/
theorem corollary_2_1_13 {D : Set E} {f : E → E} (hD : IsOpen D) {x : E} (hx : x ∈ D) :
    definition_2_1_9_b D f x ↔
      (∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U) ∧
      ∃ U, IsOpen U ∧ x ∈ U ∧
        ∃ c : ℝ, 0 < c ∧ ∀ y ∈ U, ∀ z ∈ U, c * ‖y - z‖ ≤ ‖f y - f z‖ := by
  simpa only [dist_eq_norm] using isLocallyLipschitzHomeomorphAtOn_iff (f := f) hD hx

/-- **Proposition 2.1.14** of [facchinei2003finite]. A strict Fréchet derivative is
nonsingular exactly when the map has a locally Lipschitz inverse on its image. -/
theorem proposition_2_1_14 {D : Set E} {f : E → E} {x : E} {L : E →L[ℝ] E}
    (hD : IsOpen D) (hx : x ∈ D) (h : HasStrictFDerivAt f L x) :
    Function.Injective L ↔ definition_2_1_9_b D f x :=
  (h.isLocallyLipschitzHomeomorphAtOn_iff hD hx).symm

/-- Secant limits $\Delta f(x)$ from §2.1.2 of [facchinei2003finite]. -/
noncomputable abbrev deltaPhi (f : E → E) (x : E) : Set E :=
  normalizedSecantLimits f x

/-- **Proposition 2.1.15** of [facchinei2003finite]. For a locally Lipschitz map,
having a locally Lipschitz inverse on its image is equivalent to zero being absent
from the secant limits. -/
theorem proposition_2_1_15 {f : E → E} {x : E}
    (h : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U) :
    definition_2_1_9_b univ f x ↔ 0 ∉ deltaPhi f x :=
  isLocallyLipschitzHomeomorphAtOn_univ_iff_zero_notMem_normalizedSecantLimits h

end FacchineiPang.Chapter02
