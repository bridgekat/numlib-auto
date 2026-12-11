/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Convex
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Piecewise

/-!
# Semismooth functions and their calculus
-/

open Filter Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter07

variable {n m p k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- **Definition 7.4.2** of [facchinei2003finite], semismoothness at a
point of an open domain. The radial error estimate uses the equivalent
little-o form given after the definition. -/
abbrev definition_7_4_2_semismooth (G : E → F) (a : E) : Prop :=
  IsSemismoothAt G a

/-- **Definition 7.4.2** of [facchinei2003finite], strong semismoothness,
expressed by an eventual quadratic bound on the radial error. -/
abbrev definition_7_4_2_stronglySemismooth (G : E → F) (a : E) : Prop :=
  IsStronglySemismoothAt G a

/-- **Proposition 7.4.4** of [facchinei2003finite]. Composition preserves both
semismoothness and strong semismoothness, also for vector-valued outer maps. -/
theorem proposition_7_4_4 {G : E → F} {g : F → EuclideanSpace ℝ (Fin p)} {a : E} :
    (IsSemismoothAt G a → IsSemismoothAt g (G a) → IsSemismoothAt (g ∘ G) a) ∧
      (IsStronglySemismoothAt G a → IsStronglySemismoothAt g (G a) →
        IsStronglySemismoothAt (g ∘ G) a) :=
  ⟨fun hG hg ↦ hg.comp hG, fun hG hg ↦ hg.comp hG⟩

/-- **Proposition 7.4.5(a)** of [facchinei2003finite]. A continuously
differentiable function is semismooth. -/
theorem proposition_7_4_5_a {g : E → ℝ} {a : E} (h : ContDiffAt ℝ 1 g a) :
    IsSemismoothAt g a :=
  h.isSemismoothAt

/-- **Proposition 7.4.5(b)** of [facchinei2003finite]. A continuously
differentiable function with a locally Lipschitz derivative is strongly semismooth. -/
theorem proposition_7_4_5_b {g : E → ℝ} {a : E} {U : Set E} {K : ℝ≥0}
    (h : ContDiffAt ℝ 1 g a) (hU : U ∈ 𝓝 a) (hLip : LipschitzOnWith K (fderiv ℝ g) U) :
    IsStronglySemismoothAt g a :=
  h.isStronglySemismoothAt_of_lipschitzOnWith_fderiv hU hLip

/-- **Proposition 7.4.5(c)** of [facchinei2003finite]. A scalar function
convex on an open neighborhood is semismooth at the base point. -/
theorem proposition_7_4_5_c {g : E → ℝ} {a : E} {U : Set E}
    (hU : IsOpen U) (ha : a ∈ U) (h : ConvexOn ℝ U g) : IsSemismoothAt g a :=
  h.isSemismoothAt_of_isOpen hU ha

/-- **Proposition 7.4.6** of [facchinei2003finite]. A continuous finite
selection of semismooth pieces is semismooth. -/
theorem proposition_7_4_6 {G : E → F} {P : Fin k → E → F} {U : Set E} {a : E}
    (hG : IsFiniteSelectionOn G P U) (hU : IsOpen U) (ha : a ∈ U)
    (hP : ∀ i, IsSemismoothAt (P i) a) : IsSemismoothAt G a :=
  hG.isSemismoothAt hU ha hP

/-- **Proposition 7.4.7** of [facchinei2003finite]. Piecewise affine maps
are strongly semismooth. -/
theorem proposition_7_4_7 {G : E → F} (hG : IsPiecewiseAffine G) (a : E) :
    IsStronglySemismoothAt G a :=
  hG.isStronglySemismoothAt a

end FacchineiPang.Chapter07
