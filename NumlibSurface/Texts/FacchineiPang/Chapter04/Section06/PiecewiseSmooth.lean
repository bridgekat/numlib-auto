/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Existence

/-!
# Bouligand and limiting Jacobians of piecewise smooth maps

Section 4.6 of [facchinei2003finite] describes the first-order behavior of
a piecewise smooth map through its active and locally effective pieces.
-/

open Set Filter Topology
open scoped NNReal

namespace FacchineiPang.Chapter04

variable {m n k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- **Lemma 4.6.1** of [facchinei2003finite]. A piecewise smooth map is
Bouligand differentiable, and its derivative is a piecewise linear selection
of the active Jacobians. -/
theorem lemma_4_6_1 {G : E → F} {P : Fin k → E → F} {U : Set E} {a : E}
    (hG : IsPiecewiseC1WithOn G P U) (hU : IsOpen U) (ha : a ∈ U) :
    (∀ x ∈ U, HasBouligandDerivativeAt G (bouligandDerivative G x) x) ∧
      IsPiecewiseLinear (bouligandDerivative G a) ∧
      ∀ d, ∃ i ∈ activePieces G P a, bouligandDerivative G a d = fderiv ℝ (P i) a d := by
  have hP (x : E) (hx : x ∈ U) (i : Fin k) : HasFDerivAt (P i) (fderiv ℝ (P i) x) x :=
    ((hG.2 i x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt_one.hasFDerivAt
  exact ⟨fun x hx ↦ (hG.hasBouligandDerivativeAt hU hx (hP x hx)).1,
    hG.isPiecewiseLinear_bouligandDerivative hU ha (hP a ha),
    (hG.hasBouligandDerivativeAt hU ha (hP a ha)).2⟩

/-- **Definition 4.6.2** of [facchinei2003finite]. The limiting Jacobian, also called
the B-subdifferential, consists of limits of classical Jacobians along convergent
sequences of differentiability points in the domain. -/
noncomputable abbrev definition_4_6_2 (U : Set E) (G : E → F) (a : E) :=
  limitingJacobianWithin G U a

/-- Rademacher differentiability and a local Lipschitz estimate give a nonempty
B-subdifferential at an interior point. -/
theorem definition_4_6_2_nonempty {U : Set E} {G : E → F} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hG : ∃ W ∈ 𝓝 a, ∃ K : ℝ≥0, LipschitzOnWith K G W) :
    (definition_4_6_2 U G a).Nonempty := by
  obtain ⟨W, hW, _, hK⟩ := hG
  exact limitingJacobianWithin_nonempty_of_lipschitzOnWith hU ha hW hK

/-- **Lemma 4.6.3** of [facchinei2003finite]. The limiting Jacobian is the image of
the locally effective pieces under differentiation at the base point. It contains
the limiting Jacobian of the Bouligand derivative at zero. -/
theorem lemma_4_6_3 {G : E → F} {P : Fin k → E → F} {U : Set E} {a : E}
    (hG : IsPiecewiseC1WithOn G P U) (hU : IsOpen U) (ha : a ∈ U) :
    definition_4_6_2 univ (bouligandDerivative G a) 0 ⊆ definition_4_6_2 U G a ∧
      definition_4_6_2 U G a =
        (fun i ↦ fderiv ℝ (P i) a) '' locallyEffectivePieces G P U a :=
  ⟨hG.limitingJacobian_bouligandDerivative_subset hU ha, hG.limitingJacobianWithin_eq hU ha⟩

end FacchineiPang.Chapter04
