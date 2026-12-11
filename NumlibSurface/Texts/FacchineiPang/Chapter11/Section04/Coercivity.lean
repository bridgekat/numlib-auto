/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Graph

/-!
# Complementary coercivity

This file formalizes the complementary coercivity and existence results
of §11.4.1 of [facchinei2003finite].
-/

open Set Filter Topology
open Complementarity Complementarity.InteriorPoint
open scoped Topology

namespace FacchineiPang.Chapter11

variable {ι Z W : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × Z

section Coercivity

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup W]

/-- The full norm-coercivity condition of Equation (11.4.6) in
[facchinei2003finite]. -/
def equation_11_4_6 (H : E → W) : Prop :=
  ∀ p : ℕ → E, (∀ k, p k ∈ domain ι Z) →
    Tendsto (fun k => ‖p k‖) atTop atTop → Tendsto (fun k => ‖H (p k)‖) atTop atTop

omit [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] in
/-- Full norm coercivity implies complementary coercivity. -/
theorem equation_11_4_6.isComplementarilyCoercive {H : E → W}
    (h : equation_11_4_6 H) : IsComplementarilyCoercive H := by
  intro r
  rw [isBounded_iff_forall_norm_le]
  by_contra! hu
  choose p hp hpn using fun k : ℕ => hu k
  have ht : Tendsto (fun k => ‖p k‖) atTop atTop :=
    tendsto_atTop_mono (fun k => (hpn k).le) tendsto_natCast_atTop_atTop
  obtain ⟨k, hk⟩ := ((h p (fun k => (hp k).1) ht).eventually_ge_atTop (r + 1)).exists
  linarith only [hk, (hp k).2.2]

/-- Lemma 11.4.6 of [facchinei2003finite]. The (CC) sequence condition
gives compact preimages for the interior-point map. -/
theorem lemma_11_4_6 [DecidableEq ι] {H : E → W}
    (hH : ContinuousOn H (domain ι Z))
    (hCC : ∀ (α : Finset ι) (p : ℕ → E), (∀ k, p k ∈ domain ι Z) →
      Bornology.IsBounded (range (fun k => selectCoordinates α (p k).1 (p k).2.1)) →
      Tendsto (fun k => ‖(selectCoordinates αᶜ (p k).1 (p k).2.1, (p k).2.2)‖)
        atTop atTop → Tendsto (fun k => ‖H (p k)‖) atTop atTop) :
    IsProperOver ((domain ι Z).domRestrict (interiorMap H)) (target ι W) :=
  ((isComplementarilyCoercive_iff_sequences H).mpr hCC).isProperOver hH

end Coercivity

/-- Proposition 11.4.7 of [facchinei2003finite]. For the NCP graph equation,
(CC) is exactly norm coercivity of the minimum residual. A continuous
uniformly P function has this property. -/
theorem proposition_11_4_7 {F : V → V} (hF : ContinuousOn F (nonnegOrthant ι)) :
    (IsComplementarilyCoercive (fun p : V × V × EuclideanSpace ℝ (Fin 0) =>
        p.2.1 - F p.1) ↔ IsNormCoerciveOn (fun x => coordMin x (F x)) (nonnegOrthant ι)) ∧
      (ProductVI.IsUniformlyPOn F (nonnegOrthant ι) →
        IsComplementarilyCoercive (fun p : V × V × EuclideanSpace ℝ (Fin 0) =>
          p.2.1 - F p.1)) :=
  ⟨isComplementarilyCoercive_graph_iff hF, fun hP =>
    (isComplementarilyCoercive_graph_iff hF).mpr (isNormCoerciveOn_min_of_uniformlyP hF hP)⟩

end FacchineiPang.Chapter11
