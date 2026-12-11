/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Instances.EReal.Lemmas
import Numlib.Analysis.Variational.Inequality.Sensitivity.CoerciveStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section05.SolutionBoundedness

/-!
# Solution-set stability under radial coercivity
-/

open Bornology Filter Set
open scoped Topology

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Corollary 5.5.12** of [facchinei2003finite]. A bounded weak radial
sublevel gives localized solvability under small weighted perturbations.
The proof uses a compact feasible truncation. A bounded set's preimage
under the projector can be unbounded. -/
theorem corollary_5_5_12 {K : Set E} {F : E → E} {u : E}
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K) (hu : u ∈ K)
    (hb : IsBounded {x ∈ K | inner ℝ (F x) (x - u) ≤ 0}) :
    HasVariationalInequalityPerturbationExistence K F (fun x => 1 + ‖x‖) :=
  hasVariationalInequalityPerturbationExistence_of_isBounded_radial_nonpos hcl hK hF hu hb

/-- **Proposition 5.5.13** of [facchinei2003finite]. A positive asymptotic
radial lower bound and pointwise semiregularity imply stability of the VI.
The extended-real liminf permits a radial pairing that grows faster than
linearly. -/
theorem proposition_5_5_13 {K : Set E} {F : E → E} {u : E} (hcl : IsClosed K)
    (hK : Convex ℝ K) (hF : Continuous F) (hu : u ∈ K)
    (hr : 0 < liminf (fun x => (↑(inner ℝ (F x) (x - u) / ‖x‖) : EReal)) (cocompact E ⊓ 𝓟 K))
    (hs : pointwiseSemiregular K F) : definition_5_5_1_stable K F := by
  obtain ⟨c, hc, hclim⟩ := EReal.exists_between_coe_real hr
  have hcpos : 0 < c := by exact_mod_cast hc
  apply isVariationalInequalityStable_of_eventually_radial_gt_of_pointwiseSemiregular
    hcl hK hF hu hcpos _ hs
  have hxpos : ∀ᶠ x in cocompact E ⊓ 𝓟 K, 0 < ‖x‖ :=
    (tendsto_norm_cocompact_atTop.eventually_gt_atTop (0 : ℝ)).filter_mono inf_le_left
  filter_upwards [eventually_lt_of_lt_liminf hclim, hxpos] with x hx hnx
  have he : c < inner ℝ (F x) (x - u) / ‖x‖ := EReal.coe_lt_coe_iff.mp hx
  exact (lt_div_iff₀ hnx).mp he

end FacchineiPang.Chapter05
