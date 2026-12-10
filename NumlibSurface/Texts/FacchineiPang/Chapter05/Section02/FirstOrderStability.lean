/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Equation.StabilityDegree
import Numlib.Analysis.Variational.Equation.StrictApproximation
import Numlib.Topology.Degree.IndexApproximation
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section02.Regularity

/-!
# First-order approximations and stability
-/

open Asymptotics Filter Metric Set Topology

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 5.2.15(a)** of [facchinei2003finite]. A first-order
approximant of a stable equation at a zero of nonzero local index
is stable there. Continuity on the domain suffices. -/
theorem proposition_5_2_15_a (d : BrouwerDegree E) {D : Set E} {H h : E → E} {a : E}
    (hH : ContinuousOn H D) (hh : ContinuousOn h D)
    (hFOA : (fun x => h x - H x) =o[𝓝 a] (fun x => x - a))
    (hs : definition_5_2_3_stable D H a) (hind : d.index H a ≠ 0) :
    definition_5_2_3_stable D h a := by
  have ha : H a = 0 := hs.1.1.1
  obtain ⟨U, hU⟩ := hs.1.1.2
  have hD : D ∈ 𝓝 a := mem_of_superset (hU.isOpen.mem_nhds hU.mem)
    (subset_closure.trans hU.closure_subset)
  obtain ⟨c, hc, hb⟩ := (hs.isEquationRegularZero hH).eventually_error_bound hH
  have hlarge : ∀ᶠ x in 𝓝 a, c⁻¹ * ‖x - a‖ ≤ ‖H x - H a‖ := by
    filter_upwards [hb] with x hx
    rw [ha, sub_zero, ← div_eq_inv_mul, div_le_iff₀ hc, mul_comm]
    exact hx
  have ⟨heq, _, hIndex⟩ := d.index_eq_of_firstOrderApproximation hU.isOpen hU.mem
    (hh.mono hU.closure_subset) (hH.mono hU.closure_subset) hFOA (inv_pos.mpr hc) hlarge
  refine BrouwerDegree.isEquationStableZero_of_index_ne_zero (d := d) hD hh (heq.trans ha) ?_
    (hIndex.symm ▸ hind)
  let η := (2 * c)⁻¹
  have hη : 0 < η := by positivity
  refine ⟨2 * c, by positivity, ?_⟩
  filter_upwards [hb, hFOA.bound hη] with x hx he
  have ht : ‖H x‖ ≤ ‖h x‖ + ‖h x - H x‖ := by
    have heq : H x = h x - (h x - H x) := by abel
    calc
      ‖H x‖ = ‖h x - (h x - H x)‖ := congrArg norm heq
      _ ≤ _ := norm_sub_le _ _
  have hhx := hx.trans (mul_le_mul_of_nonneg_left
    (ht.trans (add_le_add le_rfl he)) hc.le)
  have hηc : c * η = 1 / 2 := by dsimp only [η]; field_simp
  rw [mul_add, ← mul_assoc c η, hηc] at hhx
  linarith only [hhx]

/-- **Proposition 5.2.15(b)** of [facchinei2003finite]. Strong stability
is preserved under a strong first-order approximation. Such an
approximation has the same value at the base point and the error has
zero strict Fréchet derivative there. -/
theorem proposition_5_2_15_b {D : Set E} {H h : E → E} {a : E}
    (hH : ContinuousOn H D) (hh : ContinuousOn h D) (heq : h a = H a)
    (hFOA : HasStrictFDerivAt (fun x => h x - H x) (0 : E →L[ℝ] E) a) :
    definition_5_2_6 D H a ↔ definition_5_2_6 D h a := by
  refine ⟨fun hSt =>
    hSt.of_hasStrictFDerivAt_sub_zero hH hh (heq.trans hSt.1.1) hFOA, fun hSt => ?_⟩
  have hRev : HasStrictFDerivAt (fun x => H x - h x) (0 : E →L[ℝ] E) a := by
    have hNeg := hFOA.neg
    change HasStrictFDerivAt (fun x => -(h x - H x)) (- (0 : E →L[ℝ] E)) a at hNeg
    simpa only [neg_sub, neg_zero] using hNeg
  exact hSt.of_hasStrictFDerivAt_sub_zero hh hH (heq.symm.trans hSt.1.1) hRev

end FacchineiPang.Chapter05
