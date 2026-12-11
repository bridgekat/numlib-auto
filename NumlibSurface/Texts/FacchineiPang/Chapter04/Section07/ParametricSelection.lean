/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.ParametricSelection
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section07

/-!
# Joint piecewise smoothness of the parametric projector

The relevant constant-rank condition varies both the primal point and the
parameter. A fixed-parameter condition does not suffice, as Example 4.7.4 shows.
-/

open Constrained Filter Metric Set
open scoped ContDiff NNReal Topology

namespace FacchineiPang.Chapter04

variable {n m k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin k)

/-- **Theorem 4.7.5** of [facchinei2003finite], with constant rank over
a joint feasible neighborhood. The projector is a finite C¹ selection and
is jointly Lipschitz on a neighborhood of the reference argument. -/
theorem theorem_4_7_5 (g : Fin m → E × P → ℝ)
    (hcs : ∀ p j, Continuous (fun y => g j (y, p)))
    (hcv : ∀ p j, ConvexOn ℝ univ (fun y => g j (y, p))) (q : E × P)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (bestApprox (equation_4_7_1 g q.2) q.1, q.2))
    (hM : IsMFCQPoint (fun (i : Fin 0) _ => i.elim0) (fun j y => g j (y, q.2))
      (bestApprox (equation_4_7_1 g q.2) q.1))
    (hC : IsJointInequalityCRCQPoint g (bestApprox (equation_4_7_1 g q.2) q.1, q.2)) :
    let Y := fun w : E × P => bestApprox (equation_4_7_1 g w.2) w.1
    ∃ (U : Set (E × P)) (h : Finset (Fin m) → E × P → E),
      IsOpen U ∧ q ∈ U ∧ IsPiecewiseC1WithOn Y h U ∧
      ∃ r > (0 : ℝ), ball q r ⊆ U ∧ ∃ C : ℝ≥0, LipschitzOnWith C Y (ball q r) := by
  obtain ⟨U, h, hU, hq, hpc⟩ :=
    exists_open_piecewiseC1_parametricInequalityProjector g hcs hcv q hg hM hC
  exact ⟨U, h, hU, hq, hpc, hpc.exists_lipschitzOnWith hU hq⟩

/-- The same conclusion on an open parameter domain, with all slice
assumptions imposed only on that domain. -/
theorem theorem_4_7_5_on {D : Set P} (hD : IsOpen D) (g : Fin m → E × P → ℝ)
    (hcs : ∀ p ∈ D, ∀ j, Continuous (fun y => g j (y, p)))
    (hcv : ∀ p ∈ D, ∀ j, ConvexOn ℝ univ (fun y => g j (y, p)))
    (q : E × P) (hq : q.2 ∈ D)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (bestApprox (equation_4_7_1 g q.2) q.1, q.2))
    (hM : IsMFCQPoint (fun (i : Fin 0) _ => i.elim0) (fun j y => g j (y, q.2))
      (bestApprox (equation_4_7_1 g q.2) q.1))
    (hC : IsJointInequalityCRCQPoint g (bestApprox (equation_4_7_1 g q.2) q.1, q.2)) :
    let Y := fun w : E × P => bestApprox (equation_4_7_1 g w.2) w.1
    ∃ (U : Set (E × P)) (h : Finset (Fin m) → E × P → E),
      U ⊆ Prod.snd ⁻¹' D ∧ IsOpen U ∧ q ∈ U ∧ IsPiecewiseC1WithOn Y h U ∧
      ∃ r > (0 : ℝ), ball q r ⊆ U ∧ ∃ C : ℝ≥0, LipschitzOnWith C Y (ball q r) := by
  classical
  let G (j : Fin m) (w : E × P) := if w.2 ∈ D then g j w else g j (w.1, q.2)
  let y := bestApprox (equation_4_7_1 g q.2) q.1
  let z := (y, q.2)
  have hSlice (p : P) (hp : p ∈ D) (j : Fin m) :
      (fun y => G j (y, p)) = fun y => g j (y, p) := funext fun _ => ite_eq_left hp
  have hSlice' (p : P) (hp : p ∉ D) (j : Fin m) :
      (fun y => G j (y, p)) = fun y => g j (y, q.2) := funext fun _ => ite_eq_right hp
  have hBest (w : E × P) (hw : w.2 ∈ D) :
      bestApprox (equation_4_7_1 G w.2) w.1 = bestApprox (equation_4_7_1 g w.2) w.1 := by
    have he : equation_4_7_1 G w.2 = equation_4_7_1 g w.2 := by
      ext v
      simp only [equation_4_7_1, G, hw, ite_true, mem_ofPred_eq]
    rw [he]
  have hC₁ (p : P) (j : Fin m) : Continuous (fun y => G j (y, p)) := by
    by_cases hp : p ∈ D
    · exact (hSlice p hp j).symm ▸ hcs p hp j
    · exact (hSlice' p hp j).symm ▸ hcs q.2 hq j
  have hC₂ (p : P) (j : Fin m) : ConvexOn ℝ univ (fun y => G j (y, p)) := by
    by_cases hp : p ∈ D
    · exact (hSlice p hp j).symm ▸ hcv p hp j
    · exact (hSlice' p hp j).symm ▸ hcv q.2 hq j
  have hevent : ∀ᶠ w : E × P in 𝓝 z, w.2 ∈ D :=
    continuous_snd.continuousAt.tendsto.eventually (hD.mem_nhds hq)
  have hgd (j : Fin m) : ContDiffAt ℝ 2 (G j) z :=
    (hg j).congr_of_eventuallyEq (hevent.mono fun w hw => ite_eq_left hw)
  have heq : (fun j y => G j (y, q.2)) = fun j y => g j (y, q.2) := funext (hSlice q.2 hq)
  have hM' : IsMFCQPoint (fun (i : Fin 0) _ => i.elim0) (fun j y => G j (y, q.2)) y :=
    heq.symm ▸ hM
  have hegrad (w : E × P) (hw : w.2 ∈ D) (j : Fin m) :
      partialGradient (G j) w = partialGradient (g j) w := by
    unfold partialGradient
    rw [hSlice w.2 hw j]
  have hJoint : IsJointInequalityCRCQPoint G z := by
    have hs : Tendsto (id : E × P → E × P) (𝓝[{w | ∀ j, G j w ≤ 0}] z)
        (𝓝[{w | ∀ j, g j w ≤ 0}] z) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hevent.filter_mono nhdsWithin_le_nhds,
        (self_mem_nhdsWithin : ∀ᶠ w in 𝓝[{u | ∀ j, G j u ≤ 0}] z, ∀ j, G j w ≤ 0)]
        with w hw h
      simpa only [G, hw, ite_true, id_eq] using h
    refine ⟨fun j => by simpa only [z, G, hq, ite_true] using hC.1 j, ?_⟩
    filter_upwards [hs.eventually hC.2, hevent.filter_mono nhdsWithin_le_nhds] with w h hw J hJ
    have heq₀ : (fun j : J => partialGradient (G j) z) = fun j : J => partialGradient (g j) z :=
      funext fun j => hegrad z hq j
    have heq₁ : (fun j : J => partialGradient (G j) w) = fun j : J => partialGradient (g j) w :=
      funext fun j => hegrad w hw j
    rw [heq₀, heq₁]
    apply h J
    simpa only [z, G, hq, ite_true] using hJ
  obtain ⟨U, h, ho, hqU, hpc, -⟩ := theorem_4_7_5 G hC₁ hC₂ q
    (by simpa only [hBest q hq] using hgd) (by simpa only [hBest q hq] using hM')
      (by simpa only [hBest q hq] using hJoint)
  let W := U ∩ Prod.snd ⁻¹' D
  have hWo : IsOpen W := ho.inter (hD.preimage continuous_snd)
  have hqW : q ∈ W := ⟨hqU, hq⟩
  have hW : IsPiecewiseC1WithOn (fun w : E × P => bestApprox (equation_4_7_1 g w.2) w.1)
      h W := by
    refine ⟨⟨(hpc.1.1.mono (show W ⊆ U from inter_subset_left)).congr
      (fun w hw => (hBest w hw.2).symm), fun w hw => ?_⟩, fun J => (hpc.2 J).mono inter_subset_left⟩
    obtain ⟨J, hJ⟩ := hpc.1.2 w hw.1
    exact ⟨J, (hBest w hw.2).symm.trans hJ⟩
  exact ⟨W, h, inter_subset_right, hWo, hqW, hW, hW.exists_lipschitzOnWith hWo hqW⟩

end FacchineiPang.Chapter04
