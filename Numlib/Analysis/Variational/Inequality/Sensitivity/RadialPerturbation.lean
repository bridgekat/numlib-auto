/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Coercivity
import Numlib.Analysis.Variational.Inequality.Sensitivity.Perturbation

/-!
# Uniform perturbation existence from radial homotopy isolation
-/

open Bornology Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K U : Set E} {F : E → E} {a : E}

/-- If the radial homotopy has no solution on the frontier of a bounded
open set containing its anchor, small localized continuous field
perturbations have solutions inside the open set. -/
theorem exists_pos_forall_exists_variationalInequalitySolution_of_radialHomotopy_frontier
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hU : IsOpen U) (hb : IsBounded U) (haK : a ∈ K) (haU : a ∈ U)
    (hfront : ∀ x ∈ frontier U, ∀ t ∈ Icc (0 : ℝ) 1,
      ¬IsVariationalInequalitySolution (fun y => t • F y + (1 - t) • (y - a)) 0 0 K x) :
    ∃ ε > (0 : ℝ), ∀ G : E → E, ContinuousOn G K →
      (∀ x ∈ K ∩ closure U, ‖G x - F x‖ < ε) →
      ∃ x ∈ U, IsVariationalInequalitySolution G 0 0 K x := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hne : K.Nonempty := ⟨a, haK⟩
  let D := (K ∩ frontier U) ×ˢ Icc (0 : ℝ) 1
  let R (t : ℝ) (x : E) := t • F x + (1 - t) • (x - a)
  let N (p : E × ℝ) := variationalInequalityNaturalMap K (R p.2) p.1
  have hDc : IsCompact D := ((hb.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure).inter_left hcl).prod isCompact_Icc
  have hRF : ContinuousOn (fun p : E × ℝ => F p.1) D :=
    hF.comp continuousOn_fst (fun _ hp => hp.1.1)
  have hRc : ContinuousOn (fun p : E × ℝ => R p.2 p.1) D :=
    (continuousOn_snd.smul hRF).add
      ((continuousOn_const.sub continuousOn_snd).smul (continuousOn_fst.sub continuousOn_const))
  have hNc : ContinuousOn N D := continuousOn_fst.sub
    ((lipschitzWith_bestApprox hne hcl hK).continuous.comp_continuousOn (continuousOn_fst.sub hRc))
  have hNpos (p : E × ℝ) (hp : p ∈ D) : 0 < ‖N p‖ := by
    apply norm_pos_iff.mpr
    intro hzero
    exact hfront p.1 hp.1.2 p.2 hp.2
      ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mpr hzero)
  obtain ⟨ε, hε, hδ⟩ := hDc.exists_forall_le' hNc.norm hNpos
  refine ⟨ε, hε, fun G hG hclose => ?_⟩
  let Q (t : ℝ) (x : E) := t • G x + (1 - t) • (x - a)
  have hno (x : E) (hx : x ∈ frontier U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ¬IsVariationalInequalitySolution (Q t) 0 0 K x := by
    intro hs
    have hxK := (isVariationalInequalitySolution_zero_zero_iff.mp hs).1
    have hzero := (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mp hs
    have hn := dist_variationalInequalityNaturalMap_le_dist
      (F := Q t) (G := R t) hne hcl hK x
    have hd : Q t x - R t x = t • (G x - F x) := by dsimp only [Q, R]; module
    rw [hzero, dist_zero_left, dist_eq_norm, hd, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1] at hn
    have hlt := (mul_le_of_le_one_left (norm_nonneg (G x - F x)) ht.2).trans_lt
      (hclose x ⟨hxK, frontier_subset_closure hx⟩)
    exact (hδ (x, t) ⟨⟨hxK, hx⟩, ht⟩).not_gt (hn.trans_lt hlt)
  obtain ⟨x, hx, hsol⟩ := exists_isVariationalInequalitySolution_of_no_radialHomotopy_frontier
    hcl hK hG hU hb haK haU (fun x hx t ht => hno x hx t ⟨ht.1, ht.2.le⟩)
  refine ⟨x, ?_, hsol⟩
  by_contra hxU
  exact hno x ⟨hx, fun h => hxU (interior_subset h)⟩ 1 (by simp)
    (by simpa only [Q, one_smul, sub_self, zero_smul, add_zero] using hsol)
