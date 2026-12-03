/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Equation.RootStability
import Numlib.Topology.Degree.Index
import Numlib.Topology.Degree.Perturbation

/-!
# Local index and stability of equations
-/

open Bornology Filter Metric Set Topology

namespace BrouwerDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : BrouwerDegree E} {D : Set E} {H : E → E} {a : E}

/-- A linear residual bound controls the displacement of perturbed roots,
while a nonzero local index guarantees their existence. -/
theorem isEquationStableZero_of_index_ne_zero [ProperSpace E]
    (hD : D ∈ 𝓝 a) (hH : ContinuousOn H D) (ha : H a = 0)
    (hbound : ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤ c * ‖H x‖)
    (hIndex : d.index H a ≠ 0) : IsEquationStableZero D H a := by
  refine ⟨IsEquationSemistableZero.of_eventually_error_bound hD hH ha hbound, ?_⟩
  intro U hU
  have hadm : Admissible H U 0 := by
    refine ⟨hU.isOpen, hU.isBounded, hH.mono hU.closure_subset, ?_⟩
    rintro ⟨x, hx, hz⟩
    exact hx.2 (hU.isOpen.interior_eq.symm ▸ hU.eq_of_zero x hx.1 hz ▸ hU.mem)
  have hIso : IsIsolatingNeighborhood H a U :=
    ⟨ha.symm ▸ hadm, hU.mem, fun x hx hz => hU.eq_of_zero x (subset_closure hx) (hz.trans ha)⟩
  have hne : d.value H U 0 ≠ 0 := by rwa [← ha, ← d.index_eq_value hIso]
  obtain ⟨ε, hε, hcut⟩ := hU.exists_residual_cutoff hH hU.isOpen hU.mem
  refine ⟨ε, hε, fun G hG => ?_⟩
  have hclose (x : E) (hx : x ∈ frontier U) : dist (G x) (H x) < dist (H x) 0 := by
    rw [dist_eq_norm, dist_zero_right]
    have hl : ε ≤ ‖H x‖ := le_of_not_gt fun hn =>
      hx.2 (hU.isOpen.interior_eq.symm ▸ hcut x hx.1 hn)
    exact (hG.2 x hx.1).trans_le hl
  obtain ⟨hGadm, he⟩ := d.admissible_and_value_eq_of_boundary_close hadm
    (hG.1.mono hU.closure_subset) hclose
  obtain ⟨x, hx, hz⟩ := d.exists_preimage_of_value_ne_zero hGadm (he ▸ hne)
  exact ⟨x, hx, hz⟩

/-- A function has the nonvanishing property at a zero if it has a continuous
companion of nonzero local index and adding any nonnegative multiple of
the function to that companion preserves the unique zero. -/
def HasNonvanishingAt (d : BrouwerDegree E) (D : Set E) (H : E → E) (a : E) : Prop :=
  ∃ Φ : E → E, ContinuousOn Φ D ∧ d.index Φ a ≠ 0 ∧
    ∀ t ≥ (0 : ℝ), ∀ x ∈ D, Φ x + t • H x = 0 ↔ x = a

/-- A nonvanishing function with a unique zero has nonzero local index. -/
theorem HasNonvanishingAt.index_ne_zero (h : d.HasNonvanishingAt D H a)
    (hD : D ∈ 𝓝 a) (hH : ContinuousOn H D) (ha : H a = 0)
    (huniq : ∀ x ∈ D, H x = 0 → x = a) : d.index H a ≠ 0 := by
  obtain ⟨Φ, hΦc, hΦi, hΦ⟩ := h
  have haD : a ∈ D := mem_of_mem_nhds hD
  have hΦa := (hΦ 0 le_rfl a haD).2 rfl
  simp only [zero_smul, add_zero] at hΦa
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hD
  let U := ball a (r / 2)
  have haU : a ∈ U := mem_ball_self (half_pos hr)
  have hcl : closure U ⊆ D := (closure_ball_subset_closedBall.trans
    (closedBall_subset_ball (half_lt_self hr))).trans hball
  have hU : IsOpen U := isOpen_ball
  have hf (x : E) (hx : x ∈ frontier U) : x ≠ a := by
    rintro rfl
    exact hx.2 (hU.interior_eq.symm ▸ haU)
  have hHiso : IsIsolatingNeighborhood H a U := by
    refine ⟨⟨isOpen_ball, isBounded_ball, hH.mono hcl, ?_⟩, haU, fun x hx hz => ?_⟩
    · rintro ⟨x, hx, hz⟩
      exact hf x hx (huniq x (hcl hx.1) (hz.trans ha))
    · exact huniq x (hcl (subset_closure hx)) (hz.trans ha)
  have hΦuniq (x : E) (hx : x ∈ D) (hz : Φ x = 0) : x = a :=
    (hΦ 0 le_rfl x hx).1 (by simpa only [zero_smul, add_zero] using hz)
  have hΦiso : IsIsolatingNeighborhood Φ a U := by
    refine ⟨⟨isOpen_ball, isBounded_ball, hΦc.mono hcl, ?_⟩, haU, fun x hx hz => ?_⟩
    · rintro ⟨x, hx, hz⟩
      exact hf x hx (hΦuniq x (hcl hx.1) (hz.trans hΦa))
    · exact hΦuniq x (hcl (subset_closure hx)) (hz.trans hΦa)
  let hom (p : ℝ × E) := (1 - p.1) • Φ p.2 + p.1 • H p.2
  have hΦprod : ContinuousOn (fun p : ℝ × E => Φ p.2) (Icc 0 1 ×ˢ closure U) :=
    hΦc.comp continuous_snd.continuousOn (fun _ h => hcl h.2)
  have hHprod : ContinuousOn (fun p : ℝ × E => H p.2) (Icc 0 1 ×ˢ closure U) :=
    hH.comp continuous_snd.continuousOn (fun _ h => hcl h.2)
  have ht : Continuous (Prod.fst : ℝ × E → ℝ) := continuous_fst
  have hhom : ContinuousOn hom (Icc 0 1 ×ˢ closure U) :=
    ((continuous_const.sub ht).continuousOn.smul hΦprod).add (ht.continuousOn.smul hHprod)
  have hav (t : ℝ) (ht : t ∈ Icc 0 1) (x : E) (hx : x ∈ frontier U) :
      hom (t, x) ≠ 0 := by
    intro hz
    apply hf x hx
    rcases eq_or_lt_of_le ht.2 with he | hlt
    · exact huniq x (hcl hx.1) (by simpa [hom, he] using hz)
    · have hpos : 0 < 1 - t := sub_pos.mpr hlt
      have he : hom (t, x) = (1 - t) • (Φ x + (t / (1 - t)) • H x) := by
        simp only [hom, smul_add, smul_smul]
        rw [mul_div_cancel₀ _ hpos.ne']
      rw [he] at hz
      exact (hΦ _ (div_nonneg ht.1 hpos.le) _ (hcl hx.1)).1
        ((smul_eq_zero.mp hz).resolve_left hpos.ne')
  have he := d.homotopy_invariance (U := U) (H := hom) (p := fun _ => (0 : E))
    isOpen_ball isBounded_ball hhom continuousOn_const hav 0 (by simp) 1 (by simp)
  have hEq : d.index Φ a = d.index H a := by
    rw [d.index_eq_value hHiso, d.index_eq_value hΦiso, ha, hΦa]
    simpa [hom] using he
  exact hEq ▸ hΦi

end BrouwerDegree
