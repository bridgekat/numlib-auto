/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.FDeriv.Bouligand.RootBound
import Numlib.Analysis.Variational.Equation.RootStability
import Numlib.Topology.Degree.IndexApproximation

/-!
# Local residual estimates and stable zeros

In **Definition 5.2.3** of [facchinei2003finite], the neighborhood is
taken bounded, as required in the proof of **Theorem 5.2.4**.
-/

open Filter Metric Set Topology
open scoped Asymptotics

namespace FacchineiPang.Chapter05

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Lemma 5.2.1** of [facchinei2003finite]. A trivial Bouligand kernel,
global growth of the model, and a local residual error bound are equivalent. -/
theorem lemma_5_2_1 {D : Set E} {H : E → E} {a : E} (hD : IsOpen D) (haD : a ∈ D)
    (ha : H a = 0) (hH : BouligandDifferentiableAt H a) :
    ((∀ v, bouligandDerivative H a v = 0 → v = 0) ↔
      ∃ c > (0 : ℝ), ∀ v, ‖v‖ ≤ c * ‖bouligandDerivative H a v‖) ∧
    ((∃ c > (0 : ℝ), ∀ v, ‖v‖ ≤ c * ‖bouligandDerivative H a v‖) ↔
      ∃ U ⊆ D, IsOpen U ∧ a ∈ U ∧
        ∃ c > (0 : ℝ), ∀ x ∈ U, ‖x - a‖ ≤ c * ‖H x‖) := by
  have hB := hH.hasBouligandDerivativeAt
  constructor
  · constructor
    · intro hker
      exact hB.eventually_norm_sub_le_mul_norm_sub_iff.mp
        (hB.eventually_norm_sub_le_mul_norm_sub_of_kernel hker)
    · rintro ⟨c, _, hc⟩ v hzero
      simpa only [hzero, norm_zero, mul_zero, norm_le_zero_iff] using hc v
  · constructor
    · intro hb
      obtain ⟨c, hc, hbound⟩ := hB.eventually_norm_sub_le_mul_norm_sub_iff.mpr hb
      simp only [ha, sub_zero] at hbound
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
        (hbound.and (hD.mem_nhds haD))
      exact ⟨ball a r, fun x hx ↦ (hball x hx).2, isOpen_ball, mem_ball_self hr, c, hc,
        fun x hx ↦ (hball x hx).1⟩
    · rintro ⟨U, _, ho, hau, c, hc, hb⟩
      refine hB.eventually_norm_sub_le_mul_norm_sub_iff.mp ⟨c, hc, ?_⟩
      filter_upwards [show U ∈ 𝓝 a from ho.mem_nhds hau] with x hx
      simpa only [ha, sub_zero] using hb x hx

/-- **Lemma 5.2.2** of [facchinei2003finite]. A nonzero index of the
translated Bouligand model gives nearby zeros for small continuous perturbations. -/
theorem lemma_5_2_2 (d : BrouwerDegree E)
    {D N : Set E} {H : E → E} {a : E} (hD : IsOpen D) (haD : a ∈ D)
    (hHc : ContinuousOn H D) (ha : H a = 0) (hH : BouligandDifferentiableAt H a)
    (hker : ∀ v, bouligandDerivative H a v = 0 → v = 0)
    (hind : d.index (fun y ↦ bouligandDerivative H a (y - a)) a ≠ 0)
    (hN : IsOpen N) (haN : a ∈ N) :
    ∃ ε > (0 : ℝ), ∀ G, EquationPerturbationWithin D H (closure N) ε G →
      ∃ x ∈ N, G x = 0 := by
  let B := bouligandDerivative H a
  let Γ (x : E) := B (x - a)
  have hB := hH.hasBouligandDerivativeAt
  have hbound : ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤ c * ‖H x‖ := by
    simpa only [ha, sub_zero] using hB.eventually_norm_sub_le_mul_norm_sub_of_kernel hker
  obtain ⟨-, U, hUN⟩ := IsIsolatedEquationZero.of_eventually_error_bound
    ((hN.inter hD).mem_nhds ⟨haN, haD⟩) ha hbound
  have hUD : IsEquationRootNeighborhood D H a U :=
    ⟨hUN.isOpen, hUN.isBounded, hUN.mem, hUN.closure_subset.trans inter_subset_right,
      hUN.eq_of_zero⟩
  have hsub : U ⊆ N := subset_closure.trans (hUN.closure_subset.trans inter_subset_left)
  have hIso : BrouwerDegree.IsIsolatingNeighborhood H a U := by
    refine ⟨⟨hUD.isOpen, hUD.isBounded, hHc.mono hUD.closure_subset, ?_⟩, hUD.mem,
      fun x hx he ↦ hUD.eq_of_zero x (subset_closure hx) (he.trans ha)⟩
    rintro ⟨x, hx, he⟩
    have he' := hUD.eq_of_zero x hx.1 (he.trans ha)
    exact hx.2 (hUD.isOpen.interior_eq.symm ▸ he'.symm ▸ hUD.mem)
  obtain ⟨K, S, hSa, hS⟩ := hB.1
  have hΓc : Continuous Γ := (hB.lipschitzWith hSa hS).continuous.comp
    (continuous_id.sub continuous_const)
  have hB0 : B 0 = 0 := by simpa using hB.map_nonneg_smul (a := 0) le_rfl (0 : E)
  have hΓa : Γ a = 0 := by simp [Γ, hB0]
  obtain ⟨c, hc, hclow⟩ := hB.exists_lower_growth hker
  have hlarge : ∀ᶠ x in 𝓝 a, c * ‖x - a‖ ≤ ‖Γ x - Γ a‖ :=
    Eventually.of_forall fun x ↦ by simpa only [hΓa, sub_zero] using hclow (x - a)
  have hsmall : (fun x ↦ H x - Γ x) =o[𝓝 a] (fun x ↦ x - a) := by
    simpa only [ha, sub_zero] using hB.isLittleO_error
  have hIndex := (d.index_eq_of_firstOrderApproximation hUD.isOpen hUD.mem
    (hHc.mono hUD.closure_subset) hΓc.continuousOn hsmall hc hlarge).2.2
  have hValue : d.value H U 0 ≠ 0 := by
    rw [← ha, ← d.index_eq_value hIso, hIndex]
    exact hind
  obtain ⟨ε, hε, hcut⟩ := hUD.exists_residual_cutoff hHc hUD.isOpen hUD.mem
  have hadm : BrouwerDegree.Admissible H U 0 := ha ▸ hIso.1
  refine ⟨ε, hε, fun G hG ↦ ?_⟩
  have hclose (x : E) (hx : x ∈ frontier U) : dist (G x) (H x) < dist (H x) 0 := by
    rw [dist_eq_norm, dist_zero_right]
    have hle : ε ≤ ‖H x‖ := le_of_not_gt fun hn ↦
      hx.2 (hUD.isOpen.interior_eq.symm ▸ hcut x hx.1 hn)
    exact (hG.2 x (closure_mono hsub hx.1)).trans_le hle
  obtain ⟨hGadm, he⟩ := d.admissible_and_value_eq_of_boundary_close hadm
    (hG.1.mono hUD.closure_subset) hclose
  obtain ⟨x, hx, hzero⟩ := d.exists_preimage_of_value_ne_zero hGadm (he ▸ hValue)
  exact ⟨x, hsub hx, hzero⟩

/-- **Definition 5.2.3(a)** of [facchinei2003finite], semistability of a zero. -/
abbrev definition_5_2_3_semistable (D : Set E) (H : E → E) (a : E) : Prop :=
  IsEquationSemistableZero D H a

/-- **Definition 5.2.3(b)** of [facchinei2003finite], stability of a zero. -/
abbrev definition_5_2_3_stable (D : Set E) (H : E → E) (a : E) : Prop :=
  IsEquationStableZero D H a

/-- **Theorem 5.2.4** of [facchinei2003finite]. A trivial Bouligand kernel
and nonzero index of the translated model imply stability. -/
theorem theorem_5_2_4 (d : BrouwerDegree E)
    {D : Set E} {H : E → E} {a : E} (hD : IsOpen D) (haD : a ∈ D)
    (hHc : ContinuousOn H D) (ha : H a = 0) (hH : BouligandDifferentiableAt H a)
    (hker : ∀ v, bouligandDerivative H a v = 0 → v = 0)
    (hind : d.index (fun y ↦ bouligandDerivative H a (y - a)) a ≠ 0) :
    definition_5_2_3_stable D H a := by
  refine ⟨IsEquationSemistableZero.of_eventually_error_bound (hD.mem_nhds haD) hHc ha ?_,
    fun N hN ↦ lemma_5_2_2 d hD haD hHc ha hH hker hind hN.isOpen hN.mem⟩
  simpa only [ha, sub_zero] using
    hH.hasBouligandDerivativeAt.eventually_norm_sub_le_mul_norm_sub_of_kernel hker

end FacchineiPang.Chapter05
