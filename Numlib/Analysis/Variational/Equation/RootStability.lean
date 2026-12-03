/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Stability and regularity of an isolated zero

Bounds on the closure of a bounded isolating neighborhood suffice to control
the roots of nearby equations and of all small constant right-hand sides.
-/

open Bornology Filter Metric Set Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {D U W : Set E} {f g : E → F} {a : E} {ε : ℝ}

/-- A bounded open root neighborhood has closure in the domain, and its closure
contains no zero of the base map other than the distinguished zero. -/
structure IsEquationRootNeighborhood (D : Set E) (f : E → F) (a : E) (U : Set E) : Prop where
  isOpen : IsOpen U
  isBounded : IsBounded U
  mem : a ∈ U
  closure_subset : closure U ⊆ D
  eq_of_zero : ∀ x ∈ closure U, f x = 0 → x = a

/-- A continuous approximation on the domain, uniformly close to the base map
on a given set. On a compact subset of the domain the continuous error attains its maximum. -/
def EquationPerturbationWithin (D : Set E) (f : E → F) (T : Set E) (ε : ℝ) (g : E → F) : Prop :=
  ContinuousOn g D ∧ ∀ x ∈ T, ‖g x - f x‖ < ε

/-- A zero admitting a bounded isolating neighborhood with closure within the domain. -/
def IsIsolatedEquationZero (D : Set E) (f : E → F) (a : E) : Prop :=
  f a = 0 ∧ ∃ U, IsEquationRootNeighborhood D f a U

/-- A semistable zero has a local linear residual estimate at all roots of
sufficiently small perturbations in each bounded isolating neighborhood. -/
def IsEquationSemistableZero (D : Set E) (f : E → F) (a : E) : Prop :=
  IsIsolatedEquationZero D f a ∧
    ∀ U, IsEquationRootNeighborhood D f a U → ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ g, EquationPerturbationWithin D f (closure U) ε g →
        ∀ x ∈ U, g x = 0 → ‖x - a‖ ≤ c * ‖f x‖

/-- A stable zero is semistable and nearby equations have a zero inside each
bounded isolating neighborhood. -/
def IsEquationStableZero (D : Set E) (f : E → F) (a : E) : Prop :=
  IsEquationSemistableZero D f a ∧
    ∀ U, IsEquationRootNeighborhood D f a U → ∃ ε > (0 : ℝ),
      ∀ g, EquationPerturbationWithin D f (closure U) ε g → ∃ x ∈ U, g x = 0

/-- Strong stability couples existence under arbitrary continuous perturbations
with the pairwise displacement estimate for any two perturbed roots. -/
def IsEquationStronglyStableZero (D : Set E) (f : E → F) (a : E) : Prop :=
  IsIsolatedEquationZero D f a ∧
    ∀ U, IsEquationRootNeighborhood D f a U → ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ),
      (∀ g, EquationPerturbationWithin D f (closure U) ε g → ∃ x ∈ U, g x = 0) ∧
      ∀ g, EquationPerturbationWithin D f (closure U) ε g →
        ∀ h, EquationPerturbationWithin D f (closure U) ε h →
          ∀ x ∈ U, ∀ y ∈ U, g x = 0 → h y = 0 → ‖x - y‖ ≤ c * ‖f x - f y‖

/-- Regularity is localized solvability and a residual estimate for equations
with sufficiently small constant right-hand sides. -/
def IsEquationRegularZero (D : Set E) (f : E → F) (a : E) : Prop :=
  IsIsolatedEquationZero D f a ∧
    ∀ U, IsEquationRootNeighborhood D f a U → ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ),
      (∀ q : F, ‖q‖ < ε → ∃ x ∈ U, f x = q) ∧
      ∀ x ∈ U, ‖f x‖ < ε → ‖x - a‖ ≤ c * ‖f x‖

/-- Strong regularity requires all small level sets in each bounded isolating
neighborhood to be nonempty, with a Lipschitz estimate for the inverse. -/
def IsEquationStronglyRegularZero (D : Set E) (f : E → F) (a : E) : Prop :=
  IsIsolatedEquationZero D f a ∧
    ∀ U, IsEquationRootNeighborhood D f a U → ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ),
      (∀ q : F, ‖q‖ < ε → ∃ x ∈ U, f x = q) ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖f x‖ < ε → ‖f y‖ < ε → ‖x - y‖ ≤ c * ‖f x - f y‖

/-- Restricting a root neighborhood to a smaller open bounded neighborhood
retains isolation and the domain condition. -/
theorem IsEquationRootNeighborhood.mono (hU : IsEquationRootNeighborhood D f a U)
    (hWU : W ⊆ U) (hW : IsOpen W) (haW : a ∈ W) : IsEquationRootNeighborhood D f a W :=
  ⟨hW, hU.isBounded.subset hWU, haW, (closure_mono hWU).trans hU.closure_subset,
    fun x hx he ↦ hU.eq_of_zero x (closure_mono hWU hx) he⟩

/-- An open neighborhood with a positive linear error bound isolates the root. -/
theorem IsIsolatedEquationZero.of_eventually_error_bound (hD : D ∈ 𝓝 a) (ha : f a = 0)
    (hb : ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤ c * ‖f x‖) :
    IsIsolatedEquationZero D f a := by
  obtain ⟨c, _, hb⟩ := hb
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hb.and hD)
  have hsub : closure (ball a (r / 2)) ⊆ ball a r :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr))
  refine ⟨ha, ball a (r / 2), isOpen_ball, isBounded_ball, mem_ball_self (half_pos hr),
    fun x hx ↦ (hball x (hsub hx)).2, fun x hx hz ↦ ?_⟩
  have hb' := (hball x (hsub hx)).1
  rw [hz, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hb'
  exact hb'

/-- Roots of any sufficiently small perturbation inside the isolating closure
lie in the chosen open neighborhood of the distinguished zero. -/
theorem IsEquationRootNeighborhood.exists_residual_cutoff [ProperSpace E]
    (hU : IsEquationRootNeighborhood D f a U) (hf : ContinuousOn f D)
    (hW : IsOpen W) (haW : a ∈ W) :
    ∃ ε > (0 : ℝ), ∀ x ∈ closure U, ‖f x‖ < ε → x ∈ W := by
  let S := closure U \ W
  have hc : IsCompact S := hU.isBounded.isCompact_closure.diff hW
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx _ ↦ ?_⟩
    by_contra hn
    have hxS : x ∈ S := ⟨hx, hn⟩
    rw [he] at hxS
    exact hxS
  · have hcont : ContinuousOn (fun x ↦ ‖f x‖) S :=
      (hf.mono (show S ⊆ D from fun _ hx ↦ hU.closure_subset hx.1)).norm
    obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn hne hcont
    refine ⟨‖f x‖, norm_pos_iff.mpr ?_, fun y hy hlt ↦ ?_⟩
    · exact fun hz ↦ hx.2 (hU.eq_of_zero x hx.1 hz ▸ haW)
    · by_contra hyn
      exact hlt.not_ge (hmin ⟨hy, hyn⟩)

/-- A local linear residual estimate implies semistability on every bounded
isolating neighborhood. -/
theorem IsEquationSemistableZero.of_eventually_error_bound [ProperSpace E]
    (hD : D ∈ 𝓝 a) (hf : ContinuousOn f D) (ha : f a = 0)
    (hb : ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤ c * ‖f x‖) :
    IsEquationSemistableZero D f a := by
  refine ⟨IsIsolatedEquationZero.of_eventually_error_bound hD ha hb, fun U hU ↦ ?_⟩
  obtain ⟨c, hc, hb⟩ := hb
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hb
  obtain ⟨ε, hε, hnear⟩ := hU.exists_residual_cutoff hf isOpen_ball (mem_ball_self hr)
  refine ⟨ε, hε, c, hc, fun g hg x hx hzero ↦ hball x (hnear x (subset_closure hx) ?_)⟩
  simpa only [hzero, zero_sub, norm_neg] using hg.2 x (subset_closure hx)

/-- Strong stability implies stability, by comparison with the unperturbed zero. -/
theorem IsEquationStronglyStableZero.isEquationStableZero
    (h : IsEquationStronglyStableZero D f a) (hf : ContinuousOn f D) :
    IsEquationStableZero D f a := by
  refine ⟨⟨h.1, fun U hU ↦ ?_⟩, fun U hU ↦ ?_⟩
  · obtain ⟨ε, hε, c, hc, _, hb⟩ := h.2 U hU
    have hff : EquationPerturbationWithin D f (closure U) ε f :=
      ⟨hf, fun _ _ ↦ by simpa only [sub_self, norm_zero] using hε⟩
    refine ⟨ε, hε, c, hc, fun g hg x hx hzero ↦ ?_⟩
    simpa only [h.1.1, sub_zero] using hb g hg f hff x hx a hU.mem hzero h.1.1
  · obtain ⟨ε, hε, _, _, hex, _⟩ := h.2 U hU
    exact ⟨ε, hε, hex⟩

/-- Stability implies regularity, by applying the estimates to constant shifts. -/
theorem IsEquationStableZero.isEquationRegularZero
    (h : IsEquationStableZero D f a) (hf : ContinuousOn f D) :
    IsEquationRegularZero D f a := by
  refine ⟨h.1.1, fun U hU ↦ ?_⟩
  obtain ⟨ε, hε, c, hc, hb⟩ := h.1.2 U hU
  obtain ⟨δ, hδ, hex⟩ := h.2 U hU
  have hshift (q : F) {ρ : ℝ} (hq : ‖q‖ < ρ) :
      EquationPerturbationWithin D f (closure U) ρ (fun x ↦ f x - q) :=
    ⟨hf.sub continuousOn_const, fun x _ ↦ by rwa [sub_sub_cancel_left, norm_neg]⟩
  refine ⟨min ε δ, lt_min hε hδ, c, hc, fun q hq ↦ ?_, fun x hx hxf ↦ ?_⟩
  · obtain ⟨x, hx, he⟩ := hex _ (hshift q (hq.trans_le (min_le_right _ _)))
    exact ⟨x, hx, sub_eq_zero.mp he⟩
  · exact hb _ (hshift (f x) (hxf.trans_le (min_le_left _ _))) x hx (sub_self _)

/-- Regularity gives a local linear residual estimate on the base map. -/
theorem IsEquationRegularZero.eventually_error_bound
    (h : IsEquationRegularZero D f a) (hf : ContinuousOn f D) :
    ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤ c * ‖f x‖ := by
  obtain ⟨U, hU⟩ := h.1.2
  obtain ⟨ε, hε, c, hc, _, hb⟩ := h.2 U hU
  have hd : D ∈ 𝓝 a := mem_of_superset (hU.isOpen.mem_nhds hU.mem)
    (subset_closure.trans hU.closure_subset)
  have hcont := (hf a (mem_of_mem_nhds hd)).continuousAt hd
  have hsmall : ∀ᶠ x in 𝓝 a, ‖f x‖ < ε := (hcont.norm.eventually_lt continuousAt_const
    (by simpa only [h.1.1, norm_zero] using hε))
  refine ⟨c, hc, ?_⟩
  filter_upwards [show U ∈ 𝓝 a from hU.isOpen.mem_nhds hU.mem, hsmall] with x hx hxf
  exact hb x hx hxf
