/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Compactness and descent for interior-point potentials

A potential diverging at infinity and at nonzero boundary points
has compact sublevels away from the origin. The radial and centering
conditions give a quantitative descent estimate for the modified Newton step.
-/

open Bornology Filter Metric Set
open scoped InnerProductSpace Topology

namespace InteriorPoint

variable {E : Type*} [NormedAddCommGroup E]
variable {S : Set E} {p : E → ℝ}

/-- The potential tends to infinity along interior sequences escaping to
infinity or approaching a nonzero boundary point. -/
def PotentialCoerciveAwayFromZero (S : Set E) (p : E → ℝ) : Prop :=
  ∀ u : ℕ → E, (∀ k, u k ∈ interior S) →
    (Tendsto (fun k ↦ ‖u k‖) atTop atTop ∨
      ∃ a ∈ frontier S, a ≠ 0 ∧ Tendsto u atTop (𝓝 a)) →
    Tendsto (fun k ↦ p (u k)) atTop atTop

/-- The potential sublevel in the interior with a positive lower bound on the point norm. -/
def clippedPotentialSublevel (S : Set E) (p : E → ℝ) (ε γ : ℝ) : Set E :=
  {u | u ∈ interior S ∧ p u ≤ γ ∧ ε ≤ ‖u‖}

/-- For a continuous interior potential of a closed set in a proper normed
space, coercivity away from zero is equivalent to compactness of all clipped sublevels. -/
theorem potentialCoerciveAwayFromZero_iff_isCompact_clippedPotentialSublevel [ProperSpace E]
    (hS : IsClosed S) (hp : ContinuousOn p (interior S)) :
    PotentialCoerciveAwayFromZero S p ↔
      ∀ γ : ℝ, ∀ ε > (0 : ℝ), IsCompact (clippedPotentialSublevel S p ε γ) := by
  constructor
  · intro h γ ε hε
    let L := clippedPotentialSublevel S p ε γ
    have hclosed : IsClosed L := by
      rw [← isSeqClosed_iff_isClosed]
      intro u a hu hlim
      have hmem (k : ℕ) : u k ∈ interior S := (hu k).1
      have hS' : a ∈ S :=
        hS.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ interior_subset (hmem k))
      have hnorm : ε ≤ ‖a‖ := le_of_tendsto_of_tendsto tendsto_const_nhds hlim.norm
        (Eventually.of_forall fun k ↦ (hu k).2.2)
      have ha : a ∈ interior S := by
        by_contra ha
        have haf : a ∈ frontier S := ⟨subset_closure hS', ha⟩
        have hane : a ≠ 0 := by
          rintro rfl
          rw [norm_zero] at hnorm
          exact hε.not_ge hnorm
        have he := (h u hmem (Or.inr ⟨a, haf, hane, hlim⟩)).eventually_gt_atTop γ
        obtain ⟨k, hk⟩ := he.exists
        exact hk.not_ge (hu k).2.1
      have hp' := ((hp a ha).continuousAt (isOpen_interior.mem_nhds ha)).tendsto.comp hlim
      exact ⟨ha, le_of_tendsto hp' (Eventually.of_forall fun k ↦ (hu k).2.1), hnorm⟩
    have hbounded : IsBounded L := by
      by_contra hb
      have hbad (r : ℝ) : ∃ a ∈ L, r < ‖a‖ := by
        by_contra! hr
        exact hb (isBounded_iff_forall_norm_le.mpr ⟨r, hr⟩)
      choose u hu hnorm using fun k : ℕ ↦ hbad k
      have ht : Tendsto (fun k ↦ ‖u k‖) atTop atTop :=
        tendsto_atTop_mono (fun k ↦ (hnorm k).le) tendsto_natCast_atTop_atTop
      obtain ⟨k, hk⟩ := ((h u (fun k ↦ (hu k).1) (Or.inl ht)).eventually_gt_atTop γ).exists
      exact hk.not_ge (hu k).2.1
    exact isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbounded⟩
  · intro h u hu hlim
    apply Filter.tendsto_atTop.mpr
    intro γ
    rcases hlim with hescape | ⟨a, ha, hane, hlim⟩
    · let L := clippedPotentialSublevel S p 1 γ
      have hL : IsCompact L := h γ 1 zero_lt_one
      obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hL.isBounded
      filter_upwards [hescape.eventually_gt_atTop (max 1 R)] with k hk
      by_contra! hbad
      have hkL : u k ∈ L := ⟨hu k, hbad.le, (le_max_left _ _).trans hk.le⟩
      exact ((le_max_right _ _).trans_lt hk).not_ge (hR _ hkL)
    · let ε := ‖a‖ / 2
      let L := clippedPotentialSublevel S p ε γ
      have hε : 0 < ε := half_pos (norm_pos_iff.mpr hane)
      have hL : IsCompact L := h γ ε hε
      have haL : a ∉ L := fun hmem ↦ ha.2 hmem.1
      have hnear := hlim.eventually (hL.isClosed.isOpen_compl.mem_nhds haL)
      have hnear' := hlim.norm.eventually (le_mem_nhds (half_lt_self (norm_pos_iff.mpr hane)))
      filter_upwards [hnear, hnear'] with k hk hkn
      by_contra! hbad
      exact hk (show u k ∈ L from ⟨hu k, hbad.le, hkn⟩)

variable [InnerProductSpace ℝ E]

/-- The right-hand side in the Newton equation with centering. -/
noncomputable def potentialCenteringTerm (a u : E) (σ : ℝ) : E :=
  (σ * (⟪a, u⟫_ℝ / ‖a‖ ^ 2)) • a

/-- The positivity and centering conditions bound the potential derivative along
the prescribed Newton image by a strictly negative multiple of the radial derivative. -/
theorem potentialDerivative_centering_sub_le {L : E →L[ℝ] ℝ} {a u : E}
    {σ σmax : ℝ} (hσ : 0 ≤ σ) (hσmax : 0 < σmax) (hLu : 0 < L u)
    (hcent : σmax * ⟪a, u⟫_ℝ * L a ≤ ‖a‖ ^ 2 * L u) :
    L (potentialCenteringTerm a u σ - u) ≤ -(1 - σ / σmax) * L u := by
  by_cases ha : a = 0
  · subst a
    have hnon : 0 ≤ σ / σmax * L u := mul_nonneg (div_nonneg hσ hσmax.le) hLu.le
    simp only [potentialCenteringTerm, smul_zero, zero_sub, map_neg]
    linarith only [hnon]
  · have hd : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
    have hmul := mul_le_mul_of_nonneg_left hcent (div_nonneg hσ (mul_pos hσmax hd).le)
    have h₁ : σ / (σmax * ‖a‖ ^ 2) * (σmax * ⟪a, u⟫_ℝ * L a) =
        σ * (⟪a, u⟫_ℝ / ‖a‖ ^ 2) * L a := by field_simp [hσmax.ne', hd.ne']
    have h₂ : σ / (σmax * ‖a‖ ^ 2) * (‖a‖ ^ 2 * L u) = σ / σmax * L u := by
      field_simp [hσmax.ne', hd.ne']
    rw [h₁, h₂] at hmul
    simp only [potentialCenteringTerm, map_sub, map_smul, smul_eq_mul]
    linarith only [hmul]

/-- A centered Newton direction strictly decreases the composed potential
when the radial derivative is positive and the centering parameter is below its bound. -/
theorem centeredNewton_direction_descent {G : E → E} {g : E → ℝ}
    {J : E →L[ℝ] E} {L : E →L[ℝ] ℝ} {x d a : E}
    {σ σmax : ℝ} (hG : HasFDerivAt G J x) (hg : HasFDerivAt g L (G x))
    (hσ : 0 ≤ σ) (hσmax : 0 < σmax) (hσlt : σ < σmax)
    (hLu : 0 < L (G x)) (hcent : σmax * ⟪a, G x⟫_ℝ * L a ≤ ‖a‖ ^ 2 * L (G x))
    (hstep : G x + J d = potentialCenteringTerm a (G x) σ) :
    fderiv ℝ (g ∘ G) x d < 0 := by
  rw [(hg.comp x hG).fderiv, ContinuousLinearMap.comp_apply,
    show J d = potentialCenteringTerm a (G x) σ - G x by rw [← hstep]; abel]
  exact (potentialDerivative_centering_sub_le hσ hσmax hLu hcent).trans_lt
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr ((div_lt_one hσmax).mpr hσlt))) hLu)

end InteriorPoint
