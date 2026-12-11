/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Numlib.Optimization.InteriorPoint.Backtracking
import Numlib.Optimization.InteriorPoint.DirectionBound
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section03.PotentialReduction

/-!
# Limit points of centered potential reduction
-/

open Bornology Filter Set InteriorPoint LineSearch
open scoped InnerProductSpace Topology

namespace FacchineiPang.Chapter11

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {X U S : Set V} {G : V → V} {p : V → ℝ} {a : V}
variable {γ σmax : ℝ} {σ : ℕ → ℝ} {x d : ℕ → V} {i : ℕ → ℕ}

/-- The differentiability and positivity hypotheses for limit points of an
infinite potential-reduction trajectory. -/
structure PotentialReductionHypotheses
    (X U S : Set V) (G : V → V) (p : V → ℝ) (a : V) (σmax : ℝ) : Prop where
  closed_domain : IsClosed X
  closed_target : IsClosed S
  open_interior_domain : IsOpen U
  interior_domain_subset : U ⊆ X
  mapsTo_interior_target : MapsTo G U (interior S)
  preimage_interior_target : ∀ b ∈ X, G b ∈ interior S → b ∈ U
  continuousOn_map : ContinuousOn G X
  contDiffOn_map : ContDiffOn ℝ 1 G U
  invertible_derivative : ∀ b ∈ U, ∃ A : V ≃L[ℝ] V, fderiv ℝ G b = (A : V →L[ℝ] V)
  contDiffOn_potential : ContDiffOn ℝ 1 p (interior S)
  coercive_potential : PotentialCoerciveAwayFromZero S p
  radial_derivative_pos : ∀ u ∈ interior S, u ≠ 0 → 0 < fderiv ℝ p u u
  centering_bound : ∀ u ∈ interior S,
    σmax * ⟪a, u⟫_ℝ * fderiv ℝ p u a ≤ ‖a‖ ^ 2 * fderiv ℝ p u u
  centering_max_le_one : σmax ≤ 1

private theorem derivative_potential_at_iterate
    (h : PotentialReductionHypotheses X U S G p a σmax)
    (halg : algorithm_11_3_2 U G p a γ σmax σ x d i) (k : ℕ) :
    fderiv ℝ (p ∘ G) (x k) (d k) ≤
      -(1 - σ k / σmax) * fderiv ℝ p (G (x k)) (G (x k)) := by
  obtain ⟨hx, hx₀, hσ, hstep, -, -⟩ := halg.2 k
  have hu := h.mapsTo_interior_target hx
  have hG := ((h.contDiffOn_map (x k) hx).contDiffAt
    (h.open_interior_domain.mem_nhds hx)).differentiableAt_one.hasFDerivAt
  have hp := ((h.contDiffOn_potential (G (x k)) hu).contDiffAt
    (isOpen_interior.mem_nhds hu)).differentiableAt_one.hasFDerivAt
  rw [(hp.comp (x k) hG).fderiv, ContinuousLinearMap.comp_apply,
    show fderiv ℝ G (x k) (d k) = potentialCenteringTerm a (G (x k)) (σ k) - G (x k) by
      rw [← hstep]
      abel]
  exact potentialDerivative_centering_sub_le hσ.1 (hσ.1.trans_lt hσ.2)
    (h.radial_derivative_pos _ hu hx₀) (h.centering_bound _ hu)

private theorem derivative_potential_at_iterate_neg
    (h : PotentialReductionHypotheses X U S G p a σmax)
    (halg : algorithm_11_3_2 U G p a γ σmax σ x d i) (k : ℕ) :
    fderiv ℝ (p ∘ G) (x k) (d k) < 0 := by
  obtain ⟨hx, hx₀, hσ, -, -, -⟩ := halg.2 k
  have hσmax : 0 < σmax := hσ.1.trans_lt hσ.2
  exact (derivative_potential_at_iterate h halg k).trans_lt
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr ((div_lt_one hσmax).mpr hσ.2)))
      (h.radial_derivative_pos _ (h.mapsTo_interior_target hx) hx₀))

set_option maxHeartbeats 800000 in
-- The proof composes the potential and derivative limits along the same subsequence.
private theorem zero_of_tendsto_subseq_potentialReduction
    (h : PotentialReductionHypotheses X U S G p a σmax)
    (halg : algorithm_11_3_2 U G p a γ σmax σ x d i)
    (hgap : ∃ η > (0 : ℝ), ∀ᶠ k in atTop, σ k ≤ σmax - η)
    {b : V} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hb : Tendsto (x ∘ φ) atTop (𝓝 b)) :
    b ∈ X ∧ G b = 0 := by
  have hxU (k : ℕ) : x k ∈ U := (halg.2 k).1
  have hxX (k : ℕ) : x k ∈ X := h.interior_domain_subset (hxU k)
  have hu (k : ℕ) : G (x k) ∈ interior S := h.mapsTo_interior_target (hxU k)
  have hbX := h.closed_domain.mem_of_tendsto hb (Eventually.of_forall fun k ↦ hxX (φ k))
  refine ⟨hbX, ?_⟩
  by_contra hne
  have hGcomp : Tendsto (fun k ↦ G (x (φ k))) atTop (𝓝 (G b)) := by
    have hGb : Tendsto G (𝓝[X] b) (𝓝 (G b)) := h.continuousOn_map b hbX
    exact hGb.comp (tendsto_nhdsWithin_iff.mpr ⟨hb, Eventually.of_forall fun k ↦ hxX (φ k)⟩)
  have hbS : G b ∈ S := h.closed_target.mem_of_tendsto hGcomp
    (Eventually.of_forall fun k ↦ interior_subset (hu (φ k)))
  let f := p ∘ G
  have hanti : Antitone (fun k ↦ f (x k)) :=
    algorithm_11_3_2_antitone_potential halg (derivative_potential_at_iterate_neg h halg)
  have hbI : G b ∈ interior S := by
    by_contra hbi
    have hfront : G b ∈ frontier S := ⟨subset_closure hbS, hbi⟩
    have hescape := h.coercive_potential (fun k ↦ G (x (φ k))) (fun k ↦ hu (φ k))
      (Or.inr ⟨G b, hfront, hne, hGcomp⟩)
    obtain ⟨k, hk⟩ := (hescape.eventually_gt_atTop (f (x 0))).exists
    exact hk.not_ge (hanti (Nat.zero_le (φ k)))
  have hbU : b ∈ U := h.preimage_interior_target b hbX hbI
  have hGb := (h.contDiffOn_map b hbU).contDiffAt (h.open_interior_domain.mem_nhds hbU)
  have hpb := (h.contDiffOn_potential (G b) hbI).contDiffAt (isOpen_interior.mem_nhds hbI)
  have hfb : ContDiffAt ℝ 1 f b := hpb.comp b hGb
  let R := fderiv ℝ p (G b) (G b)
  have hR : 0 < R := h.radial_derivative_pos _ hbI hne
  have hRlim : Tendsto (fun k ↦ fderiv ℝ p (G (x (φ k))) (G (x (φ k)))) atTop (𝓝 R) := by
    have hDlim := (hpb.continuousAt_fderiv (by norm_num)).tendsto.comp hGcomp
    have hEval : Continuous (fun q : (V →L[ℝ] ℝ) × V ↦ q.1 q.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hEval.continuousAt.tendsto.comp (hDlim.prodMk_nhds hGcomp)
  obtain ⟨η, hη, hηlim⟩ := hgap
  have hsmax : 0 < σmax := (halg.2 0).2.2.1.1.trans_lt (halg.2 0).2.2.1.2
  let c := (η / σmax) * (R / 2)
  have hc : 0 < c := mul_pos (div_pos hη hsmax) (half_pos hR)
  let s (k : ℕ) := -fderiv ℝ f (x k) (d k)
  have hpos (k : ℕ) : 0 < s k := neg_pos.mpr (derivative_potential_at_iterate_neg h halg k)
  have hslower : ∀ᶠ j in atTop, c ≤ s (φ j) := by
    filter_upwards [hφ.tendsto_atTop.eventually hηlim,
      hRlim.eventually (le_mem_nhds (half_lt_self hR))] with j hjσ hjR
    have hgap' : η / σmax ≤ 1 - σ (φ j) / σmax := by
      apply le_sub_iff_add_le.mpr
      rw [← add_div, div_le_one hsmax]
      linarith
    have hmul := mul_le_mul hgap' hjR (div_nonneg hR.le (by norm_num))
      ((div_nonneg hη.le hsmax.le).trans hgap')
    exact hmul.trans (by
      have hstep := derivative_potential_at_iterate h halg (φ j)
      dsimp only [s, f]
      linarith only [hstep])
  obtain ⟨A, hA⟩ := h.invertible_derivative b hbU
  let M := ‖(A.symm : V →L[ℝ] V)‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hJlim : Tendsto (fun j ↦ ‖fderiv ℝ G (x (φ j)) - (A : V →L[ℝ] V)‖)
      atTop (𝓝 0) := by
    have hl := (((hGb.continuousAt_fderiv (by norm_num)).tendsto.comp hb).sub_const
      (A : V →L[ℝ] V)).norm
    simpa only [Function.comp_def, hA, sub_self, norm_zero] using hl
  have hBnd : ∀ᶠ j in atTop, ‖d (φ j)‖ ≤ (2 * M) * (2 * (‖G b‖ + 1)) := by
    have htol : 0 < (2 * M)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) hM)
    filter_upwards [hJlim.eventually (ge_mem_nhds htol),
      hGcomp.norm.eventually (ge_mem_nhds (lt_add_one ‖G b‖))] with j hjJ hjG
    have hdl := norm_le_two_mul_norm_apply_of_near_equiv A (d (φ j)) hjJ
    have hσ' := (halg.2 (φ j)).2.2.1
    have hJd : ‖fderiv ℝ G (x (φ j)) (d (φ j))‖ ≤ 2 * (‖G b‖ + 1) := by
      rw [show fderiv ℝ G (x (φ j)) (d (φ j)) =
        potentialCenteringTerm a (G (x (φ j))) (σ (φ j)) - G (x (φ j)) by
          rw [← (halg.2 (φ j)).2.2.2.1]
          abel]
      have hh := norm_potentialCenteringTerm_le a (G (x (φ j))) hσ'.1
        (hσ'.2.le.trans h.centering_max_le_one)
      have hs := norm_sub_le (potentialCenteringTerm a (G (x (φ j))) (σ (φ j))) (G (x (φ j)))
      linarith only [hh, hs, hjG]
    exact hdl.trans (mul_le_mul_of_nonneg_left hJd (by positivity))
  have hfφ : Tendsto (fun j ↦ f (x (φ j))) atTop (𝓝 (f b)) :=
    hfb.continuousAt.tendsto.comp hb
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto _ hfφ)
  have hB : BddBelow (range (fun k ↦ f (x k))) := by
    refine ⟨-M₀, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk : -M₀ ≤ f (x (φ k)) :=
      (neg_le_neg (hM₀ _ (mem_range_self k))).trans (neg_abs_le _)
    exact hk.trans (hanti (hφ.id_le k))
  have hlim := tendsto_atTop_ciInf hanti hB
  have hdiff : Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  let τ (k : ℕ) := dyadicStep (i k)
  have hprod : Tendsto (fun k ↦ τ k * s k) atTop (𝓝 0) := by
    have hbound : Tendsto (fun k ↦ (f (x k) - f (x (k + 1))) / γ) atTop (𝓝 0) := by
      simpa only [zero_div] using hdiff.div_const γ
    refine squeeze_zero (fun k ↦ mul_nonneg (dyadicStep_pos _).le (hpos k).le)
      (fun k ↦ ?_) hbound
    obtain ⟨-, -, -, -, hi, hk⟩ := halg.2 k
    have hh : f (x k + τ k • d k) ≤ f (x k) - γ * τ k * s k := hi.1.2
    apply (le_div_iff₀ halg.1.1).mpr
    rw [hk]
    linarith only [hh]
  have hτ : Tendsto (fun j ↦ τ (φ j)) atTop (𝓝 0) := by
    have hbnd : Tendsto (fun j ↦ τ (φ j) * s (φ j) / c) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_div] using (hprod.comp hφ.tendsto_atTop).div_const c
    refine squeeze_zero' (Eventually.of_forall fun j ↦ (dyadicStep_pos (i (φ j))).le) ?_ hbnd
    filter_upwards [hslower] with j hj
    exact (le_div_iff₀ hc).mpr (mul_le_mul_of_nonneg_left hj (dyadicStep_pos (i (φ j))).le)
  have ht₂ : Tendsto (fun j ↦ 2 * τ (φ j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hτ.const_mul (2 : ℝ)
  have htest := eventually_feasible_diniArmijo_of_contDiffAt h.open_interior_domain hbU hfb
    halg.1.2 hc (show 0 ≤ (2 * M) * (2 * (‖G b‖ + 1)) by positivity)
    hb ht₂
    (Eventually.of_forall fun j ↦ mul_nonneg (by norm_num) (dyadicStep_pos (i (φ j))).le)
    hBnd hslower
  obtain ⟨j, htestj, htj⟩ := (htest.and
    (ht₂.eventually (gt_mem_nhds (show (0 : ℝ) < 2 by norm_num)))).exists
  have hposi : 0 < i (φ j) := by
    by_contra! hf
    have hi : i (φ j) = 0 := Nat.eq_zero_of_le_zero hf
    simp [τ, hi, dyadicStep] at htj
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hposi.ne'
  have hEq : 2 * τ (φ j) = dyadicStep l := by
    rw [show τ (φ j) = dyadicStep (i (φ j)) from rfl, hl, two_mul_dyadicStep_succ]
  have hpast : potentialReductionAccepts U f γ (x (φ j)) (d (φ j)) l := by
    unfold potentialReductionAccepts
    rw [← hEq]
    exact htestj
  have hleast := (halg.2 (φ j)).2.2.2.2.1.2 hpast
  omega

variable [ProperSpace V]

/-- **Theorem 11.3.4(b)** of [facchinei2003finite]. Every subsequential
limit of an infinite potential-reduction trajectory solves the constrained
equation. A bounded trajectory supplies such a limit. -/
theorem theorem_11_3_4_b
    (h : PotentialReductionHypotheses X U S G p a σmax)
    (halg : algorithm_11_3_2 U G p a γ σmax σ x d i)
    (hgap : ∃ η > (0 : ℝ), ∀ᶠ k in atTop, σ k ≤ σmax - η) :
    (∀ (b : V) (φ : ℕ → ℕ), StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 b) →
      b ∈ X ∧ G b = 0) ∧
    (IsBounded (range x) → ∃ b ∈ X, G b = 0) := by
  refine ⟨fun _ _ hφ hlim ↦ zero_of_tendsto_subseq_potentialReduction h halg hgap hφ hlim,
    fun hb ↦ ?_⟩
  obtain ⟨b, -, φ, hφ, hlim⟩ := (Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure, hb.closure⟩).tendsto_subseq (fun k ↦ subset_closure (mem_range_self k))
  exact ⟨b, zero_of_tendsto_subseq_potentialReduction h halg hgap hφ hlim⟩

/-- **Theorem 11.3.4(c)** of [facchinei2003finite]. Properness over the
interior part of a closed range set forces the residuals to converge to zero. -/
theorem theorem_11_3_4_c
    (h : PotentialReductionHypotheses X U S G p a σmax)
    (halg : algorithm_11_3_2 U G p a γ σmax σ x d i)
    (hgap : ∃ η > (0 : ℝ), ∀ᶠ k in atTop, σ k ≤ σmax - η)
    {Z : Set V} (hZ : IsClosed Z) (hxZ : range (G ∘ x) ⊆ Z)
    (hproper : IsProperOver (X.domRestrict G) (Z ∩ interior S)) :
    Tendsto (G ∘ x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra! hb
  let L := Z ∩ clippedPotentialSublevel S p ε (p (G (x 0)))
  have hLc : IsCompact L :=
    ((lemma_11_3_1 h.closed_target h.contDiffOn_potential.continuousOn).mp h.coercive_potential
      _ ε hε).inter_left hZ
  have hLsub : L ⊆ Z ∩ interior S := fun _ hm ↦ ⟨hm.1, hm.2.1⟩
  let W := Subtype.val '' ((X.domRestrict G) ⁻¹' L)
  have hWc : IsCompact W := (hproper L hLsub hLc).image continuous_subtype_val
  have hanti :=
    algorithm_11_3_2_antitone_potential halg (derivative_potential_at_iterate_neg h halg)
  have hfreq : ∃ᶠ k in atTop, x k ∈ W := by
    refine hb.mono fun k hk ↦ ?_
    have hxU := (halg.2 k).1
    refine ⟨⟨x k, h.interior_domain_subset hxU⟩, ⟨hxZ (mem_range_self k), ?_⟩, rfl⟩
    exact ⟨h.mapsTo_interior_target hxU, hanti (Nat.zero_le _),
      by
        change ε ≤ ‖G (x k)‖
        simpa only [Function.comp_def, dist_zero_right] using hk⟩
  obtain ⟨b, hbW, φ, hφ, hlim⟩ := hWc.tendsto_subseq' hfreq
  have hz := (zero_of_tendsto_subseq_potentialReduction h halg hgap hφ hlim).2
  obtain ⟨z, hzL, he⟩ := hbW
  have hn₀ : ε ≤ ‖G z.1‖ := hzL.2.2.2
  have hn : ε ≤ ‖G b‖ := he ▸ hn₀
  rw [hz, norm_zero] at hn
  exact hε.not_ge hn

/-- **Theorem 11.3.4** of [facchinei2003finite]. If the upper limit of the
centering parameters is below their safeguard, the output range is bounded,
all accumulated iterates solve the constrained equation, and properness
has the two stated consequences. -/
theorem theorem_11_3_4
    (h : PotentialReductionHypotheses X U S G p a σmax)
    (halg : algorithm_11_3_2 U G p a γ σmax σ x d i)
    (hσ : limsup (fun k ↦ (σ k : EReal)) atTop < (σmax : EReal)) :
    IsBounded (range (G ∘ x)) ∧
    ((∀ (b : V) (φ : ℕ → ℕ), StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 b) →
        b ∈ X ∧ G b = 0) ∧
      (IsBounded (range x) → ∃ b ∈ X, G b = 0)) ∧
    ∀ Z : Set V, IsClosed Z → range (G ∘ x) ⊆ Z →
      (IsProperOver (X.domRestrict G) (Z ∩ interior S) → Tendsto (G ∘ x) atTop (𝓝 0)) ∧
      (IsProperOver (X.domRestrict G) Z → IsBounded (range x)) := by
  obtain ⟨r, hr, hrt⟩ := EReal.exists_between_coe_real hσ
  have hr' : r < σmax := EReal.coe_lt_coe_iff.mp hrt
  have hgap : ∃ η > (0 : ℝ), ∀ᶠ k in atTop, σ k ≤ σmax - η := by
    refine ⟨σmax - r, sub_pos.mpr hr', ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hr] with k hk
    rw [sub_sub_cancel]
    exact (EReal.coe_lt_coe_iff.mp hk).le
  have hanti := algorithm_11_3_2_antitone_potential halg
    (derivative_potential_at_iterate_neg h halg)
  have hbounded := theorem_11_3_4_a h.closed_target h.contDiffOn_potential.continuousOn
    h.coercive_potential (fun k ↦ h.mapsTo_interior_target (halg.2 k).1) hanti
  refine ⟨hbounded, theorem_11_3_4_b h halg hgap, fun Z hZ hxZ ↦ ?_⟩
  exact ⟨theorem_11_3_4_c h halg hgap hZ hxZ, fun hp ↦ theorem_11_3_4_d
    (fun k ↦ h.interior_domain_subset (halg.2 k).1) hZ hxZ hp hbounded⟩

/-- **Corollary 11.3.5** of [facchinei2003finite]. Bounded two-sided residual
levels yield convergence of residuals. Bounded upper residual levels
yield bounded iterates. -/
theorem corollary_11_3_5
    (h : PotentialReductionHypotheses X U S G p a σmax)
    (halg : algorithm_11_3_2 U G p a γ σmax σ x d i)
    (hσ : limsup (fun k ↦ (σ k : EReal)) atTop < (σmax : EReal)) :
    ((∀ δ η : ℝ, 0 < δ → 0 < η → IsBounded {b ∈ U | δ ≤ ‖G b‖ ∧ ‖G b‖ ≤ η}) →
      Tendsto (G ∘ x) atTop (𝓝 0)) ∧
    ((∀ η : ℝ, 0 < η → IsBounded {b ∈ U | ‖G b‖ ≤ η}) → IsBounded (range x)) := by
  obtain ⟨hbound, hsol, -⟩ := theorem_11_3_4 h halg hσ
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbound
  let η := max 1 R
  have hη : 0 < η := zero_lt_one.trans_le (le_max_left _ _)
  have hxbound (k : ℕ) : ‖G (x k)‖ ≤ η :=
    (hR _ (mem_range_self k)).trans (le_max_right _ _)
  constructor
  · intro hb
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    by_contra! hf
    let W := {b ∈ U | δ ≤ ‖G b‖ ∧ ‖G b‖ ≤ η}
    have hWc : IsCompact (closure W) := Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_closure, (hb δ η hδ hη).closure⟩
    have hfreq : ∃ᶠ k in atTop, x k ∈ closure W := by
      refine hf.mono fun k hk ↦ subset_closure ⟨(halg.2 k).1, ?_, hxbound k⟩
      simpa only [Function.comp_def, dist_zero_right] using hk
    obtain ⟨b, hbW, φ, hφ, hlim⟩ := hWc.tendsto_subseq' hfreq
    have hz := (hsol.1 b φ hφ hlim).2
    have hcl : IsClosed (X ∩ (fun b ↦ ‖G b‖) ⁻¹' Ici δ) := by
      rw [← isSeqClosed_iff_isClosed]
      intro y z hy hz
      have hyX : ∀ᶠ k in atTop, y k ∈ X := Eventually.of_forall fun k ↦ (hy k).1
      have hzX := h.closed_domain.mem_of_tendsto hz hyX
      have hz' : Tendsto y atTop (𝓝[X] z) := tendsto_nhdsWithin_iff.mpr ⟨hz, hyX⟩
      have hGz : Tendsto (fun b ↦ ‖G b‖) (𝓝[X] z) (𝓝 ‖G z‖) :=
        h.continuousOn_map.norm z hzX
      exact ⟨hzX, isClosed_Ici.mem_of_tendsto (hGz.comp hz')
        (Eventually.of_forall fun k ↦ (hy k).2)⟩
    have hWsub : W ⊆ X ∩ (fun b ↦ ‖G b‖) ⁻¹' Ici δ := fun _ hb ↦
      ⟨h.interior_domain_subset hb.1, hb.2.1⟩
    have hδb : δ ≤ ‖G b‖ := (closure_minimal hWsub hcl hbW).2
    rw [hz, norm_zero] at hδb
    exact hδ.not_ge hδb
  · intro hb
    exact (hb η hη).subset (by
      rintro _ ⟨k, rfl⟩
      exact ⟨(halg.2 k).1, hxbound k⟩)

end FacchineiPang.Chapter11
