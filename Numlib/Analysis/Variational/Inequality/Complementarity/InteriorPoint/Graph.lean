/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Coercivity
import Numlib.Analysis.Variational.Inequality.AffineResidual
import Numlib.Analysis.Variational.Inequality.Product.PFunctions

/-!
# Complementary coercivity of a nonlinear complementarity graph
-/

open Set Metric Bornology

namespace Complementarity.InteriorPoint

variable {ι Z : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

/-- A continuous function on the orthant is bounded on every bounded part
of its domain. -/
theorem exists_norm_bound_on_orthant (F : V → V)
    (hF : ContinuousOn F (nonnegOrthant ι)) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ nonnegOrthant ι, ‖x‖ ≤ R → ‖F x‖ ≤ B := by
  have hc : IsCompact (nonnegOrthant ι ∩ closedBall (0 : V) R) :=
    (isCompact_closedBall _ _).inter_left isClosed_nonnegOrthant
  obtain ⟨B, hB⟩ := (hc.image_of_continuousOn (hF.mono inter_subset_left)).isBounded.exists_norm_le
  refine ⟨max 0 B, le_max_left _ _, fun x hx hn => ?_⟩
  exact (hB _ ⟨x, ⟨hx, mem_closedBall_zero_iff.mpr hn⟩, rfl⟩).trans (le_max_right _ _)

/-- The coordinatewise minimum is nonexpansive in its second argument. -/
theorem norm_coordMin_sub_le (x y z : V) :
    ‖coordMin x y - coordMin x z‖ ≤ ‖y - z‖ := by
  apply norm_le_of_coord_abs_le
  intro i
  change |min (x i) (y i) - min (x i) (z i)| ≤ |y i - z i|
  simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (y i - z i))] using
    abs_min_sub_min_le_max (x i) (y i) (x i) (z i)

/-- Complementary coercivity for the graph equation is equivalent to norm
coercivity of the coordinatewise minimum residual. -/
theorem isComplementarilyCoercive_graph_iff [NormedAddCommGroup Z] [Subsingleton Z]
    {F : V → V} (hF : ContinuousOn F (nonnegOrthant ι)) :
    IsComplementarilyCoercive (fun p : V × V × Z => p.2.1 - F p.1) ↔
      IsNormCoerciveOn (fun x => coordMin x (F x)) (nonnegOrthant ι) := by
  constructor
  · intro h r
    obtain ⟨B, hB⟩ := (h r).exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨B, fun x hx => ?_⟩
    let N := coordMin x (F x)
    let y := F x - N
    have hy : y ∈ nonnegOrthant ι := fun i => sub_nonneg.mpr (min_le_right _ _)
    have hmin : ‖coordMin x y‖ ≤ ‖N‖ := by
      apply norm_le_of_coord_abs_le
      intro i
      change |min (x i) (F x i - min (x i) (F x i))| ≤ |min (x i) (F x i)|
      rcases le_total (F x i) (x i) with hi | hi
      · rw [min_eq_right hi, sub_self, min_eq_right (hx.1 i), abs_zero]
        exact abs_nonneg _
      · rw [min_eq_left hi, abs_of_nonneg (le_min (hx.1 i) (sub_nonneg.mpr hi))]
        exact (min_le_left _ _).trans (le_abs_self _)
    have hz : ‖y - F x‖ = ‖N‖ := by dsimp [y]; rw [sub_sub_cancel_left, norm_neg]
    exact (le_max_left _ _).trans (hB (x, y, 0)
      ⟨⟨hx.1, hy, mem_univ _⟩, hmin.trans hx.2, hz.trans_le hx.2⟩)
  · intro h r
    obtain ⟨R, hR⟩ := (h (r + r)).exists_norm_le
    obtain ⟨B, hB0, hB⟩ := exists_norm_bound_on_orthant F hF R
    refine isBounded_iff_forall_norm_le.mpr ⟨max R (max (r + B) 0), fun p hp => ?_⟩
    have hf : ‖coordMin p.1 (F p.1)‖ ≤ r + r := by
      have ht := norm_coordMin_sub_le p.1 (F p.1) p.2.1
      rw [norm_sub_rev (F p.1) p.2.1] at ht
      have htri := norm_add_le (coordMin p.1 (F p.1) - coordMin p.1 p.2.1)
        (coordMin p.1 p.2.1)
      rw [sub_add_cancel] at htri
      exact htri.trans (add_le_add (ht.trans hp.2.2) hp.2.1)
    have hx : ‖p.1‖ ≤ R := hR _ ⟨hp.1.1, hf⟩
    have hy : ‖p.2.1‖ ≤ r + B := by
      have ht := norm_add_le (p.2.1 - F p.1) (F p.1)
      rw [sub_add_cancel] at ht
      exact ht.trans (add_le_add hp.2.2 (hB _ hp.1.1 hx))
    change max ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖) ≤ _
    rw [Subsingleton.elim p.2.2 0, norm_zero]
    exact max_le_max hx (max_le_max_right _ hy)

/-- A continuous uniformly P function has a norm-coercive minimum residual
on the nonnegative orthant. -/
theorem isNormCoerciveOn_min_of_uniformlyP {F : V → V}
    (hF : ContinuousOn F (nonnegOrthant ι)) (hP : ProductVI.IsUniformlyPOn F (nonnegOrthant ι)) :
    IsNormCoerciveOn (fun x => coordMin x (F x)) (nonnegOrthant ι) := by
  obtain ⟨μ, hμ, hP⟩ := hP
  intro r
  let B := |r|
  let t : V := WithLp.toLp 2 (fun _ => B)
  obtain ⟨D, hD, hFD⟩ := exists_norm_bound_on_orthant F hF ‖t‖
  refine isBounded_iff_forall_norm_le.mpr ⟨(B + D) / μ + ‖t‖, fun x hx => ?_⟩
  let w := coordMin x t
  have hw : w ∈ nonnegOrthant ι := fun i => le_min (hx.1 i) (abs_nonneg r)
  have hwt : ‖w‖ ≤ ‖t‖ := norm_le_of_coord_abs_le fun i => by
    change |min (x i) B| ≤ |B|
    rw [abs_of_nonneg (le_min (hx.1 i) (abs_nonneg r)), abs_of_nonneg (abs_nonneg r)]
    exact min_le_right _ _
  have hbound : ‖x - w‖ ≤ (B + D) / μ := by
    by_cases hxw : x = w
    · rw [hxw, sub_self, norm_zero]
      positivity
    obtain ⟨i, hi⟩ := hP hx.1 hw
    have hpos : 0 < μ * ‖x - w‖ ^ 2 :=
      mul_pos hμ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxw)) _)
    have hxi : B < x i := by
      by_contra! h
      have he : x i - w i = 0 := by change x i - min (x i) B = 0; rw [min_eq_left h, sub_self]
      have hz : ProductVI.blockPairing F x w i = 0 := by
        simp [ProductVI.blockPairing, he]
      linarith only [hi, hpos, hz]
    have hwi : w i = B := min_eq_right hxi.le
    have hNi : min (x i) (F x i) ≤ B :=
      (le_abs_self _).trans ((PiLp.norm_apply_le (coordMin x (F x)) i).trans
        (hx.2.trans (le_abs_self r)))
    have hFi : F x i ≤ B := (min_le_iff.mp hNi).resolve_left (not_le.mpr hxi)
    have hFw : -(D) ≤ F w i := by
      have hb := (PiLp.norm_apply_le (F w) i).trans (hFD _ hw hwt)
      exact (abs_le.mp hb).1
    have hdif : 0 ≤ x i - w i := by rw [hwi]; exact sub_nonneg.mpr hxi.le
    have hdifB : x i - w i ≤ ‖x - w‖ :=
      (le_abs_self _).trans (PiLp.norm_apply_le (x - w) i)
    have hb : μ * ‖x - w‖ ^ 2 ≤ (B + D) * ‖x - w‖ := by
      have hle : F x i - F w i ≤ B + D := by linarith only [hFi, hFw]
      have hn : 0 ≤ B + D := add_nonneg (abs_nonneg r) hD
      have hrow : ProductVI.blockPairing F x w i ≤ (B + D) * (x i - w i) := by
        change (x i - w i) * (F x i - F w i) ≤ _
        rw [mul_comm (x i - w i)]
        exact mul_le_mul_of_nonneg_right hle hdif
      exact hi.trans (hrow.trans (mul_le_mul_of_nonneg_left hdifB hn))
    apply (le_div_iff₀ hμ).mpr
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (sub_ne_zero.mpr hxw))
    nlinarith only [hb]
  have htri := norm_add_le (x - w) w
  rw [sub_add_cancel] at htri
  exact htri.trans (add_le_add hbound hwt)

end Complementarity.InteriorPoint
