/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Numlib.Analysis.Calculus.FDeriv.Bouligand

/-!
# Operations on Bouligand derivatives

Bouligand derivatives obey a chain rule. A strictly Fréchet differentiable outer function
preserves strong Bouligand differentiability. These results also give derivatives of
constructions from scalar minimum and positive-part functions.

## Main results

* `HasBouligandDerivativeAt.comp` gives the chain rule for Bouligand derivatives.
* `HasStrongBouligandDerivativeAt.comp_hasStrictFDerivAt` gives the strong chain rule.
-/

open Asymptotics Filter Set
open scoped Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {g : F → G} {D : E → F} {D' : F → G} {x : E}

/-- A Bouligand differentiable function is continuous at the base point. -/
theorem HasBouligandDerivativeAt.continuousAt (h : HasBouligandDerivativeAt f D x) :
    ContinuousAt f x := by
  obtain ⟨K, U, hU, hL⟩ := h.1
  exact hL.continuousOn.continuousAt hU

/-- The Bouligand derivative of a composite is the composite of the two directional derivative
maps, at the corresponding base points. -/
theorem HasBouligandDerivativeAt.comp (hg : HasBouligandDerivativeAt g D' (f x))
    (hf : HasBouligandDerivativeAt f D x) :
    HasBouligandDerivativeAt (g ∘ f) (D' ∘ D) x := by
  constructor
  · obtain ⟨Kf, U, hU, hfL⟩ := hf.1
    obtain ⟨Kg, V, hV, hgL⟩ := hg.1
    exact ⟨Kg * Kf, U ∩ f ⁻¹' V, inter_mem hU (hf.continuousAt hV),
      hgL.comp (hfL.mono inter_subset_left) ((mapsTo_preimage f V).mono_left inter_subset_right)⟩
  · intro d
    rw [hasRightLineDerivAt_iff_tendsto]
    have htid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
    have hp := htid.prodMk (hasRightLineDerivAt_iff_tendsto.mp (hf.2 d))
    apply ((hg.tendsto_rightLineSlope_prod (D d)).comp hp).congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    have ht' : 0 < t := ht
    have hstep : f x + t • rightLineSlope f x t d = f (x + t • d) := by
      simp only [rightLineSlope, smul_inv_smul₀ ht'.ne', add_sub_cancel]
    change t⁻¹ • (g (f x + t • rightLineSlope f x t d) - g (f x)) =
      t⁻¹ • (g (f (x + t • d)) - g (f x))
    rw [hstep]

/-- The composition of two Bouligand differentiable functions is Bouligand differentiable. -/
theorem BouligandDifferentiableAt.comp (hg : BouligandDifferentiableAt g (f x))
    (hf : BouligandDifferentiableAt f x) : BouligandDifferentiableAt (g ∘ f) x :=
  ⟨_, hg.hasBouligandDerivativeAt.comp hf.hasBouligandDerivativeAt⟩

private theorem HasStrictFDerivAt.comp_bouligand_of_zero
    (hg : HasStrictFDerivAt g (0 : F →L[ℝ] G) (f x)) (hf : HasBouligandDerivativeAt f D x) :
    HasStrictFDerivAt (g ∘ f) (0 : E →L[ℝ] G) x := by
  obtain ⟨K, U, hU, hL⟩ := hf.1
  have hO : (fun p : E × E ↦ f p.1 - f p.2) =O[𝓝 (x, x)] (fun p ↦ p.1 - p.2) := by
    apply IsBigO.of_bound K
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod hU hU] with p hp
    exact hL.norm_sub_le hp.1 hp.2
  have hp : Tendsto (fun p : E × E ↦ (f p.1, f p.2)) (𝓝 (x, x)) (𝓝 (f x, f x)) :=
    (hf.continuousAt.comp continuousAt_fst).prodMk (hf.continuousAt.comp continuousAt_snd)
  have ho := hg.isLittleO.comp_tendsto hp
  apply HasStrictFDerivAt.of_isLittleO
  simp only [Function.comp_apply, zero_apply, sub_zero] at ho ⊢
  exact ho.trans_isBigO hO

/-- If the inner function has a strong Bouligand derivative and the outer function has a
strict Fréchet derivative at the image point, their composite has a strong Bouligand
derivative given by composing the two derivative maps. -/
theorem HasStrongBouligandDerivativeAt.comp_hasStrictFDerivAt {L : F →L[ℝ] G}
    (hf : HasStrongBouligandDerivativeAt f D x) (hg : HasStrictFDerivAt g L (f x)) :
    HasStrongBouligandDerivativeAt (g ∘ f) (L ∘ D) x := by
  have hgB := hg.hasStrongBouligandDerivativeAt
  refine ⟨hgB.1.comp hf.1, ?_⟩
  let eF : E → F := fun y ↦ f y - f x - D (y - x)
  let eG : F → G := fun v ↦ g v - g (f x) - L (v - f x)
  have hg0 : HasStrictFDerivAt (eG ∘ f) (0 : E →L[ℝ] G) x :=
    hgB.2.comp_bouligand_of_zero hf.1
  have hf0 : HasStrictFDerivAt (L ∘ eF) (0 : E →L[ℝ] G) x := by
    change HasStrictFDerivAt (fun y ↦ L (f y - f x - D (y - x))) 0 x
    simpa only [ContinuousLinearMap.comp_zero] using L.hasStrictFDerivAt.comp x hf.2
  have he : (fun y ↦ (g ∘ f) y - (g ∘ f) x - (L ∘ D) (y - x)) =
      (eG ∘ f) + (L ∘ eF) := by
    funext y
    simp only [Pi.add_apply, Function.comp_apply, eF, eG, map_sub]
    abel
  rw [he]
  simpa only [zero_add] using hg0.add hf0

/-- The Bouligand derivative of a pair of functions pairs their directional derivatives. -/
theorem HasBouligandDerivativeAt.prodMk {h : E → G} {Dh : E → G}
    (hf : HasBouligandDerivativeAt f D x) (hh : HasBouligandDerivativeAt h Dh x) :
    HasBouligandDerivativeAt (fun y ↦ (f y, h y)) (fun d ↦ (D d, Dh d)) x := by
  obtain ⟨Kf, U, hU, hfL⟩ := hf.1
  obtain ⟨Kh, V, hV, hhL⟩ := hh.1
  refine ⟨⟨max Kf Kh, U ∩ V, inter_mem hU hV,
    (hfL.mono inter_subset_left).prodMk (hhL.mono inter_subset_right)⟩, fun d ↦ ?_⟩
  exact HasDerivWithinAt.prodMk (hf.2 d) (hh.2 d)

/-- A pair of Bouligand differentiable functions is Bouligand differentiable. -/
theorem BouligandDifferentiableAt.prodMk {h : E → G}
    (hf : BouligandDifferentiableAt f x) (hh : BouligandDifferentiableAt h x) :
    BouligandDifferentiableAt (fun y ↦ (f y, h y)) x :=
  ⟨_, hf.hasBouligandDerivativeAt.prodMk hh.hasBouligandDerivativeAt⟩

/-- Differences of Bouligand differentiable functions have the
difference of the directional models as their derivative. -/
theorem HasBouligandDerivativeAt.sub {g : E → F} {Dg : E → F}
    (hf : HasBouligandDerivativeAt f D x) (hg : HasBouligandDerivativeAt g Dg x) :
    HasBouligandDerivativeAt (fun y => f y - g y) (fun d => D d - Dg d) x := by
  let L := ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F
  have hL : HasBouligandDerivativeAt (L : F × F → F) (L : F × F → F) (f x, g x) :=
    L.hasStrictFDerivAt.hasStrongBouligandDerivativeAt.1
  exact HasBouligandDerivativeAt.comp (f := fun y : E => (f y, g y)) (x := x)
    hL (hf.prodMk hg)

/-- A local equality preserves the Bouligand derivative. -/
theorem HasBouligandDerivativeAt.congr_of_eventuallyEq {h : E → F}
    (hf : HasBouligandDerivativeAt f D x) (he : h =ᶠ[𝓝 x] f) :
    HasBouligandDerivativeAt h D x := by
  obtain ⟨K, U, hU, hL⟩ := hf.1
  refine ⟨⟨K, U ∩ {y | h y = f y}, inter_mem hU he, ?_⟩, fun d ↦ ?_⟩
  · intro y hy z hz
    rw [show h y = f y from hy.2, show h z = f z from hz.2]
    exact hL hy.1 hz.1
  · rw [hasRightLineDerivAt_iff_tendsto]
    have hv : ContinuousAt (fun t : ℝ ↦ x + t • d) 0 := by fun_prop
    have hlim : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] 0) (𝓝 x) := by
      simpa only [zero_smul, add_zero] using
        tendsto_nhdsWithin_of_tendsto_nhds hv.tendsto
    apply (hasRightLineDerivAt_iff_tendsto.mp (hf.2 d)).congr'
    filter_upwards [hlim he] with t ht
    have ht' : h (x + t • d) = f (x + t • d) := ht
    simp only [rightLineSlope, ht', he.self_of_nhds]

/-- A continuously differentiable map is Bouligand differentiable. -/
theorem ContDiffAt.bouligandDifferentiableAt {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ n f x) (hn : n ≠ 0) : BouligandDifferentiableAt f x :=
  ⟨_, (h.hasStrictFDerivAt_fderiv hn).hasStrongBouligandDerivativeAt.1⟩

/-- A positively homogeneous Lipschitz function is its own Bouligand derivative at zero. -/
theorem LipschitzWith.hasBouligandDerivativeAt_zero_of_posHomogeneous {K : NNReal}
    (hL : LipschitzWith K f) (hh : ∀ (t : ℝ), 0 ≤ t → ∀ d : E, f (t • d) = t • f d) :
    HasBouligandDerivativeAt f f 0 := by
  refine ⟨⟨K, univ, univ_mem, hL.lipschitzOnWith⟩, fun d ↦ ?_⟩
  have hzero : f 0 = 0 := by simpa only [zero_smul] using hh 0 le_rfl 0
  rw [hasRightLineDerivAt_iff_tendsto]
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
  have ht' : 0 < t := ht
  rw [rightLineSlope, zero_add, hzero, sub_zero, hh t ht'.le, inv_smul_smul₀ ht'.ne']

/-- A local formula $f(y)=f(x)+D(y-x)$ with Lipschitz, positively homogeneous $D$
gives a strong Bouligand derivative $D$ at $x$. In this case the approximation error
vanishes on a neighborhood. -/
theorem LipschitzWith.hasStrongBouligandDerivativeAt_of_eventuallyEq {K : NNReal}
    (hL : LipschitzWith K D) (hh : ∀ (t : ℝ), 0 ≤ t → ∀ d : E, D (t • d) = t • D d)
    (he : f =ᶠ[𝓝 x] fun y ↦ f x + D (y - x)) : HasStrongBouligandDerivativeAt f D x := by
  have hzero : D 0 = 0 := by simpa only [zero_smul] using hh 0 le_rfl 0
  have hL' : LipschitzWith K (fun y ↦ f x + D (y - x)) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [dist_add_left]
    simpa only [dist_sub_right] using hL.dist_le_mul (y - x) (z - x)
  have hb : HasBouligandDerivativeAt (fun y ↦ f x + D (y - x)) D x := by
    refine ⟨⟨K, univ, univ_mem, hL'.lipschitzOnWith⟩, fun d ↦ ?_⟩
    rw [hasRightLineDerivAt_iff_tendsto]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    have ht' : 0 < t := ht
    rw [rightLineSlope, add_sub_cancel_left, sub_self, hzero, add_zero, add_sub_cancel_left,
      hh t ht'.le, inv_smul_smul₀ ht'.ne']
  refine ⟨hb.congr_of_eventuallyEq he, ?_⟩
  have hc : HasStrictFDerivAt (fun _ : E ↦ (0 : F)) (0 : E →L[ℝ] F) x :=
    hasStrictFDerivAt_const _ _
  apply hc.congr_of_eventuallyEq
  filter_upwards [he] with y hy
  have hy' : f y = f x + D (y - x) := hy
  rw [hy', add_sub_cancel_left, sub_self]

/-- The minimum of two real coordinates is Bouligand differentiable everywhere. -/
theorem bouligandDifferentiableAt_min (p : ℝ × ℝ) :
    BouligandDifferentiableAt (fun q : ℝ × ℝ ↦ min q.1 q.2) p := by
  rcases p with ⟨a, b⟩
  by_cases hab : a = b
  · subst b
    exact ⟨_, (hasStrongBouligandDerivativeAt_min_diag a).1⟩
  · exact (contDiffAt_min_of_ne (k := 1) hab).bouligandDifferentiableAt one_ne_zero

/-- The positive part of a real number is Bouligand differentiable everywhere. -/
theorem bouligandDifferentiableAt_posPart (t : ℝ) :
    BouligandDifferentiableAt (fun t : ℝ ↦ max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h0 : ContDiffAt ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) t := contDiffAt_const
    refine (h0.congr_of_eventuallyEq ?_).bouligandDifferentiableAt one_ne_zero
    filter_upwards [gt_mem_nhds ht] with y hy
    exact max_eq_left hy.le
  · refine ⟨_, (LipschitzWith.id.const_max 0).hasBouligandDerivativeAt_zero_of_posHomogeneous ?_⟩
    intro a ha d
    simpa only [id, smul_zero] using (smul_max_of_nonneg ha (0 : ℝ) d).symm
  · have hi : ContDiffAt ℝ 1 (fun t : ℝ ↦ t) t := contDiffAt_id
    refine (hi.congr_of_eventuallyEq ?_).bouligandDifferentiableAt one_ne_zero
    filter_upwards [lt_mem_nhds ht] with y hy
    exact max_eq_right hy.le
