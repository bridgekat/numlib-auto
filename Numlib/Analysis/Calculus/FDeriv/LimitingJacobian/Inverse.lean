/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Secant
import Numlib.Nonlinear.Newton.LinearInverseBounds
import Numlib.ThirdParty.FixedPoint.Brouwer
import Numlib.Topology.LocalHomeomorphism

/-!
# Inverting a map with nonsingular generalized Jacobians
-/

open Filter Metric Newton Set Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {G : E → E} {U W : Set E} {a : E} {K : NNReal}

omit [FiniteDimensional ℝ E] in
private theorem norm_le_mul_norm_apply_of_uniform_inverse {C : ℝ}
    {A : E →L[ℝ] E} (e : E ≃L[ℝ] E) (he : (e : E →L[ℝ] E) = A)
    (hCe : ‖(e.symm : E →L[ℝ] E)‖ ≤ C) (d : E) :
    ‖d‖ ≤ C * ‖A d‖ := by
  rw [← he]
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
    ((e.symm : E →L[ℝ] E).le_opNorm (e d)).trans
      (mul_le_mul_of_nonneg_right hCe (norm_nonneg _))

/-- A nonsingular Clarke Jacobian gives uniform inverse Lipschitz bounds on
a ball. On every smaller closed ball centered at the base point, its image
contains an explicitly sized ball. -/
theorem exists_lipschitz_inverse_ball_of_clarkeJacobianWithin
    (hU : IsOpen U) (ha : a ∈ U) (hW : W ∈ 𝓝 a) (hLip : LipschitzOnWith K G W)
    (hInv : ∀ A ∈ clarkeJacobianWithin G U a, Function.Injective A) :
    ∃ r > 0, ∃ C > (0 : ℝ), ball a r ⊆ U ∩ W ∧
      (∀ y ∈ ball a r, ∀ z ∈ ball a r, dist y z ≤ C * dist (G y) (G z)) ∧
      ∀ s ∈ Ioo 0 r, ball (G a) (s / C) ⊆ G '' ball a s := by
  let K₀ := clarkeJacobianWithin G U a
  have hK₀ : IsCompact K₀ := isCompact_clarkeJacobianWithin_of_lipschitzOnWith hW hLip
  obtain ⟨C, hC, O, hO, hKO, hOi⟩ :=
    exists_open_superset_of_compact_injective_linearMaps hK₀ hInv
  obtain ⟨δ, hδ, hδO⟩ := hK₀.exists_thickening_subset_open hO hKO
  let S := cthickening (δ / 2) K₀
  have hS : IsCompact S := hK₀.cthickening
  have hSv : Convex ℝ S :=
    (convex_clarkeJacobianWithin (f := G) (U := U) (a := a)).cthickening _
  have hSO : S ⊆ O := (cthickening_subset_thickening' hδ (half_lt_self hδ) K₀).trans hδO
  have hnorm (A : E →L[ℝ] E) (hA : A ∈ S) (d : E) : ‖d‖ ≤ C * ‖A d‖ := by
    obtain ⟨e, he, _, hCe⟩ := hOi A (hSO hA)
    exact norm_le_mul_norm_apply_of_uniform_inverse e he hCe d
  have hNS := upperHemicontinuousAt_clarkeJacobianWithin_of_lipschitzOnWith
    (U := U) hW hLip
  have hnear : ∀ᶠ z in 𝓝 a, clarkeJacobianWithin G U z ⊆ S := by
    have hSnh : S ∈ 𝓝ˢ K₀ := cthickening_mem_nhdsSet K₀ (half_pos hδ)
    exact ((upperHemicontinuousAt_iff.mp hNS) S hSnh).mono fun _ h => subset_of_mem_nhdsSet h
  obtain ⟨r, hr, hrsub⟩ := Metric.eventually_nhds_iff_ball.mp
    (hnear.and (inter_mem (hU.mem_nhds ha) hW))
  have hrUW : ball a r ⊆ U ∩ W := fun z hz => (hrsub z hz).2
  have hsec (x y : E) (hx : x ∈ ball a r) (hy : y ∈ ball a r) :
      ∃ A ∈ S, A (y - x) = G y - G x := by
    have hseg := (convex_ball a r).segment_subset hx hy
    have hG : LocallyLipschitzOn (ball a r) G :=
      fun _ _ => ⟨K, ball a r, self_mem_nhdsWithin, hLip.mono (hrUW.trans inter_subset_right)⟩
    have hSw : ∀ z ∈ openSegment ℝ x y, clarkeJacobianWithin G (ball a r) z ⊆ S := by
      intro z hz
      have hzball := hseg (openSegment_subset_segment ℝ x y hz)
      have hm : limitingJacobianWithin G (ball a r) z ⊆ limitingJacobianWithin G U z := by
        rintro A ⟨p, hp, hpl, hAl⟩
        exact ⟨p, fun n => ⟨(hrUW (hp n).1).1, (hp n).2⟩, hpl, hAl⟩
      exact (convexHull_mono hm).trans (hrsub z hzball).1
    exact exists_apply_eq_sub_of_clarkeJacobianWithin_subset isOpen_ball hG hseg hS hSv hSw
  have hdist (x : E) (hx : x ∈ ball a r) (y : E) (hy : y ∈ ball a r) :
      dist x y ≤ C * dist (G x) (G y) := by
    obtain ⟨A, hA, he⟩ := hsec y x hy hx
    simpa only [dist_eq_norm, he] using hnorm A hA (x - y)
  refine ⟨r, hr, C, hC, hrUW, hdist, ?_⟩
  intro s hs w hw
  have hspos : 0 < s := hs.1
  have hw' : ‖w - G a‖ < s / C := by simpa only [mem_ball, dist_eq_norm] using hw
  let B := closedBall (0 : E) s
  obtain ⟨A₀, hA₀, _⟩ := hsec a a (mem_ball_self hr) (mem_ball_self hr)
  obtain ⟨e, he, _, _⟩ := hOi A₀ (hSO hA₀)
  have hB (x : B) : a + (x : E) ∈ ball a r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hx := x.property
    change dist (x : E) 0 ≤ s at hx
    rw [dist_zero_right] at hx
    exact hx.trans_lt hs.2
  by_contra hn
  have hno (x : B) : G (a + (x : E)) ≠ w := by
    intro h
    have hle := hdist (a + (x : E)) (hB x) a (mem_ball_self hr)
    rw [h, dist_eq_norm, add_sub_cancel_left, dist_eq_norm] at hle
    have hxs : ‖(x : E)‖ < s :=
      hle.trans_lt (by calc
        C * ‖w - G a‖ < C * (s / C) := mul_lt_mul_of_pos_left hw' hC
        _ = s := by rw [mul_div_cancel₀ _ hC.ne'])
    exact hn ⟨a + (x : E), by simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left] using hxs, h⟩
  let V (x : B) := e.symm (G (a + (x : E)) - w)
  have hVnz (x : B) : V x ≠ 0 := fun h => hno x
    (sub_eq_zero.mp (e.symm.injective (h.trans e.symm.map_zero.symm)))
  have hVc : Continuous V := by
    have hX : Continuous (fun x : B => a + (x : E)) := continuous_const.add continuous_subtype_val
    have hGW := (hLip.mono (hrUW.trans inter_subset_right)).continuousOn
    have hg := hGW.comp_continuous hX hB
    exact e.symm.continuous.comp (hg.sub continuous_const)
  let T (x : B) := (-(s / ‖V x‖)) • V x
  have hTs (x : B) : ‖T x‖ = s := by
    simp only [T, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos hspos (norm_pos_iff.mpr (hVnz x))),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hVnz x))]
  have hTc : Continuous T :=
    (continuous_const.div hVc.norm
      (fun x => norm_ne_zero_iff.mpr (hVnz x))).neg.smul hVc
  have hTmem (x : B) : T x ∈ B := by
    change dist (T x) 0 ≤ s
    rw [dist_zero_right, hTs]
  let M : C(B, B) := ⟨fun x => ⟨T x, hTmem x⟩, hTc.subtype_mk hTmem⟩
  obtain ⟨x, hfix⟩ := Numlib.FixedPoint.brouwer_fixed_point B (convex_closedBall _ _)
    (isCompact_closedBall _ _) ⟨0, mem_closedBall_self hspos.le⟩ M
  have hxT : T x = (x : E) := congrArg Subtype.val hfix
  have hxnorm : ‖(x : E)‖ = s := hxT ▸ hTs x
  let t := ‖V x‖ / s
  have ht : 0 < t := div_pos (norm_pos_iff.mpr (hVnz x)) hspos
  have hVx : V x = -(t • (x : E)) := by
    rw [← hxT]
    change V x = -(t • (-(s / ‖V x‖) • V x))
    dsimp only [t]
    rw [smul_smul, mul_neg, div_mul_div_comm,
      show ‖V x‖ * s / (s * ‖V x‖) = 1 by rw [mul_comm s, div_self
        (mul_ne_zero (norm_ne_zero_iff.mpr (hVnz x)) hspos.ne')], neg_smul, one_smul, neg_neg]
  have hrad : G (a + (x : E)) - w = -(t • A₀ (x : E)) := by
    have heq := congrArg e hVx
    simpa only [V, e.apply_symm_apply, map_neg, map_smul, ← he,
      ContinuousLinearEquiv.coe_coe] using heq
  obtain ⟨A, hA, hAeq⟩ := hsec a (a + (x : E)) (mem_ball_self hr) (hB x)
  rw [add_sub_cancel_left] at hAeq
  let R := (1 / (1 + t)) • A + (t / (1 + t)) • A₀
  have ht' : 0 < 1 + t := by positivity
  have hR : R ∈ S := hSv hA hA₀ (div_nonneg zero_le_one ht'.le) (div_nonneg ht.le ht'.le)
    (by rw [← add_div, div_self ht'.ne'])
  have hReq : (1 + t) • R (x : E) = w - G a := by
    have heq : (1 + t) • R (x : E) = A (x : E) + t • A₀ (x : E) := by
      have hmul (u : ℝ) : (1 + t) * (u / (1 + t)) = u := mul_div_cancel₀ u ht'.ne'
      simp only [R, add_apply, smul_apply, smul_add, smul_smul, hmul, one_smul]
    rw [heq, hAeq]
    calc
      G (a + (x : E)) - G a + t • A₀ (x : E) =
          (G (a + (x : E)) - w) + t • A₀ (x : E) + (w - G a) := by abel
      _ = w - G a := by rw [hrad, neg_add_cancel, zero_add]
  have hscale : ‖R (x : E)‖ ≤ ‖w - G a‖ := by
    rw [← hReq, norm_smul, Real.norm_eq_abs, abs_of_pos ht']
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  have habs := (hnorm R hR (x : E)).trans (mul_le_mul_of_nonneg_left hscale hC.le)
  rw [hxnorm] at habs
  exact (not_lt_of_ge (by rw [div_le_iff₀ hC, mul_comm]; exact habs)) hw'
