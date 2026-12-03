/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Equation.RootStability
import Numlib.ThirdParty.FixedPoint.Brouwer
import Numlib.Topology.LocalHomeomorphism

/-!
# Strong regularity and strong stability of equations

A Lipschitz inverse for small right-hand sides turns the perturbation of an
equation into a fixed-point problem on a compact convex ball.
-/

open Filter Metric Set Topology
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {D : Set E} {f : E → F} {a : E}

/-- Strong stability applies to constant perturbations and yields strong regularity. -/
theorem IsEquationStronglyStableZero.isEquationStronglyRegularZero
    (h : IsEquationStronglyStableZero D f a) (hf : ContinuousOn f D) :
    IsEquationStronglyRegularZero D f a := by
  refine ⟨h.1, fun U hU ↦ ?_⟩
  obtain ⟨ε, hε, c, hc, hex, hb⟩ := h.2 U hU
  have hshift (q : F) (hq : ‖q‖ < ε) :
      EquationPerturbationWithin D f (closure U) ε (fun x ↦ f x - q) :=
    ⟨hf.sub continuousOn_const, fun x _ ↦ by rwa [sub_sub_cancel_left, norm_neg]⟩
  refine ⟨ε, hε, c, hc, fun q hq ↦ ?_, fun x hx y hy hxf hyf ↦ ?_⟩
  · obtain ⟨x, hx, he⟩ := hex _ (hshift q hq)
    exact ⟨x, hx, sub_eq_zero.mp he⟩
  · exact hb _ (hshift (f x) hxf) _ (hshift (f y) hyf) x hx y hy (sub_self _) (sub_self _)

/-- Strong regularity implies strong stability. Brouwer's theorem produces a
fixed point of the local inverse composed with the perturbation error. -/
theorem IsEquationStronglyRegularZero.isEquationStronglyStableZero
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : IsEquationStronglyRegularZero D f a) (hf : ContinuousOn f D) :
    IsEquationStronglyStableZero D f a := by
  classical
  refine ⟨h.1, fun U hU ↦ ?_⟩
  obtain ⟨ε, hε, c, hc, hex, hb⟩ := h.2 U hU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU.isOpen a hU.mem
  let R := r / 2
  have hR : 0 < R := half_pos hr
  let C := closedBall a R
  have hCU : C ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hCD : C ⊆ D := hCU.trans (subset_closure.trans hU.closure_subset)
  let δ := min ε (R / c)
  have hδ : 0 < δ := lt_min hε (div_pos hR hc)
  let Q := ball (0 : F) ε
  have hQ (q : Q) : ‖(q : F)‖ < ε := mem_ball_zero_iff.mp q.property
  choose T hTU hTq using fun q : Q ↦ hex q (hQ q)
  have hTsmall (q : Q) : ‖f (T q)‖ < ε := by rw [hTq q]; exact hQ q
  have hTc : Continuous T := by
    apply (LipschitzWith.of_dist_le_mul (K := ⟨c, hc.le⟩) fun q q' ↦ ?_).continuous
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    calc
      ‖T q - T q'‖ ≤ c * ‖f (T q) - f (T q')‖ :=
        hb (T q) (hTU q) (T q') (hTU q') (hTsmall q) (hTsmall q')
      _ = c * ‖(q : F) - q'‖ := by rw [hTq q, hTq q']
  have hsmall (g : E → F) (hg : EquationPerturbationWithin D f (closure U) δ g)
      (x : E) (hx : x ∈ U) (hz : g x = 0) : ‖f x‖ < ε := by
    have hδx := (hg.2 x (subset_closure hx)).trans_le (min_le_left _ _)
    simpa only [hz, zero_sub, norm_neg] using hδx
  refine ⟨δ, hδ, c, hc, ?_, ?_⟩
  · intro g hg
    let e (x : C) := f x - g x
    have henorm (x : C) : ‖e x‖ < δ := by
      change ‖f x - g x‖ < δ
      rw [norm_sub_rev]
      exact hg.2 x (subset_closure (hCU x.property))
    have heQ (x : C) : e x ∈ Q := mem_ball_zero_iff.mpr ((henorm x).trans_le (min_le_left _ _))
    let Φ (x : C) := T ⟨e x, heQ x⟩
    have hΦC (x : C) : Φ x ∈ C := by
      have hΦq : f (Φ x) = e x := hTq ⟨e x, heQ x⟩
      have hnorm : ‖Φ x - a‖ ≤ c * ‖e x‖ := by
        have hpair := hb (Φ x) (hTU _) a hU.mem
          (hTsmall ⟨e x, heQ x⟩) (by simpa only [h.1.1, norm_zero] using hε)
        simpa only [h.1.1, sub_zero, hΦq] using hpair
      rw [show C = closedBall a R from rfl, mem_closedBall, dist_eq_norm]
      exact hnorm.trans ((lt_div_iff₀' hc).mp ((henorm x).trans_le (min_le_right _ _))).le
    have hec : Continuous e := by
      exact (continuousOn_iff_continuous_domRestrict.mp (hf.mono hCD)).sub
        (continuousOn_iff_continuous_domRestrict.mp (hg.1.mono hCD))
    have hΦc : Continuous Φ := hTc.comp (hec.subtype_mk heQ)
    let A : C(C, C) := ⟨fun x ↦ ⟨Φ x, hΦC x⟩, hΦc.subtype_mk hΦC⟩
    obtain ⟨x, hfixed⟩ := Numlib.FixedPoint.brouwer_fixed_point C (convex_closedBall _ _)
      (isCompact_closedBall _ _) ⟨a, mem_closedBall_self hR.le⟩ A
    have hx : Φ x = x := congrArg Subtype.val hfixed
    have hfun : f (Φ x) = f x - g x := hTq ⟨e x, heQ x⟩
    rw [hx] at hfun
    exact ⟨x, hCU x.property, sub_eq_self.mp hfun.symm⟩
  · intro g hg k hk x hx y hy hzero hz
    exact hb x hx y hy (hsmall g hg x hx hzero) (hsmall k hk y hy hz)

/-- A local inverse Lipschitz estimate and a neighborhood in the image
suffice for strong regularity on every bounded isolating neighborhood. -/
theorem IsEquationStronglyRegularZero.of_local_inverse [ProperSpace E] {V : Set E} {c : ℝ}
    (hf : ContinuousOn f D) (ha : f a = 0) (hVD : V ⊆ D) (hV : IsOpen V) (haV : a ∈ V)
    (hImage : f '' V ∈ 𝓝 (0 : F)) (hc : 0 < c)
    (hb : ∀ x ∈ V, ∀ y ∈ V, ‖x - y‖ ≤ c * ‖f x - f y‖) :
    IsEquationStronglyRegularZero D f a := by
  have hbase (x : E) (hx : x ∈ V) : ‖x - a‖ ≤ c * ‖f x‖ := by
    simpa only [ha, sub_zero] using hb x hx a haV
  have hnearV : ∀ᶠ x in 𝓝 a, x ∈ V := hV.mem_nhds haV
  have hIso := IsIsolatedEquationZero.of_eventually_error_bound
    (mem_of_superset (hV.mem_nhds haV) hVD) ha
    ⟨c, hc, hnearV.mono hbase⟩
  refine ⟨hIso, fun U hU ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU.isOpen a hU.mem
  obtain ⟨ρ, hρ, hρI⟩ := Metric.mem_nhds_iff.mp hImage
  obtain ⟨τ, hτ, hnear⟩ := hU.exists_residual_cutoff hf hV haV
  let ε := min (min ρ τ) (r / c)
  have hε : 0 < ε := lt_min (lt_min hρ hτ) (div_pos hr hc)
  have hεR : ε ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hετ : ε ≤ τ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, c, hc, ?_, fun x hx y hy hxf hyf ↦ ?_⟩
  · intro q hq
    obtain ⟨x, hx, he⟩ := hρI (mem_ball_zero_iff.mpr (hq.trans_le hεR))
    have hdist : ‖x - a‖ < r := (hbase x hx).trans_lt (by
      rw [he]
      exact (lt_div_iff₀' hc).mp (hq.trans_le (min_le_right _ _)))
    exact ⟨x, hball (mem_ball.mpr (by rwa [dist_eq_norm])), he⟩
  · exact hb x (hnear x (subset_closure hx) (hxf.trans_le hετ))
      y (hnear y (subset_closure hy) (hyf.trans_le hετ))

/-- Strong regularity of a locally Lipschitz map gives a Lipschitz local homeomorphism. -/
theorem IsEquationStronglyRegularZero.isLocallyLipschitzHomeomorphAtOn
    (h : IsEquationStronglyRegularZero D f a) (hf : ContinuousOn f D)
    (hLip : ∃ K : ℝ≥0, ∃ W ∈ 𝓝 a, LipschitzOnWith K f W) :
    IsLocallyLipschitzHomeomorphAtOn D f a := by
  obtain ⟨U, hU⟩ := h.1.2
  obtain ⟨ε, hε, c, hc, _, hb⟩ := h.2 U hU
  obtain ⟨K, W, hW, hK⟩ := hLip
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hW
  let V := (U ∩ f ⁻¹' (ball 0 ε)) ∩ ball a r
  have hUc : ContinuousOn f U := hf.mono (subset_closure.trans hU.closure_subset)
  have hV : IsOpen V :=
    (hUc.isOpen_inter_preimage hU.isOpen isOpen_ball).inter isOpen_ball
  have haV : a ∈ V := ⟨⟨hU.mem, by simp [h.1.1, hε]⟩, mem_ball_self hr⟩
  refine ⟨V, fun x hx ↦ hU.closure_subset (subset_closure hx.1.1), hV, haV, K,
    ⟨c, hc.le⟩, hK.mono (fun x hx ↦ hball hx.2), AntilipschitzWith.of_le_mul_dist ?_⟩
  intro x y
  change dist (x : E) y ≤ c * dist (f x) (f y)
  rw [dist_eq_norm, dist_eq_norm]
  exact hb x x.property.1.1 y y.property.1.1
    (mem_ball_zero_iff.mp x.property.1.2) (mem_ball_zero_iff.mp y.property.1.2)
