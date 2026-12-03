/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.EReal.Lemmas
import Numlib.Analysis.Calculus.FDeriv.Bouligand
import Numlib.Optimization.Optimality.Unconstrained

/-!
# Upper Dini derivatives and constrained stationarity
-/

open Filter Set Topology

namespace Optimization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {x d : E}

/-- The upper right Dini derivative, with extended-real values to allow unbounded
directional difference quotients. -/
noncomputable def upperDiniDerivative (f : E → ℝ) (x d : E) : EReal :=
  limsup (fun t => ((rightLineSlope f x t d : ℝ) : EReal)) (𝓝[>] (0 : ℝ))

/-- A right directional derivative equals the upper Dini derivative. -/
theorem upperDiniDerivative_eq_of_hasRightLineDerivAt {v : ℝ}
    (h : HasRightLineDerivAt f v x d) :
    upperDiniDerivative f x d = v :=
  (continuous_coe_real_ereal.continuousAt.tendsto.comp
    (hasRightLineDerivAt_iff_tendsto.mp h)).limsup_eq

/-- An upper Dini derivative strictly below a real threshold implies eventual
strict upper bounds on the difference quotients at that threshold. -/
theorem eventually_rightLineSlope_lt_of_upperDiniDerivative_lt {a : ℝ}
    (h : upperDiniDerivative f x d < a) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), rightLineSlope f x t d < a := by
  exact (eventually_lt_of_limsup_lt h).mono fun _ ht => EReal.coe_lt_coe_iff.mp ht

private theorem tendsto_ray (x d : E) :
    Tendsto (fun t : ℝ => x + t • d) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  have h : Continuous (fun t : ℝ => x + t • d) := by fun_prop
  simpa only [zero_smul, add_zero] using (h.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

private theorem eventually_norm_rightLineSlope_sub_le {L : NNReal} {U : Set E}
    (hU : U ∈ 𝓝 x) (hL : LipschitzOnWith L f U) (d e : E) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖rightLineSlope f x t d - rightLineSlope f x t e‖ ≤ (L : ℝ) * ‖d - e‖ := by
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    tendsto_ray x d hU, tendsto_ray x e hU] with t ht hd he
  exact norm_rightLineSlope_sub_le hL ht hd he

private theorem rightLineSlope_zero (f : E → ℝ) (x : E) (t : ℝ) :
    rightLineSlope f x t 0 = 0 := by
  simp [rightLineSlope]

/-- The upper right Dini derivative is positively homogeneous in the direction. -/
theorem upperDiniDerivative_nonneg_smul {a : ℝ} (ha : 0 ≤ a) :
    upperDiniDerivative f x (a • d) = (a : EReal) * upperDiniDerivative f x d := by
  obtain rfl | ha := ha.eq_or_lt
  · simp only [zero_smul, EReal.coe_zero, zero_mul, upperDiniDerivative,
      rightLineSlope_zero, limsup_const]
  have hmap : map (fun t : ℝ => a * t) (𝓝[>] (0 : ℝ)) = 𝓝[>] 0 := by
    have hs : Function.Surjective (fun t : ℝ => a * t) := fun y => ⟨y / a, by field_simp⟩
    simpa only [comap_mulLeft_nhdsGT_zero ha] using
      map_comap_of_surjective hs (𝓝[>] (0 : ℝ))
  have hquot : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ((rightLineSlope f x t (a • d) : ℝ) : EReal) =
        (a : EReal) * ((rightLineSlope f x (a * t) d : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    have ht0 : 0 < t := ht
    rw [← EReal.coe_mul]
    apply congrArg Real.toEReal
    simp only [rightLineSlope, smul_smul, smul_eq_mul, mul_comm t a]
    field_simp
  calc
    _ = limsup (fun t => (a : EReal) * ((rightLineSlope f x (a * t) d : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) := limsup_congr hquot
    _ = (a : EReal) * limsup (fun t => ((rightLineSlope f x (a * t) d : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) :=
      EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ha.le) (EReal.coe_ne_top _)
    _ = _ := by
      unfold upperDiniDerivative limsup
      congr 2
      conv_rhs => rw [← hmap, Filter.map_map]
      rfl

/-- The upper Dini derivative is finite when the objective is locally Lipschitz. -/
theorem coe_toReal_upperDiniDerivative {L : NNReal} {U : Set E}
    (hU : U ∈ 𝓝 x) (hL : LipschitzOnWith L f U) (d : E) :
    ((upperDiniDerivative f x d).toReal : EReal) = upperDiniDerivative f x d := by
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), |rightLineSlope f x t d| ≤ (L : ℝ) * ‖d‖ := by
    simpa only [rightLineSlope_zero, sub_zero, Real.norm_eq_abs] using
      eventually_norm_rightLineSlope_sub_le hU hL d 0
  have hu : upperDiniDerivative f x d ≤ (((L : ℝ) * ‖d‖) : EReal) :=
    limsup_le_of_le (h := hbound.mono fun _ ht => EReal.coe_le_coe_iff.mpr (abs_le.mp ht).2)
  have hl : ((-((L : ℝ) * ‖d‖) : ℝ) : EReal) ≤ upperDiniDerivative f x d :=
    le_limsup_of_frequently_le (hbound.mono fun _ ht =>
      EReal.coe_le_coe_iff.mpr (abs_le.mp ht).1).frequently
  exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hu)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hl)

/-- The upper Dini derivative is Lipschitz as a function of the direction
with any Lipschitz constant for the objective near the base point. -/
theorem lipschitzWith_upperDiniDerivative {L : NNReal} {U : Set E}
    (hU : U ∈ 𝓝 x) (hL : LipschitzOnWith L f U) :
    LipschitzWith L (fun d => (upperDiniDerivative f x d).toReal) := by
  have hle (d e : E) : (upperDiniDerivative f x d).toReal ≤
      (upperDiniDerivative f x e).toReal + (L : ℝ) * ‖d - e‖ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hlt : upperDiniDerivative f x e <
        (((upperDiniDerivative f x e).toReal + ε : ℝ) : EReal) := by
      calc
        _ = ((upperDiniDerivative f x e).toReal : EReal) :=
          (coe_toReal_upperDiniDerivative hU hL e).symm
        _ < _ := EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε)
    apply EReal.coe_le_coe_iff.mp
    rw [coe_toReal_upperDiniDerivative hU hL d]
    refine limsup_le_of_le (h := ?_)
    filter_upwards [eventually_rightLineSlope_lt_of_upperDiniDerivative_lt hlt,
      eventually_norm_rightLineSlope_sub_le hU hL d e] with t ht hde
    apply EReal.coe_le_coe_iff.mpr
    have hh := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hde)
    linarith
  refine LipschitzWith.of_dist_le_mul fun d e => ?_
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  refine ⟨?_, by linarith [hle d e]⟩
  have he := hle e d
  rw [norm_sub_rev e d] at he
  linarith

/-- The upper Dini derivative is continuous in the direction for an objective
that is locally Lipschitz at the base point. -/
theorem continuous_upperDiniDerivative {L : NNReal} {U : Set E}
    (hU : U ∈ 𝓝 x) (hL : LipschitzOnWith L f U) :
    Continuous (upperDiniDerivative f x) := by
  convert continuous_coe_real_ereal.comp (lipschitzWith_upperDiniDerivative hU hL).continuous
    using 1
  exact funext fun d => (coe_toReal_upperDiniDerivative hU hL d).symm

/-- A feasible point is Dini stationary when its upper right Dini derivative
is nonnegative in every positive tangent direction. -/
def IsDiniStationary (f : E → ℝ) (X : Set E) (x : E) : Prop :=
  x ∈ X ∧ ∀ d ∈ posTangentConeAt X x, 0 ≤ upperDiniDerivative f x d

/-- For a convex feasible set and an ambient locally Lipschitz objective,
testing Dini stationarity on feasible displacements suffices. -/
theorem isDiniStationary_iff_nonneg_feasibleDisplacement {X U : Set E} {L : NNReal}
    (hX : Convex ℝ X) (hx : x ∈ X) (hU : U ∈ 𝓝 x) (hL : LipschitzOnWith L f U) :
    IsDiniStationary f X x ↔ ∀ d : E, x + d ∈ X → 0 ≤ upperDiniDerivative f x d := by
  refine ⟨fun h d hd => h.2 d ?_, fun h => ⟨hx, fun d hd => ?_⟩⟩
  · simpa only [add_sub_cancel_left] using
      sub_mem_posTangentConeAt_of_segment_subset (hX.segment_subset hx hd)
  · obtain ⟨c, v, _, hv, hdir⟩ := mem_tangentConeAt_iff_exists_seq.mp hd
    have hlim := (continuous_upperDiniDerivative hU hL).continuousAt.tendsto.comp hdir
    refine ge_of_tendsto hlim ?_
    filter_upwards [hv] with n hn
    change 0 ≤ upperDiniDerivative f x ((c n : ℝ) • v n)
    rw [upperDiniDerivative_nonneg_smul (NNReal.coe_nonneg _)]
    exact EReal.mul_nonneg (EReal.coe_nonneg.mpr (NNReal.coe_nonneg _)) (h _ hn)

/-- Local minimality implies Dini stationarity when the objective is
Lipschitz on an ambient neighborhood of the local minimizer. -/
theorem isDiniStationary_of_isLocalMinOn {X U : Set E} {L : NNReal}
    (hx : x ∈ X) (hmin : IsLocalMinOn f X x) (hU : U ∈ 𝓝 x)
    (hL : LipschitzOnWith L f U) :
    IsDiniStationary f X x := by
  refine ⟨hx, fun d hd => ?_⟩
  by_cases hzero : d = 0
  · subst d
    rw [upperDiniDerivative]
    simp only [rightLineSlope_zero, EReal.coe_zero, limsup_const]
    exact le_rfl
  obtain ⟨c, z, hz, hzX, hdir⟩ := mem_tangentConeAt_iff_exists_seq.mp hd
  let dir (n : ℕ) : E := c n • z n
  let step (n : ℕ) : ℝ := (c n : ℝ)⁻¹
  change Tendsto dir atTop (𝓝 d) at hdir
  have hdir0 : ∀ᶠ n in atTop, dir n ≠ 0 := hdir.eventually_ne hzero
  have hc : ∀ᶠ n in atTop, 0 < (c n : ℝ) := hdir0.mono fun n hn =>
    lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm fun he => hn (by
      simp only [dir, NNReal.smul_def, he, zero_smul]))
  have hstep : Tendsto step atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hc.mono fun _ hn => inv_pos.mpr hn⟩
    have hdiv : Tendsto (fun n => ‖z n‖ / ‖dir n‖) atTop (𝓝 (0 : ℝ)) := by
      have h := hz.norm.div hdir.norm (norm_ne_zero_iff.mpr hzero)
      rw [norm_zero, zero_div] at h
      exact h
    refine hdiv.congr' ?_
    filter_upwards [hc, hdir0] with n hn hn'
    have hzn : z n ≠ 0 := fun he => hn' (by simp [dir, he])
    dsimp only [dir]
    rw [NNReal.smul_def, norm_smul, Real.norm_of_nonneg hn.le]
    change ‖z n‖ / ((c n : ℝ) * ‖z n‖) = ((c n : ℝ))⁻¹
    field_simp [norm_ne_zero_iff.mpr hzn]
  have heq : ∀ᶠ n in atTop, step n • dir n = z n := hc.mono fun n hn => by
    dsimp only [step, dir]
    rw [NNReal.smul_def, inv_smul_smul₀ hn.ne']
  have hfeas : Tendsto (fun n => x + z n) atTop (𝓝[X] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hzX⟩
    simpa only [add_zero] using tendsto_const_nhds.add hz
  by_contra! hneg
  let v : ℝ := (upperDiniDerivative f x d).toReal / 2
  have hval : (upperDiniDerivative f x d).toReal < 0 := by
    apply EReal.coe_lt_coe_iff.mp
    simpa only [coe_toReal_upperDiniDerivative hU hL d, EReal.coe_zero] using hneg
  have hv : v < 0 := by dsimp [v]; linarith
  have hslope : upperDiniDerivative f x d < (v : EReal) := by
    calc
      _ = ((upperDiniDerivative f x d).toReal : EReal) :=
        (coe_toReal_upperDiniDerivative hU hL d).symm
      _ < _ := EReal.coe_lt_coe_iff.mpr (by dsimp [v]; linarith)
  have herr : Tendsto (fun n => (L : ℝ) * ‖dir n - d‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using (hdir.sub_const d).norm.const_mul (L : ℝ)
  have hslopes : ∀ᶠ n in atTop, rightLineSlope f x (step n) d < v :=
    hstep.eventually (eventually_rightLineSlope_lt_of_upperDiniDerivative_lt hslope)
  have hpositive : ∀ᶠ n in atTop, 0 ≤ rightLineSlope f x (step n) (dir n) := by
    filter_upwards [hfeas.eventually hmin, heq, hc] with n hf he hn
    rw [rightLineSlope, he, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (inv_nonneg.mpr hn.le)) (sub_nonneg.mpr hf)
  have hcontr : ∀ᶠ _ : ℕ in atTop, False := by
    filter_upwards [hpositive, hslopes, herr.eventually (gt_mem_nhds (neg_pos.mpr hv)), heq,
      hc, hfeas.eventually (nhdsWithin_le_nhds hU), hstep (tendsto_ray x d hU)] with n hp hs hr he
      hn hzu hdu
    have hdiff := norm_rightLineSlope_sub_le hL (inv_pos.mpr hn)
      (show x + step n • dir n ∈ U by rwa [he]) hdu
    have hh := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hdiff)
    linarith
  exact hcontr.exists.elim fun _ hf => hf

/-- Strict positivity of the Bouligand derivative on every nonzero
positive tangent direction implies strict local optimality. -/
theorem isStrictLocalMinOn_of_bouligandDerivative_pos [FiniteDimensional ℝ E]
    {X : Set E} {D : E → ℝ} (hD : HasBouligandDerivativeAt f D x)
    (hpos : ∀ d ∈ posTangentConeAt X x, d ≠ 0 → 0 < D d) :
    IsStrictLocalMinOn f X x := by
  by_contra hmin
  obtain ⟨y, z, hy, hy0, hz, hdir⟩ := exists_seq_of_not_isStrictLocalMinOn hmin
  have hsub : Tendsto (fun n => y n - x) atTop (𝓝 0) := by simpa using hy0.sub_const x
  let t (n : ℕ) : ℝ := ‖y n - x‖
  let e (n : ℕ) : E := (t n)⁻¹ • (y n - x)
  have ht (n : ℕ) : 0 < t n := norm_pos_iff.mpr (sub_ne_zero.mpr (hy n).2.1)
  have he : z ∈ posTangentConeAt X x := by
    refine mem_tangentConeAt_of_seq atTop (fun n => Real.toNNReal (t n)⁻¹)
      (fun n => y n - x) hsub (Eventually.of_forall fun n => by simpa using (hy n).1) ?_
    simpa only [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.mpr (ht _).le)] using hdir
  have htlim : Tendsto t atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall ht⟩
    simpa only [norm_zero] using hsub.norm
  have hslope := (hD.tendsto_rightLineSlope_prod z).comp (htlim.prodMk hdir)
  have hnonpos : D z ≤ 0 := by
    refine le_of_tendsto' hslope fun n => ?_
    change rightLineSlope f x (t n) (e n) ≤ 0
    rw [rightLineSlope]
    dsimp only [e]
    rw [smul_inv_smul₀ (ht n).ne', add_sub_cancel, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (ht n).le)
      (sub_nonpos.mpr (hy n).2.2)
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  exact (hpos z he hz0).not_ge hnonpos

/-- The continuous objective $\sqrt{|y|}-x$ has a global minimum at the origin
on the closed convex epigraph $y\ge x^2$, and its upper Dini derivative
in the tangent direction $(1,0)$ is $-1$. -/
theorem not_isDiniStationary_parabola_counterexample :
    let X : Set (ℝ × ℝ) := {p | p.1 ^ 2 ≤ p.2}
    let f : ℝ × ℝ → ℝ := fun p => Real.sqrt |p.2| - p.1
    Convex ℝ X ∧ IsClosed X ∧ Continuous f ∧ (0 : ℝ × ℝ) ∈ X ∧ IsMinOn f X 0 ∧
      ¬ IsDiniStationary f X 0 := by
  dsimp only
  refine ⟨?_, isClosed_le (continuous_fst.pow 2) continuous_snd, by fun_prop, by simp, ?_, ?_⟩
  · simpa using (even_two.convexOn_pow (𝕜 := ℝ)).convex_epigraph
  · refine isMinOn_iff.mpr fun p hp => ?_
    have hp' : p.1 ^ 2 ≤ |p.2| := hp.trans (le_abs_self _)
    have hs := Real.sqrt_le_sqrt hp'
    rw [Real.sqrt_sq_eq_abs] at hs
    simpa only [Prod.fst_zero, Prod.snd_zero, abs_zero, Real.sqrt_zero, sub_zero] using
      sub_nonneg.mpr ((le_abs_self _).trans hs)
  · intro hstat
    let y (t : ℝ) : ℝ × ℝ := (t, t ^ 2)
    have htan : ((1, 0) : ℝ × ℝ) ∈ posTangentConeAt {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2} 0 := by
      refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t => Real.toNNReal t⁻¹) y ?_
        (Eventually.of_forall fun t => by simp [y]) ?_
      · have hy : Continuous y := continuous_id.prodMk (continuous_id.pow 2)
        change Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 ((0, 0) : ℝ × ℝ))
        simpa [y] using (hy.tendsto 0).mono_left nhdsWithin_le_nhds
      · have hv : Tendsto (fun t : ℝ => ((1, t) : ℝ × ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (1, 0)) :=
          (continuous_const.prodMk continuous_id).continuousAt.mono_left nhdsWithin_le_nhds
        refine hv.congr' ?_
        filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
        have ht0 : 0 < t := ht
        rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.mpr ht0.le)]
        change (1, t) = (t⁻¹ * t, t⁻¹ * t ^ 2)
        congr 1 <;> field_simp
    have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        rightLineSlope (fun p : ℝ × ℝ => Real.sqrt |p.2| - p.1) 0 t (1, 0) = -1 := by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
      have ht0 : 0 < t := ht
      simp only [rightLineSlope, zero_add, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
        abs_zero, Real.sqrt_zero, Prod.snd_zero, Prod.fst_zero, sub_zero, zero_sub,
        mul_neg, inv_mul_cancel₀ ht0.ne']
    have h := hstat.2 (1, 0) htan
    unfold upperDiniDerivative at h
    rw [Filter.limsup_congr (hslope.mono fun _ ht => congrArg Real.toEReal ht), limsup_const] at h
    have hbad : ¬ (0 : EReal) ≤ ((-1 : ℝ) : EReal) := by norm_num
    exact hbad h

end Optimization
