/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Kernel
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepRadialTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepWeakRegularity

/-!
# Flat-wall strip estimates for the prescribed step flow

Away from either end of each radial wall, the actual step is locally an
open Euclidean half-plane. The prescribed zero trace permits an $H^1_0$
localization and an energy estimate in the physical inward strip.

## Deviations from the source

* **Remark 3.10** of [elman2014finite]. The strip estimate is a boundary
  regularity prerequisite on the actual radial walls. Smooth extension to
  the rays and the prescribed corner expansion require further estimates.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Filter MeasureTheory Metric Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal Topology

noncomputable section

local notation "V" => FlowSpace 2
local notation "Ω" => stokesStepOpenDomain
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "H" => SobolevEuclidean 2 1 2 Ω
local notation "B" => stokesStepBoundaryData
local notation "T" => stokesStepTraceFamily
local notation "Γ[" a "]" => StokesReferenceData.essentialBoundary (example_3_1_2 a)
local notation "β" => (3 * Real.pi / 4)
local notation "X" => stokesStepCornerAnnularPoint
local notation "J" => Ioo (0 : ℝ) 1

private theorem abs_coord_sub_lt_of_mem_ball {x y : V} {R : ℝ} (hx : x ∈ ball y R)
    (i : Fin 2) : |x i - y i| < R := by
  have hd : ‖x - y‖ < R := by simpa only [mem_ball, dist_eq_norm] using hx
  have h : |x i - y i| ≤ ‖x - y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  exact h.trans_lt hd

/-- Each corner ray point has a flat chart that uses physical distance in
the inward normal coordinate. A radius less than the distance to both ends
of the ray stays inside this chart. Its boundary is stationary and essential. -/
theorem stokesStepCornerRay_flatChart {r θ R : ℝ} (hr : r ∈ J)
    (hθ : θ ∈ ({-β, β} : Set ℝ)) (hR : R ≤ min r (1 - r)) :
    ∃ F : V ≃ᵃⁱ[ℝ] V,
      (∀ x : V, (F x) 1 = if θ = -β then x 0 else x 1) ∧
      (stepDomain ∩ ball (X r θ) R =
        ball (X r θ) R ∩ F ⁻¹' EuclideanSpace.epigraph (0 : EuclideanSpace ℝ (Fin 1) → ℝ)) ∧
      ∀ a x, x ∈ frontier stepDomain ∩ ball (X r θ) R →
        x ∈ Γ[a] ∧ (example_3_1_2 a).wallVelocity x = 0 := by
  have hRr := hR.trans (min_le_left _ _)
  have hR1 := hR.trans (min_le_right _ _)
  have hRsmall : R < 1 := hRr.trans_lt hr.2
  have hcart (x : V) (hx : x ∈ ball (X r θ) R) :
      x 0 ∈ Ioo (-1 : ℝ) 5 ∧ x 1 ∈ Ioo (-1 : ℝ) 1 ∧
        (if θ = -β then x 1 < 0 else x 0 < 0) := by
    have h₀ := abs_lt.mp (abs_coord_sub_lt_of_mem_ball hx 0)
    have h₁ := abs_lt.mp (abs_coord_sub_lt_of_mem_ball hx 1)
    rcases (show θ = -β ∨ θ = β from by simpa using hθ) with rfl | rfl
    · simp only [stokesStepCornerAnnularPoint_neg_wall, EuclideanSpace.single,
        PiLp.single_eq_same, PiLp.single_eq_of_ne (p := 2) (by decide : (0 : Fin 2) ≠ 1)]
        at h₀ h₁
      have hneg : x 1 < 0 := by linarith only [h₁.2, hRr]
      exact ⟨⟨by linarith [h₀.1], by linarith [h₀.2]⟩,
        ⟨by linarith [h₁.1], hneg.trans (by norm_num)⟩, by simpa using hneg⟩
    · simp only [stokesStepCornerAnnularPoint_pos_wall, EuclideanSpace.single,
        PiLp.single_eq_same, PiLp.single_eq_of_ne (p := 2) (by decide : (1 : Fin 2) ≠ 0)]
        at h₀ h₁
      have hne : β ≠ -β := by linarith [Real.pi_pos]
      simp only [ite_eq_right hne]
      exact ⟨⟨by linarith [h₀.1], by linarith [h₀.2]⟩,
        ⟨by linarith [h₁.1], by linarith [h₁.2]⟩, by linarith [h₀.2]⟩
  let F : V ≃ᵃⁱ[ℝ] V :=
    if θ = -β then
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)).toAffineIsometryEquiv
    else AffineIsometryEquiv.refl ℝ V
  have hF : ∀ x : V, (F x) 1 = if θ = -β then x 0 else x 1 := by
    intro x
    by_cases h : θ = -β
    · simp only [ite_eq_left h, F, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
        LinearIsometryEquiv.piLpCongrLeft_apply]
      change x ((Equiv.swap (0 : Fin 2) 1).symm 1) = _
      simp
    · simp only [ite_eq_right h, F]
      rfl
  have hepi : ∀ x : V, x ∈ F ⁻¹' EuclideanSpace.epigraph (0 : EuclideanSpace ℝ (Fin 1) → ℝ) ↔
      if θ = -β then 0 < x 0 else 0 < x 1 := by
    intro x
    change 0 < (F x) 1 ↔ _
    rw [hF]
    split <;> rfl
  refine ⟨F, hF, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      refine ⟨hx.2, (hepi x).2 ?_⟩
      have hn := (hcart x hx.2).2.2
      have hh := (show x ∈ stepDomain from hx.1).2
      by_cases h : θ = -β
      · simp only [ite_eq_left h] at hn ⊢
        exact lt_of_not_ge fun h₀ ↦ hh ⟨h₀, hn.le⟩
      · simp only [ite_eq_right h] at hn ⊢
        exact lt_of_not_ge fun h₁ ↦ hh ⟨hn.le, h₁⟩
    · intro hx
      obtain ⟨h₀, h₁, _⟩ := hcart x hx.1
      have hn := (hepi x).1 hx.2
      refine ⟨⟨⟨h₀, h₁⟩, ?_⟩, hx.1⟩
      intro hxq
      have hq : x 0 ≤ 0 ∧ x 1 ≤ 0 := hxq
      by_cases h : θ = -β
      · exact (show 0 < x 0 from by simpa only [ite_eq_left h] using hn).not_ge hq.1
      · exact (show 0 < x 1 from by simpa only [ite_eq_right h] using hn).not_ge hq.2
  · intro a x hx
    have h₀ := (hcart x hx.2).1
    exact ⟨⟨hx.1, fun h ↦ h₀.2.ne h.1⟩, by simp [example_3_1_2, h₀.1.ne']⟩

/-- The part of the actual fluid within a wall-centered ball of radius
`R` and at inward normal distance less than `t`. On a wall chart its
normal coordinate is the Cartesian distance to the wall. -/
def stokesStepWallStrip (r θ R t : ℝ) : Set V :=
  stepDomain ∩ ball (X r θ) R ∩ {x | (if θ = -β then x 0 else x 1) < t}

private theorem wallStrip_measurable (r θ R t : ℝ) :
    MeasurableSet (stokesStepWallStrip r θ R t) := by
  unfold stokesStepWallStrip
  refine (isOpen_stepDomain.inter isOpen_ball).measurableSet.inter ?_
  by_cases h : θ = -β
  · simp only [ite_eq_left h]
    exact measurableSet_Iio.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  · simp only [ite_eq_right h]
    exact measurableSet_Iio.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable

/-- A velocity component with the prescribed essential data obeys the physical
flat-wall strip estimate on either ray. The fixed localized scalar agrees
with the original velocity in the larger ball and belongs to $H^1_0$. -/
theorem stokesStepCornerRay_localEnergyStrip {a : ℝ} {u : U}
    (hu : ∀ i : Fin 2, ((stokesBoundaryTrace Ω T Γ[a] u) i : V → ℝ) =ᵐ[(B).σ.restrict Γ[a]]
      fun x ↦ (example_3_1_2 a).wallVelocity x i)
    {r θ R ρ : ℝ} (hr : r ∈ J) (hθ : θ ∈ ({-β, β} : Set ℝ))
    (hR : R < min r (1 - r)) (hρ : ρ < R) (i : Fin 2) :
    ∃ w : H, w ∈ SobolevEuclideanZero 2 1 2 Ω ∧
      fn w =ᵐ[volume.restrict (stepDomain ∩ closedBall (X r θ) R)] fn (u i) ∧
      ∀ t, 0 < t → ρ + t ≤ R →
        (∫ x in stokesStepWallStrip r θ ρ t, (fn (u i) x) ^ 2) ≤
          t ^ 2 * ∫ x in stokesStepWallStrip r θ R t, ‖gradFn w x‖ ^ 2 := by
  obtain ⟨F, hFN, hF, _⟩ := stokesStepCornerRay_flatChart hr hθ hR.le
  obtain ⟨_, _, _, hwall⟩ := stokesStepCornerRay_flatChart hr hθ
    (R := min r (1 - r)) le_rfl
  obtain ⟨w, hw, hweq⟩ := stokesStep_exists_H1Zero_eq_on_compact hu
    isOpen_ball (isCompact_closedBall _ _) (closedBall_subset_ball hR) (hwall a) i
  refine ⟨w, hw, hweq, fun t ht hρt ↦ ?_⟩
  let S (q : ℝ) : Set V :=
    (Ω : Set V) ∩ ball (X r θ) q ∩ F ⁻¹' {y | y (Fin.last 1) < (0 : ℝ) + t}
  have hsets (q : ℝ) : S q = stokesStepWallStrip r θ q t := by
    ext x
    simp only [S, stokesStepWallStrip, mem_inter_iff, mem_preimage, mem_ofPred_eq,
      zero_add, show Fin.last 1 = (1 : Fin 2) from rfl, hFN]
    rfl
  have hh : (∫ x in S ρ, |fn w x| ^ (2 : ℝ≥0∞).toReal) ≤
      t ^ (2 : ℝ≥0∞).toReal * ∫ x in S R, ‖gradFn w x‖ ^ (2 : ℝ≥0∞).toReal :=
    SobolevEuclideanZero.integral_strip_rpow_le ENNReal.ofNat_ne_top
      hw F (continuous_const : Continuous (0 : EuclideanSpace ℝ (Fin 1) → ℝ)) hF ht hρt
  rw [hsets ρ, hsets R] at hh
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] at hh
  refine le_trans (le_of_eq ?_) hh
  apply integral_congr_ae
  have hsub : stokesStepWallStrip r θ ρ t ⊆ stepDomain ∩ closedBall (X r θ) R :=
    fun _ hx ↦ ⟨hx.1.1, ball_subset_closedBall ((ball_subset_ball hρ.le) hx.1.2)⟩
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hweq] with x hx
  exact congrArg (fun y : ℝ ↦ y ^ 2) hx.symm

private theorem integrable_grad_sq (w : H) :
    Integrable (fun x ↦ ‖gradFn w x‖ ^ 2) (volume.restrict stepDomain) := by
  have hID : (fun x : V ↦ ‖gradFn w x‖ ^ 2) =
      fun x ↦ ∑ j : Fin 2, (weakDeriv w (MultiIndexLE.single j) x) ^ 2 := by
    funext x
    simp only [PiLp.norm_sq_eq_of_L2, gradFn_apply, Real.norm_eq_abs, sq_abs]
  rw [hID]
  exact integrable_finsetSum _ fun j _ ↦
    (Lp.memLp (weakDeriv w (MultiIndexLE.single j))).integrable_sq

private theorem wallStrip_integral_tendsto_zero {g : V → ℝ}
    (hg : Integrable g (volume.restrict stepDomain)) (hg0 : ∀ x, 0 ≤ g x)
    {r θ R : ℝ} (hr : r ∈ J) (hθ : θ ∈ ({-β, β} : Set ℝ))
    (hR : R ≤ min r (1 - r)) :
    Tendsto (fun t ↦ ∫ x in stokesStepWallStrip r θ R t, g x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨F, hFN, hF, _⟩ := stokesStepCornerRay_flatChart hr hθ hR
  let μ := volume.restrict stepDomain
  let G (t : ℝ) (x : V) := (stokesStepWallStrip r θ R t).indicator g x
  have hlim : Tendsto (fun t ↦ ∫ x, G t x ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : V, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence g
    · exact Eventually.of_forall fun t ↦
        hg.aestronglyMeasurable.indicator (wallStrip_measurable r θ R t)
    · exact Eventually.of_forall fun t ↦ Eventually.of_forall fun x ↦ by
        by_cases h : x ∈ stokesStepWallStrip r θ R t
        · rw [show G t x = g x from indicator_of_mem h _, Real.norm_of_nonneg (hg0 x)]
        · rw [show G t x = 0 from indicator_of_notMem h _, norm_zero]
          exact hg0 x
    · exact hg
    · filter_upwards [ae_restrict_mem (μ := volume) isOpen_stepDomain.measurableSet] with x hx
      by_cases hb : x ∈ ball (X r θ) R
      · have hm : x ∈ ball (X r θ) R ∩ F ⁻¹'
            EuclideanSpace.epigraph (0 : EuclideanSpace ℝ (Fin 1) → ℝ) :=
          hF ▸ (show x ∈ stepDomain ∩ ball (X r θ) R from ⟨hx, hb⟩)
        have hn : 0 < (F x) 1 := hm.2
        refine tendsto_const_nhds.congr' ?_
        have hnear : Iio ((F x) 1) ∈ 𝓝[>] (0 : ℝ) :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn)
        filter_upwards [hnear] with t ht
        refine (indicator_of_notMem ?_ _).symm
        intro hv
        have hval : (if θ = -β then x 0 else x 1) < t := hv.2
        rw [← hFN] at hval
        exact (lt_asymm ht hval)
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun t ↦ ?_)
        have hn : x ∉ stokesStepWallStrip r θ R t := fun h ↦ hb h.1.2
        exact (indicator_of_notMem hn g).symm
  rw [integral_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun t ↦ ?_)
  change (∫ x, (stokesStepWallStrip r θ R t).indicator g x ∂μ) = _
  have hsub : stokesStepWallStrip r θ R t ⊆ stepDomain := fun _ hx ↦ hx.1.1
  rw [integral_indicator (wallStrip_measurable r θ R t), Measure.restrict_restrict_of_subset hsub]

/-- The actual weak velocity has squared mass $o(t^2)$ in every sufficiently
small physical radial wall strip. The ball radii can be chosen uniformly
over a closed radial subinterval inside $(0,1)$. -/
theorem stokesStepCornerRay_stripEnergy_tendsto_zero {a : ℝ} {u : U}
    (hu : ∀ i : Fin 2, ((stokesBoundaryTrace Ω T Γ[a] u) i : V → ℝ) =ᵐ[(B).σ.restrict Γ[a]]
      fun x ↦ (example_3_1_2 a).wallVelocity x i)
    {r θ R ρ : ℝ} (hr : r ∈ J) (hθ : θ ∈ ({-β, β} : Set ℝ))
    (hR : R < min r (1 - r)) (hρ : ρ < R) (i : Fin 2) :
    Tendsto (fun t ↦ (∫ x in stokesStepWallStrip r θ ρ t, (fn (u i) x) ^ 2) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨w, _, _, hbound⟩ := stokesStepCornerRay_localEnergyStrip hu hr hθ hR hρ i
  refine squeeze_zero' (Eventually.of_forall fun t ↦ ?_) ?_
    (wallStrip_integral_tendsto_zero (integrable_grad_sq w) (fun x ↦ sq_nonneg _) hr hθ hR.le)
  · exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
  · have hnear : Iio (R - ρ) ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hρ))
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)), hnear] with t ht htR
    have ht0 : 0 < t := ht
    have hρt : ρ + t ≤ R := by linarith [show t < R - ρ from htR]
    apply (div_le_iff₀ (sq_pos_of_pos ht0)).2
    simpa only [mul_comm] using hbound t ht0 hρt

private theorem norm_le_sum_abs_coords (x : V) : ‖x‖ ≤ |x 0| + |x 1| := by
  have he : x = planeVector (x 0) (x 1) := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp
  conv_lhs => rw [he, planeVector]
  refine (norm_add_le _ _).trans_eq ?_
  simp [norm_smul, Real.norm_eq_abs, EuclideanSpace.single]

/-- The physical fluid strip over the closed radius interval `[a,b]`.
The variable `t` is inward normal distance from the stationary wall. -/
def stokesStepClosedRayStrip (a b θ t : ℝ) : Set V :=
  stepDomain ∩ {x : V |
    (if θ = -β then -x 1 else -x 0) ∈ Icc a b ∧
      (if θ = -β then x 0 else x 1) ∈ Ioo 0 t}

/-- On each closed radial subinterval strictly inside `(0,1)`, the
squared velocity mass in the full physical inward strip is `o(t²)`. -/
theorem stokesStepClosedRayStrip_mass_tendsto_zero {c : ℝ} {u : U}
    (hu : ∀ i : Fin 2, ((stokesBoundaryTrace Ω T Γ[c] u) i : V → ℝ) =ᵐ[(B).σ.restrict Γ[c]]
      fun x ↦ (example_3_1_2 c).wallVelocity x i)
    {a b θ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hθ : θ ∈ ({-β, β} : Set ℝ)) (i : Fin 2) :
    Tendsto (fun t ↦ (∫ x in stokesStepClosedRayStrip a b θ t, (fn (u i) x) ^ 2) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let m := (a + b) / 2
  let w := (b - a) / 2
  let g := min a (1 - b)
  let R := w + g / 2
  let ρ := w + g / 4
  have hg : 0 < g := lt_min ha (sub_pos.mpr hb)
  have hm : m ∈ J := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hR : R < min m (1 - m) := lt_min
    (by dsimp [R, w, m]; linarith [show g ≤ a from min_le_left _ _])
    (by dsimp [R, w, m]; linarith [show g ≤ 1 - b from min_le_right _ _])
  have hρ : ρ < R := by dsimp [ρ, R]; linarith
  have hlim := stokesStepCornerRay_stripEnergy_tendsto_zero hu hm hθ hR hρ i
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)) ?_ hlim
  have ht' : Iio (g / 4) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [ht'] with t ht
  have hsub : stokesStepClosedRayStrip a b θ t ⊆ stokesStepWallStrip m θ ρ t := by
    intro x hx
    have hxD := hx.1
    have hrad := hx.2.1
    have hd := hx.2.2
    change x ∈ (stepDomain ∩ ball (X m θ) ρ) ∩
      {x | (if θ = -β then x 0 else x 1) < t}
    refine ⟨⟨hxD, ?_⟩, hd.2⟩
    rw [mem_ball, dist_eq_norm]
    refine (norm_le_sum_abs_coords (x - X m θ)).trans_lt ?_
    simp only [PiLp.sub_apply]
    rcases (show θ = -β ∨ θ = β from by simpa using hθ) with rfl | rfl
    · simp only [eq_self, ite_true] at hrad hd
      simp only [stokesStepCornerAnnularPoint_neg_wall, EuclideanSpace.single,
        PiLp.single_eq_same, PiLp.single_eq_of_ne (p := 2) (by decide : (0 : Fin 2) ≠ 1)]
      have hpar : |x 1 - -m| ≤ w := abs_le.2
        ⟨by dsimp [m, w]; linarith [hrad.2], by dsimp [m, w]; linarith [hrad.1]⟩
      rw [sub_zero, abs_of_nonneg hd.1.le]
      dsimp [ρ]
      linarith only [hd.2, hpar, show t < g / 4 from ht]
    · have hne : β ≠ -β := by linarith [Real.pi_pos]
      simp only [ite_eq_right hne] at hrad hd
      simp only [stokesStepCornerAnnularPoint_pos_wall, EuclideanSpace.single,
        PiLp.single_eq_same, PiLp.single_eq_of_ne (p := 2) (by decide : (1 : Fin 2) ≠ 0)]
      have hpar : |x 0 - -m| ≤ w := abs_le.2
        ⟨by dsimp [m, w]; linarith [hrad.2], by dsimp [m, w]; linarith [hrad.1]⟩
      rw [sub_zero, abs_of_nonneg hd.1.le]
      dsimp [ρ]
      linarith only [hd.2, hpar, show t < g / 4 from ht]
  apply div_le_div_of_nonneg_right _ (sq_nonneg t)
  have hlarge : stokesStepWallStrip m θ ρ t ⊆ stepDomain := fun _ hx ↦ hx.1.1
  have hint := (memLp (u i)).integrable_sq.mono_measure (Measure.restrict_mono hlarge le_rfl)
  exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall hsub)

/-- For the smooth *interior* representative of the actual prescribed
inlet solution, the squared mass in every compact radial wall strip is
`o(t²)`. The conclusion is independent of the values assigned on the
boundary itself. -/
theorem example_3_1_2_exists_weakSolution_with_closedRayStripDecay (c : ℝ) :
    ∃ (u : U) (p : P) (v : Fin 2 → V → ℝ),
      (∀ i : Fin 2, ((stokesBoundaryTrace Ω T Γ[c] u) i : V → ℝ) =ᵐ[(B).σ.restrict Γ[c]]
        fun x ↦ (example_3_1_2 c).wallVelocity x i) ∧
      stokesDivergence Ω u = 0 ∧
      (∀ z : (stokesBoundaryTrace Ω T Γ[c]).ker,
        stokesVelocityForm Ω u z - stokesPressureForm Ω p z = 0) ∧
      (∀ i, ContDiffOn ℝ ∞ (v i) Ω ∧ fn (u i) =ᵐ[volume.restrict stepDomain] v i) ∧
      ∀ a b θ, 0 < a → a ≤ b → b < 1 → θ ∈ ({-β, β} : Set ℝ) → ∀ i : Fin 2,
        Tendsto (fun t ↦ (∫ x in stokesStepClosedRayStrip a b θ t, (v i x) ^ 2) / t ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨u, p, htrace, hdiv, hmom, v, _, hv, _, _, _⟩ :=
    example_3_1_2_exists_weakSolution_with_classicalInterior c
  refine ⟨u, p, v, htrace, hdiv, hmom, hv, fun a b θ ha hab hb hθ i ↦ ?_⟩
  apply (stokesStepClosedRayStrip_mass_tendsto_zero htrace ha hab hb hθ i).congr'
  exact Eventually.of_forall fun t ↦ by
    have hsub : stokesStepClosedRayStrip a b θ t ⊆ stepDomain := fun _ hx ↦ hx.1
    apply congrArg (· / t ^ 2)
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (hv i).2] with x hx
    exact congrArg (fun y : ℝ ↦ y ^ 2) hx

end

end ElmanSilvesterWathen.Chapter03
