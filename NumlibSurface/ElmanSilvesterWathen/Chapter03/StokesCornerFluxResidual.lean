/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCornerAnnularBalance

/-!
# Scale-sensitive Green flux residual at the physical step corner

The four Cartesian traces of the stream, its radial derivative, its
Laplacian and the radial derivative of its Laplacian have different radial powers.
The reciprocal Green pairing cancels these powers against the dual traces.

## Deviations from the source

* **Remark 3.10** of [elman2014finite]. The flux estimate is conditional on
  explicit remainder trace rates. Establishing those rates and detecting a
  nonzero coefficient for the prescribed expansion flow remain open.
-/

namespace ElmanSilvesterWathen.Chapter03

open Filter InnerProductSpace MeasureTheory Set intervalIntegral
open scoped ContDiff Gradient Interval Laplacian Topology

noncomputable section

local notation "V" => FlowSpace 2
local notation "β" => (3 * Real.pi / 4)
local notation "F" => stokesCornerAngular
local notation "frame" => EuclideanSpace.basisFun (Fin 2) ℝ

local notation "X" => stokesStepCornerAnnularPoint
local notation "walls" => Icc (-β) β

/-- The four Cartesian stream traces along the positive-radius family of physical arcs. -/
structure StepCornerArcTraces where
  value : ℝ
  radial : ℝ
  laplacian : ℝ
  laplacianRadial : ℝ

/-- Evaluate the Green traces in the physical angle measured from the step bisector. -/
def stokesStepCornerArcTraces (u : V → ℝ) (r θ : ℝ) : StepCornerArcTraces where
  value := u (X r θ)
  radial := deriv (fun t ↦ u (X t θ)) r
  laplacian := Δ u (X r θ)
  laplacianRadial := deriv (fun t ↦ Δ u (X t θ)) r

local notation "tr" => stokesStepCornerArcTraces

private def density (r : ℝ) (u v : StepCornerArcTraces) : ℝ :=
  r * (v.value * u.laplacianRadial - u.laplacian * v.radial -
    u.value * v.laplacianRadial + v.laplacian * u.radial)

/-- A single tolerance dominates the four trace errors after division by their
respective leading radial powers. The Cartesian derivatives are evaluated before
taking the differences with the proposed leading mode. -/
def StepCornerArcExpansion (u : V → ℝ) (α c r ε : ℝ) : Prop :=
  ∀ θ ∈ walls,
    let U := tr u r θ
    let P := tr (stokesStepCornerStream α) r θ
    |U.value - c * P.value| ≤ ε * r ^ (1 + α) ∧
    |U.radial - c * P.radial| ≤ ε * r ^ α ∧
    |U.laplacian - c * P.laplacian| ≤ ε * r ^ (α - 1) ∧
    |U.laplacianRadial - c * P.laplacianRadial| ≤ ε * r ^ (α - 2)

private theorem normalizedDualTraces (α : ℝ) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ walls) :
    let s := 1 - α
    let L := stokesCornerAngularLap s (F α) θ
    tr (-stokesStepCornerStream (-α)) r θ =
      ⟨r ^ s * F α θ, s * r ^ (s - 1) * F α θ,
        r ^ (s - 2) * L, (s - 2) * r ^ (s - 2 - 1) * L⟩ := by
  have hθ' : θ ∈ Ioo (-Real.pi) Real.pi :=
    ⟨(show -Real.pi < -β by linarith [Real.pi_pos]).trans_le hθ.1,
      hθ.2.trans_lt (by linarith [Real.pi_pos])⟩
  have hV : (fun t ↦ (-stokesStepCornerStream (-α)) (X t θ)) =ᶠ[𝓝 r]
      (fun t ↦ stokesCornerCircleStream (1 - α) (F α) t θ) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have hs := (stokesStepCornerStream_polar_traces (-α) ht hθ').1
    rw [stokesCornerAngular_negExponent, ← sub_eq_add_neg] at hs
    change stokesStepCornerStream (-α) (X t θ) = _ at hs
    rw [Pi.neg_apply, hs]
    simp [stokesCornerCircleStream]
  have hL : (fun t ↦ Δ (-stokesStepCornerStream (-α)) (X t θ)) =ᶠ[𝓝 r]
      (fun t ↦ stokesCornerCircleLap (1 - α) (F α) t θ) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have hs := (stokesStepCornerStream_polar_traces (-α) ht hθ').2
    rw [stokesCornerAngular_negExponent, ← sub_eq_add_neg] at hs
    change Δ (stokesStepCornerStream (-α)) (X t θ) = _ at hs
    rw [laplacian_neg, Pi.neg_apply, hs]
    simp only [stokesCornerCircleLap, stokesCornerAngularLap,
      show (fun θ ↦ -F α θ) = -(F α) from rfl]
    rw [show deriv (-(F α)) = -(deriv (F α)) from funext fun _ ↦ deriv.neg, deriv.neg]
    ring
  have hd (e k : ℝ) : deriv (fun t : ℝ ↦ t ^ e * k) r = e * r ^ (e - 1) * k :=
    ((Real.hasDerivAt_rpow_const (p := e) (.inl hr.ne')).mul_const k).deriv
  simp only [stokesStepCornerArcTraces, hV.eq_of_nhds, hL.eq_of_nhds, hV.deriv_eq, hL.deriv_eq,
    stokesCornerCircleStream, stokesCornerCircleLap, hd]

private theorem arc_radial_eq {u : V → ℝ} {r θ : ℝ}
    (hu : DifferentiableAt ℝ u (X r θ)) :
    deriv (fun t ↦ u (X t θ)) r = fderiv ℝ u (X r θ) (X 1 θ) :=
  (hu.hasFDerivAt.comp_hasDerivAt r
    (Curvilinear.hasDerivAt_polarPoint_fst frame (θ + Real.pi / 4) r)).deriv

private theorem arc_trace_continuity {u : V → ℝ} {r : ℝ}
    (hu : ∀ θ ∈ walls, ContDiffAt ℝ 1 u (X r θ)) :
    ContinuousOn (fun θ ↦ u (X r θ)) walls ∧
      ContinuousOn (fun θ ↦ deriv (fun t ↦ u (X t θ)) r) walls := by
  have hX (t : ℝ) : Continuous (X t) := by
    unfold stokesStepCornerAnnularPoint Curvilinear.polarPoint
    fun_prop
  constructor
  · intro θ hθ
    exact ((hu θ hθ).continuousAt.comp (hX r).continuousAt).continuousWithinAt
  · have hD : ContinuousOn (fun θ ↦ fderiv ℝ u (X r θ)) walls := by
      intro θ hθ
      exact (((hu θ hθ).fderiv_right (m := 0) (by simp)).continuousAt.comp
        (hX r).continuousAt).continuousWithinAt
    refine (hD.clm_apply (hX 1).continuousOn).congr ?_
    intro θ hθ
    exact arc_radial_eq ((hu θ hθ).differentiableAt one_ne_zero)

private def dualWeight (α θ : ℝ) : ℝ :=
  let s := 1 - α
  let L := stokesCornerAngularLap s (F α) θ
  |F α θ| + |s * F α θ| + |(s - 2) * L| + |L|

/-- The explicit angular constant bounding all four dual traces after scaling. -/
def stokesStepCornerDualTraceWeight (α : ℝ) : ℝ :=
  ∫ θ in (-β)..β, dualWeight α θ

private theorem angular_continuity (α q : ℝ) :
    Continuous (F α) ∧ Continuous (stokesCornerAngularLap q (F α)) := by
  have h : ContDiff ℝ 2 (F α) := by unfold stokesCornerAngular; fun_prop
  have hD := ((contDiff_succ_iff_deriv.mp h).2.2).continuous_deriv_one
  refine ⟨h.continuous, ?_⟩
  unfold stokesCornerAngularLap
  fun_prop

private theorem density_continuousOn {u : V → ℝ} {α r : ℝ} (hr : 0 < r)
    (hu : ∀ θ ∈ walls, ContDiffAt ℝ 1 u (X r θ))
    (hLu : ∀ θ ∈ walls, ContDiffAt ℝ 1 (Δ u) (X r θ)) :
    ContinuousOn (fun θ ↦ density r (tr u r θ) (tr (-stokesStepCornerStream (-α)) r θ))
      walls := by
  obtain ⟨hu₀, hu₁⟩ := arc_trace_continuity hu
  obtain ⟨hu₂, hu₃⟩ := arc_trace_continuity hLu
  obtain ⟨hF, hL⟩ := angular_continuity α (1 - α)
  let s := 1 - α
  let L := stokesCornerAngularLap s (F α)
  have hc : ContinuousOn (fun θ ↦ density r (tr u r θ)
      ⟨r ^ s * F α θ, s * r ^ (s - 1) * F α θ,
        r ^ (s - 2) * L θ, (s - 2) * r ^ (s - 2 - 1) * L θ⟩) walls := by
    exact (((((hF.continuousOn.const_mul (r ^ s)).mul hu₃).sub
      (hu₂.mul (hF.continuousOn.const_mul (s * r ^ (s - 1))))).sub
      (hu₀.mul (hL.continuousOn.const_mul ((s - 2) * r ^ (s - 2 - 1))))).add
      ((hL.continuousOn.const_mul (r ^ (s - 2))).mul hu₁)).const_mul r
  refine hc.congr ?_
  intro θ hθ
  dsimp only
  rw [normalizedDualTraces α hr hθ]

private theorem trace_weight_bound {r e c d ε : ℝ} (hr : 0 < r)
    (h : |d| ≤ ε * r ^ (-e)) :
    |r ^ e * c * d| ≤ |c| * ε := by
  rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  calc
    _ ≤ (r ^ e * |c|) * (ε * r ^ (-e)) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg (Real.rpow_nonneg hr.le _) (abs_nonneg _))
    _ = _ := by
      rw [Real.rpow_neg hr.le]
      field_simp

private theorem remainder_density_bound {u : V → ℝ} {α c r ε θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ walls) (h : StepCornerArcExpansion u α c r ε) :
    let D := tr (-stokesStepCornerStream (-α)) r θ
    |density r (tr u r θ) D - c * density r (tr (stokesStepCornerStream α) r θ) D|
      ≤ ε * dualWeight α θ := by
  let U := tr u r θ
  let P := tr (stokesStepCornerStream α) r θ
  let s := 1 - α
  let L := stokesCornerAngularLap s (F α) θ
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h θ hθ
  dsimp only
  rw [normalizedDualTraces α hr hθ]
  change |density r U _ - c * density r P _| ≤ _
  let j₃ := r ^ (2 - α) * F α θ * (U.laplacianRadial - c * P.laplacianRadial)
  let j₂ := r ^ (1 - α) * (s * F α θ) * (U.laplacian - c * P.laplacian)
  let j₀ := r ^ (-(1 + α)) * ((s - 2) * L) * (U.value - c * P.value)
  let j₁ := r ^ (-α) * L * (U.radial - c * P.radial)
  have hpow (e : ℝ) : r * r ^ e = r ^ (1 + e) := calc
    _ = r ^ (1 : ℝ) * r ^ e := by rw [Real.rpow_one]
    _ = _ := (Real.rpow_add hr 1 e).symm
  have he₃ : r * r ^ s = r ^ (2 - α) := by
    rw [hpow]
    congr 1
    dsimp only [s]
    ring
  have he₂ : r * r ^ (s - 1) = r ^ (1 - α) := by
    rw [hpow]
    congr 1
    dsimp only [s]
    ring
  have he₀ : r * r ^ (s - 2 - 1) = r ^ (-(1 + α)) := by
    rw [hpow]
    congr 1
    dsimp only [s]
    ring
  have he₁ : r * r ^ (s - 2) = r ^ (-α) := by
    rw [hpow]
    congr 1
    dsimp only [s]
    ring
  have hsplit : density r U
      ⟨r ^ s * F α θ, s * r ^ (s - 1) * F α θ, r ^ (s - 2) * L,
        (s - 2) * r ^ (s - 2 - 1) * L⟩ -
      c * density r P
        ⟨r ^ s * F α θ, s * r ^ (s - 1) * F α θ, r ^ (s - 2) * L,
          (s - 2) * r ^ (s - 2 - 1) * L⟩ = j₃ - j₂ - j₀ + j₁ := by
    simp only [density, j₃, j₂, j₀, j₁]
    rw [← he₃, ← he₂, ← he₀, ← he₁]
    ring
  rw [hsplit]
  have b₀ : |j₀| ≤ |(s - 2) * L| * ε :=
    trace_weight_bound hr (by simpa only [neg_neg] using h₀)
  have b₁ : |j₁| ≤ |L| * ε :=
    trace_weight_bound hr (by simpa only [neg_neg] using h₁)
  have b₂ : |j₂| ≤ |s * F α θ| * ε :=
    trace_weight_bound hr (by rwa [show -(1 - α) = α - 1 by ring])
  have b₃ : |j₃| ≤ |F α θ| * ε :=
    trace_weight_bound hr (by rwa [show -(2 - α) = α - 2 by ring])
  have ht₁ := abs_sub j₃ j₂
  have ht₂ := abs_sub (j₃ - j₂) j₀
  have ht₃ := abs_add_le (j₃ - j₂ - j₀) j₁
  change _ ≤ ε * (|F α θ| + |s * F α θ| + |(s - 2) * L| + |L|)
  linarith only [b₀, b₁, b₂, b₃, ht₁, ht₂, ht₃]

private theorem primalTraces (α : ℝ) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ walls) :
    let q := 1 + α
    let L := stokesCornerAngularLap q (F α) θ
    tr (stokesStepCornerStream α) r θ =
      ⟨r ^ q * F α θ, q * r ^ (q - 1) * F α θ,
        r ^ (q - 2) * L, (q - 2) * r ^ (q - 2 - 1) * L⟩ := by
  have hθ' : θ ∈ Ioo (-Real.pi) Real.pi :=
    ⟨(show -Real.pi < -β by linarith [Real.pi_pos]).trans_le hθ.1,
      hθ.2.trans_lt (by linarith [Real.pi_pos])⟩
  have hV : (fun t ↦ stokesStepCornerStream α (X t θ)) =ᶠ[𝓝 r]
      (fun t ↦ stokesCornerCircleStream (1 + α) (F α) t θ) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (stokesStepCornerStream_polar_traces α ht hθ').1
  have hL : (fun t ↦ Δ (stokesStepCornerStream α) (X t θ)) =ᶠ[𝓝 r]
      (fun t ↦ stokesCornerCircleLap (1 + α) (F α) t θ) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (stokesStepCornerStream_polar_traces α ht hθ').2
  have hd (e k : ℝ) : deriv (fun t : ℝ ↦ t ^ e * k) r = e * r ^ (e - 1) * k :=
    ((Real.hasDerivAt_rpow_const (p := e) (.inl hr.ne')).mul_const k).deriv
  simp only [stokesStepCornerArcTraces, hV.eq_of_nhds, hL.eq_of_nhds, hV.deriv_eq, hL.deriv_eq,
    stokesCornerCircleStream, stokesCornerCircleLap, hd]

private theorem primalDensity_continuousOn (α : ℝ) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun θ ↦ density r (tr (stokesStepCornerStream α) r θ)
      (tr (-stokesStepCornerStream (-α)) r θ)) walls := by
  let q := 1 + α
  let s := 1 - α
  let LP := stokesCornerAngularLap q (F α)
  let LD := stokesCornerAngularLap s (F α)
  obtain ⟨hF, hP⟩ := angular_continuity α q
  have hD := (angular_continuity α s).2
  have hc : Continuous (fun θ ↦ density r
      ⟨r ^ q * F α θ, q * r ^ (q - 1) * F α θ,
        r ^ (q - 2) * LP θ, (q - 2) * r ^ (q - 2 - 1) * LP θ⟩
      ⟨r ^ s * F α θ, s * r ^ (s - 1) * F α θ,
        r ^ (s - 2) * LD θ, (s - 2) * r ^ (s - 2 - 1) * LD θ⟩) := by
    dsimp only [density]
    fun_prop
  refine hc.continuousOn.congr ?_
  intro θ hθ
  dsimp only
  rw [primalTraces α hr hθ, normalizedDualTraces α hr hθ]

/-- The four normalized physical trace errors bound the integrated Green flux
residual by the same tolerance times a known angular weight. -/
theorem stokesStepStreamGreenFlux_residual_of_arcExpansion {u : V → ℝ} {α c r ε : ℝ}
    (hr : 0 < r)
    (hu : ∀ θ ∈ walls, ContDiffAt ℝ 1 u (X r θ))
    (hLu : ∀ θ ∈ walls, ContDiffAt ℝ 1 (Δ u) (X r θ))
    (h : StepCornerArcExpansion u α c r ε) :
    |stokesStepStreamGreenFlux u (-stokesStepCornerStream (-α)) r -
      c * stokesStepStreamGreenFlux (stokesStepCornerStream α) (-stokesStepCornerStream (-α)) r|
      ≤ ε * stokesStepCornerDualTraceWeight α := by
  let d (v : V → ℝ) (θ : ℝ) :=
    density r (tr v r θ) (tr (-stokesStepCornerStream (-α)) r θ)
  let P := stokesStepCornerStream α
  have hβ : -β ≤ β := by linarith [Real.pi_pos]
  have hv : IntervalIntegrable (d u) volume (-β) β :=
    (density_continuousOn hr hu hLu).intervalIntegrable_of_Icc hβ
  have hp : IntervalIntegrable (d P) volume (-β) β :=
    (primalDensity_continuousOn α hr).intervalIntegrable_of_Icc hβ
  obtain ⟨hF, hL⟩ := angular_continuity α (1 - α)
  have hW : Continuous (dualWeight α) := by
    unfold dualWeight
    dsimp only
    fun_prop
  have hW' : IntervalIntegrable (fun θ ↦ ε * dualWeight α θ) volume (-β) β :=
    (hW.const_mul ε).intervalIntegrable _ _
  change |(∫ θ in (-β)..β, d u θ) - c * (∫ θ in (-β)..β, d P θ)| ≤ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hv (hp.const_mul c),
    stokesStepCornerDualTraceWeight, ← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.abs_integral_le_integral_abs hβ).trans
    (intervalIntegral.integral_mono_on hβ (hv.sub (hp.const_mul c)).abs hW'
      (fun θ hθ ↦ remainder_density_bound hr hθ h))

/-- A certified observation of the physical arc flux detects a nonzero leading
coefficient whenever its magnitude exceeds the observation error plus the
four-trace expansion error. -/
theorem stokesStepStreamGreenFlux_nonzero_coefficient_of_observation
    {u : V → ℝ} {α c r ε M ζ : ℝ} (hr : 0 < r) (_hr₁ : r < 1)
    (hu : ∀ θ ∈ walls, ContDiffAt ℝ 1 u (X r θ))
    (hLu : ∀ θ ∈ walls, ContDiffAt ℝ 1 (Δ u) (X r θ))
    (h : StepCornerArcExpansion u α c r ε)
    (hobs : |M - stokesStepStreamGreenFlux u (-stokesStepCornerStream (-α)) r| ≤ ζ)
    (hstrict : ζ + ε * stokesStepCornerDualTraceWeight α < |M|) :
    c ≠ 0 := by
  intro hc
  have hf := stokesStepStreamGreenFlux_residual_of_arcExpansion hr hu hLu h
  rw [hc, zero_mul, sub_zero] at hf
  have ht := abs_add_le
    (M - stokesStepStreamGreenFlux u (-stokesStepCornerStream (-α)) r)
    (stokesStepStreamGreenFlux u (-stokesStepCornerStream (-α)) r)
  rw [sub_add_cancel] at ht
  exact (not_lt_of_ge (ht.trans (add_le_add hobs hf))) hstrict

/-- An observation of the forcing-corrected outer flux detects a nonzero
coefficient from a four-trace expansion certificate on the inner arc. -/
theorem stokesStepStreamGreenFlux_annular_nonzero_of_observation
    {u f g : V → ℝ} {α c a b ε M ζ : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hdata : StepCornerGreenAnnularData u (-stokesStepCornerStream (-α)) a b)
    (hforce : ∀ r ∈ Ioo a b, ∀ θ ∈ Ioo (-β) β,
      Δ (Δ u) (X r θ) = f (X r θ) ∧
        Δ (Δ (-stokesStepCornerStream (-α))) (X r θ) = g (X r θ))
    (htrace : StepCornerArcExpansion u α c a ε)
    (hobs : |M - (stokesStepStreamGreenFlux u (-stokesStepCornerStream (-α)) b -
        stokesStepAnnularGreenSource u (-stokesStepCornerStream (-α)) f g a b)| ≤ ζ)
    (hstrict : ζ + ε * stokesStepCornerDualTraceWeight α < |M|) :
    c ≠ 0 := by
  have hB := stokesStepStreamGreenFlux_annular_balance ha hab hb hdata hforce
  have ih (θ : ℝ) (hθ : θ ∈ walls) := hdata.regular a ⟨le_rfl, hab.le⟩ θ hθ
  apply stokesStepStreamGreenFlux_nonzero_coefficient_of_observation ha (hab.trans hb)
    (fun θ hθ ↦ (ih θ hθ).1.of_le (by decide))
    (fun θ hθ ↦ (ih θ hθ).2.2.1.of_le (by decide)) htrace ?_ hstrict
  rwa [show stokesStepStreamGreenFlux u (-stokesStepCornerStream (-α)) a =
    stokesStepStreamGreenFlux u (-stokesStepCornerStream (-α)) b -
      stokesStepAnnularGreenSource u (-stokesStepCornerStream (-α)) f g a b by linarith]

/-- The stream of a smooth unforced Stokes solution on the physical step is
biharmonic in its interior. -/
theorem stokesStep_stream_biharmonic {u : V → V} {p vort ψ : V → ℝ}
    (hu : ContDiffOn ℝ 3 u stepDomain) (hp : ContDiffOn ℝ 2 p stepDomain)
    (hψ : ContDiffOn ℝ 2 ψ stepDomain) (hS : StokesEquations stepDomain u p 0)
    (hstream : vorticityAndStreamFunction stepDomain u vort ψ) :
    EqOn (Δ (Δ ψ)) 0 stepDomain := by
  have hs := stokesStreamVorticity isOpen_stepDomain hu hp hψ hS hstream
  intro x hx
  have he : Δ ψ =ᶠ[𝓝 x] -vort := by
    filter_upwards [isOpen_stepDomain.mem_nhds hx] with y hy
    simpa [eq_neg_iff_add_eq_zero] using (hs y hy).2
  rw [(laplacian_congr_nhds he).eq_of_nhds, laplacian_neg, Pi.neg_apply, (hs x hx).1, neg_zero]
  rfl

/-- The separated Cartesian step stream is biharmonic throughout the step interior,
for either sign of the exponent. -/
theorem stokesStepCornerStream_biharmonic (α : ℝ) :
    EqOn (Δ (Δ (stokesStepCornerStream α))) 0 stepDomain := by
  let R := stokesStepCornerRotation
  let u := stokesStepCornerVelocity α
  let ψ := stokesStepCornerStream α
  let vort := fun x ↦ planarPartial 0 (fun y ↦ u y 1) x - planarPartial 1 (fun y ↦ u y 0) x
  have hh := stokesCornerMode_contDiffOn α
  have hmap : MapsTo R stepDomain stokesCornerWedge :=
    fun _ hx ↦ stepDomain_subset_stokesStepCornerCone hx
  have hR (n : ℕ∞ω) : ContDiffOn ℝ n R stepDomain :=
    R.toContinuousLinearEquiv.contDiff.contDiffOn
  have hp : ContDiffOn ℝ 2 (stokesStepCornerPressure α) stepDomain :=
    (hh.2.1.of_le (by simp)).comp (hR 2) hmap
  have hψ : ContDiffOn ℝ 2 ψ stepDomain :=
    (hh.2.2.of_le (by simp)).comp (hR 2) hmap
  have hu : ContDiffOn ℝ 3 u stepDomain :=
    ((stokesStepCornerVelocity_contDiffOn α).of_le (by simp)).mono
      stepDomain_subset_stokesStepCornerCone
  apply stokesStep_stream_biharmonic hu hp hψ (stokesStepCornerMode_stokesEquations α)
    (vort := vort)
  intro x hx
  have h := stokesStepCornerStream_velocity α (stepDomain_subset_stokesStepCornerCone hx)
  have hcoord (i : Fin 2) : (∇ ψ x) i = planarPartial i ψ x :=
    EuclideanSpace.gradient_apply ψ x i
  refine ⟨?_, ?_, rfl⟩
  · have he := congrArg (fun w : V ↦ w 0) h
    change u x 0 = (∇ ψ x) 1 at he
    exact he.trans (hcoord 1)
  · have he := congrArg (fun w : V ↦ w 1) h
    change u x 1 = -(∇ ψ x) 0 at he
    exact he.trans (congrArg Neg.neg (hcoord 0))

/-- A vanishing normalized trace error identifies the exact leading coefficient
from any fixed physical arc in a homogeneous, clamped annular sector. The
coefficient is nonzero precisely when the actual flux on that arc is nonzero. -/
theorem stokesStepStreamGreenFlux_identifies_coefficient
    {u : V → ℝ} {α c b : ℝ} {ε : ℝ → ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hroot : Real.sin (2 * β * α) = α)
    (hb₀ : 0 < b) (hb₁ : b < 1)
    (hforce : EqOn (Δ (Δ u)) 0 stepDomain)
    (hdata : ∀ a ∈ Ioo 0 b, StepCornerGreenAnnularData u (-stokesStepCornerStream (-α)) a b)
    (htrace : ∀ᶠ r in 𝓝[>] (0 : ℝ), StepCornerArcExpansion u α c r (ε r))
    (htol : Tendsto ε (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    let v := -stokesStepCornerStream (-α)
    stokesStepStreamGreenFlux u v b =
        c * stokesStepStreamGreenFlux (stokesStepCornerStream α) v b ∧
      (c ≠ 0 ↔ stokesStepStreamGreenFlux u v b ≠ 0) := by
  let v := -stokesStepCornerStream (-α)
  let M := stokesStepStreamGreenFlux u v b
  let C := stokesStepStreamGreenFlux (stokesStepCornerStream α) v b
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hup : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < b :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb₀)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 b := hpos.and hup
  have hnorm (r : ℝ) (hr : 0 < r) :
      stokesStepStreamGreenFlux (stokesStepCornerStream α) v r = C := by
    dsimp only [C, v]
    rw [stokesStepStreamGreenFlux_eq_pairing α hr, stokesStepStreamGreenFlux_eq_pairing α hb₀,
      stokesCornerCircleGreenPairing_normalization hroot hr,
      stokesCornerCircleGreenPairing_normalization hroot hb₀]
  have hd (x : V) (hx : x ∈ stepDomain) : Δ (Δ v) x = 0 := by
    rw [show v = -stokesStepCornerStream (-α) from rfl, laplacian_neg, laplacian_neg,
      Pi.neg_apply, stokesStepCornerStream_biharmonic (-α) hx, Pi.zero_apply, neg_zero]
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |M - c * C| ≤ ε r * stokesStepCornerDualTraceWeight α := by
    filter_upwards [hsmall, htrace] with r hr ht
    have hD := hdata r hr
    have hi (θ : ℝ) (hθ : θ ∈ walls) :=
      hD.regular r ⟨le_rfl, hr.2.le⟩ θ hθ
    have hB := stokesStepStreamGreenFlux_annular_balance hr.1 hr.2 hb₁ hD
      (f := 0) (g := 0) (fun s hs θ hθ ↦ by
        have hx := stokesStepCornerAnnularPoint_mem (hr.1.trans hs.1) (hs.2.trans hb₁) hθ
        exact ⟨hforce hx, hd _ hx⟩)
    have hM : stokesStepStreamGreenFlux u v r = M :=
      (sub_eq_zero.mp (by simpa [stokesStepAnnularGreenSource] using hB)).symm
    have hres := stokesStepStreamGreenFlux_residual_of_arcExpansion hr.1
      (fun θ hθ ↦ (hi θ hθ).1.of_le (by decide))
      (fun θ hθ ↦ (hi θ hθ).2.2.1.of_le (by decide)) ht
    change |stokesStepStreamGreenFlux u v r -
      c * stokesStepStreamGreenFlux (stokesStepCornerStream α) v r| ≤ _ at hres
    rwa [hM, hnorm r hr.1] at hres
  have hlim : Tendsto (fun _ : ℝ ↦ |M - c * C|) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hbound
      (by simpa only [zero_mul] using htol.mul_const (stokesStepCornerDualTraceWeight α))
  have he : M = c * C := sub_eq_zero.mp (abs_eq_zero.mp
    (tendsto_nhds_unique tendsto_const_nhds hlim))
  have hC : C ≠ 0 := (stokesStepStreamGreenFlux_neg hα hα₁ hroot hb₀).ne
  change M = c * C ∧ (c ≠ 0 ↔ M ≠ 0)
  exact ⟨he, by rw [he, mul_ne_zero_iff]; simp [hC]⟩

end

end ElmanSilvesterWathen.Chapter03
