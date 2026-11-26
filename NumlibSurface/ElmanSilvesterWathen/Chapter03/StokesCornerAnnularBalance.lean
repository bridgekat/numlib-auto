/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.Prod
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCornerGreenPairing

/-!
# Annular Green balance for the physical step corner

The radial and angular Green currents have weights `r` and `1 / r`.
The wall contribution vanishes when both stream traces are clamped.

## Deviations from the source

* **Remark 3.10** of [elman2014finite]. The balance transfers a measured
  outer-arc flux to an inner-arc coefficient test with a forcing correction.
  The global completed dual and the sign of its prescribed inlet moment
  remain separate problems.
-/

namespace ElmanSilvesterWathen.Chapter03

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Interval Laplacian Topology

noncomputable section

/-- Integrating the two coordinate derivatives of a planar current over a
rectangle gives the difference of its radial-side integrals when the other
two side currents have equal endpoint values. -/
theorem stepCornerRectangleBalance {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {J K H L : ℝ → ℝ → ℝ}
    (hJ : ContinuousOn J.uncurry (Icc a b ×ˢ Icc c d))
    (hH : ContinuousOn H.uncurry (Icc a b ×ˢ Icc c d))
    (hL : ContinuousOn L.uncurry (Icc a b ×ˢ Icc c d))
    (hR : ∀ θ ∈ Icc c d, ∀ r ∈ Ioo a b, HasDerivAt (fun s ↦ J s θ) (H r θ) r)
    (hK : ∀ r ∈ Icc a b, ContinuousOn (K r) (Icc c d))
    (hT : ∀ r ∈ Icc a b, ∀ θ ∈ Ioo c d, HasDerivAt (K r) (L r θ) θ)
    (hwall : ∀ r ∈ Icc a b, K r c = K r d) :
    (∫ θ in c..d, J b θ) - (∫ θ in c..d, J a θ) =
      ∫ r in a..b, ∫ θ in c..d, H r θ + L r θ := by
  have hJr (θ : ℝ) (hθ : θ ∈ Icc c d) :
      ContinuousOn (fun r ↦ J r θ) (Icc a b) :=
    hJ.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx ↦ ⟨hx, hθ⟩)
  have hHr (θ : ℝ) (hθ : θ ∈ Icc c d) :
      IntervalIntegrable (fun r ↦ H r θ) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact hH.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx ↦ ⟨hx, hθ⟩)
  have hHθ (r : ℝ) (hr : r ∈ Icc a b) : IntervalIntegrable (H r) volume c d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcd.le]
    exact hH.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx ↦ ⟨hr, hx⟩)
  have hLθ (r : ℝ) (hr : r ∈ Icc a b) : IntervalIntegrable (L r) volume c d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcd.le]
    exact hL.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx ↦ ⟨hr, hx⟩)
  have hJθ (r : ℝ) (hr : r ∈ Icc a b) : IntervalIntegrable (J r) volume c d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcd.le]
    exact hJ.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx ↦ ⟨hr, hx⟩)
  have hzero (r : ℝ) (hr : r ∈ Icc a b) : (∫ θ in c..d, L r θ) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt_of_le hcd.le (hK r hr) (hT r hr) (hLθ r hr), hwall r hr,
      sub_self]
  have hint : IntegrableOn H.uncurry (uIoc a b ×ˢ uIoc c d) := by
    rw [uIoc_of_le hab.le, uIoc_of_le hcd.le]
    exact (hH.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap := intervalIntegral_intervalIntegral_swap hint
  calc
    _ = ∫ θ in c..d, J b θ - J a θ :=
      (intervalIntegral.integral_sub (hJθ b ⟨hab.le, le_rfl⟩) (hJθ a ⟨le_rfl, hab.le⟩)).symm
    _ = ∫ θ in c..d, ∫ r in a..b, H r θ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hcd.le]
      intro θ hθ
      exact (integral_eq_sub_of_hasDerivAt_of_le hab.le (hJr θ hθ) (hR θ hθ) (hHr θ hθ)).symm
    _ = ∫ r in a..b, ∫ θ in c..d, H r θ := hswap.symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab.le]
      intro r hr
      change (∫ θ in c..d, H r θ) = ∫ θ in c..d, H r θ + L r θ
      rw [intervalIntegral.integral_add (hHθ r hr) (hLθ r hr), hzero r hr, add_zero]

local notation "V" => FlowSpace 2
local notation "β" => (3 * Real.pi / 4)
local notation "point" => Curvilinear.polarPoint (EuclideanSpace.basisFun (Fin 2) ℝ)

/-- The step corner arc at radius `r`, with angle measured from the physical bisector. -/
def stokesStepCornerAnnularPoint (r θ : ℝ) : V := point r (θ + Real.pi / 4)

local notation "X" => stokesStepCornerAnnularPoint

private def current (u v p q : ℝ → ℝ) (x : ℝ) : ℝ :=
  v x * deriv p x - p x * deriv v x - u x * deriv q x + q x * deriv u x

private def currentDerivative (u v p q : ℝ → ℝ) (x : ℝ) : ℝ :=
  v x * deriv (deriv p) x - p x * deriv (deriv v) x -
    u x * deriv (deriv q) x + q x * deriv (deriv u) x

private theorem current_hasDerivAt {u v p q : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hp : ContDiffAt ℝ 2 p x) (hq : ContDiffAt ℝ 2 q x) :
    HasDerivAt (current u v p q) (currentDerivative u v p q x) x := by
  have d {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f x) : HasDerivAt f (deriv f x) x :=
    (hf.differentiableAt (by norm_num)).hasDerivAt
  have dd {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f x) :
      HasDerivAt (deriv f) (deriv (deriv f) x) x := by
    have h := (hf.fderiv_right (m := 1) le_rfl).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))
    simp only [fderiv_apply_one_eq_deriv] at h
    exact (h.differentiableAt (by norm_num)).hasDerivAt
  convert (((d hv).mul (dd hp)).sub ((d hp).mul (dd hv))).sub
    ((d hu).mul (dd hq)) |>.add ((d hq).mul (dd hu)) using 1
  · rfl
  · unfold currentDerivative
    ring

private def radial (u v : V → ℝ) (r θ : ℝ) : ℝ :=
  r * current (fun s ↦ u (X s θ)) (fun s ↦ v (X s θ))
    (fun s ↦ Δ u (X s θ)) (fun s ↦ Δ v (X s θ)) r

private def angular (u v : V → ℝ) (r θ : ℝ) : ℝ :=
  r⁻¹ * current (fun t ↦ u (X r t)) (fun t ↦ v (X r t))
    (fun t ↦ Δ u (X r t)) (fun t ↦ Δ v (X r t)) θ

/-- Local Cartesian regularity sufficient for both polar derivatives of the Green current. -/
def StepCornerGreenRegular (u v : V → ℝ) (x : V) : Prop :=
  ContDiffAt ℝ 2 u x ∧ ContDiffAt ℝ 2 v x ∧
    ContDiffAt ℝ 2 (Δ u) x ∧ ContDiffAt ℝ 2 (Δ v) x

private theorem radial_smooth (θ : ℝ) : ContDiff ℝ 2 (fun s ↦ X s θ) := by
  unfold stokesStepCornerAnnularPoint Curvilinear.polarPoint
  fun_prop

private theorem angular_smooth (r : ℝ) : ContDiff ℝ 2 (fun t ↦ X r t) := by
  unfold stokesStepCornerAnnularPoint Curvilinear.polarPoint
  fun_prop

private theorem radial_hasDerivAt {u v : V → ℝ} {r θ : ℝ}
    (h : StepCornerGreenRegular u v (X r θ)) :
    HasDerivAt (fun s ↦ radial u v s θ)
      (current (fun s ↦ u (X s θ)) (fun s ↦ v (X s θ))
        (fun s ↦ Δ u (X s θ)) (fun s ↦ Δ v (X s θ)) r +
        r * currentDerivative (fun s ↦ u (X s θ)) (fun s ↦ v (X s θ))
          (fun s ↦ Δ u (X s θ)) (fun s ↦ Δ v (X s θ)) r) r := by
  rcases h with ⟨hu, hv, hp, hq⟩
  have hc := (radial_smooth θ).contDiffAt (x := r)
  convert (hasDerivAt_id r).mul (current_hasDerivAt
    (hu.comp r hc) (hv.comp r hc) (hp.comp r hc) (hq.comp r hc)) using 1
  · rfl
  · simp only [id_eq, one_mul, Function.comp_def]

private theorem angular_hasDerivAt {u v : V → ℝ} {r θ : ℝ}
    (h : StepCornerGreenRegular u v (X r θ)) :
    HasDerivAt (angular u v r)
      (r⁻¹ * currentDerivative (fun t ↦ u (X r t)) (fun t ↦ v (X r t))
        (fun t ↦ Δ u (X r t)) (fun t ↦ Δ v (X r t)) θ) θ := by
  rcases h with ⟨hu, hv, hp, hq⟩
  have hc := (angular_smooth r).contDiffAt (x := θ)
  exact (current_hasDerivAt (hu.comp θ hc) (hv.comp θ hc)
    (hp.comp θ hc) (hq.comp θ hc)).const_mul r⁻¹

private theorem laplacian_arc {f : V → ℝ} {r θ : ℝ} (hr : r ≠ 0)
    (hf : ContDiffAt ℝ 2 f (X r θ)) :
    Δ f (X r θ) =
      deriv (deriv fun s ↦ f (X s θ)) r + r⁻¹ * deriv (fun s ↦ f (X s θ)) r +
        (r ^ 2)⁻¹ * deriv (deriv fun t ↦ f (X r t)) θ := by
  unfold stokesStepCornerAnnularPoint
  let g := fun t ↦ f (point r t)
  have he : (deriv fun t ↦ g (t + Real.pi / 4)) =
      fun t ↦ deriv g (t + Real.pi / 4) :=
    funext fun t ↦ deriv_comp_add_const g _ t
  have he₂ : (deriv (deriv fun t ↦ g (t + Real.pi / 4))) θ =
      deriv (deriv g) (θ + Real.pi / 4) := by
    rw [he, deriv_comp_add_const]
  change _ = _ + _ + (r ^ 2)⁻¹ * deriv (deriv fun t ↦ g (t + Real.pi / 4)) θ
  rw [he₂]
  exact stokesCorner_laplacian_polar_at hr _ hf

private theorem divergence_current {u v : V → ℝ} {r θ : ℝ} (hr : r ≠ 0)
    (h : StepCornerGreenRegular u v (X r θ)) :
    deriv (fun s ↦ radial u v s θ) r + deriv (angular u v r) θ =
      r * (v (X r θ) * Δ (Δ u) (X r θ) - u (X r θ) * Δ (Δ v) (X r θ)) := by
  rw [(radial_hasDerivAt h).deriv, (angular_hasDerivAt h).deriv]
  rcases h with ⟨hu, hv, hp, hq⟩
  rw [laplacian_arc hr hp, laplacian_arc hr hq]
  have hv' := laplacian_arc hr hv
  have hu' := laplacian_arc hr hu
  simp only [current, currentDerivative]
  rw [hv', hu']
  field_simp
  ring

private theorem hasDerivAt_axis (z e : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ z + s • e) e t := by
  simpa using ((hasDerivAt_id t).smul_const e).const_add z

private theorem axis_deriv {F : ℝ × ℝ → ℝ} {z e : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F z) :
    deriv (fun t : ℝ ↦ F (z + t • e)) 0 = fderiv ℝ F z e := by
  have hd : DifferentiableAt ℝ F (z + (0 : ℝ) • e) := by
    simpa using hF.differentiableAt (by norm_num)
  simpa only [Function.comp_def, zero_smul, add_zero] using
    (hd.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_axis z e 0)).deriv

private theorem axis_second {F : ℝ × ℝ → ℝ} {z e : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F z) :
    deriv (deriv fun t : ℝ ↦ F (z + t • e)) 0 = fderiv ℝ (fderiv ℝ F) z e e := by
  have haxis := hasDerivAt_axis z e 0
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 F (z + t • e) :=
    haxis.continuousAt.eventually (by simpa using hF.eventually (by simp))
  have he : (deriv fun t : ℝ ↦ F (z + t • e)) =ᶠ[𝓝 0]
      fun t ↦ fderiv ℝ F (z + t • e) e := by
    filter_upwards [hnear] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_axis z e t)).deriv
  rw [he.deriv_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (z + (0 : ℝ) • e) := by
    simpa using (hF.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
  simpa using
    ((hd.hasFDerivAt.comp_hasDerivAt 0 haxis).clm_apply (hasDerivAt_const 0 e)).deriv

private theorem axis_partials_continuous {F : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F z) (e : ℝ × ℝ) :
    ContinuousAt (fun w ↦ deriv (fun t : ℝ ↦ F (w + t • e)) 0) z ∧
      ContinuousAt (fun w ↦ deriv (deriv fun t : ℝ ↦ F (w + t • e)) 0) z := by
  have hD := hF.fderiv_right (m := 1) le_rfl
  have hD₂ := hD.fderiv_right (m := 0) (by simp)
  constructor
  · have hb : ContinuousAt (fun w ↦ fderiv ℝ F w e) z :=
      hD.continuousAt.clm_apply continuousAt_const
    apply hb.congr
    filter_upwards [hF.eventually (by simp)] with w hw
    exact (axis_deriv (e := e) hw).symm
  · have hb : ContinuousAt (fun w ↦ fderiv ℝ (fderiv ℝ F) w e e) z :=
      (hD₂.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
    apply hb.congr
    filter_upwards [hF.eventually (by simp)] with w hw
    exact (axis_second (e := e) hw).symm

private theorem profile_partials_continuous {f : V → ℝ} {z : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f (X z.1 z.2)) :
    ContinuousAt (fun w : ℝ × ℝ ↦ f (X w.1 w.2)) z ∧
    ContinuousAt (fun w : ℝ × ℝ ↦ deriv (fun r ↦ f (X r w.2)) w.1) z ∧
    ContinuousAt (fun w : ℝ × ℝ ↦ deriv (deriv fun r ↦ f (X r w.2)) w.1) z ∧
    ContinuousAt (fun w : ℝ × ℝ ↦ deriv (fun θ ↦ f (X w.1 θ)) w.2) z ∧
    ContinuousAt (fun w : ℝ × ℝ ↦ deriv (deriv fun θ ↦ f (X w.1 θ)) w.2) z := by
  let F := fun w : ℝ × ℝ ↦ f (X w.1 w.2)
  have hX : ContDiff ℝ 2 (fun w : ℝ × ℝ ↦ X w.1 w.2) := by
    unfold stokesStepCornerAnnularPoint Curvilinear.polarPoint
    fun_prop
  have hF : ContDiffAt ℝ 2 F z := hf.comp z hX.contDiffAt
  have hr := axis_partials_continuous hF (1, 0)
  have ht := axis_partials_continuous hF (0, 1)
  have hshift₁ (g : ℝ → ℝ) (x : ℝ) :
      deriv (fun t ↦ g (x + t)) 0 = deriv g x := by
    rw [deriv_comp_const_add, add_zero]
  have hshift₂ (g : ℝ → ℝ) (x : ℝ) :
      deriv (deriv fun t ↦ g (x + t)) 0 = deriv (deriv g) x := by
    rw [show (deriv fun t ↦ g (x + t)) = (fun t ↦ deriv g (x + t)) from
      funext fun t ↦ deriv_comp_const_add g x t, deriv_comp_const_add, add_zero]
  simp only [F, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_one, mul_zero,
    add_zero] at hr ht
  have hR₁ (w : ℝ × ℝ) := hshift₁ (fun s ↦ f (X s w.2)) w.1
  have hR₂ (w : ℝ × ℝ) := hshift₂ (fun s ↦ f (X s w.2)) w.1
  have hT₁ (w : ℝ × ℝ) := hshift₁ (fun t ↦ f (X w.1 t)) w.2
  have hT₂ (w : ℝ × ℝ) := hshift₂ (fun t ↦ f (X w.1 t)) w.2
  rw [funext hR₁, funext hR₂] at hr
  rw [funext hT₁, funext hT₂] at ht
  exact ⟨hF.continuousAt, hr.1, hr.2, ht.1, ht.2⟩

private theorem currents_continuous {u v : V → ℝ} {z : ℝ × ℝ} (hr : z.1 ≠ 0)
    (h : StepCornerGreenRegular u v (X z.1 z.2)) :
    ContinuousAt (radial u v).uncurry z ∧
    ContinuousAt (fun r θ ↦ deriv (fun s ↦ radial u v s θ) r).uncurry z ∧
    ContinuousAt (fun r θ ↦ deriv (angular u v r) θ).uncurry z := by
  obtain ⟨hu, hv, hp, hq⟩ := h
  obtain ⟨u₀, uR, uRR, _, uTT⟩ := profile_partials_continuous hu
  obtain ⟨v₀, vR, vRR, _, vTT⟩ := profile_partials_continuous hv
  obtain ⟨p₀, pR, pRR, _, pTT⟩ := profile_partials_continuous hp
  obtain ⟨q₀, qR, qRR, _, qTT⟩ := profile_partials_continuous hq
  have hc : Continuous (fun w : ℝ × ℝ ↦ X w.1 w.2) := by
    unfold stokesStepCornerAnnularPoint Curvilinear.polarPoint
    fun_prop
  have hn : ∀ᶠ w : ℝ × ℝ in 𝓝 z, StepCornerGreenRegular u v (X w.1 w.2) := by
    filter_upwards [hc.continuousAt.eventually (hu.eventually (by simp)),
      hc.continuousAt.eventually (hv.eventually (by simp)),
      hc.continuousAt.eventually (hp.eventually (by simp)),
      hc.continuousAt.eventually (hq.eventually (by simp))] with w h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  have hR : ContinuousAt
      (fun r θ ↦ current (fun s ↦ u (X s θ)) (fun s ↦ v (X s θ))
        (fun s ↦ Δ u (X s θ)) (fun s ↦ Δ v (X s θ)) r).uncurry z := by
    simp only [current]
    fun_prop
  have hRR : ContinuousAt
      (fun r θ ↦ currentDerivative (fun s ↦ u (X s θ)) (fun s ↦ v (X s θ))
        (fun s ↦ Δ u (X s θ)) (fun s ↦ Δ v (X s θ)) r).uncurry z := by
    simp only [currentDerivative]
    fun_prop
  have hTT : ContinuousAt
      (fun r θ ↦ currentDerivative (fun t ↦ u (X r t)) (fun t ↦ v (X r t))
        (fun t ↦ Δ u (X r t)) (fun t ↦ Δ v (X r t)) θ).uncurry z := by
    simp only [currentDerivative]
    fun_prop
  have hrad : ContinuousAt (radial u v).uncurry z :=
    continuous_fst.continuousAt.mul hR
  have hrad' := hR.add (continuous_fst.continuousAt.mul hRR)
  have hang' := (continuous_fst.continuousAt.inv₀ hr).mul hTT
  refine ⟨hrad, hrad'.congr ?_, hang'.congr ?_⟩
  · filter_upwards [hn] with w hw
    exact (radial_hasDerivAt hw).deriv.symm
  · filter_upwards [hn] with w hw
    exact (angular_hasDerivAt hw).deriv.symm

/-- The open annular sector of radii below one lies in the physical step. -/
theorem stokesStepCornerAnnularPoint_mem {r θ : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hθ : θ ∈ Ioo (-β) β) : X r θ ∈ stepDomain :=
  stokesStepCornerGreenArc_mem hr hr₁ hθ

/-- Both stream traces are clamped on the two wall rays at radius `r`. -/
def StepCornerStreamClamped (u v : V → ℝ) (r : ℝ) : Prop :=
  ∀ θ ∈ ({-β, β} : Set ℝ),
    u (X r θ) = 0 ∧ deriv (fun t ↦ u (X r t)) θ = 0 ∧
    v (X r θ) = 0 ∧ deriv (fun t ↦ v (X r t)) θ = 0

/-- Source contribution to the second Green identity, including the physical
polar area factor. The inputs are Cartesian biharmonic sources. -/
def stokesStepAnnularGreenSource (u v f g : V → ℝ) (a b : ℝ) : ℝ :=
  ∫ r in a..b, ∫ θ in (-β)..β, r * (v (X r θ) * f (X r θ) - u (X r θ) * g (X r θ))

/-- Cartesian regularity on the closed annulus and clamping on the two wall rays. -/
structure StepCornerGreenAnnularData (u v : V → ℝ) (a b : ℝ) : Prop where
  regular : ∀ r ∈ Icc a b, ∀ θ ∈ Icc (-β) β, StepCornerGreenRegular u v (X r θ)
  clamped : ∀ r ∈ Icc a b, StepCornerStreamClamped u v r

/-- The closed-angle wall terms vanish, so the difference of physical outward radial
Green fluxes equals the integrated forcing on the intervening sector. -/
theorem stokesStepStreamGreenFlux_annular_balance {u v f g : V → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (_hb : b < 1)
    (hdata : StepCornerGreenAnnularData u v a b)
    (hforce : ∀ r ∈ Ioo a b, ∀ θ ∈ Ioo (-β) β,
      Δ (Δ u) (X r θ) = f (X r θ) ∧ Δ (Δ v) (X r θ) = g (X r θ)) :
    stokesStepStreamGreenFlux u v b - stokesStepStreamGreenFlux u v a =
      stokesStepAnnularGreenSource u v f g a b := by
  have hβ : 0 < β := by positivity
  have hwall (r : ℝ) (hr : r ∈ Icc a b) (θ : ℝ) (hθ : θ ∈ ({-β, β} : Set ℝ)) :
      angular u v r θ = 0 := by
    obtain ⟨hu, hu', hv, hv'⟩ := hdata.clamped r hr θ hθ
    simp [angular, current, hu, hu', hv, hv']
  have hcont (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc (-β) β) :=
    currents_continuous (ha.trans_le hz.1.1).ne' (hdata.regular z.1 hz.1 z.2 hz.2)
  have hR (θ : ℝ) (hθ : θ ∈ Icc (-β) β) (r : ℝ) (hr : r ∈ Ioo a b) :=
    (radial_hasDerivAt (hdata.regular r (Ioo_subset_Icc_self hr) θ hθ)).differentiableAt.hasDerivAt
  have hT (r : ℝ) (hr : r ∈ Icc a b) (θ : ℝ) (hθ : θ ∈ Ioo (-β) β) :=
    (angular_hasDerivAt (hdata.regular r hr θ (Ioo_subset_Icc_self hθ))).differentiableAt.hasDerivAt
  have hrect := stepCornerRectangleBalance hab (by linarith : -β < β)
    (fun z hz ↦ (hcont z hz).1.continuousWithinAt)
    (fun z hz ↦ (hcont z hz).2.1.continuousWithinAt)
    (fun z hz ↦ (hcont z hz).2.2.continuousWithinAt)
    hR
    (fun r hr θ hθ ↦
      (angular_hasDerivAt (hdata.regular r hr θ hθ)).continuousAt.continuousWithinAt)
    hT
    (fun r hr ↦ (hwall r hr (-β) (by simp)).trans (hwall r hr β (by simp)).symm)
  change (∫ θ in (-β)..β, radial u v b θ) -
    (∫ θ in (-β)..β, radial u v a θ) = _
  rw [hrect]
  unfold stokesStepAnnularGreenSource
  apply intervalIntegral.integral_congr_Ioo_of_le hab.le
  intro r hr
  apply intervalIntegral.integral_congr_Ioo_of_le (by linarith : -β ≤ β)
  intro θ hθ
  change deriv (fun s ↦ radial u v s θ) r + deriv (angular u v r) θ =
    r * (v (X r θ) * f (X r θ) - u (X r θ) * g (X r θ))
  obtain ⟨hu, hv⟩ := hforce r hr θ hθ
  rw [divergence_current (ha.trans hr.1).ne'
    (hdata.regular r (Ioo_subset_Icc_self hr) θ (Ioo_subset_Icc_self hθ)), hu, hv]

/-- A certified inner expansion residual gives a lower bound for the coefficient
from the outer arc after subtracting the exact source contribution. If the corrected
flux exceeds the residual tolerance in absolute value, the coefficient is nonzero. -/
theorem stokesStepStreamGreenFlux_annular_coefficient_bound
    {u f g : V → ℝ} {α a b c ε : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hroot : Real.sin (2 * β * α) = α)
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hdata : StepCornerGreenAnnularData u (-stokesStepCornerStream (-α)) a b)
    (hforce : ∀ r ∈ Ioo a b, ∀ θ ∈ Ioo (-β) β,
      Δ (Δ u) (X r θ) = f (X r θ) ∧
        Δ (Δ (-stokesStepCornerStream (-α))) (X r θ) = g (X r θ))
    (hres : |stokesStepStreamGreenFlux u (-stokesStepCornerStream (-α)) a -
      c * stokesStepStreamGreenFlux (stokesStepCornerStream α)
        (-stokesStepCornerStream (-α)) a| ≤ ε) :
    let corrected := stokesStepStreamGreenFlux u (-stokesStepCornerStream (-α)) b -
      stokesStepAnnularGreenSource u (-stokesStepCornerStream (-α)) f g a b
    (|corrected| - ε) / |stokesStepStreamGreenFlux (stokesStepCornerStream α)
        (-stokesStepCornerStream (-α)) a| ≤ |c| ∧ (ε < |corrected| → c ≠ 0) := by
  dsimp only
  have hbalance := stokesStepStreamGreenFlux_annular_balance ha hab hb hdata hforce
  have hcorrected : stokesStepStreamGreenFlux u (-stokesStepCornerStream (-α)) b -
      stokesStepAnnularGreenSource u (-stokesStepCornerStream (-α)) f g a b =
        stokesStepStreamGreenFlux u (-stokesStepCornerStream (-α)) a := by linarith
  rw [hcorrected]
  refine ⟨stokesStepStreamGreenFlux_coefficient_bound hα hα₁ hroot ha (hab.trans hb) u hres, ?_⟩
  intro hm hc
  have hz : |stokesStepStreamGreenFlux u (-stokesStepCornerStream (-α)) a| ≤ ε := by
    simpa [hc] using hres
  exact (not_lt_of_ge hz) hm

end

end ElmanSilvesterWathen.Chapter03
