/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section03

/-!
# Elman, Silvester and Wathen, Chapter 6: A priori streamline diffusion error

Section 6.4.1 of [elman2014finite] analyzes the streamline diffusion error for constant unit wind
with full Dirichlet data. Near the Péclet threshold the viscous part of the energy supplies the
directional control. At $h\ge4\epsilon$ the streamline weight alone is also comparable to $h$. The
Hessian factor is the seminorm of the particular exact solution. The fitted triangular $P_1$ and
axis-aligned rectangular $Q_1$ branches share the same comparison argument. Each uses an exact
discrete Dirichlet lift and a single weight over its physical cells. The rectangular mesh uses a
conforming triangular refinement for the traces.

## Deviations from the source

* **Equation (6.58)** (correction). The planar Laplacian has an $L^2$ bound by twice the weak
  Hessian seminorm. The unit constant fails for $u=x^2+y^2$.
* **Remark 6.8** (reading). In the convention $P_h=h/(2\epsilon)$, the crosswind scaling from the
  energy estimate is $\sqrt{2P_h}h$ times the Hessian factor and the energy constant.
-/

open MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter06

private noncomputable abbrev volumeOn {n : ℕ} (Ω : Opens (FlowSpace n)) :
    Measure (FlowSpace n) := volume.restrict (Ω : Set (FlowSpace n))

local notation "μ[" Ω "]" => volumeOn Ω
local notation "L²[" Ω "]" => Lp ℝ 2 μ[Ω]
local notation "H[" Ω "]" => SobolevEuclidean _ 1 2 Ω
local notation "I₂[" Ω "]" =>
  fnL ℝ (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin _) ℝ)) 1 2 Ω volume

/-- The uniform unit-wind weight (6.50), written using $P_h=h/(2\epsilon)$. -/
noncomputable def uniformStreamlineDiffusionParameter (h ε : ℝ) : ℝ :=
  max 0 (h / 2 - ε)

/-- The weight in the mesh Péclet convention of (6.50). -/
theorem uniformStreamlineDiffusionParameter_eq {h ε : ℝ} (hh : h ≠ 0) :
    uniformStreamlineDiffusionParameter h ε = max 0 (h / 2 * (1 - 1 / (h / (2 * ε)))) := by
  unfold uniformStreamlineDiffusionParameter
  congr 1
  rw [one_div_div]
  field_simp

/-- When $h\ge4\epsilon$, the stabilization weight alone controls a fixed fraction of $h$. -/
theorem uniformStreamlineDiffusionParameter_ge_quarter {h ε : ℝ} (hb : 4 * ε ≤ h) :
    h / 4 ≤ uniformStreamlineDiffusionParameter h ε := by
  exact le_max_of_le_right (by linarith)

/-- In the range $2\epsilon<h<4\epsilon$ the positive stabilization weight
is below $h/4$, while viscosity exceeds $h/4$. -/
theorem uniformStreamlineDiffusionParameter_near {h ε : ℝ}
    (hlo : 2 * ε < h) (hhi : h < 4 * ε) :
    0 < uniformStreamlineDiffusionParameter h ε ∧
      uniformStreamlineDiffusionParameter h ε < h / 4 ∧ h / 4 < ε := by
  rw [uniformStreamlineDiffusionParameter, max_eq_right (by linarith)]
  exact ⟨by linarith, by linarith, by linarith⟩

section Comparison

variable {n : ℕ} {Ω : Opens (FlowSpace n)} (w : Lp (FlowSpace n) ⊤ μ[Ω]) (ε δ : ℝ)

private noncomputable def weightedGradient (v : H[Ω]) :
    WithLp 2 ((PiLp 2 fun _ : Fin n => L²[Ω]) × L²[Ω]) :=
  WithLp.toLp 2 (Real.sqrt ε • grad v, Real.sqrt δ • windDerivative Ω w v)

/-- The energy (6.42) with a constant weight, using the global directional derivative. -/
noncomputable def uniformStreamlineNorm (v : H[Ω]) : ℝ := ‖weightedGradient w ε δ v‖

/-- The squared energy is the sum of the diffusion and streamline contributions. -/
theorem uniformStreamlineNorm_sq (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (v : H[Ω]) :
    uniformStreamlineNorm w ε δ v ^ 2 =
      ε * gradNorm v ^ 2 + δ * ‖windDerivative Ω w v‖ ^ 2 := by
  simp [uniformStreamlineNorm, weightedGradient, WithLp.prod_norm_sq_eq_of_L2, gradNorm,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt, hε, hδ]

private theorem uniformStreamlineNorm_add_le (u v : H[Ω]) :
    uniformStreamlineNorm w ε δ (u + v) ≤
      uniformStreamlineNorm w ε δ u + uniformStreamlineNorm w ε δ v := by
  have h : weightedGradient w ε δ (u + v) =
      weightedGradient w ε δ u + weightedGradient w ε δ v := by
    simp [weightedGradient, grad_add, smul_add, ← WithLp.toLp_add]
  unfold uniformStreamlineNorm
  rw [h]
  exact norm_add_le _ _

private theorem norm_windDerivative_le (hw : ‖w‖ ≤ 1) (v : H[Ω]) :
    ‖windDerivative Ω w v‖ ≤ gradNorm v := by
  have hsub : (Ω : Set (FlowSpace n)) ⊆ (Ω : Set (FlowSpace n)) := Subset.rfl
  have hG : ‖SobolevEuclidean.gradFnL 2 Ω hsub v‖ = gradNorm v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (gradNorm_nonneg _)).mp
    have h := SobolevEuclidean.integral_norm_gradFn_rpow_eq (p := 2) (by norm_num)
      hsub v
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [← h, ← Elliptic.dirichletForm_self_eq_gradNorm_sq, Elliptic.dirichletForm_apply]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [gradFn, pow_two]
  unfold windDerivative
  rw [ContinuousLinearMap.comp_apply]
  refine ((innerSL ℝ).norm_holder_apply_apply_le _ _).trans ?_
  rw [hG]
  have hw' : ‖(innerSL ℝ : FlowSpace n →L[ℝ] FlowSpace n →L[ℝ] ℝ)‖ * ‖w‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) (norm_nonneg w)).trans (by simpa)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hw' (gradNorm_nonneg v)

/-- The conforming bilinear form when every trial has zero element Laplacian. -/
noncomputable def uniformStreamlineForm : SesqForm ℝ H[Ω] :=
  convectionDiffusionForm Ω ε w +
    δ • (((innerSL ℝ).comp (windDerivative Ω w)).flip.comp (windDerivative Ω w)).flip

/-- The uniform form adds a directional $L^2$ pairing to the conforming form. -/
theorem uniformStreamlineForm_apply (u v : H[Ω]) :
    uniformStreamlineForm w ε δ u v = convectionDiffusionForm Ω ε w u v +
      δ * ⟪windDerivative Ω w u, windDerivative Ω w v⟫_ℝ := rfl

/-- The method's right-hand side with a uniform weight and full Dirichlet data. -/
noncomputable def uniformStreamlineLoad (f : L²[Ω]) : H[Ω] →L[ℝ] ℝ :=
  Elliptic.load Ω f + δ • (innerSL ℝ f).comp (windDerivative Ω w)

/-- The stabilized load adds the source pairing with the directional test derivative. -/
theorem uniformStreamlineLoad_apply (f : L²[Ω]) (v : H[Ω]) :
    uniformStreamlineLoad w δ f v = Elliptic.load Ω f v + δ * ⟪f, windDerivative Ω w v⟫_ℝ :=
  rfl

private theorem mul_le_of_mul_sq_le {a b N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hN : 0 ≤ N) (h : a * b ^ 2 ≤ N ^ 2) : Real.sqrt a * b ≤ N := by
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hb) hN).mp
  simpa [mul_pow, Real.sq_sqrt ha] using h

private theorem directional_mul_sqrt_le {h : ℝ} (hh : 0 ≤ h)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hbal : ε + δ = h / 2) (hw : ‖w‖ ≤ 1) (v : H[Ω]) :
    Real.sqrt h * ‖windDerivative Ω w v‖ ≤ 2 * uniformStreamlineNorm w ε δ v := by
  let D := ‖windDerivative Ω w v‖
  have hD₀ : 0 ≤ D := norm_nonneg _
  have hD : D ≤ gradNorm v := norm_windDerivative_le w hw v
  have hDsq : h / 2 * D ^ 2 ≤ uniformStreamlineNorm w ε δ v ^ 2 := by
    rw [uniformStreamlineNorm_sq w ε δ hε hδ, ← hbal, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD₀ hD 2) hε) le_rfl
  have hN : 0 ≤ uniformStreamlineNorm w ε δ v := norm_nonneg _
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hD₀) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hh, mul_pow]
  nlinarith only [hDsq, sq_nonneg (uniformStreamlineNorm w ε δ v)]

/-- The source rate on the whole convection range. The stencil uses
$\delta=h/2-\epsilon$. The combined directional lower bound uses viscosity
when the weight approaches zero at the threshold. -/
theorem streamlineDiffusion_hessianBound_of_approximation
    {h C₀ C₁ D₂ : ℝ} {z uh I : H[Ω]} (lap : L²[Ω])
    (hε : 0 < ε) (hh : 2 * ε < h) (hδ : δ = uniformStreamlineDiffusionParameter h ε)
    (hw : ‖w‖ ≤ 1)
    (hskew : convectionForm Ω w (z - I) (uh - I) =
      -convectionForm Ω w (uh - I) (z - I))
    (hdiag : convectionForm Ω w (uh - I) (uh - I) = 0)
    (herror : uniformStreamlineForm w ε δ (z - uh) (uh - I) =
      δ * ε * ⟪lap, windDerivative Ω w (uh - I)⟫_ℝ)
    (hG : gradNorm (z - I) ≤ C₁ * h * D₂) (hL : ‖I₂[Ω] (z - I)‖ ≤ C₀ * h ^ 2 * D₂)
    (hLap : ‖lap‖ ≤ 2 * D₂) :
    uniformStreamlineNorm w ε δ (z - uh) ≤
      (4 * C₁ + 2 * C₀ + 2) * (h * Real.sqrt h) * D₂ := by
  have hh₀ : 0 < h := by linarith
  have hbal : δ = h / 2 - ε := by
    rw [hδ, uniformStreamlineDiffusionParameter, max_eq_right (by linarith)]
  have hd₀ : 0 ≤ δ := by linarith
  let d := uh - I
  let η := z - I
  let N := uniformStreamlineNorm w ε δ d
  let G := gradNorm η
  let L := ‖I₂[Ω] η‖
  let D := ‖windDerivative Ω w d‖
  let s := Real.sqrt h
  have hN : 0 ≤ N := norm_nonneg _
  have hD : 0 ≤ D := norm_nonneg _
  have hNs : N ^ 2 = ε * gradNorm d ^ 2 + δ * D ^ 2 :=
    uniformStreamlineNorm_sq w ε δ hε.le hd₀ d
  have hεN : Real.sqrt ε * gradNorm d ≤ N :=
    mul_le_of_mul_sq_le hε.le (gradNorm_nonneg _) hN
      (by rw [hNs]; exact le_add_of_nonneg_right (mul_nonneg hd₀ (sq_nonneg _)))
  have hδN : Real.sqrt δ * D ≤ N :=
    mul_le_of_mul_sq_le hd₀ hD hN
      (by rw [hNs]; exact le_add_of_nonneg_left (mul_nonneg hε.le (sq_nonneg _)))
  have hs : 0 < s := Real.sqrt_pos.2 hh₀
  have hss : s ^ 2 = h := Real.sq_sqrt hh₀.le
  have hDN : D ≤ (2 / s) * N := by
    rw [show 2 / s * N = (2 * N) / s by ring, le_div_iff₀ hs, mul_comm D s]
    exact directional_mul_sqrt_le w ε δ hh₀.le hε.le hd₀ (by linarith) hw d
  have hεs : Real.sqrt ε ≤ s := Real.sqrt_le_sqrt (by linarith)
  have hδs : Real.sqrt δ ≤ s := Real.sqrt_le_sqrt (by linarith)
  have hgradη : ‖windDerivative Ω w η‖ ≤ G := norm_windDerivative_le w hw η
  have hNormη : uniformStreamlineNorm w ε δ η ≤ 2 * s * G := by
    have hG₀ : 0 ≤ G := gradNorm_nonneg _
    have hηsq := uniformStreamlineNorm_sq w ε δ hε.le hd₀ η
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    change uniformStreamlineNorm w ε δ η ^ 2 ≤ _
    rw [hηsq, mul_pow, mul_pow, hss]
    have hdir := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hgradη 2) hd₀
    have hscale := mul_le_mul_of_nonneg_right
      (show ε + δ ≤ 2 ^ 2 * h by linarith) (sq_nonneg G)
    nlinarith only [hdir, hscale]
  have hdiag' : uniformStreamlineForm w ε δ d d = N ^ 2 := by
    rw [uniformStreamlineForm_apply, convectionDiffusionForm_apply,
      Elliptic.dirichletForm_self_eq_gradNorm_sq, hdiag, add_zero, real_inner_self_eq_norm_sq, hNs]
  have heq : N ^ 2 = uniformStreamlineForm w ε δ η d -
      δ * ε * ⟪lap, windDerivative Ω w d⟫_ℝ := by
    change uniformStreamlineForm w ε δ (z - uh) d = _ at herror
    rw [show z - uh = η - d by dsimp [η, d]; abel] at herror
    have hsplit := congrArg (fun A : H[Ω] →L[ℝ] ℝ => A d)
      (map_sub (uniformStreamlineForm w ε δ) η d)
    change uniformStreamlineForm w ε δ (η - d) d =
      uniformStreamlineForm w ε δ η d - uniformStreamlineForm w ε δ d d at hsplit
    rw [hsplit, hdiag'] at herror
    linarith only [herror]
  have hpair := Elliptic.abs_dirichletForm_le Ω η d
  have hdiff : ε * Elliptic.dirichletForm Ω η d ≤ s * G * N := calc
    _ ≤ ε * (G * gradNorm d) := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans hpair) hε.le
    _ = (Real.sqrt ε * G) * (Real.sqrt ε * gradNorm d) := by
      calc
        _ = (Real.sqrt ε) ^ 2 * (G * gradNorm d) := by rw [Real.sq_sqrt hε.le]
        _ = _ := by ring
    _ ≤ (s * G) * N := mul_le_mul (mul_le_mul_of_nonneg_right hεs (gradNorm_nonneg _))
      hεN (mul_nonneg (Real.sqrt_nonneg _) (gradNorm_nonneg _))
      (mul_nonneg hs.le (gradNorm_nonneg _))
  have hadv : convectionForm Ω w η d ≤ ((2 / s) * L) * N := by
    rw [hskew]
    rw [convectionForm_apply_inner]
    calc
      _ ≤ |⟪windDerivative Ω w d, I₂[Ω] η⟫_ℝ| := neg_le_abs _
      _ ≤ D * L := abs_real_inner_le_norm _ _
      _ ≤ ((2 / s) * L) * N := by
        rw [show (2 / s) * L * N = ((2 / s) * N) * L by ring]
        exact mul_le_mul_of_nonneg_right hDN (norm_nonneg _)
  have hstream : δ * ⟪windDerivative Ω w η, windDerivative Ω w d⟫_ℝ ≤ s * G * N := calc
    _ ≤ δ * (‖windDerivative Ω w η‖ * D) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) hd₀
    _ ≤ δ * (G * D) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hgradη hD) hd₀
    _ = (Real.sqrt δ * G) * (Real.sqrt δ * D) := by
      calc
        _ = (Real.sqrt δ) ^ 2 * (G * D) := by rw [Real.sq_sqrt hd₀]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hδs (gradNorm_nonneg _))
      hδN (by positivity) (mul_nonneg hs.le (gradNorm_nonneg _))
  have hlast : -(δ * ε * ⟪lap, windDerivative Ω w d⟫_ℝ) ≤
      (h * s * ‖lap‖) * N := calc
    _ ≤ δ * ε * (‖lap‖ * D) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left
        ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)) (mul_nonneg hd₀ hε.le)
    _ = (ε * Real.sqrt δ * ‖lap‖) * (Real.sqrt δ * D) := by
      calc
        _ = (Real.sqrt δ) ^ 2 * ε * (‖lap‖ * D) := by rw [Real.sq_sqrt hd₀]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (show ε ≤ h by linarith) hδs (Real.sqrt_nonneg _) hh₀.le)
        (norm_nonneg _)) hδN (by positivity) (by positivity)
  have hb : N ≤ 2 * s * G + (2 / s) * L + h * s * ‖lap‖ := by
    rcases eq_or_lt_of_le hN with hzero | hpos
    · rw [← hzero]
      exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (gradNorm_nonneg _))
        (mul_nonneg (by positivity) (norm_nonneg _))) (by positivity)
    · apply le_of_mul_le_mul_right _ hpos
      rw [← pow_two, heq, uniformStreamlineForm_apply, convectionDiffusionForm_apply]
      linarith only [hdiff, hadv, hstream, hlast]
  calc
    _ ≤ uniformStreamlineNorm w ε δ η + N := by
      have hneg : uniformStreamlineNorm w ε δ (-d) = N := by
        apply (sq_eq_sq₀ (norm_nonneg _) hN).mp
        change uniformStreamlineNorm w ε δ (-d) ^ 2 = N ^ 2
        rw [uniformStreamlineNorm_sq w ε δ hε.le hd₀, hNs, map_neg, norm_neg,
          show -d = (-1 : ℝ) • d by simp, gradNorm_smul]
        simp [D]
      rw [show z - uh = η + -d by dsimp [η, d]; abel, ← hneg]
      exact uniformStreamlineNorm_add_le w ε δ η (-d)
    _ ≤ 4 * s * G + (2 / s) * L + h * s * ‖lap‖ := by linarith only [hNormη, hb]
    _ ≤ 4 * s * (C₁ * h * D₂) + (2 / s) * (C₀ * h ^ 2 * D₂) +
        h * s * (2 * D₂) :=
      add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hG (by positivity))
          (mul_le_mul_of_nonneg_left hL (by positivity)))
        (mul_le_mul_of_nonneg_left hLap (by positivity))
    _ = _ := by
      change _ = (4 * C₁ + 2 * C₀ + 2) * (h * s) * D₂
      rw [← hss]
      field_simp [hs.ne']

/-- **Remark 6.7** of [elman2014finite]. A streamline diffusion error bound
also bounds the weighted directional derivative, as in (6.59). -/
theorem remark_6_7 (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (e : H[Ω]) {b : ℝ}
    (hb : uniformStreamlineNorm w ε δ e ≤ b) :
    Real.sqrt δ * ‖windDerivative Ω w e‖ ≤ b := by
  apply le_trans _ hb
  apply mul_le_of_mul_sq_le hδ (norm_nonneg _) (norm_nonneg _)
  change δ * ‖windDerivative Ω w e‖ ^ 2 ≤ uniformStreamlineNorm w ε δ e ^ 2
  rw [uniformStreamlineNorm_sq w ε δ hε hδ]
  exact le_add_of_nonneg_left (mul_nonneg hε (sq_nonneg _))

/-- For bounded unit wind the combined energy controls the unweighted
streamline derivative even when $\delta$ approaches zero within $h>2\epsilon$. -/
theorem streamlineDiffusion_streamlineRate (hε : 0 < ε) {h C D₂ : ℝ} (hh : 2 * ε < h)
    (hδ : δ = uniformStreamlineDiffusionParameter h ε) (hw : ‖w‖ ≤ 1)
    (e : H[Ω]) (hb : uniformStreamlineNorm w ε δ e ≤ C * (h * Real.sqrt h) * D₂) :
    ‖windDerivative Ω w e‖ ≤ (2 * C) * h * D₂ := by
  have hh₀ : 0 < h := by linarith
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.2 hh₀
  have hbal : ε + δ = h / 2 := by
    rw [hδ, uniformStreamlineDiffusionParameter, max_eq_right (by linarith)]
    ring
  have hd₀ : 0 ≤ δ := by rw [hδ]; exact le_max_left _ _
  have hdir := directional_mul_sqrt_le w ε δ hh₀.le hε.le hd₀ hbal hw e
  apply le_of_mul_le_mul_left _ hs
  calc
    _ ≤ 2 * uniformStreamlineNorm w ε δ e := hdir
    _ ≤ 2 * (C * (h * Real.sqrt h) * D₂) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

end Comparison

section Broken

open Chapter01

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {σ : Measure (FlowSpace n)} {E : Type*}
  [Fintype E] (M : PoissonElementPartition Ω σ E)

private theorem sum_cellInner (f g : L²[Ω]) :
    ∑ e, ⟪streamlineCellSource M f e, streamlineCellSource M g e⟫_ℝ = ⟪f, g⟫_ℝ := by
  have h (e : E) (r : L²[Ω]) : (streamlineCellSource M r e : FlowSpace n → ℝ) =ᵐ[μ[M.cell e]] r :=
    Lp.coeFn_monoMeasureL _ _
  simp only [L2.inner_eq_integral_mul]
  calc
    _ = ∑ e, ∫ x, f x * g x ∂μ[M.cell e] := by
      exact Finset.sum_congr rfl fun e _ => integral_congr_ae ((h e f).mul (h e g))
    _ = _ := by
      have hu : μ[Ω] = ∑ e, μ[M.cell e] :=
        (Measure.restrict_congr_set M.volume_cover).symm.trans
          ((Measure.restrict_iUnion_ae M.volume_disjoint
            fun e => (M.cell e).isOpen.measurableSet.nullMeasurableSet).trans
            (Measure.sum_fintype _))
      have hi := (Lp.memLp f).integrable_mul (Lp.memLp g)
      let p : FlowSpace n → ℝ := fun x => f x * g x
      change (∑ e, ∫ x, p x ∂μ[M.cell e]) = ∫ x, p x ∂μ[Ω]
      rw [hu]
      exact (integral_finsetSum_measure fun e _ =>
        hi.mono_measure (Measure.restrict_mono (M.cell_le e) le_rfl)).symm

/-- The sum of the physical cell inner products equals the global
volume pairing of the common sources. -/
theorem streamlineCellSource_sum_inner (f g : L²[Ω]) :
    ∑ e, ⟪streamlineCellSource M f e, streamlineCellSource M g e⟫_ℝ = ⟪f, g⟫_ℝ :=
  sum_cellInner M f g

omit [Fintype E] in
/-- The cell streamline derivatives are the restrictions of the global weak derivative. -/
theorem streamlineCellDerivative_eq_restrict (w : Lp (FlowSpace n) ⊤ μ[Ω])
    (e : E) (v : H[Ω]) :
    streamlineCellDerivative M w e v = streamlineCellSource M (windDerivative Ω w v) e := by
  apply Lp.ext
  have hμ : μ[M.cell e] ≤ μ[Ω] := Measure.restrict_mono (M.cell_le e) le_rfl
  have hW : (streamlineCellWind M w e : FlowSpace n → FlowSpace n) =ᵐ[μ[M.cell e]] w :=
    Lp.coeFn_monoMeasureL _ _
  have hg := ae_all_iff.mpr
    (fun i : Fin n => weakDeriv_restrictL (M.cell_le e) v (MultiIndexLE.single i))
  change (windDerivative (M.cell e) (streamlineCellWind M w e)
    (poissonCellRestriction M e v) : FlowSpace n → ℝ) =ᵐ[μ[M.cell e]] _
  refine (coeFn_windDerivative _ _ _).trans ?_
  refine .trans ?_ ((Lp.coeFn_monoMeasureL hμ
    (windDerivative Ω w v)).trans (ae_mono hμ (coeFn_windDerivative _ _ _))).symm
  filter_upwards [hW, hg] with x hx hgrad
  rw [hx]
  congr 1
  ext i
  simpa only [gradFn_apply, poissonCellRestriction] using hgrad i

omit [Fintype E] in
private theorem cellLaplacian_eq_restrict {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (e : E) (u : SobolevEuclidean n 2 2 Ω) (z : X)
    (hz : (z : H[Ω]) = toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      2 Ω volume (by decide : (1 : ℕ) ≤ 2) u) :
    streamlineCellLaplacian B e z = streamlineCellSource M (sobolevLaplacianL Ω u) e := by
  let r := restrictL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 2 2 volume (M.cell_le e) u
  have hr : B.cellH2 e z = r := by
    apply ext_of_fn_ae_eq
    have h : fn (B.cellH2 e z) =ᵐ[μ[M.cell e]] fn (z : H[Ω]) := by
      change fn (toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        2 (M.cell e) volume (by decide : (1 : ℕ) ≤ 2) (B.cellH2 e z)) =ᵐ[μ[M.cell e]] _
      rw [B.compatible]
      exact fn_restrictL (M.cell_le e) (z : H[Ω])
    exact h.trans ((fn_restrictL (M.cell_le e) u).symm.mono fun x hx => by
      rw [hz]
      exact hx)
  apply Lp.ext
  change (sobolevLaplacianL (M.cell e) (B.cellH2 e z) : FlowSpace n → ℝ) =ᵐ[μ[M.cell e]] _
  rw [hr, sobolevLaplacianL_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have hsource := Lp.coeFn_monoMeasureL
    (Measure.restrict_mono (M.cell_le e) (le_rfl : volume ≤ volume)) (sobolevLaplacianL Ω u)
  change (streamlineCellSource M (sobolevLaplacianL Ω u) e : FlowSpace n → ℝ)
    =ᵐ[μ[M.cell e]] _ at hsource
  refine .trans ?_ hsource.symm
  rw [sobolevLaplacianL_apply]
  have hμ : μ[M.cell e] ≤ μ[Ω] := Measure.restrict_mono (M.cell_le e) le_rfl
  let g (i : Fin n) := weakDeriv u (MultiIndexLE.addSingle i (MultiIndexLE.single i))
  have hg : (⇑(∑ i, g i) : FlowSpace n → ℝ) =ᵐ[μ[M.cell e]]
      (∑ i, ⇑(g i)) :=
    ae_mono hμ (Lp.coeFn_finsetSum Finset.univ g)
  refine .trans ?_ (Filter.EventuallyEq.symm hg)
  have hr' := ae_all_iff.mpr
    (fun i : Fin n => weakDeriv_restrictL (M.cell_le e) u
      (MultiIndexLE.addSingle i (MultiIndexLE.single i)))
  filter_upwards [hr'] with x hx
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => hx i)

omit [Fintype E] in
/-- An $H^2$ strong equation restricts to the exact element operator in
(6.52). Compatibility identifies the cell lift with the true restriction. -/
theorem streamlineCellOperator_eq_source_of_H2 {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω])
    (f : L²[Ω]) (u : SobolevEuclidean n 2 2 Ω) (z : X)
    (hz : (z : H[Ω]) = toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      2 Ω volume (by decide : (1 : ℕ) ≤ 2) u)
    (hf : f = windDerivative Ω w z - ε • sobolevLaplacianL Ω u) (e : E) :
    streamlineCellOperator M B ε w e z = streamlineCellSource M f e := by
  simp only [streamlineCellOperator, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply,
    streamlineCellDerivative_eq_restrict, cellLaplacian_eq_restrict M B e u z hz, hf]
  unfold streamlineCellSource
  rw [map_sub, map_smul]

/-- The energy in (6.42) is independent of whether the directional term is
integrated over the partition or over the whole domain. -/
theorem streamlineDiffusionNorm_const_eq (w : Lp (FlowSpace n) ⊤ μ[Ω])
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (v : H[Ω]) :
    streamlineDiffusionNorm M ε w (fun _ => δ) v = uniformStreamlineNorm w ε δ v := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
  change streamlineDiffusionNorm M ε w (fun _ => δ) v ^ 2 = uniformStreamlineNorm w ε δ v ^ 2
  rw [streamlineDiffusionNorm_sq M ε w _ hε (fun _ => hδ), uniformStreamlineNorm_sq w ε δ hε hδ]
  simp only [streamlineDiffusionEnergy, streamlineCellDerivative_eq_restrict,
    ← Finset.mul_sum, ← real_inner_self_eq_norm_sq, sum_cellInner]

/-- For a uniform weight and zero cell Laplacian, the original broken form
evaluates to the conforming form with the added global directional pairing. -/
theorem streamlineDiffusionForm_const_of_laplacian_zero {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (ε δ : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω])
    (u v : X) (hu : ∀ e, streamlineCellLaplacian B e u = 0) :
    streamlineDiffusionForm M B ε w (fun _ => δ) u v = uniformStreamlineForm w ε δ u v := by
  rw [streamlineDiffusionForm_apply, uniformStreamlineForm_apply]
  simp only [streamlineCellOperator, sub_apply, smul_apply, hu, smul_zero, sub_zero,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, streamlineCellDerivative_eq_restrict,
    ← Finset.mul_sum, sum_cellInner]

/-- The full Dirichlet broken load reduces to the global directional pairing. -/
theorem streamlineDiffusionLoad_const_dirichlet {X : Submodule ℝ H[Ω]}
    (ε δ : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω]) (T : H[Ω] →L[ℝ] Lp ℝ 2 σ)
    (f : L²[Ω]) (v : X) :
    streamlineDiffusionLoad M ε w (fun _ => δ) T 0 f v = uniformStreamlineLoad w δ f v := by
  rw [streamlineDiffusionLoad_apply, uniformStreamlineLoad_apply, convectionDiffusionLoad_apply]
  simp only [inner_zero_left, mul_zero, add_zero, streamlineCellDerivative_eq_restrict,
    ← Finset.mul_sum, sum_cellInner, Elliptic.load_apply_inner, fnL_eq_weakDeriv_zero]

/-- Equations (6.52)–(6.54) of [elman2014finite]. The cellwise strong equation
and the conforming weak equation imply orthogonality for the actual broken
form, with any fixed set of stabilization weights. -/
theorem streamlineDiffusion_orthogonal {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω]) (δ : E → ℝ)
    (traceN : H[Ω] →L[ℝ] Lp ℝ 2 σ) (g : Lp ℝ 2 σ) (f : L²[Ω])
    (u uh v : X)
    (hweak : convectionDiffusionForm Ω ε w u v = convectionDiffusionLoad Ω ε traceN f g v)
    (hstrong : ∀ e, streamlineCellOperator M B ε w e u = streamlineCellSource M f e)
    (hdiscrete : streamlineDiffusionForm M B ε w δ uh v =
      streamlineDiffusionLoad M ε w δ traceN g f v) :
    streamlineDiffusionForm M B ε w δ (u - uh) v = 0 := by
  rw [map_sub, sub_apply, streamlineDiffusion_consistent M B ε w δ traceN g f u v hweak hstrong,
    hdiscrete, sub_self]

/-- The $H^2$ form of (6.54), starting from a single global strong equation
and the conforming weak equation. -/
theorem streamlineDiffusion_orthogonal_of_H2 {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω]) (δ : E → ℝ)
    (traceN : H[Ω] →L[ℝ] Lp ℝ 2 σ) (g : Lp ℝ 2 σ) (f : L²[Ω])
    (u : SobolevEuclidean n 2 2 Ω) (z uh v : X)
    (hz : (z : H[Ω]) = toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      2 Ω volume (by decide : (1 : ℕ) ≤ 2) u)
    (hf : f = windDerivative Ω w z - ε • sobolevLaplacianL Ω u)
    (hweak : convectionDiffusionForm Ω ε w z v = convectionDiffusionLoad Ω ε traceN f g v)
    (hdiscrete : streamlineDiffusionForm M B ε w δ uh v =
      streamlineDiffusionLoad M ε w δ traceN g f v) :
    streamlineDiffusionForm M B ε w δ (z - uh) v = 0 :=
  streamlineDiffusion_orthogonal M B ε w δ traceN g f z uh v hweak
    (streamlineCellOperator_eq_source_of_H2 M B ε w f u z hz hf) hdiscrete

end Broken

section TriangularP1

open Chapter01

local notation "V" => FlowSpace 2
local notation "H₂[" Ω "]" => SobolevEuclidean 2 2 2 Ω

private theorem norm_laplacian_le_hessian {Ω : Opens V} (u : H₂[Ω]) :
    ‖sobolevLaplacianL Ω u‖ ≤ 2 * Real.sqrt (poissonHessianSq u) := by
  rw [sobolevLaplacianL_apply]
  apply (norm_sum_le _ _).trans
  have h (i : Fin 2) : ‖weakDeriv u (MultiIndexLE.addSingle i (MultiIndexLE.single i))‖ ≤
      Real.sqrt (poissonHessianSq u) := by
    let α : MultiIndexEq (Fin 2) 2 :=
      ⟨MultiIndexLE.addSingle i (MultiIndexLE.single i), by
        rw [MultiIndexLE.sum_addSingle]
        simp [MultiIndexLE.single]⟩
    have hsq : ‖topDeriv u α‖ ^ 2 ≤ poissonHessianSq u :=
      Finset.single_le_sum (f := fun β => ‖topDeriv u β‖ ^ 2)
        (fun β _ => sq_nonneg _) (Finset.mem_univ α)
    have hD : 0 ≤ poissonHessianSq u := (sq_nonneg _).trans hsq
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hD]
    exact hsq
  calc
    _ ≤ ∑ _ : Fin 2, Real.sqrt (poissonHessianSq u) := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

set_option maxHeartbeats 850000 in
-- The affine trial space, full trace and restricted cell forms elaborate together.
private theorem lowOrderStreamlineErrorBound {Ω : Opens V} {J : Type*} [Fintype J]
    {P : PoissonElementPartition Ω 0 J} {X : Submodule ℝ H[Ω]} (B : StreamlineBrokenH2 P X)
    {D : BoundaryData Ω} (F : D.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    {W : V → V} (hW₀ : ContinuousOn W (closure (Ω : Set V)))
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set V)) (hdiv : EuclideanSpace.div W =ᵐ[μ[Ω]] 0)
    (hw : ‖closureWindLp D hW₀‖ ≤ 1) {ε h : ℝ} (hε : 0 < ε) (hh : 2 * ε < h)
    (S : Submodule ℝ X) (lift uh I : X) (u : H₂[Ω]) (f : L²[Ω])
    (htrace : poissonBoundaryTrace F (frontier (Ω : Set V)) (poissonH2ToH1 u) =
      poissonBoundaryTrace F (frontier (Ω : Set V)) lift.val)
    (hS : ∀ v ∈ S, poissonBoundaryTrace F (frontier (Ω : Set V)) (v : H[Ω]) = 0)
    (htrial : I - lift ∈ S) (hB : ∀ e, streamlineCellLaplacian B e uh = 0)
    (hf : f = ε • (-sobolevLaplacianL Ω u) +
      windDerivative Ω (closureWindLp D hW₀) (poissonH2ToH1 u))
    (huh : IsConvectionDiffusionGalerkin
      (streamlineDiffusionForm P B ε (closureWindLp D hW₀)
        (fun _ => uniformStreamlineDiffusionParameter h ε))
      (streamlineDiffusionLoad P ε (closureWindLp D hW₀)
        (fun _ => uniformStreamlineDiffusionParameter h ε) 0 0 f) S lift uh)
    {C₀ C₁ : ℝ}
    (hG : gradNorm (poissonH2ToH1 u - I.val) ≤ C₁ * h * Real.sqrt (poissonHessianSq u))
    (hL : ‖I₂[Ω] (poissonH2ToH1 u - I.val)‖ ≤ C₀ * h ^ 2 * Real.sqrt (poissonHessianSq u)) :
    streamlineDiffusionNorm P ε (closureWindLp D hW₀)
        (fun _ => uniformStreamlineDiffusionParameter h ε)
        (poissonH2ToH1 u - uh.val) ≤
      (4 * C₁ + 2 * C₀ + 2) * (h * Real.sqrt h) * Real.sqrt (poissonHessianSq u) := by
  let z := poissonH2ToH1 u
  let w := closureWindLp D hW₀
  let δ := uniformStreamlineDiffusionParameter h ε
  let d := uh - I
  have hdS : d ∈ S := by
    rw [show d = (uh - lift) - (I - lift) by dsimp [d]; abel]
    exact S.sub_mem huh.1 htrial
  have hdz := hS d hdS
  have hWk := weakConvectionDiffusionOfH2 F isClosed_frontier.measurableSet ε w u
    htrace (gN := 0) (by
      simp only [sdiff_self, Measure.restrict_empty, ae_zero, Filter.EventuallyEq,
        Filter.eventually_bot]) hf
  have hweak : convectionDiffusionForm Ω ε w z d.val = Elliptic.load Ω f d.val := by
    have he := hWk.2 d.val hdz
    change convectionDiffusionForm Ω ε w z d.val =
      convectionDiffusionLoad Ω ε (poissonBoundaryTrace F (frontier (Ω : Set V) \
        frontier (Ω : Set V))) f 0 d.val at he
    simpa only [convectionDiffusionLoad_apply, inner_zero_left, mul_zero, add_zero,
      Elliptic.load_apply_inner, fnL_eq_weakDeriv_zero] using he
  have hdisc : uniformStreamlineForm w ε δ uh.val d.val = uniformStreamlineLoad w δ f d.val := by
    have he := huh.2 d hdS
    rwa [streamlineDiffusionForm_const_of_laplacian_zero P B ε δ w uh d hB,
      streamlineDiffusionLoad_const_dirichlet P] at he
  have herror : uniformStreamlineForm w ε δ (z - uh.val) d.val =
      δ * ε * ⟪sobolevLaplacianL Ω u, windDerivative Ω w d.val⟫_ℝ := by
    have hs := congrArg (fun A : H[Ω] →L[ℝ] ℝ => A d.val)
      (map_sub (uniformStreamlineForm w ε δ) z uh.val)
    change uniformStreamlineForm w ε δ (z - uh.val) d.val =
      uniformStreamlineForm w ε δ z d.val - uniformStreamlineForm w ε δ uh.val d.val at hs
    rw [hs, hdisc, uniformStreamlineForm_apply, uniformStreamlineLoad_apply, hweak]
    have hsource := congrArg (fun r : L²[Ω] => ⟪r, windDerivative Ω w d.val⟫_ℝ) hf
    change ⟪f, windDerivative Ω w d.val⟫_ℝ =
      ⟪ε • (-sobolevLaplacianL Ω u) + windDerivative Ω w z, windDerivative Ω w d.val⟫_ℝ at hsource
    rw [hsource, inner_add_left, real_inner_smul_left, inner_neg_left]
    ring
  have hskew := convectionForm_skew F hd hW₀ hW hdiv (z - I.val) d.val hdz
  have hdiag : convectionForm Ω w d.val d.val = 0 := by
    linarith only [convectionForm_skew F hd hW₀ hW hdiv d.val d.val hdz]
  rw [streamlineDiffusionNorm_const_eq P w ε δ hε.le (le_max_left _ _)]
  exact streamlineDiffusion_hessianBound_of_approximation w ε δ
    (sobolevLaplacianL Ω u) hε hh rfl hw hskew hdiag herror hG hL (norm_laplacian_le_hessian u)

/-- The physical triangular cells with empty Neumann boundary. -/
def streamlineDirichletPartition {Ω : Opens V} (mesh : Triangulation Ω) :
    PoissonElementPartition Ω 0 mesh.elems :=
  .ofTriangulation mesh (fun _ => ∅) (fun _ => empty_subset _) (fun _ => MeasurableSet.empty)
    (by simp) (by simp [Pairwise, AEDisjoint])

set_option maxHeartbeats 1200000 in
-- The actual nodal, trace and broken Sobolev spaces require several reducible inclusions.
/-- **Theorem 6.6** of [elman2014finite] for conforming triangular $P_1$.
A common minimum angle fixes the interpolation constants before the choice of
diffusivity, wind, mesh size or solution. All exterior edges carry Dirichlet
data admitting an exact affine lift. The strong equation is in $L^2$, and the
bound allows the exact solution's Hessian to depend on diffusivity. The stated
wind class includes constant unit winds. A common stabilization weight is used
over the physical triangulation. -/
theorem theorem_6_6_triangularP1 :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ {Ω : Opens V} (mesh : Triangulation Ω) (hI : mesh.InteriorEdgesSubset)
        (edges : Finset (mesh.elems × Fin 3)),
        (∀ e ∈ edges, mesh.IsBoundaryEdge e.1 e.2) →
        poissonP1EssentialEdges mesh edges = frontier (Ω : Set V) →
        IsSobolevExtensionDomainAll 2 Ω → SobolevEuclidean.HasSmoothDensity 2 2 Ω →
        ∀ (θ : ℝ), 0 < θ → θ ≤ Real.pi / 3 →
        (∀ e, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex mesh e)) →
        let M := streamlineDirichletPartition mesh
        let X := mesh.polySpace 2 1
        let S := triangleFreeNodalSpace (conformingTriangleP1 mesh)
          (poissonP1EssentialEdges mesh edges)
        ∃ B : StreamlineBrokenH2 M X, ∀ {W : V → V}
          (hW₀ : ContinuousOn W (closure (Ω : Set V))),
          ContDiffOnClosure ℝ 1 W (Ω : Set V) → EuclideanSpace.div W =ᵐ[μ[Ω]] 0 →
          let w := closureWindLp mesh.boundaryData hW₀
          ‖w‖ ≤ 1 → ∀ {ε : ℝ}, 0 < ε → 2 * ε < mesh.meshSize →
          let δ := uniformStreamlineDiffusionParameter mesh.meshSize ε
          ∀ (f : L²[Ω]) (lift uh : X) (u : H₂[Ω]),
            poissonBoundaryTrace (mesh.traceFamily hI) (frontier (Ω : Set V)) (poissonH2ToH1 u) =
              poissonBoundaryTrace (mesh.traceFamily hI) (frontier (Ω : Set V)) lift.val →
            f = ε • (-sobolevLaplacianL Ω u) + windDerivative Ω w (poissonH2ToH1 u) →
            IsConvectionDiffusionGalerkin (streamlineDiffusionForm M B ε w (fun _ => δ))
              (streamlineDiffusionLoad M ε w (fun _ => δ) 0 0 f) S lift uh →
            streamlineDiffusionNorm M ε w (fun _ => δ) (poissonH2ToH1 u - uh.val) ≤
              (4 * (C₁ / Real.sin θ) + 2 * C₀ + 2) *
                (mesh.meshSize * Real.sqrt mesh.meshSize) * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C₀, hC₀, hL2⟩ := poissonP1Interpolation_L2_le
  obtain ⟨C₁, hC₁, hgrad⟩ := poissonP1Interpolation_gradNorm_le
  refine ⟨C₀, hC₀, C₁, hC₁, ?_⟩
  intro Ω mesh hI edges hboundary hcover hExt hd θ hθ hθ' hangle M X S
  obtain ⟨B, hB⟩ := streamlineDiffusion_lowOrderSpace mesh M (fun _ => rfl)
  refine ⟨B, ?_⟩
  intro W hW₀ hW hdiv w hw ε hε hh δ f lift uh u htrace hf huh
  let F := mesh.traceFamily hI
  let z := poissonH2ToH1 u
  obtain ⟨v, hv, hc⟩ := exists_poissonH2_continuous_representative hExt mesh.isBounded u
  let I := poissonP1Interpolant mesh v
  have htrace' :
      poissonBoundaryTrace F (poissonP1EssentialEdges mesh edges) (z - lift.val) = 0 := by
    rw [hcover, map_sub, htrace, sub_self]
  have hrep : fn (z - lift.val) =ᵐ[μ[Ω]] v - mesh.polySpaceRep 2 lift :=
    (fn_sub _ _).trans (hv.sub (mesh.fn_ae_eq_polySpaceRep 2 lift))
  have hnodal := poissonP1EssentialEdges_eq_zero_of_trace mesh hI edges hboundary (z - lift.val)
    hrep (hc.sub (mesh.continuousOn_polySpaceRep 2 lift)) htrace'
  have htrial : I - lift ∈ S := by
    intro i hi
    change globalSimplicialNodalSpaces (conformingTriangleP1 mesh) (I - lift) i = 0
    rw [map_sub, Pi.sub_apply, globalSimplicialNodalSpaces_apply,
      globalSimplicialNodalSpaces_apply]
    let j : TriangleGlobalNode mesh EuclideanSpace.referenceTriangleVertex := i
    exact (congrArg (fun t : ℝ => t - mesh.polySpaceRep 2 lift i.val)
      (poissonP1Interpolant_apply_node mesh v j)).trans (hnodal hi)
  have hm (v : X) (hv : v ∈ S) :
      poissonBoundaryTrace F (frontier (Ω : Set V)) v.val = 0 := by
    rw [← hcover]
    exact poissonP1FreeNodalSpace_le_traceKer mesh hI edges ⟨v, hv, rfl⟩
  exact lowOrderStreamlineErrorBound B F hd hW₀ hW hdiv hw hε hh S lift uh I u f htrace hm
    htrial (fun e => hB e uh) hf huh
    (hgrad mesh u v hv hc θ hθ hθ' hangle) (hL2 mesh u v hv hc)

end TriangularP1

section RectangularQ1

open Chapter01 Approximation

local notation "V" => FlowSpace 2
local notation "H₂[" Ω "]" => SobolevEuclidean 2 2 2 Ω

private theorem q1_factor (i : Fin 2) (x : ℝ) :
    (Lagrange.basis Finset.univ q1Axis i).eval x = (1 + q1Axis i * x) / 2 := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  fin_cases i
  · change (Lagrange.basis Finset.univ q1Axis 0).eval x = (1 + q1Axis 0 * x) / 2
    rw [hu, Lagrange.basis_pair_left (by decide : (0 : Fin 2) ≠ 1)]
    norm_num [Lagrange.basisDivisor, q1Axis]
    ring
  · change (Lagrange.basis Finset.univ q1Axis 1).eval x = (1 + q1Axis 1 * x) / 2
    rw [hu, Lagrange.basis_pair_right (by decide : (0 : Fin 2) ≠ 1)]
    norm_num [Lagrange.basisDivisor, q1Axis]
    ring

/-- The nodal interpolation on an axis-aligned rectangle has four monomials
in the physical coordinates. The diagonal inverse affine map preserves
degree at most one in each coordinate. -/
theorem poissonRectangle_interpolate_eq_rectangularQ1 (T : PoissonRectangle) (u : V → ℝ) :
    ∃ a b c d : ℝ, T.interpolate u = rectangularQ1 a b c d := by
  let r : Fin 2 → ℝ := ![T.width / 2, T.height / 2]
  have hr (i : Fin 2) : r i ≠ 0 := by
    fin_cases i
    · exact div_ne_zero T.width_pos.ne' (by norm_num)
    · exact div_ne_zero T.height_pos.ne' (by norm_num)
  have hcoord (x : V) (i : Fin 2) :
      T.linearPart.symm (x - T.center) i = (x i - T.center i) / r i := by
    have he := congrArg (fun v : V => v i) (T.linearPart.apply_symm_apply (x - T.center))
    change T.linearPart (T.linearPart.symm (x - T.center)) i = (x - T.center) i at he
    rw [T.linearPart_apply, PiLp.sub_apply] at he
    apply (eq_div_iff (hr i)).mpr
    exact (mul_comm _ _).trans he
  let A (j i : Fin 2) := (1 - q1Axis i * T.center j / r j) / 2
  let B (j i : Fin 2) := q1Axis i / r j / 2
  let c (i : Fin 2 → Fin 2) := T.pullback u (poissonReferenceTensorNode q1Axis i)
  refine ⟨∑ i, c i * A 0 (i 0) * A 1 (i 1), ∑ i, c i * B 0 (i 0) * A 1 (i 1),
    ∑ i, c i * A 0 (i 0) * B 1 (i 1), ∑ i, c i * B 0 (i 0) * B 1 (i 1), ?_⟩
  funext x
  simp only [PoissonRectangle.interpolate, PoissonRectangle.tensorInterpolate, Function.comp_apply,
    poissonReferenceTensor, nodalInterp_apply, TensorLagrange.shape, Fin.prod_univ_two, smul_eq_mul,
    hcoord, rectangularQ1, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change _ * c i = _
  rw [q1_factor (i 0), q1_factor (i 1)]
  dsimp only [A, B]
  simp only [div_eq_mul_inv]
  ring

/-- Open rectangular volume cells with empty Neumann boundary. The triangular
refinement of a fitted rectangular mesh is used for its trace, while the
stabilization integrates over the rectangles themselves. -/
noncomputable def streamlineRectangularDirichletPartition {Ω : Opens V} {I : Type*}
    (M : PoissonRectanglePartition Ω I) : PoissonElementPartition Ω 0 I where
  cell i := (M.cells i).cell
  cell_le := M.cell_le
  volume_cover := M.ae_union
  volume_disjoint := M.pairwise_disjoint.aedisjoint
  neumann _ := ∅
  neumann_subset_frontier _ := empty_subset _
  neumann_measurable _ := MeasurableSet.empty
  neumann_cover := by simp
  neumann_disjoint := by simp [Pairwise, AEDisjoint]

/-- Each function in the fitted conforming nodal $Q_1$ space restricts to a
bilinear polynomial in the physical coordinates of each rectangle. -/
theorem streamlineDiffusion_rectangularQ1NodalCarrier {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I) (e : I) (v : M.q1Space) :
    ∃ a b c d : ℝ, fn (v : H[Ω]) =ᵐ[μ[(M.cells e).cell]] rectangularQ1 a b c d := by
  obtain ⟨g, hg⟩ := v.property
  obtain ⟨a, b, c, d, he⟩ := poissonRectangle_interpolate_eq_rectangularQ1 (M.cells e) g
  refine ⟨a, b, c, d, ?_⟩
  change M.q1Interp g = (v : H[Ω]) at hg
  rw [← hg, ← he]
  exact M.fn_q1Interp_on_cell g e

/-- The fitted conforming rectangular Q₁ space carries compatible physical
cell $H^2$ restrictions whose broken Laplacians vanish. -/
theorem streamlineDiffusion_fittedRectangularQ1Space {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I) :
    ∃ B : StreamlineBrokenH2 (streamlineRectangularDirichletPartition M.toPoissonRectanglePartition)
        M.q1Space, ∀ e v, streamlineCellLaplacian B e v = 0 := by
  classical
  let := M.vertexFintype
  let : FiniteDimensional ℝ M.q1Space := FiniteDimensional.of_surjective
    M.q1NodalInterpolation.toLinearMap M.q1NodalInterpolation.surjective
  let P := streamlineRectangularDirichletPartition M.toPoissonRectanglePartition
  apply streamlineDiffusion_rectangularQ1Space P M.q1Space
  · intro e
    exact M.triangulation.isBounded.subset (M.cell_le e)
  · exact streamlineDiffusion_rectangularQ1NodalCarrier M

set_option maxHeartbeats 1000000 in
-- The fitted trace, affine trial space and volume-cell Sobolev forms elaborate together.
/-- **Theorem 6.6** of [elman2014finite], on fitted rectangular $Q_1$ meshes.
The mesh has axis-aligned face-to-face rectangles and the specified conforming
triangular refinement for the trace. The indicated exterior sides are all
Dirichlet, and the exact boundary datum equals the trace of a discrete lift.
A common aspect bound enters the coefficient. The same weight is applied to
every physical rectangle and the rate holds throughout $h>2\epsilon$. -/
theorem theorem_6_6_rectangularQ1 :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ {Ω : Opens V} {J : Type*} [Fintype J] [Nonempty J]
        (M : PoissonRectangleQ1Mesh Ω J) (hI : M.triangulation.InteriorEdgesSubset)
        (sides : Finset (J × Fin 4)), M.AreBoundarySides sides →
        M.essentialSides sides = frontier (Ω : Set V) →
        IsSobolevExtensionDomainAll 2 Ω →
        ∀ β : ℝ, 0 ≤ β → (∀ j, (M.cells j).aspect ≤ β) →
        let P := streamlineRectangularDirichletPartition M.toPoissonRectanglePartition
        let X := M.q1Space
        let F := M.triangulation.traceFamily hI
        let S := (M.q1TestSpace F sides).comap X.subtype
        ∃ B : StreamlineBrokenH2 P X, ∀ {W : V → V}
          (hW₀ : ContinuousOn W (closure (Ω : Set V))),
          ContDiffOnClosure ℝ 1 W (Ω : Set V) → EuclideanSpace.div W =ᵐ[μ[Ω]] 0 →
          let w := closureWindLp M.triangulation.boundaryData hW₀
          ‖w‖ ≤ 1 → ∀ {ε : ℝ}, 0 < ε → 2 * ε < M.meshSize →
          let δ := uniformStreamlineDiffusionParameter M.meshSize ε
          ∀ (f : L²[Ω]) (lift uh : X) (u : H₂[Ω]),
            poissonBoundaryTrace F (frontier (Ω : Set V)) (poissonH2ToH1 u) =
              poissonBoundaryTrace F (frontier (Ω : Set V)) lift.val →
            f = ε • (-sobolevLaplacianL Ω u) + windDerivative Ω w (poissonH2ToH1 u) →
            IsConvectionDiffusionGalerkin (streamlineDiffusionForm P B ε w (fun _ => δ))
              (streamlineDiffusionLoad P ε w (fun _ => δ) 0 0 f) S lift uh →
            streamlineDiffusionNorm P ε w (fun _ => δ) (poissonH2ToH1 u - uh.val) ≤
              (4 * (C₁ * β) + 2 * C₀ + 2) *
                (M.meshSize * Real.sqrt M.meshSize) * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C₀, hC₀, hL2⟩ := poissonQ1Interpolation_L2_le
  obtain ⟨C₁, hC₁, hgrad⟩ := poissonQ1Interpolation_gradNorm_le
  refine ⟨C₀, hC₀, C₁, hC₁, ?_⟩
  intro Ω J _ _ M hI sides hside hcover hExt β hβ haspect P X F S
  obtain ⟨B, hB⟩ := streamlineDiffusion_fittedRectangularQ1Space M
  refine ⟨B, ?_⟩
  intro W hW₀ hW hdiv w hw ε hε hh δ f lift uh u htrace hf huh
  let Γ := M.essentialSides sides
  let z := poissonH2ToH1 u
  obtain ⟨v, hv, hc⟩ := exists_poissonH2_continuous_representative hExt
    M.triangulation.isBounded u
  let I : X := ⟨M.q1Interp v, M.q1Interp_mem v⟩
  obtain ⟨g, hg⟩ := lift.property
  change M.q1Interp g = lift.val at hg
  have htrace' : poissonBoundaryTrace F Γ z = poissonBoundaryTrace F Γ lift.val := by
    rw [show Γ = frontier (Ω : Set V) from hcover]
    exact htrace
  have hdata : (poissonBoundaryTrace F Γ z : V → ℝ) =ᵐ[
      M.triangulation.boundaryData.σ.restrict Γ] M.glued g := by
    rw [htrace', ← hg]
    exact (poissonBoundaryTrace_ae_eq F Γ _).trans (ae_restrict_of_ae
      (F.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ (M.fn_q1Interp g) (M.continuousOn_glued g)))
  have hcg : ContinuousOn (M.glued g) Γ := by
    apply (M.continuousOn_glued g).mono
    rw [show Γ = frontier (Ω : Set V) from hcover]
    exact frontier_subset_closure
  have hagree' := M.agreeOnSideVertices_of_trace hI sides hside z hv hc hcg hdata
  have hagree : M.AgreeOnSideVertices sides v g := by
    intro e he
    obtain ⟨h₁, h₂⟩ := hagree' e he
    rw [M.glued_vertex] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have htrial : I - lift ∈ S := by
    have ht := M.q1Interp_mem_trial F sides hagree
    change M.q1Interp v - M.q1Interp g ∈ M.q1TestSpace F sides at ht
    change M.q1Interp v - lift.val ∈ M.q1TestSpace F sides
    rwa [hg] at ht
  have ht (q : X) (hq : q ∈ S) : poissonBoundaryTrace F (frontier (Ω : Set V)) q.val = 0 := by
    rw [← hcover]
    exact (show q.val ∈ M.q1Space ⊓ (poissonBoundaryTrace F Γ).ker from hq).2
  have hsize : 0 ≤ M.meshSize := by linarith
  have hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω :=
    (hExt.isSobolevExtensionDomain 2).hasSmoothDensity ENNReal.ofNat_ne_top
  exact lowOrderStreamlineErrorBound B F hd hW₀ hW hdiv hw hε hh S lift uh I u f htrace ht
    htrial (fun e => hB e uh) hf huh
    (hgrad M.toPoissonRectanglePartition u v hv hc I.val (M.fn_q1Interp_on_cell v)
      β M.meshSize hβ hsize haspect M.size_le_meshSize)
    (hL2 M.toPoissonRectanglePartition u v hv hc I.val (M.fn_q1Interp_on_cell v)
      M.meshSize M.size_le_meshSize)

end RectangularQ1

section DirectionalError

local notation "V" => FlowSpace 2

/-- Rotate a planar wind by a right angle to obtain the crosswind direction. -/
def crosswindDirection (a : V) : V := WithLp.toLp 2 ![-a 1, a 0]

/-- Rotation preserves the wind speed. -/
theorem crosswindDirection_norm (a : V) : ‖crosswindDirection a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, crosswindDirection,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The rotated wind is orthogonal to the original wind. -/
theorem crosswindDirection_inner (a : V) : ⟪crosswindDirection a, a⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    crosswindDirection, Matrix.cons_val_zero, Matrix.cons_val_one, conj_trivial]
  ring

/-- A spatially constant transport direction as an essentially bounded field. -/
noncomputable def constantTransportWind (Ω : Opens V) (a : V) : Lp V ⊤ μ[Ω] :=
  (memLp_top_const a).toLp (fun _ => a)

/-- The constant direction represents the same wind as the closure-continuous
field in the finite-element theorems. -/
theorem constantTransportWind_eq_closureWindLp {Ω : Opens V} (D : BoundaryData Ω) (a : V) :
    constantTransportWind Ω a =
      closureWindLp D (W := fun _ => a) continuousOn_const := by
  apply Lp.ext
  exact (MemLp.coeFn_toLp (memLp_top_const a)).trans (coeFn_closureWindLp D continuousOn_const).symm

private theorem norm_constantTransportWind_le (Ω : Opens V) [IsFiniteMeasure μ[Ω]] (a : V)
    (ha : ‖a‖ ≤ 1) : ‖constantTransportWind Ω a‖ ≤ 1 := by
  have h : ∀ᵐ x ∂μ[Ω], ‖constantTransportWind Ω a x‖ ≤ 1 :=
    (MemLp.coeFn_toLp (memLp_top_const a)).mono (fun x hx => by
      change constantTransportWind Ω a x = a at hx
      rw [hx]
      exact ha)
  simpa using Lp.norm_le_of_ae_bound zero_le_one h

private theorem twice_unitPeclet {h ε : ℝ} (hε : 0 < ε) :
    2 * meshPecletNumber 1 h ε = h / ε := by
  simp only [meshPecletNumber, AdvectionDiffusion.localPeclet, abs_one, one_mul]
  field_simp [hε.ne']

/-- **Remark 6.8** of [elman2014finite]. In the unit-wind convention
$P_h=h/(2\epsilon)$, the estimates of Theorems 6.4 and 6.6 give the three
directional scalings, with the exact coefficient in each inequality.
The Hessian factor is allowed to depend on the diffusivity. -/
theorem remark_6_8 {Ω : Opens V} [IsFiniteMeasure μ[Ω]] (a : V) (ha : ‖a‖ = 1)
    {ε h Cg Csd D₂ : ℝ} (hε : 0 < ε) (hh : 2 * ε < h)
    (hCg : 0 ≤ Cg) (hD₂ : 0 ≤ D₂) (eg esd : H[Ω])
    (hGal : gradNorm eg ≤ Cg * (1 + h / ε) * h * D₂)
    (hSD : uniformStreamlineNorm (constantTransportWind Ω a) ε
      (uniformStreamlineDiffusionParameter h ε) esd ≤ Csd * (h * Real.sqrt h) * D₂) :
    gradNorm eg ≤ (3 * Cg) * meshPecletNumber 1 h ε * h * D₂ ∧
    ‖windDerivative Ω (constantTransportWind Ω a) esd‖ ≤ (2 * Csd) * h * D₂ ∧
    ‖windDerivative Ω (constantTransportWind Ω (crosswindDirection a)) esd‖ ≤
      Csd * Real.sqrt (2 * meshPecletNumber 1 h ε) * h * D₂ := by
  have hh₀ : 0 < h := by linarith
  have hPe := twice_unitPeclet (h := h) hε
  have hPe₁ : 1 ≤ meshPecletNumber 1 h ε := by
    have hh' : 2 ≤ h / ε := (le_div_iff₀ hε).mpr hh.le
    linarith only [hPe, hh']
  refine ⟨hGal.trans ?_, streamlineDiffusion_streamlineRate _ _ _ hε hh rfl
    (norm_constantTransportWind_le Ω a ha.le) esd hSD, ?_⟩
  · have hm : 1 + h / ε ≤ 3 * meshPecletNumber 1 h ε := by linarith only [hPe, hPe₁]
    calc
      _ ≤ Cg * (3 * meshPecletNumber 1 h ε) * h * D₂ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm hCg) hh₀.le) hD₂
      _ = _ := by ring
  · let w := constantTransportWind Ω a
    let c := constantTransportWind Ω (crosswindDirection a)
    let δ := uniformStreamlineDiffusionParameter h ε
    let N := uniformStreamlineNorm w ε δ esd
    have hc : ‖c‖ ≤ 1 :=
      norm_constantTransportWind_le Ω (crosswindDirection a)
        (by rw [crosswindDirection_norm, ha])
    have hdir : ‖windDerivative Ω c esd‖ ≤ gradNorm esd := norm_windDerivative_le c hc esd
    have hd : Real.sqrt ε * gradNorm esd ≤ N :=
      mul_le_of_mul_sq_le hε.le (gradNorm_nonneg _) (norm_nonneg _)
        (by rw [show N ^ 2 = ε * gradNorm esd ^ 2 + δ * ‖windDerivative Ω w esd‖ ^ 2 from
                  uniformStreamlineNorm_sq w ε δ hε.le (le_max_left _ _) esd]
            exact le_add_of_nonneg_right (mul_nonneg (le_max_left _ _) (sq_nonneg _)))
    have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    change ‖windDerivative Ω c esd‖ ≤ _
    calc
      _ ≤ (Csd * (h * Real.sqrt h) * D₂) / Real.sqrt ε := by
        apply (le_div_iff₀ hs).mpr
        rw [mul_comm _ (Real.sqrt ε)]
        exact ((mul_le_mul_of_nonneg_left hdir hs.le).trans hd).trans hSD
      _ = _ := by rw [hPe, Real.sqrt_div hh₀.le]; ring

end DirectionalError

end ElmanSilvesterWathen.Chapter06
