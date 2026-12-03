/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Numlib.Analysis.Analytic.FiniteCurveWitness

/-!
# Curve selection on prepared analytic quadratic curves

The order of a one-variable analytic discriminant gives four local
analytic parametrizations, using a square in the first coordinate.
-/

open Filter Metric Set Topology

namespace RealAnalyticGeometry

/-- A finite family of analytic parameter germs gives a selected arc if
arbitrarily small parameter neighborhoods cover the semianalytic germ. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_finite_local_parameter_cover
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Finite ι]
    {S : Set E} (hS : IsSemianalytic S) {x : E} (hcl : x ∈ closure S) (hmiss : x ∉ S)
    {γ : ι → ℝ → E} (hγ : ∀ i, AnalyticAt ℝ (γ i) 0) (hγ₀ : ∀ i, γ i 0 = x)
    (hcover : ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝[S] x, ∃ i t, |t| < ε ∧ γ i t = y) :
    HasAnalyticArcWithinAt S x := by
  classical
  by_cases hc : ∃ i, (0 : ℝ) ∈ closure (γ i ⁻¹' S)
  · obtain ⟨i, hi⟩ := hc
    rw [← hγ₀ i]
    exact hS.hasAnalyticArcWithinAt_of_closure_preimage (hγ i) hi (hγ₀ i ▸ hmiss)
  push Not at hc
  have hout (i : ι) : ∀ᶠ t in 𝓝 (0 : ℝ), γ i t ∉ S := by
    have hn : ∀ᶠ t in 𝓝 (0 : ℝ), t ∉ closure (γ i ⁻¹' S) :=
      isClosed_closure.isOpen_compl.mem_nhds (hc i)
    exact hn.mono fun _ ht hmem ↦ ht (subset_closure hmem)
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, γ i t ∉ S := eventually_all.mpr hout
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hall
  have : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hmem : ∀ᶠ y in 𝓝[S] x, y ∈ S := self_mem_nhdsWithin
  obtain ⟨y, ⟨i, t, ht, he⟩, hy⟩ := ((hcover ε hε).and hmem).exists
  have ht' : t ∈ ball (0 : ℝ) ε := by rwa [mem_ball_zero_iff, Real.norm_eq_abs]
  exact (hball ht' i (he.symm ▸ hy)).elim

private theorem analyticAt_abs_of_ne_zero {f : ℝ → ℝ} {a : ℝ}
    (hf : AnalyticAt ℝ f a) (hfa : f a ≠ 0) : AnalyticAt ℝ (fun t ↦ |f t|) a := by
  rcases lt_or_gt_of_ne hfa with hn | hp
  · refine hf.fun_neg.congr ?_
    have hn' : ∀ᶠ t in 𝓝 a, f t < 0 := hf.continuousAt.eventually_mem (Iio_mem_nhds hn)
    exact hn'.mono fun _ ht ↦ (abs_of_neg ht).symm
  · refine hf.congr ?_
    have hp' : ∀ᶠ t in 𝓝 a, 0 < f t := hf.continuousAt.eventually_mem (Ioi_mem_nhds hp)
    exact hp'.mono fun _ ht ↦ (abs_of_pos ht).symm

private theorem analyticAt_sqrt_of_pos {a : ℝ} (ha : 0 < a) : AnalyticAt ℝ Real.sqrt a := by
  have h : AnalyticAt ℝ (fun t ↦ Real.log t * (1 / 2 : ℝ)) a :=
    (analyticAt_log ha).mul analyticAt_const
  refine h.rexp'.congr ?_
  have hpos : ∀ᶠ t in 𝓝 a, 0 < t := Ioi_mem_nhds ha
  exact hpos.mono fun t ht ↦ by rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]

private def curveSign (b : Bool) : ℝ := if b then 1 else -1

private theorem exists_curveSign_mul_abs (x : ℝ) : ∃ b, curveSign b * |x| = x := by
  by_cases hx : 0 ≤ x
  · exact ⟨true, by simp [curveSign, abs_of_nonneg hx]⟩
  · exact ⟨false, by simp [curveSign, abs_of_neg (lt_of_not_ge hx)]⟩

/-- Curve selection for an arbitrary punctured semianalytic germ carried
by `(y - c(x))² = g(x)` with analytic center and discriminant. This
includes repeated tangents and discriminants of arbitrary vanishing order. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_square_analytic_curve
    {S : Set (ℝ × ℝ)} (hS : IsSemianalytic S) (hcl : (0, 0) ∈ closure S)
    (hmiss : (0, 0) ∉ S) {c g : ℝ → ℝ} (hc : AnalyticAt ℝ c 0) (hg : AnalyticAt ℝ g 0)
    (hc₀ : c 0 = 0) (hg₀ : g 0 = 0)
    (hcurve : ∀ᶠ z in 𝓝[S] ((0, 0) : ℝ × ℝ), (z.2 - c z.1) ^ 2 = g z.1) :
    HasAnalyticArcWithinAt S (0, 0) := by
  have hfst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝[S] (0, 0)) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  by_cases ho : analyticOrderAt g 0 = ⊤
  · let γ (_ : Unit) (t : ℝ) := (t, c t)
    refine hS.hasAnalyticArcWithinAt_of_finite_local_parameter_cover hcl hmiss
      (γ := γ) (fun _ ↦ analyticAt_id.prod hc) (fun _ ↦ Prod.ext rfl hc₀) ?_
    intro ε hε
    have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |t| < ε :=
      (show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ ball 0 ε from ball_mem_nhds _ hε).mono
        (fun _ ht ↦ by rwa [mem_ball_zero_iff, Real.norm_eq_abs] at ht)
    filter_upwards [hcurve, hfst.eventually (analyticOrderAt_eq_top.mp ho), hfst.eventually hsmall]
      with z hz hz₀ hεz
    have hy := sub_eq_zero.mp (sq_eq_zero_iff.mp (hz.trans hz₀))
    exact ⟨(), z.1, hεz, Prod.ext rfl hy.symm⟩
  let m := analyticOrderNatAt g 0
  obtain ⟨u, hu, hu₀, hfac⟩ :=
    (hg.analyticOrderNatAt_eq_iff ho).mp (rfl : analyticOrderNatAt g 0 = m)
  have hfac' : ∀ᶠ t in 𝓝 0, g t = t ^ m * u t := by
    simpa only [sub_zero, smul_eq_mul] using hfac
  have hm : m ≠ 0 := by
    intro hm₀
    have h0 := hfac'.self_of_nhds
    rw [hm₀, pow_zero, one_mul, hg₀] at h0
    exact hu₀ h0.symm
  let X (b : Bool) (t : ℝ) := curveSign b * t ^ 2
  let γ (b : Bool × Bool) (t : ℝ) :=
    (X b.1 t, c (X b.1 t) + curveSign b.2 * (t ^ m * Real.sqrt |u (X b.1 t)|))
  have hX (b : Bool) : AnalyticAt ℝ (X b) 0 := analyticAt_const.mul (analyticAt_id.pow 2)
  have hX₀ (b : Bool) : X b 0 = 0 := by simp [X]
  have hroot : AnalyticAt ℝ (fun x ↦ Real.sqrt |u x|) 0 :=
    (analyticAt_sqrt_of_pos (abs_pos.mpr hu₀)).fun_comp_of_eq (analyticAt_abs_of_ne_zero hu hu₀) rfl
  have hγ (b : Bool × Bool) : AnalyticAt ℝ (γ b) 0 := by
    have hc' := hc.fun_comp_of_eq (hX b.1) (hX₀ b.1)
    have hr := hroot.fun_comp_of_eq (hX b.1) (hX₀ b.1)
    exact (hX b.1).prod (hc'.add (analyticAt_const.mul ((analyticAt_id.pow m).mul hr)))
  refine hS.hasAnalyticArcWithinAt_of_finite_local_parameter_cover hcl hmiss hγ ?_ ?_
  · intro b
    simp [γ, hX₀, hc₀, zero_pow hm]
  · intro ε hε
    have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |t| < ε ^ 2 :=
      (show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ ball 0 (ε ^ 2) from ball_mem_nhds _ (sq_pos_of_pos hε)).mono
        (fun _ ht ↦ by rwa [mem_ball_zero_iff, Real.norm_eq_abs] at ht)
    filter_upwards [hcurve, hfst.eventually hfac', hfst.eventually hsmall] with z hz hu' hsmall'
    let t := Real.sqrt |z.1|
    have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
    have ht₂ : t ^ 2 = |z.1| := Real.sq_sqrt (abs_nonneg _)
    have htε : |t| < ε := by
      rw [abs_of_nonneg ht₀]
      exact (sq_lt_sq₀ ht₀ hε.le).mp (ht₂.trans_lt hsmall')
    obtain ⟨b₁, hb₁⟩ := exists_curveSign_mul_abs z.1
    obtain ⟨b₂, hb₂⟩ := exists_curveSign_mul_abs (z.2 - c z.1)
    have hx' : X b₁ t = z.1 := by
      change curveSign b₁ * t ^ 2 = z.1
      rw [ht₂, hb₁]
    have hy' : t ^ m * Real.sqrt |u z.1| = |z.2 - c z.1| := by
      apply (sq_eq_sq₀ (mul_nonneg (pow_nonneg ht₀ _) (Real.sqrt_nonneg _)) (abs_nonneg _)).mp
      calc
        (t ^ m * Real.sqrt |u z.1|) ^ 2 = |z.1| ^ m * |u z.1| := by
          rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, ht₂, Real.sq_sqrt (abs_nonneg _)]
        _ = |(z.2 - c z.1) ^ 2| := by rw [hz, hu', abs_mul, abs_pow]
        _ = |z.2 - c z.1| ^ 2 := abs_pow _ _
    exact ⟨(b₁, b₂), t, htε, Prod.ext hx' (by
      change c (X b₁ t) + curveSign b₂ * (t ^ m * Real.sqrt |u (X b₁ t)|) = z.2
      rw [hx', hy', hb₂]
      abel)⟩

/-- Curve selection for a semianalytic germ in a prepared monic quadratic
with analytic coefficients and a double zero at the base point. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_monic_quadratic_analytic_curve
    {S : Set (ℝ × ℝ)} (hS : IsSemianalytic S) (hcl : (0, 0) ∈ closure S)
    (hmiss : (0, 0) ∉ S) {a b : ℝ → ℝ} (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0)
    (ha₀ : a 0 = 0) (hb₀ : b 0 = 0)
    (hcurve : ∀ᶠ z in 𝓝[S] ((0, 0) : ℝ × ℝ), z.2 ^ 2 + a z.1 * z.2 + b z.1 = 0) :
    HasAnalyticArcWithinAt S (0, 0) := by
  let c (x : ℝ) := -(a x / 2)
  let g (x : ℝ) := (a x / 2) ^ 2 - b x
  have hhalf : AnalyticAt ℝ (fun x ↦ a x / 2) 0 :=
    ha.div analyticAt_const (by norm_num : (2 : ℝ) ≠ 0)
  have hc : AnalyticAt ℝ c 0 := hhalf.fun_neg
  have hg : AnalyticAt ℝ g 0 := (hhalf.pow 2).fun_sub hb
  refine hS.hasAnalyticArcWithinAt_of_square_analytic_curve hcl hmiss hc hg
    (by simp [c, ha₀]) (by simp [g, ha₀, hb₀]) ?_
  exact hcurve.mono fun z hz ↦ by
    dsimp [c, g]
    nlinarith only [hz]

end RealAnalyticGeometry
