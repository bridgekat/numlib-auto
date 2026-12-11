/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Upstreaming candidate: general material with no numerical-analysis-specific content, written
to Mathlib conventions with a view to contributing it to Mathlib.
Natural home: `Mathlib.MeasureTheory.Constructions.HaarToSphere` (the normalized measure and the
slab bound), `Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup` (the Gamma ratio bound).
Keep it free of dependencies on the rest of `Numlib` other than other upstreaming candidates.
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The uniform distribution on the unit sphere

Let $E$ be a finite-dimensional real inner product space of dimension $n$, with unit sphere
$S = \{b \in E \mid \|b\| = 1\}$ and open unit ball $B$. Mathlib's
`MeasureTheory.Measure.toSphere` transports the volume of $E$ to the measure $\sigma$ on $S$ with
$\sigma(A) = n \operatorname{vol}(\{r a \mid 0 < r < 1,\ a \in A\})$. This file normalizes it to
the probability measure `MeasureTheory.Measure.uniformSphere E`, so that the probability of a
measurable $A \subseteq S$ is the volume of the open cone over $A$ in $B$ divided by
$\operatorname{vol}(B)$. This is the law of the random starting vector of randomized Krylov
methods ([kuczynski1992estimating], [royer2020newton], Lemma 9).

The main result bounds the probability of a thin slab around a hyperplane: for a unit vector $u$,
$n \ge 2$ and $0 \le s < 1$,
$$\mathbb{P}\big(|\langle u, b\rangle| \le s\big) \le \sqrt{\frac{2(n-1)}{\pi}}\,
\frac{s}{\sqrt{1 - s^2}}.$$
In particular every hyperplane through the origin has probability zero.

## Main definitions

* `MeasureTheory.Measure.uniformSphere`: the uniform probability measure on the unit sphere.

## Main results

* `MeasureTheory.Measure.isProbabilityMeasure_uniformSphere`: if $E \ne 0$, the measure
  `uniformSphere E` is a probability measure;
  `MeasureTheory.Measure.isZeroOrProbabilityMeasure_uniformSphere` covers every $E$.
* `MeasureTheory.Measure.uniformSphere_apply`: the measure of a measurable set $A \subseteq S$ is
  $\operatorname{vol}((0, 1) \cdot A) / \operatorname{vol}(B)$.
* `MeasureTheory.Measure.uniformSphere_abs_inner_le`: the slab bound above;
  `MeasureTheory.Measure.uniformSphere_abs_inner_le_gamma` is the same bound with the constant
  $2\Gamma(\frac n2)/(\sqrt\pi\,\Gamma(\frac{n-1}2)) \le \sqrt{2(n-1)/\pi}$.
* `MeasureTheory.Measure.uniformSphere_inner_sq_le`: $\mathbb{P}(\langle u, b\rangle^2 \le \nu) \le
  2\Gamma(\frac n2)/(\sqrt\pi\,\Gamma(\frac{n-1}2)) \cdot \sqrt{\nu/(1 - \nu)}$ for
  $0 \le \nu < 1$.
* `MeasureTheory.Measure.uniformSphere_inner_eq_zero`: a hyperplane $u^\perp$, $u \ne 0$, has
  measure zero.
* `Real.Gamma_add_half_le_sqrt_mul_Gamma`: $\Gamma(x + \frac12) \le \sqrt{x}\,\Gamma(x)$ for
  $x > 0$.

## Proof outline

The probability of the slab is $\operatorname{vol}(C)/\operatorname{vol}(B)$, where the cone $C$
over the slab lies in $\{x \in B \mid |\langle u, x\rangle| \le s\|x\|\}$. Write $x = t + y$ with
$t \in \mathbb{R} u$ and $y \perp u$. Then $\|x\|^2 = \|t\|^2 + \|y\|^2$, and
$|\langle u, x\rangle| = \|t\| \le s\|x\|$ gives $\|t\| \le c\|y\|$ with
$c = s/\sqrt{1 - s^2}$; also $\|y\| < 1$. The orthogonal decomposition $E \cong \mathbb{R} u \times
u^\perp$ preserves volume, so by Tonelli
$$\operatorname{vol}(C) \le \int_{\|y\| < 1} 2c\|y\|\,dy = 2c\,\frac{n-1}{n}
\operatorname{vol}(B_{u^\perp}),$$
the last integral by polar coordinates. With the volume
$\pi^{k/2}/\Gamma(k/2 + 1)$ of the $k$-dimensional unit ball the ratio becomes
$c \cdot 2\Gamma(\frac{n}{2})/(\sqrt\pi\,\Gamma(\frac{n-1}{2}))$, and
$\Gamma(x + \frac12) \le \sqrt x\,\Gamma(x)$ at $x = \frac{n-1}{2}$ (log-convexity of $\Gamma$)
bounds it by $c\sqrt{2(n-1)/\pi}$.

## Implementation notes

* `uniformSphere E` is a measure on the subtype `Metric.sphere (0 : E) 1`. A set of unit vectors
  is written `{b : Metric.sphere (0 : E) 1 | P (b : E)}`. Since measures are outer measures,
  bounds such as `MeasureTheory.Measure.uniformSphere_le_of_forall_abs_inner_le` apply to every
  set, measurable or not.
* The definition uses the `volume` of $E$. Every additive Haar measure is a multiple of it, so the
  normalized measure does not depend on this choice.
* For $E = 0$ the sphere is empty and `uniformSphere E` is the zero measure.
-/

open MeasureTheory Metric Set Real Module
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### A bound on the ratio $\Gamma(x + \frac12) / \Gamma(x)$ -/

/-- For $x > 0$, $\Gamma(x + \frac12) \le \sqrt{x}\,\Gamma(x)$. This follows from the
log-convexity of $\Gamma$ between $x$ and $x + 1$. -/
theorem Real.Gamma_add_half_le_sqrt_mul_Gamma {x : ℝ} (hx : 0 < x) :
    Gamma (x + 1 / 2) ≤ √x * Gamma x := by
  have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx (by linarith : 0 < x + 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hG : 0 ≤ Gamma x := (Gamma_pos_of_pos hx).le
  rw [Gamma_add_one hx.ne', mul_rpow hx.le hG, ← mul_assoc, mul_comm (Gamma x ^ _),
    mul_assoc, ← rpow_add' hG (by norm_num), ← sqrt_eq_rpow] at h
  convert h using 2 <;> norm_num
  ring

/-- The constant of the slab bound in closed form: for $m \ge 1$,
$$\frac{2m}{m+1} \cdot \frac{\pi^{m/2}/\Gamma(\frac m2 + 1)}
{\pi^{(m+1)/2}/\Gamma(\frac{m+1}{2} + 1)} = \frac{2\,\Gamma(\frac m2 + \frac12)}
{\sqrt\pi\,\Gamma(\frac m2)}.$$ -/
private theorem two_mul_div_mul_volume_ratio_eq {m : ℕ} (hm : 1 ≤ m) :
    2 * m / (m + 1) * (√π ^ m / Gamma (m / 2 + 1)) /
      (√π ^ (m + 1) / Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1)) =
      2 * Gamma (m / 2 + 1 / 2) / (√π * Gamma (m / 2)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : (0 : ℝ) < m / 2 := by positivity
  have hG := Gamma_pos_of_pos hx
  have hπ : 0 < √π := sqrt_pos.2 pi_pos
  have key : ((m + 1 : ℕ) : ℝ) / 2 + 1 = (m / 2 + 1 / 2) + 1 := by push_cast; ring
  have hG' := Gamma_pos_of_pos (by positivity : (0 : ℝ) < m / 2 + 1 / 2)
  rw [key, Gamma_add_one hx.ne', Gamma_add_one (by positivity)]
  field_simp
  ring

/-- The constant of the slab bound: for $m \ge 1$,
$$\frac{2m}{m+1} \cdot \frac{\pi^{m/2}/\Gamma(\frac m2 + 1)}
{\pi^{(m+1)/2}/\Gamma(\frac{m+1}{2} + 1)} \le \sqrt{\frac{2m}{\pi}}.$$ -/
private theorem two_mul_div_mul_volume_ratio_le {m : ℕ} (hm : 1 ≤ m) :
    2 * m / (m + 1) * (√π ^ m / Gamma (m / 2 + 1)) /
      (√π ^ (m + 1) / Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1)) ≤ √(2 * m / π) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : (0 : ℝ) < m / 2 := by positivity
  have hG := Gamma_pos_of_pos hx
  have hπ : 0 < √π := sqrt_pos.2 pi_pos
  rw [two_mul_div_mul_volume_ratio_eq hm, div_le_iff₀ (by positivity)]
  have h2 : √(2 * m / π) * (√π * Gamma (m / 2)) = 2 * (√(m / 2) * Gamma (m / 2)) := by
    rw [← mul_assoc, ← sqrt_mul (by positivity), show 2 * m / π * π = 2 ^ 2 * (m / 2) by
      field_simp, sqrt_mul (by positivity), sqrt_sq (by norm_num)]
    ring
  rw [h2]
  gcongr
  exact Gamma_add_half_le_sqrt_mul_Gamma hx

/-! ### Integral of the norm over the unit ball -/

/-- $\int_0^\infty y^{m-1} \cdot \mathbf 1_{y < 1}\, a y \, dy = a/(m+1)$ for $m \ge 1$. -/
private theorem integral_Ioi_pow_mul_indicator_Iio_one (m : ℕ) (hm : 1 ≤ m) (a : ℝ) :
    ∫ y in Ioi (0 : ℝ), y ^ (m - 1) • (Iio 1).indicator (fun r => a * r) y = a / (m + 1) := by
  have h1 : (fun y : ℝ => y ^ (m - 1) • (Iio 1).indicator (fun r => a * r) y) =
      (Iio 1).indicator (fun y => a * y ^ m) := by
    funext y
    by_cases hy : y < 1
    · simp only [indicator_of_mem (show y ∈ Iio 1 from hy), smul_eq_mul]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      simp only [Nat.add_sub_cancel_left]
      ring
    · simp [indicator_of_notMem (show y ∉ Iio 1 from hy)]
  rw [h1, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    integral_pow]
  simp
  ring

/-- Let $\mu$ be an additive Haar measure on a nontrivial finite-dimensional real normed space $F$
of dimension $m$, with open unit ball $B$, and let $a \ge 0$. Then
$$\int_B a\|y\|\,d\mu(y) = m\,\mu(B)\,\frac{a}{m+1}.$$ -/
theorem MeasureTheory.lintegral_indicator_ball_mul_norm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [Nontrivial F]
    (μ : Measure F) [μ.IsAddHaarMeasure] {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ y, (ball (0 : F) 1).indicator (fun y => ENNReal.ofReal (a * ‖y‖)) y ∂μ =
      ENNReal.ofReal (finrank ℝ F * μ.real (ball 0 1) * (a / (finrank ℝ F + 1))) := by
  have h1 : (ball (0 : F) 1).indicator (fun y => ENNReal.ofReal (a * ‖y‖)) =
      fun y => ENNReal.ofReal ((Iio 1).indicator (fun r => a * r) ‖y‖) := by
    funext y
    by_cases hy : ‖y‖ < 1
    · simp [indicator_of_mem (show y ∈ ball (0 : F) 1 by simpa using hy),
        indicator_of_mem (show ‖y‖ ∈ Iio 1 from hy)]
    · simp [indicator_of_notMem (show y ∉ ball (0 : F) 1 by simpa using hy),
        indicator_of_notMem (show ‖y‖ ∉ Iio 1 from hy)]
  have h2 : (fun y : F => (Iio 1).indicator (fun r => a * r) ‖y‖) =
      (ball (0 : F) 1).indicator (fun y => a * ‖y‖) := by
    funext y
    by_cases hy : ‖y‖ < 1
    · simp [indicator_of_mem (show y ∈ ball (0 : F) 1 by simpa using hy),
        indicator_of_mem (show ‖y‖ ∈ Iio 1 from hy)]
    · simp [indicator_of_notMem (show y ∉ ball (0 : F) 1 by simpa using hy),
        indicator_of_notMem (show ‖y‖ ∉ Iio 1 from hy)]
  have hint : Integrable (fun y : F => (Iio 1).indicator (fun r => a * r) ‖y‖) μ := by
    rw [h2, integrable_indicator_iff measurableSet_ball]
    exact ((continuous_const.mul continuous_norm).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint, integral_fun_norm_addHaar,
    integral_Ioi_pow_mul_indicator_Iio_one _ finrank_pos]
  · simp only [nsmul_eq_mul, smul_eq_mul, mul_assoc]
  · refine .of_forall fun y => ?_
    simp only [Pi.zero_apply]
    exact indicator_apply_nonneg fun _ => mul_nonneg ha (norm_nonneg _)

/-- The volume of the open unit ball of a nontrivial finite-dimensional real inner product space
$F$ of dimension $m$ is $\pi^{m/2}/\Gamma(\frac m2 + 1)$. -/
theorem InnerProductSpace.volume_real_ball_zero_one (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [Nontrivial F] :
    volume.real (ball (0 : F) 1) = √π ^ finrank ℝ F / Gamma (finrank ℝ F / 2 + 1) := by
  rw [measureReal_def, InnerProductSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (div_nonneg (by positivity) (Gamma_pos_of_pos (by positivity)).le)]

/-! ### The cone over a slab -/

/-- From $a \le s\sqrt{a^2 + q^2}$ with $a, q \ge 0$ and $0 \le s < 1$ follows
$a \le \frac{s}{\sqrt{1 - s^2}}\, q$. -/
private theorem le_div_sqrt_one_sub_sq_mul {a q s : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hs0 : 0 ≤ s)
    (hs1 : s < 1) (h : a ≤ s * √(a ^ 2 + q ^ 2)) : a ≤ s / √(1 - s ^ 2) * q := by
  have h1s : 0 < 1 - s ^ 2 := by nlinarith
  have hsq : 0 < √(1 - s ^ 2) := sqrt_pos.2 h1s
  have h2 : a ^ 2 ≤ s ^ 2 * (a ^ 2 + q ^ 2) := by
    have := pow_le_pow_left₀ ha h 2
    rwa [mul_pow, sq_sqrt (by positivity)] at this
  have h3 : (a * √(1 - s ^ 2)) ^ 2 ≤ (s * q) ^ 2 := by
    rw [mul_pow, mul_pow, sq_sqrt h1s.le]; nlinarith
  have h4 : a * √(1 - s ^ 2) ≤ s * q :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h3
  rw [div_mul_eq_mul_div, le_div_iff₀ hsq]
  exact h4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a unit vector $u$, the orthogonal projection of $x$ onto the line $\mathbb{R} u$ has norm
$|\langle u, x\rangle|$. -/
theorem Submodule.norm_orthogonalProjectionOnto_span_singleton {u : E} (hu : ‖u‖ = 1) (x : E) :
    ‖(ℝ ∙ u).orthogonalProjectionOnto x‖ = |⟪u, x⟫| := by
  rw [← Submodule.norm_coe, ← Submodule.starProjection_apply, Submodule.starProjection_singleton,
    norm_smul, hu]
  simp

/-- If $\|u\| = 1$, $\|x\| < 1$ and $|\langle u, x\rangle| \le s\|x\|$ with $0 \le s < 1$, then the
component $y$ of $x$ orthogonal to $u$ has $\|y\| < 1$, and the component $t$ along $u$ has
$\|t\| \le \frac{s}{\sqrt{1 - s^2}}\|y\|$. -/
private theorem norm_orthogonalProjectionOnto_lt_and_le {u : E} (hu : ‖u‖ = 1) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) {x : E} (hx1 : ‖x‖ < 1) (hxs : |⟪u, x⟫| ≤ s * ‖x‖) :
    ‖(ℝ ∙ u)ᗮ.orthogonalProjectionOnto x‖ < 1 ∧
      ‖(ℝ ∙ u).orthogonalProjectionOnto x‖ ≤
        s / √(1 - s ^ 2) * ‖(ℝ ∙ u)ᗮ.orthogonalProjectionOnto x‖ := by
  have hpy := Submodule.norm_sq_eq_add_norm_sq_projection x (ℝ ∙ u)
  rw [Submodule.norm_orthogonalProjectionOnto_span_singleton hu] at hpy ⊢
  constructor
  · refine lt_of_le_of_lt ?_ hx1
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [hpy]; nlinarith [sq_nonneg |⟪u, x⟫|]
  · refine le_div_sqrt_one_sub_sq_mul (abs_nonneg _) (norm_nonneg _) hs0 hs1 ?_
    rwa [← hpy, sqrt_sq (norm_nonneg _)]

/-- The point $0 < r < 1$ times a unit vector $b$ with $|\langle u, b\rangle| \le s$ lies in the
open unit ball and satisfies $|\langle u, r b\rangle| \le s\|r b\|$. -/
private theorem Ioo_smul_slab_subset {u : E} {s : ℝ} :
    Ioo (0 : ℝ) 1 • (Subtype.val '' {b : sphere (0 : E) 1 | |⟪u, (b : E)⟫| ≤ s}) ⊆
      {x : E | ‖x‖ < 1 ∧ |⟪u, x⟫| ≤ s * ‖x‖} := by
  intro x hx
  obtain ⟨r, ⟨hr0, hr1⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := Set.mem_smul.1 hx
  have hb1 : ‖(b : E)‖ = 1 := by simp
  replace hb : |⟪u, (b : E)⟫| ≤ s := hb
  refine ⟨by simpa [norm_smul, hb1, abs_of_pos hr0] using hr1, ?_⟩
  rw [inner_smul_right, abs_mul, norm_smul, hb1, abs_of_pos hr0, Real.norm_of_nonneg hr0.le]
  nlinarith [abs_nonneg ⟪u, (b : E)⟫]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For a line $K$ and $c \ge 0$, the slice at $y \in K^\perp$ of the set
$\{(t, y) \mid \|y\| < 1,\ \|t\| \le c\|y\|\}$ is a segment of length $2c\|y\|$ if $\|y\| < 1$,
and empty otherwise. -/
private theorem volume_preimage_prodMk_right {K : Submodule ℝ E} (hK : finrank ℝ K = 1) {c : ℝ}
    (hc : 0 ≤ c) (y : Kᗮ) :
    volume ((fun t : K => (t, y)) ⁻¹' {p : K × Kᗮ | ‖p.2‖ < 1 ∧ ‖p.1‖ ≤ c * ‖p.2‖}) =
      (ball (0 : Kᗮ) 1).indicator (fun y => ENNReal.ofReal (2 * c * ‖y‖)) y := by
  by_cases hy : ‖y‖ < 1
  · have : (fun t : K => (t, y)) ⁻¹' {p : K × Kᗮ | ‖p.2‖ < 1 ∧ ‖p.1‖ ≤ c * ‖p.2‖} =
        closedBall 0 (c * ‖y‖) := by
      ext t
      simp only [mem_preimage, mem_ofPred_eq, mem_closedBall_zero_iff]
      exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
    rw [this, InnerProductSpace.volume_closedBall_of_dim_odd (k := 0) (by simpa using hK),
      indicator_of_mem (by simpa using hy), hK, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp
    ring
  · have : (fun t : K => (t, y)) ⁻¹' {p : K × Kᗮ | ‖p.2‖ < 1 ∧ ‖p.1‖ ≤ c * ‖p.2‖} = ∅ := by
      ext t
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hy h.1
    rw [this, indicator_of_notMem (by simpa using hy), measure_empty]

/-- For a unit vector $u$ and $0 \le s < 1$, the volume of
$\{x \mid \|x\| < 1,\ |\langle u, x\rangle| \le s\|x\|\}$ is at most
$\int_{B_{u^\perp}} \frac{2s}{\sqrt{1 - s^2}}\|y\|\,dy$. -/
private theorem volume_le_lintegral_indicator_ball {u : E} (hu : ‖u‖ = 1) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) :
    volume {x : E | ‖x‖ < 1 ∧ |⟪u, x⟫| ≤ s * ‖x‖} ≤
      ∫⁻ y : (ℝ ∙ u)ᗮ, (ball (0 : (ℝ ∙ u)ᗮ) 1).indicator
        (fun y => ENNReal.ofReal (2 * (s / √(1 - s ^ 2)) * ‖y‖)) y := by
  set K := ℝ ∙ u
  set c := s / √(1 - s ^ 2)
  have hc : 0 ≤ c := by positivity
  let T : Set (K × Kᗮ) := {p | ‖p.2‖ < 1 ∧ ‖p.1‖ ≤ c * ‖p.2‖}
  have hT : MeasurableSet T :=
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).measurableSet.inter
      (isClosed_le (continuous_norm.comp continuous_fst)
        (continuous_const.mul (continuous_norm.comp continuous_snd))).measurableSet
  have hf : MeasurePreserving (WithLp.ofLp ∘ K.orthogonalDecomposition) volume volume :=
    (WithLp.volume_preserving_ofLp _ _).comp K.orthogonalDecomposition.measurePreserving
  have hK : finrank ℝ K = 1 := finrank_span_singleton (by rintro rfl; simp at hu)
  calc volume {x : E | ‖x‖ < 1 ∧ |⟪u, x⟫| ≤ s * ‖x‖}
      ≤ volume ((WithLp.ofLp ∘ K.orthogonalDecomposition) ⁻¹' T) := by
        refine measure_mono fun x hx => ?_
        simpa [T] using norm_orthogonalProjectionOnto_lt_and_le hu hs0 hs1 hx.1 hx.2
    _ = volume T := hf.measure_preimage hT.nullMeasurableSet
    _ = _ := by
        rw [Measure.volume_eq_prod, Measure.prod_apply_symm hT]
        exact lintegral_congr fun y => volume_preimage_prodMk_right hK hc y

namespace MeasureTheory.Measure

/-! ### The uniform measure on the sphere -/

variable (E) in
/-- The **uniform probability measure on the unit sphere** $S$ of a finite-dimensional real inner
product space $E$:
$$\mu_S = \sigma(S)^{-1} \cdot \sigma,$$
where $\sigma$ is `MeasureTheory.Measure.toSphere` of the volume of $E$, the measure with
$\sigma(A) = \dim E \cdot \operatorname{vol}(\{r a \mid 0 < r < 1,\ a \in A\})$.

It is a measure on the subtype `Metric.sphere (0 : E) 1`. It is a probability measure when
$E \ne 0$ (`MeasureTheory.Measure.isProbabilityMeasure_uniformSphere`); for $E = 0$ the sphere
is empty and the measure is zero. -/
noncomputable def uniformSphere : Measure (sphere (0 : E) 1) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

/-- The uniform measure `MeasureTheory.Measure.uniformSphere E` is the normalization
$\sigma(S)^{-1} \cdot \sigma$ of `MeasureTheory.Measure.toSphere` of the volume. -/
theorem uniformSphere_def :
    uniformSphere E = ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere :=
  rfl

/-- Let $E \ne 0$ be a finite-dimensional real inner product space. Then `uniformSphere E` is a
probability measure on the unit sphere of $E$.

The total mass $\sigma(S) = \dim E \cdot \operatorname{vol}(B)$ of the unnormalized measure is
positive and finite. -/
instance isProbabilityMeasure_uniformSphere [Nontrivial E] :
    IsProbabilityMeasure (uniformSphere E) :=
  ⟨by
    rw [uniformSphere, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (measure_univ_ne_zero.2 (toSphere_ne_zero _))
      (measure_ne_top _ _)⟩

/-- `uniformSphere E` is a probability measure, or the zero measure when $E = 0$ and the sphere is
empty. -/
instance isZeroOrProbabilityMeasure_uniformSphere :
    IsZeroOrProbabilityMeasure (uniformSphere E) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨Or.inl (by rw [Measure.eq_zero_of_isEmpty (uniformSphere E)]; rfl)⟩
  · infer_instance

/-- For a measurable set $A$ of unit vectors, `uniformSphere E` $A$ is the volume of the open cone
$(0, 1) \cdot A = \{r a \mid 0 < r < 1,\ a \in A\}$ divided by the volume of the open unit
ball. -/
theorem uniformSphere_apply {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) :
    uniformSphere E A = volume (Ioo (0 : ℝ) 1 • (Subtype.val '' A)) / volume (ball (0 : E) 1) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : A = ∅ := eq_empty_of_forall_notMem fun x _ => by
      have := x.2
      simp [Subsingleton.elim (x : E) 0] at this
    simp [this]
  have hn : (finrank ℝ E : ℝ≥0∞) ≠ 0 := by simp [finrank_pos.ne']
  rw [uniformSphere, smul_apply, smul_eq_mul, toSphere_apply_univ, toSphere_apply' _ hA,
    ENNReal.mul_inv (.inl hn) (.inl (ENNReal.natCast_ne_top _)), div_eq_mul_inv]
  calc (finrank ℝ E : ℝ≥0∞)⁻¹ * (volume (ball (0 : E) 1))⁻¹ *
        (finrank ℝ E * volume (Ioo (0 : ℝ) 1 • (Subtype.val '' A)))
      = ((finrank ℝ E : ℝ≥0∞)⁻¹ * finrank ℝ E) *
          (volume (Ioo (0 : ℝ) 1 • (Subtype.val '' A)) * (volume (ball (0 : E) 1))⁻¹) := by
        ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _), one_mul]

/-! ### The slab bound -/

/-- **Slab bound, Gamma form**, for the uniform distribution on the sphere. Let $E$ be a
real inner product space of finite dimension $n \ge 2$, let $u \in E$ with $\|u\| = 1$, and let
$0 \le s < 1$. Then
$$\mu_S\{b \mid |\langle u, b\rangle| \le s\} \le 2c(n)\,\frac{s}{\sqrt{1 - s^2}}, \qquad
c(n) = \frac{\Gamma(\frac n2)}{\sqrt\pi\,\Gamma(\frac{n-1}2)},$$
where $\mu_S$ = `MeasureTheory.Measure.uniformSphere E`. ($c(n)$ is the value at $0$ of the density
$c(n)(1 - t^2)^{(n-3)/2}$ of a coordinate of a uniform unit vector.) The proof compares the volume
of the cone over the slab with the volume of the unit ball via the orthogonal decomposition
$E \cong \mathbb{R} u \times u^\perp$; `MeasureTheory.Measure.uniformSphere_abs_inner_le` bounds
the constant by $\sqrt{2(n-1)/\pi}$. -/
theorem uniformSphere_abs_inner_le_gamma (hn : 2 ≤ finrank ℝ E) {u : E} (hu : ‖u‖ = 1) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    uniformSphere E {b | |⟪u, (b : E)⟫| ≤ s} ≤
      ENNReal.ofReal (2 * Gamma (finrank ℝ E / 2) / (√π * Gamma ((finrank ℝ E - 1) / 2)) *
        (s / √(1 - s ^ 2))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  set K := ℝ ∙ u
  have hK : finrank ℝ K = 1 := finrank_span_singleton (by rintro rfl; simp at hu)
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ Kᗮ = m := ⟨_, rfl⟩
  have hKK : finrank ℝ E = m + 1 := by
    rw [← K.finrank_add_finrank_orthogonal, hK, hm]; ring
  have hm1 : 1 ≤ m := by omega
  have : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ Kᗮ)
  set c := s / √(1 - s ^ 2)
  have hc : 0 ≤ c := by positivity
  have hmeas : MeasurableSet {b : sphere (0 : E) 1 | |⟪u, (b : E)⟫| ≤ s} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [uniformSphere_apply hmeas]
  have hvol := (measure_mono Ioo_smul_slab_subset).trans
    (volume_le_lintegral_indicator_ball hu hs0 hs1)
  rw [lintegral_indicator_ball_mul_norm _ (by positivity),
    InnerProductSpace.volume_real_ball_zero_one, hm] at hvol
  have hBE : volume (ball (0 : E) 1) = ENNReal.ofReal (volume.real (ball (0 : E) 1)) :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hvE : volume.real (ball (0 : E) 1) =
      √π ^ (m + 1) / Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1) := by
    rw [InnerProductSpace.volume_real_ball_zero_one, hKK]
  have hvE0 : 0 < volume.real (ball (0 : E) 1) := by
    rw [hvE]; exact div_pos (by positivity) (Gamma_pos_of_pos (by positivity))
  refine (ENNReal.div_le_div_right hvol _).trans ?_
  rw [hBE, ← ENNReal.ofReal_div_of_pos hvE0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn' : (finrank ℝ E : ℝ) - 1 = m := by rw [hKK]; push_cast; ring
  have hn2 : (finrank ℝ E : ℝ) / 2 = m / 2 + 1 / 2 := by rw [hKK]; push_cast; ring
  rw [hn', hn2]
  refine le_of_eq ?_
  calc (m : ℝ) * (√π ^ m / Gamma (m / 2 + 1)) * (2 * c / (m + 1)) /
        volume.real (ball (0 : E) 1)
      = c * (2 * m / (m + 1) * (√π ^ m / Gamma (m / 2 + 1)) /
          volume.real (ball (0 : E) 1)) := by ring
    _ = c * (2 * Gamma (m / 2 + 1 / 2) / (√π * Gamma (m / 2))) := by
        rw [hvE, two_mul_div_mul_volume_ratio_eq hm1]
    _ = _ := mul_comm _ _

/-- **Slab bound** for the uniform distribution on the sphere. Let $E$ be a real inner product
space of finite dimension $n \ge 2$, let $u \in E$ with $\|u\| = 1$, and let $0 \le s < 1$. Then
the set of unit vectors $b$ with $|\langle u, b\rangle| \le s$ has, under the uniform measure
$\mu_S$ = `MeasureTheory.Measure.uniformSphere E`,
$$\mu_S\{b \mid |\langle u, b\rangle| \le s\} \le
\sqrt{\frac{2(n-1)}{\pi}}\,\frac{s}{\sqrt{1 - s^2}}.$$

This is the distributional input of the analysis of the randomized Lanczos method in
[kuczynski1992estimating]. The set is `{b : Metric.sphere (0 : E) 1 | |⟪u, (b : E)⟫| ≤ s}`, and the
right-hand side is `ENNReal.ofReal` of the real bound. It follows from
`MeasureTheory.Measure.uniformSphere_abs_inner_le_gamma` and the bound on a ratio of Gamma values
`Real.Gamma_add_half_le_sqrt_mul_Gamma`. -/
theorem uniformSphere_abs_inner_le (hn : 2 ≤ finrank ℝ E) {u : E} (hu : ‖u‖ = 1) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    uniformSphere E {b | |⟪u, (b : E)⟫| ≤ s} ≤
      ENNReal.ofReal (√(2 * (finrank ℝ E - 1) / π) * (s / √(1 - s ^ 2))) := by
  refine (uniformSphere_abs_inner_le_gamma hn hu hs0 hs1).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ E = m + 1 := ⟨finrank ℝ E - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have h := two_mul_div_mul_volume_ratio_le hm1
  rw [two_mul_div_mul_volume_ratio_eq hm1] at h
  have hn' : (finrank ℝ E : ℝ) - 1 = m := by rw [hm]; push_cast; ring
  have hn2 : (finrank ℝ E : ℝ) / 2 = m / 2 + 1 / 2 := by rw [hm]; push_cast; ring
  rw [hn', hn2]
  exact h

/-- **Small squared coordinates are unlikely.** Let $E$ have finite dimension $n \ge 2$, let
$\|u\| = 1$ and $0 \le \nu < 1$. Then
$$\mu_S\{b \mid \langle u, b\rangle^2 \le \nu\} \le 2c(n)\sqrt{\frac{\nu}{1 - \nu}}, \qquad
c(n) = \frac{\Gamma(\frac n2)}{\sqrt\pi\,\Gamma(\frac{n-1}2)},$$
where $\mu_S$ = `MeasureTheory.Measure.uniformSphere E`. This is the slab bound
`MeasureTheory.Measure.uniformSphere_abs_inner_le_gamma` at $s = \sqrt\nu$. It is the probability
estimate (23) of [liu2023newton] up to the factor $1/\sqrt{1 - \nu}$: the source states
$2c(n)\sqrt\nu$, which follows from the exact density $c(n)(1 - t^2)^{(n-3)/2} \le c(n)$
($n \ge 3$) of $\langle u, b\rangle$. Solving $2c(n)\sqrt{\nu/(1 - \nu)} = \delta$ gives
$\langle u, b\rangle^2 \ge \delta^2/(4c(n)^2 + \delta^2)$ with probability at least $1 - \delta$. -/
theorem uniformSphere_inner_sq_le (hn : 2 ≤ finrank ℝ E) {u : E} (hu : ‖u‖ = 1) {ν : ℝ}
    (hν0 : 0 ≤ ν) (hν1 : ν < 1) :
    uniformSphere E {b | ⟪u, (b : E)⟫ ^ 2 ≤ ν} ≤
      ENNReal.ofReal (2 * Gamma (finrank ℝ E / 2) / (√π * Gamma ((finrank ℝ E - 1) / 2)) *
        √(ν / (1 - ν))) := by
  have hs1 : √ν < 1 := by rwa [Real.sqrt_lt' one_pos, one_pow]
  have hsub : {b : sphere (0 : E) 1 | ⟪u, (b : E)⟫ ^ 2 ≤ ν} ⊆
      {b : sphere (0 : E) 1 | |⟪u, (b : E)⟫| ≤ √ν} := fun b hb => Real.abs_le_sqrt hb
  refine (measure_mono hsub).trans
    ((uniformSphere_abs_inner_le_gamma hn hu (Real.sqrt_nonneg ν) hs1).trans_eq ?_)
  rw [Real.sq_sqrt hν0, Real.sqrt_div hν0]

/-- The slab bound for an arbitrary set of unit vectors inside the slab. Let $E$ have finite
dimension $n \ge 2$, let $\|u\| = 1$ and $0 \le s < 1$, and let $A$ be any set of unit vectors
with $|\langle u, b\rangle| \le s$ for all $b \in A$. Then the uniform measure $\mu_S$ on the
sphere satisfies
$$\mu_S(A) \le \sqrt{\frac{2(n-1)}{\pi}}\,\frac{s}{\sqrt{1 - s^2}}.$$
The set $A$ need not be measurable. -/
theorem uniformSphere_le_of_forall_abs_inner_le (hn : 2 ≤ finrank ℝ E) {u : E} (hu : ‖u‖ = 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {A : Set (sphere (0 : E) 1)}
    (hA : ∀ b ∈ A, |⟪u, (b : E)⟫| ≤ s) :
    uniformSphere E A ≤ ENNReal.ofReal (√(2 * (finrank ℝ E - 1) / π) * (s / √(1 - s ^ 2))) :=
  (measure_mono fun b hb => hA b hb).trans (uniformSphere_abs_inner_le hn hu hs0 hs1)

/-- Hyperplanes through the origin are null sets for the uniform measure $\mu_S$ on the sphere: for
$u \ne 0$,
$$\mu_S\{b \mid \langle u, b\rangle = 0\} = 0.$$
For $\dim E \ge 2$ this is the slab bound at $s = 0$; for $\dim E \le 1$ the set is empty. -/
theorem uniformSphere_inner_eq_zero {u : E} (hu : u ≠ 0) :
    uniformSphere E {b | ⟪u, (b : E)⟫ = 0} = 0 := by
  by_cases hn : 2 ≤ finrank ℝ E
  · have hu' : ‖‖u‖⁻¹ • u‖ = 1 := by simp [norm_smul, hu]
    refine le_antisymm ((uniformSphere_le_of_forall_abs_inner_le hn hu' le_rfl (by norm_num)
      fun b (hb : ⟪u, (b : E)⟫ = 0) => ?_).trans (by simp)) bot_le
    simp [inner_smul_left, hb]
  · suffices h : {b : sphere (0 : E) 1 | ⟪u, (b : E)⟫ = 0} = ∅ by
      rw [h, measure_empty]
    refine eq_empty_of_forall_notMem fun b hb => hn ?_
    have hb : ⟪u, (b : E)⟫ = 0 := hb
    have hb0 : (b : E) ≠ 0 := by
      intro h; have := b.2; simp [h] at this
    have hmem : (b : E) ∈ (ℝ ∙ u)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hb
    have hpos : 0 < finrank ℝ (ℝ ∙ u)ᗮ := by
      refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨b, hmem⟩, ?_⟩
      simpa using hb0
    have := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu] at this
    omega

/-- Almost every unit vector is not orthogonal to a fixed $u \ne 0$:
$\langle u, b\rangle \ne 0$ for `uniformSphere E`-almost every $b$. -/
theorem ae_uniformSphere_inner_ne_zero {u : E} (hu : u ≠ 0) :
    ∀ᵐ b : sphere (0 : E) 1 ∂uniformSphere E, ⟪u, (b : E)⟫ ≠ 0 := by
  rw [ae_iff]
  simpa using uniformSphere_inner_eq_zero hu

end MeasureTheory.Measure
