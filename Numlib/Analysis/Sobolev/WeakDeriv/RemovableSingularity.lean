/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Upstreaming candidate: general material with no numerical-analysis-specific content, written
to Mathlib conventions with a view to contributing it to Mathlib.
Natural home: `Mathlib.Analysis.Distribution.WeakDeriv`.
Keep it free of dependencies on the rest of `Numlib` other than other upstreaming candidates.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Numlib.Analysis.InnerProductSpace.Calculus.NormPow
import Numlib.Analysis.Sobolev.WeakDeriv

/-!
# Removable point singularities of weak derivatives

Let $\Omega$ be an open subset of a finite-dimensional real normed space $E$, and let $a \in E$. A
function that is classically differentiable on $\Omega \setminus \{a\}$ need not have that
derivative as its weak derivative on all of $\Omega$: the Heaviside function on $\mathbb{R}$ has
classical derivative $0$ away from the origin, but its weak derivative is a Dirac mass. A
quantitative smallness of the function near the singular point rules such a jump out. The sharp
condition is
$$\int_{B(a, \delta)} \|f\| = o(\delta) \qquad \text{as } \delta \to 0^+.$$
Under this condition, if the classical derivative is locally integrable on $\Omega$, then it is the
weak derivative of $f$ on $\Omega$, the singular point included
(`hasWeakFDerivOn_of_hasFDerivAt_compl_singleton`). The module also gives a sufficient condition for
the smallness, a power bound $\|f(x)\| \le C \|x\|^s$ with $s > 1 - d$, where $d = \dim E$. As an
application, the classical derivatives of the radial power $|x|^\lambda$ on $\mathbb{R}^d$ are its
weak derivatives on every ball about the origin, which is the computation behind Example 7.2.5 of
[han2009theoretical].

## Main definitions

* `punctureBump`: a smooth bump $\chi_{a,\delta}$ equal to $1$ on the closed ball
  $\bar B(a, \delta)$, supported in $B(a, 2\delta)$, with values in $[0, 1]$ and with derivative of
  size $O(1/\delta)$.

## Main results

* `hasWeakFDerivOn_of_hasFDerivAt_compl_singleton`: the removable singularity lemma above.
* `hasWeakIteratedLineDerivOn_of_hasFDerivAt_compl_singleton`: the same conclusion along a single
  direction, which is the form in which a Sobolev space indexed by multi-indices asks for a
  first-order derivative.
* `hasWeakFDerivOn_of_hasFDerivAt`, `hasWeakIteratedLineDerivOn_of_hasFDerivAt`: the case with no
  singular point, that is, a classical first derivative that is locally integrable is a weak
  derivative.
* `tendsto_inv_mul_setIntegral_norm_ball_zero`: if $\|f(x)\| \le C \|x\|^s$ near the origin for some
  $s > 1 - d$, then $\int_{B(0, \delta)} \|f\| = o(\delta)$. This covers every radial singularity
  milder than $\|x\|^{1-d}$, in particular every logarithmic one. The variant
  `tendsto_inv_mul_setIntegral_norm_ball_zero_of_ne` needs the bound off the origin only.
* `setIntegral_norm_rpow_ball_zero`, `integrableOn_norm_rpow_ball_zero`: the scaling law and the
  integrability of a power $\|x\|^s$ on a ball about the origin.
* `hasWeakIteratedLineDerivOn_iteratedFDeriv_normRpow`: on $\mathbb{R}^d$, for $\lambda > k - d$,
  every classical derivative $D^n |\cdot|^\lambda$ with $n \le k$ is the weak derivative of
  $|x|^\lambda$ on every ball about the origin.

## Proof outline

The proof integrates by parts against a test function multiplied by the cutoff
$1 - \chi_{a,\delta}$, which vanishes on $B(a, \delta)$, where the classical derivative is
available, and lets $\delta \to 0$. The error term from the derivative of the cutoff carries the
factor $\delta^{-1}$, because the cutoff climbs from $0$ to $1$ across an annulus of width $\delta$.
The smallness condition is exactly what makes this term vanish in the limit. No mollification and no
convolution is used.

## Notation

* $B(a, \delta)$ and $\bar B(a, \delta)$: the open and the closed ball of radius $\delta$ about $a$.
* $d$: the dimension of $E$, `Module.finrank ℝ E`.

## Implementation notes

* The exceptional set is a single point. A closed set of vanishing $(d-1)$-dimensional capacity
  would also do. But the cutoff would then have to be built by a smooth Urysohn lemma, and the bound
  $\|\nabla \chi\| = O(1/\delta)$ would have to be assumed rather than computed. Nothing is gained
  for the applications, which are radial functions on a ball that are singular at the centre.
* The smallness condition is imposed on $f$ alone. The corresponding error term for the derivative
  is handled by the hypothesis that the derivative is locally integrable on all of $\Omega$, the
  singular point included. This hypothesis is also part of the conclusion, because a weak derivative
  is locally integrable by definition.
* Nothing is assumed about the continuity of the derivative. The integration by parts uses
  `integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable`, which needs only pointwise
  differentiability on the support of the test function. So `HasFDerivAt` off the singular point is
  the whole differentiability hypothesis.
-/

open Filter MeasureTheory Metric Set TopologicalSpace

open scoped ContDiff Distributions ENNReal NNReal Topology

/-! ### A smooth bump concentrated near a point -/

section Bump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]

variable (E) in
/-- The smooth bump function of $E$ that equals $1$ on the closed unit ball and vanishes outside the
open ball of radius $2$. The bump `punctureBump` is a rescaling of it. -/
noncomputable def unitPunctureBump : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The smooth bump $\chi_{a,\delta}(x) = \chi((x - a)/\delta)$, where $\chi$ is
`unitPunctureBump E`. For $\delta > 0$ it equals $1$ on the closed ball $\bar B(a, \delta)$,
vanishes outside the ball $B(a, 2\delta)$, takes values in $[0, 1]$, and has derivative of size
$O(1/\delta)$.

The product of a test function with $1 - \chi_{a,\delta}$ is a test function that vanishes near
$a$. This is how one integrates by parts away from a point singularity. -/
noncomputable def punctureBump (a : E) (δ : ℝ) : E → ℝ :=
  fun x ↦ unitPunctureBump E (δ⁻¹ • (x - a))

variable {a x : E} {δ : ℝ}

omit [HasContDiffBump E] in
/-- The derivative of the rescaling map $y \mapsto \delta^{-1}(y - a)$ that defines `punctureBump`
is $\delta^{-1}$ times the identity. -/
private theorem hasFDerivAt_punctureBump_arg (a : E) (δ : ℝ) (x : E) :
    HasFDerivAt (fun y ↦ δ⁻¹ • (y - a)) (δ⁻¹ • (ContinuousLinearMap.id ℝ E)) x :=
  ((hasFDerivAt_id x).sub_const a).const_smul δ⁻¹

/-- For every $a \in E$ and $\delta \in \mathbb{R}$, the bump $\chi_{a,\delta}$ is smooth
($C^\infty$). -/
theorem contDiff_punctureBump (a : E) (δ : ℝ) : ContDiff ℝ ∞ (punctureBump a δ) :=
  (unitPunctureBump E).contDiff.comp
    ((contDiff_id.sub contDiff_const).const_smul δ⁻¹)

/-- The bump is nonnegative: $\chi_{a,\delta}(x) \ge 0$ for all $a$, $\delta$ and $x$. -/
theorem punctureBump_nonneg : 0 ≤ punctureBump a δ x := ContDiffBump.nonneg _

/-- The bump is at most $1$: $\chi_{a,\delta}(x) \le 1$ for all $a$, $\delta$ and $x$. -/
theorem punctureBump_le_one : punctureBump a δ x ≤ 1 := ContDiffBump.le_one _

/-- Let $\delta > 0$. If $\|x - a\| \le \delta$, then $\chi_{a,\delta}(x) = 1$. -/
theorem punctureBump_eq_one (hδ : 0 < δ) (hx : dist x a ≤ δ) : punctureBump a δ x = 1 := by
  refine ContDiffBump.one_of_mem_closedBall _ ?_
  simp only [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos hδ, unitPunctureBump]
  rw [inv_mul_le_iff₀ hδ, mul_one, ← dist_eq_norm]
  exact hx

/-- Let $\delta > 0$. If $\|x - a\| \ge 2\delta$, then $\chi_{a,\delta}(x) = 0$. -/
theorem punctureBump_eq_zero (hδ : 0 < δ) (hx : 2 * δ ≤ dist x a) : punctureBump a δ x = 0 := by
  refine ContDiffBump.zero_of_le_dist _ ?_
  simp only [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hδ,
    unitPunctureBump]
  rw [le_inv_mul_iff₀ hδ, ← dist_eq_norm]
  linarith

/-- Let $\delta > 0$. The support of $\chi_{a,\delta}$ is contained in the ball $B(a, 2\delta)$. -/
theorem support_punctureBump_subset (hδ : 0 < δ) :
    Function.support (punctureBump a δ) ⊆ ball a (2 * δ) := fun x hx ↦ by
  by_contra hmem
  rw [mem_ball, not_lt] at hmem
  exact hx (punctureBump_eq_zero hδ hmem)

/-- Let $\delta > 0$. If $\|x - a\| \ge 2\delta$, then the derivative of $\chi_{a,\delta}$ at $x$ is
$0$.

At such a point the bump has a global minimum. -/
theorem fderiv_punctureBump_eq_zero (hδ : 0 < δ) (hx : 2 * δ ≤ dist x a) :
    fderiv ℝ (punctureBump a δ) x = 0 := by
  refine IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y ↦ ?_)
  rw [punctureBump_eq_zero hδ hx]
  exact punctureBump_nonneg

/-- **The derivative of the bump is $O(1/\delta)$.** Let $E$ be finite-dimensional. There is a
constant $K \ge 0$, which depends only on $E$, such that for all $a \in E$, all $\delta > 0$ and
all $x \in E$,
$$\|D\chi_{a,\delta}(x)\| \le K / \delta.$$

The bump climbs from $0$ to $1$ across an annulus of width $\delta$. -/
theorem exists_norm_fderiv_punctureBump_le [FiniteDimensional ℝ E] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : E) (δ : ℝ), 0 < δ → ∀ x, ‖fderiv ℝ (punctureBump a δ) x‖ ≤ K / δ := by
  have hb : ContDiff ℝ ∞ (unitPunctureBump E : E → ℝ) := ContDiffBump.contDiff _
  obtain ⟨K, hK⟩ := ((unitPunctureBump E).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb.continuous_fderiv (by simp))
  refine ⟨K, le_trans (norm_nonneg _) (hK 0), fun a δ hδ x ↦ ?_⟩
  have hcomp : HasFDerivAt (punctureBump a δ)
      ((fderiv ℝ (unitPunctureBump E) (δ⁻¹ • (x - a))).comp (δ⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
    (hb.differentiable (by simp)).differentiableAt.hasFDerivAt.comp
      x (hasFDerivAt_punctureBump_arg a δ x)
  rw [hcomp.fderiv]
  refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
  have h2 : ‖(δ⁻¹ • ContinuousLinearMap.id ℝ E : E →L[ℝ] E)‖ ≤ δ⁻¹ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hδ]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  rw [div_eq_mul_inv]
  exact mul_le_mul (hK _) h2 (norm_nonneg _) (le_trans (norm_nonneg _) (hK 0))

end Bump

/-! ### Integration by parts against a test function -/

section IntegrationByParts

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → F} {w : E → E →L[ℝ] F}

/-- **Integration by parts against a test function whose support avoids the singularities.** Let
$\mu$ be an additive Haar measure on $E$, and let $f : E \to F$ and
$w : E \to \mathcal{L}(E, F)$ be locally integrable on $\Omega$. Let $\psi$ be a test function
on $\Omega$, and assume that $f$ is differentiable at every point $x$ of the support of $\psi$,
with derivative $w(x)$. Then for every $v \in E$,
$$\int_E D\psi(x) v \, f(x) \, d\mu(x) = -\int_E \psi(x) \, w(x) v \, d\mu(x).$$

Nothing is assumed about $f$ off the support of $\psi$. This makes the lemma usable with a
cutoff. -/
theorem integral_fderiv_smul_eq_neg_integral_smul_apply
    (hf : LocallyIntegrableOn f Ω μ) (hw : LocallyIntegrableOn w Ω μ) (ψ : 𝓓(Ω, ℝ))
    (hfd : ∀ x ∈ tsupport (ψ : E → ℝ), HasFDerivAt f (w x) x) (v : E) :
    ∫ x, fderiv ℝ (ψ : E → ℝ) x v • f x ∂μ = -∫ x, (ψ : E → ℝ) x • w x v ∂μ := by
  have hψf : Integrable (fun x ↦ (ψ : E → ℝ) x • f x) μ :=
    hf.integrable_smul_left_of_tsupport_subset ψ.contDiff.continuous ψ.hasCompactSupport
      ψ.tsupport_subset
  have hψ'f : Integrable (fun x ↦ fderiv ℝ (ψ : E → ℝ) x v • f x) μ :=
    hf.integrable_smul_left_of_tsupport_subset (ψ.fderivApply v).contDiff.continuous
      (ψ.fderivApply v).hasCompactSupport (ψ.fderivApply v).tsupport_subset
  have hψw : Integrable (fun x ↦ (ψ : E → ℝ) x • w x v) μ := by
    have h := (hw.integrable_smul_left_of_tsupport_subset ψ.contDiff.continuous
      ψ.hasCompactSupport ψ.tsupport_subset).apply_continuousLinearMap v
    simpa using h
  have heq : ∀ x, (ψ : E → ℝ) x • fderiv ℝ f x v = (ψ : E → ℝ) x • w x v := fun x ↦ by
    by_cases hx : x ∈ tsupport (ψ : E → ℝ)
    · rw [(hfd x hx).fderiv]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]
  have hψf' : Integrable (fun x ↦ (ψ : E → ℝ) x • fderiv ℝ f x v) μ :=
    hψw.congr (Eventually.of_forall fun x ↦ (heq x).symm)
  have key := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := μ)
    (f := (ψ : E → ℝ)) (g := f) (v := v) hψ'f hψf' hψf
    (fun x _ ↦ ψ.contDiff.differentiable (by simp) x) (fun x hx ↦ (hfd x hx).differentiableAt)
  rw [← integral_congr_ae (Eventually.of_forall heq), key, neg_neg]

end IntegrationByParts

/-! ### Removable point singularities -/

section RemovableSingularity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → F} {w : E → E →L[ℝ] F} {a : E}

/-- **A classical derivative is a weak derivative**, first-order form. Let $\mu$ be an additive Haar
measure on $E$, and let $f : E \to F$ and $w : E \to \mathcal{L}(E, F)$ be locally integrable on
$\Omega$. If $f$ is differentiable at every point $x \in \Omega$ with derivative $w(x)$, then
$w$ is the weak derivative of $f$ on $\Omega$.

The derivative is given as $w$, not written as `fderiv`. -/
theorem hasWeakFDerivOn_of_hasFDerivAt (hf : LocallyIntegrableOn f Ω μ)
    (hw : LocallyIntegrableOn w Ω μ) (hfd : ∀ x ∈ (Ω : Set E), HasFDerivAt f (w x) x) :
    HasWeakFDerivOn f w Ω μ := by
  refine hasWeakFDerivOn_iff.2 ⟨hf, hw, fun φ v ↦ ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [show fderiv ℝ (φ : E → ℝ) x v = 0 from (φ.fderivApply v).eq_zero_of_notMem hx,
          zero_smul],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [φ.eq_zero_of_notMem hx, zero_smul]]
  exact integral_fderiv_smul_eq_neg_integral_smul_apply hf hw φ
    (fun x hx ↦ hfd x (φ.tsupport_subset hx)) v

/-- **A classical derivative is a weak derivative**, along a single direction. Let $\mu$ be an
additive Haar measure on $E$, and let $f : E \to F$ and $w : E \to \mathcal{L}(E, F)$ be locally
integrable on $\Omega$, with $f$ differentiable at every point $x \in \Omega$ with derivative
$w(x)$. Let $y$ be a tuple of length $n = 1$ whose entry is $u \in E$. Then $x \mapsto w(x) u$
is the weak derivative of $f$ along $y$ on $\Omega$.

This is the form in which a Sobolev space indexed by multi-indices asks for a first-order
derivative. -/
theorem hasWeakIteratedLineDerivOn_of_hasFDerivAt {n : ℕ} {y : Fin n → E} {u : E} (hn : n = 1)
    (hy : ∀ i, y i = u) (hf : LocallyIntegrableOn f Ω μ) (hw : LocallyIntegrableOn w Ω μ)
    (hfd : ∀ x ∈ (Ω : Set E), HasFDerivAt f (w x) x) :
    HasWeakIteratedLineDerivOn y f (fun x ↦ w x u) Ω μ := by
  subst hn
  have h := (hasWeakFDerivOn_of_hasFDerivAt hf hw hfd).lineDeriv y
  simpa [hy 0] using h

variable [Nontrivial E]

omit [BorelSpace E] [Nontrivial E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
private theorem norm_integral_le_mul_setIntegral_norm {g h : E → F} {s : Set E} {C : ℝ}
    (hg : Integrable g μ) (hh : IntegrableOn h s μ) (hs : MeasurableSet s)
    (hb : ∀ x, ‖g x‖ ≤ C * s.indicator (fun y ↦ ‖h y‖) x) :
    ‖∫ x, g x ∂μ‖ ≤ C * ∫ x in s, ‖h x‖ ∂μ := by
  refine le_trans (norm_integral_le_integral_norm g) (le_trans (integral_mono hg.norm ?_ hb) ?_)
  · exact ((integrable_indicator_iff hs).2 hh.norm).const_mul C
  · exact le_of_eq (by rw [integral_const_mul, integral_indicator hs])

/-- **The removable singularity lemma for weak derivatives.** Let $E$ be a nontrivial
finite-dimensional real normed space with an additive Haar measure $\mu$, let
$\Omega \subseteq E$ be open, and let $a \in E$. Let $f : E \to F$ and
$w : E \to \mathcal{L}(E, F)$ be locally integrable on $\Omega$, and assume that $f$ is
differentiable with derivative $w(x)$ at every point $x \in \Omega$ with $x \neq a$. If moreover
$$\frac{1}{\delta} \int_{B(a, \delta)} \|f\| \, d\mu \to 0 \qquad \text{as } \delta \to 0^+,$$
then $w$ is the weak derivative of $f$ on all of $\Omega$, the point $a$ included.

Some such smallness is needed: on $\mathbb{R}$ the Heaviside function is locally integrable and
has classical derivative $0$ away from the origin, but its weak derivative is a Dirac mass, not
$0$. The proof integrates by parts against $\varphi \, (1 - \chi_{a,\delta})$, a test function
that vanishes near $a$, and lets $\delta \to 0$. The term in which the cutoff is differentiated
is $O(\delta^{-1})$ times the integral in the hypothesis, and this is why the hypothesis is the
right one. -/
theorem hasWeakFDerivOn_of_hasFDerivAt_compl_singleton (hf : LocallyIntegrableOn f Ω μ)
    (hw : LocallyIntegrableOn w Ω μ)
    (hfd : ∀ x ∈ (Ω : Set E), x ≠ a → HasFDerivAt f (w x) x)
    (hlim : Tendsto (fun δ : ℝ ↦ δ⁻¹ * ∫ x in ball a δ, ‖f x‖ ∂μ) (𝓝[>] 0) (𝓝 0)) :
    HasWeakFDerivOn f w Ω μ := by
  refine hasWeakFDerivOn_iff.2 ⟨hf, hw, fun φ v ↦ ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [show fderiv ℝ (φ : E → ℝ) x v = 0 from (φ.fderivApply v).eq_zero_of_notMem hx,
          zero_smul],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [φ.eq_zero_of_notMem hx, zero_smul]]
  by_cases ha : a ∈ (Ω : Set E)
  swap
  · exact integral_fderiv_smul_eq_neg_integral_smul_apply hf hw φ
      (fun x hx ↦ hfd x (φ.tsupport_subset hx)
        fun hxa ↦ ha (hxa ▸ φ.tsupport_subset hx)) v
  -- The singular point lies in `Ω`. Cut it out with a cutoff of width `δ` and let `δ → 0`.
  obtain ⟨r, hr, hrsub⟩ : ∃ r > 0, closedBall a r ⊆ (Ω : Set E) := by
    obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.1 Ω.isOpen a ha
    exact ⟨R / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hRsub⟩
  obtain ⟨K, hK0, hK⟩ := exists_norm_fderiv_punctureBump_le (E := E)
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
  have hM0 : (0 : ℝ) ≤ M := le_trans (norm_nonneg _) (hM a)
  have hβ : ∀ δ : ℝ, ContDiff ℝ ∞ (punctureBump a δ) := fun δ ↦ contDiff_punctureBump a δ
  have hβ' : ∀ δ : ℝ, ContDiff ℝ ∞ fun x ↦ fderiv ℝ (punctureBump a δ) x v := fun δ ↦
    (((hβ δ).fderiv_right le_rfl).clm_apply contDiff_const)
  have hint : ∀ θ : 𝓓(Ω, ℝ), Integrable (fun x ↦ (θ : E → ℝ) x • f x) μ := fun θ ↦
    hf.integrable_smul_left_of_tsupport_subset θ.contDiff.continuous θ.hasCompactSupport
      θ.tsupport_subset
  have hintw : ∀ θ : 𝓓(Ω, ℝ), Integrable (fun x ↦ (θ : E → ℝ) x • w x v) μ := fun θ ↦ by
    have h := (hw.integrable_smul_left_of_tsupport_subset θ.contDiff.continuous
      θ.hasCompactSupport θ.tsupport_subset).apply_continuousLinearMap v
    simpa using h
  set I := ∫ x, fderiv ℝ (φ : E → ℝ) x v • f x ∂μ with hIdef
  set J := ∫ x, (φ : E → ℝ) x • w x v ∂μ with hJdef
  set A : ℝ → F := fun δ ↦
    ∫ x, (fderiv ℝ (φ : E → ℝ) x v * punctureBump a δ x) • f x ∂μ with hAdef
  set B : ℝ → F := fun δ ↦
    ∫ x, ((φ : E → ℝ) x * fderiv ℝ (punctureBump a δ) x v) • f x ∂μ with hBdef
  set C : ℝ → F := fun δ ↦
    ∫ x, ((φ : E → ℝ) x * punctureBump a δ x) • w x v ∂μ with hCdef
  -- The integration by parts identity at width `δ`.
  have hid : ∀ δ : ℝ, 0 < δ → I + J = A δ + B δ + C δ := by
    intro δ hδ
    set ψ : 𝓓(Ω, ℝ) := φ.mulContDiff (contDiff_const.sub (hβ δ)) with hψdef
    have hcoe : (ψ : E → ℝ) = fun x ↦ (φ : E → ℝ) x * (1 - punctureBump a δ x) := rfl
    have hzero : ∀ x ∈ ball a δ, (ψ : E → ℝ) x = 0 := fun x hx ↦ by
      rw [hcoe]
      simp [punctureBump_eq_one hδ (le_of_lt (mem_ball.1 hx))]
    have hsupp : tsupport (ψ : E → ℝ) ⊆ (ball a δ)ᶜ :=
      closure_minimal (fun x hx hmem ↦ hx (hzero x hmem)) isOpen_ball.isClosed_compl
    have key := integral_fderiv_smul_eq_neg_integral_smul_apply hf hw ψ
      (fun x hx ↦ hfd x (ψ.tsupport_subset hx)
        fun hxa ↦ hsupp hx (hxa ▸ mem_ball_self hδ)) v
    have hderiv : ∀ x, fderiv ℝ (ψ : E → ℝ) x v
        = fderiv ℝ (φ : E → ℝ) x v - fderiv ℝ (φ : E → ℝ) x v * punctureBump a δ x
          - (φ : E → ℝ) x * fderiv ℝ (punctureBump a δ) x v := by
      intro x
      have h1 : HasFDerivAt (φ : E → ℝ) (fderiv ℝ (φ : E → ℝ) x) x :=
        (φ.contDiff.differentiable (by simp) x).hasFDerivAt
      have h2 : HasFDerivAt (punctureBump a δ) (fderiv ℝ (punctureBump a δ) x) x :=
        ((hβ δ).differentiable (by simp) x).hasFDerivAt
      have h3 := h1.fun_mul (h2.const_sub (1 : ℝ))
      rw [hcoe, h3.fderiv]
      simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
      ring
    have e1 : ∫ x, fderiv ℝ (ψ : E → ℝ) x v • f x ∂μ = I - A δ - B δ := by
      have hfun : (fun x ↦ fderiv ℝ (ψ : E → ℝ) x v • f x)
          = fun x ↦ (fderiv ℝ (φ : E → ℝ) x v • f x
            - (fderiv ℝ (φ : E → ℝ) x v * punctureBump a δ x) • f x)
            - ((φ : E → ℝ) x * fderiv ℝ (punctureBump a δ) x v) • f x := by
        funext x; rw [hderiv x, sub_smul, sub_smul]
      have i1 : Integrable (fun x ↦ fderiv ℝ (φ : E → ℝ) x v • f x) μ :=
        hint (φ.fderivApply v)
      have i2 : Integrable
          (fun x ↦ (fderiv ℝ (φ : E → ℝ) x v * punctureBump a δ x) • f x) μ :=
        hint ((φ.fderivApply v).mulContDiff (hβ δ))
      have i3 : Integrable
          (fun x ↦ ((φ : E → ℝ) x * fderiv ℝ (punctureBump a δ) x v) • f x) μ :=
        hint (φ.mulContDiff (hβ' δ))
      have i12 : Integrable (fun x ↦ fderiv ℝ (φ : E → ℝ) x v • f x
          - (fderiv ℝ (φ : E → ℝ) x v * punctureBump a δ x) • f x) μ := i1.sub i2
      rw [hfun, integral_sub i12 i3, integral_sub i1 i2]
    have e2 : ∫ x, (ψ : E → ℝ) x • w x v ∂μ = J - C δ := by
      have hfun : (fun x ↦ (ψ : E → ℝ) x • w x v)
          = fun x ↦ (φ : E → ℝ) x • w x v - ((φ : E → ℝ) x * punctureBump a δ x) • w x v := by
        funext x; rw [hcoe]; simp [mul_sub, sub_smul]
      have i1 : Integrable (fun x ↦ (φ : E → ℝ) x • w x v) μ := hintw φ
      have i2 : Integrable (fun x ↦ ((φ : E → ℝ) x * punctureBump a δ x) • w x v) μ :=
        hintw (φ.mulContDiff (hβ δ))
      rw [hfun, integral_sub i1 i2]
    rw [e1, e2] at key
    have h0 : (I - A δ - B δ) - -(J - C δ) = 0 := sub_eq_zero_of_eq key
    have h1 : I + J - (A δ + B δ + C δ) = 0 := by rw [← h0]; abel
    exact sub_eq_zero.1 h1
  -- Almost every point differs from the singular one.
  have hae : ∀ᵐ x ∂μ, x ≠ a := Measure.ae_ne μ a
  have hvanish : ∀ x : E, x ≠ a →
      ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧ punctureBump a δ x = 0 := by
    intro x hx
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < dist x a / 2 by
        simpa using dist_pos.2 hx))] with δ h1 h2
    simp only [mem_Iio] at h2
    exact ⟨h1, punctureBump_eq_zero h1 (by linarith)⟩
  -- The two error terms in which the cutoff is not differentiated vanish by dominated convergence.
  have hAlim : Tendsto A (𝓝[>] 0) (𝓝 0) := by
    rw [hAdef, show (0 : F) = ∫ (_ : E), (0 : F) ∂μ by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖fderiv ℝ (φ : E → ℝ) x v • f x‖)
      (Eventually.of_forall fun δ ↦
        (hint ((φ.fderivApply v).mulContDiff (hβ δ))).aestronglyMeasurable)
      (Eventually.of_forall fun δ ↦ Eventually.of_forall fun x ↦ ?_)
      (hint (φ.fderivApply v)).norm ?_
    · calc ‖(fderiv ℝ (φ : E → ℝ) x v * punctureBump a δ x) • f x‖
          = |fderiv ℝ (φ : E → ℝ) x v| * (|punctureBump a δ x| * ‖f x‖) := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
        _ ≤ |fderiv ℝ (φ : E → ℝ) x v| * (1 * ‖f x‖) := by
            gcongr
            exact abs_le.2 ⟨by linarith [punctureBump_nonneg (a := a) (δ := δ) (x := x)],
              punctureBump_le_one⟩
        _ = ‖fderiv ℝ (φ : E → ℝ) x v • f x‖ := by rw [norm_smul, Real.norm_eq_abs, one_mul]
    · filter_upwards [hae] with x hx
      refine Tendsto.congr' (EventuallyEq.symm ?_) tendsto_const_nhds
      filter_upwards [hvanish x hx] with δ hδ
      rw [hδ.2, mul_zero, zero_smul]
  have hClim : Tendsto C (𝓝[>] 0) (𝓝 0) := by
    rw [hCdef, show (0 : F) = ∫ (_ : E), (0 : F) ∂μ by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖(φ : E → ℝ) x • w x v‖)
      (Eventually.of_forall fun δ ↦ (hintw (φ.mulContDiff (hβ δ))).aestronglyMeasurable)
      (Eventually.of_forall fun δ ↦ Eventually.of_forall fun x ↦ ?_) (hintw φ).norm ?_
    · calc ‖((φ : E → ℝ) x * punctureBump a δ x) • w x v‖
          = |(φ : E → ℝ) x| * (|punctureBump a δ x| * ‖w x v‖) := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
        _ ≤ |(φ : E → ℝ) x| * (1 * ‖w x v‖) := by
            gcongr
            exact abs_le.2 ⟨by linarith [punctureBump_nonneg (a := a) (δ := δ) (x := x)],
              punctureBump_le_one⟩
        _ = ‖(φ : E → ℝ) x • w x v‖ := by rw [norm_smul, Real.norm_eq_abs, one_mul]
    · filter_upwards [hae] with x hx
      refine Tendsto.congr' (EventuallyEq.symm ?_) tendsto_const_nhds
      filter_upwards [hvanish x hx] with δ hδ
      rw [hδ.2, mul_zero, zero_smul]
  -- The term in which the cutoff is differentiated is `O(δ⁻¹ ∫_{B(a,3δ)} ‖f‖)`.
  have h3 : Tendsto (fun δ : ℝ ↦ 3 * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun δ : ℝ ↦ 3 * δ) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_const_mul (3 : ℝ)).tendsto (0 : ℝ)
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_pos three_pos (mem_Ioi.1 hδ)
  have hR : Tendsto (fun δ : ℝ ↦ δ⁻¹ * ∫ x in ball a (3 * δ), ‖f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
    have h := (hlim.comp h3).const_mul (3 : ℝ)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    simp only [Function.comp_apply]
    rw [mul_inv, ← mul_assoc, ← mul_assoc]
    norm_num
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 3 * δ ≤ r := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < r / 3 by positivity))]
      with δ hδ
    simp only [mem_Iio] at hδ
    linarith
  have hBlim : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hR.const_mul (M * (K * ‖v‖)))
    filter_upwards [self_mem_nhdsWithin, hsmall] with δ hδ hδr
    replace hδ : (0 : ℝ) < δ := hδ
    have hfball : IntegrableOn f (ball a (3 * δ)) μ :=
      (hf.integrableOn_compact_subset
        ((closedBall_subset_closedBall hδr).trans hrsub) (isCompact_closedBall a (3 * δ))).mono_set
        ball_subset_closedBall
    have hb : ∀ x, ‖((φ : E → ℝ) x * fderiv ℝ (punctureBump a δ) x v) • f x‖
        ≤ M * (K * ‖v‖) * δ⁻¹ * (ball a (3 * δ)).indicator (fun y ↦ ‖f y‖) x := by
      intro x
      by_cases hx : x ∈ ball a (3 * δ)
      · rw [indicator_of_mem hx]
        have hφ : |(φ : E → ℝ) x| ≤ M := by simpa [Real.norm_eq_abs] using hM x
        have hd : |fderiv ℝ (punctureBump a δ) x v| ≤ K * ‖v‖ * δ⁻¹ := by
          have h1 : ‖fderiv ℝ (punctureBump a δ) x v‖
              ≤ ‖fderiv ℝ (punctureBump a δ) x‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
          have h2 : ‖fderiv ℝ (punctureBump a δ) x‖ ≤ K / δ := hK a δ hδ x
          rw [Real.norm_eq_abs] at h1
          calc |fderiv ℝ (punctureBump a δ) x v| ≤ ‖fderiv ℝ (punctureBump a δ) x‖ * ‖v‖ := h1
            _ ≤ (K / δ) * ‖v‖ := by gcongr
            _ = K * ‖v‖ * δ⁻¹ := by ring
        calc ‖((φ : E → ℝ) x * fderiv ℝ (punctureBump a δ) x v) • f x‖
            = |(φ : E → ℝ) x| * |fderiv ℝ (punctureBump a δ) x v| * ‖f x‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul]
          _ ≤ M * (K * ‖v‖ * δ⁻¹) * ‖f x‖ := by gcongr
          _ = M * (K * ‖v‖) * δ⁻¹ * ‖f x‖ := by ring
      · rw [indicator_of_notMem hx, mul_zero]
        rw [mem_ball, not_lt] at hx
        rw [fderiv_punctureBump_eq_zero hδ (by linarith)]
        simp
    have hbnd := norm_integral_le_mul_setIntegral_norm (μ := μ)
      (hint (φ.mulContDiff (hβ' δ))) hfball measurableSet_ball hb
    calc ‖B δ‖ ≤ M * (K * ‖v‖) * δ⁻¹ * ∫ x in ball a (3 * δ), ‖f x‖ ∂μ := hbnd
      _ = M * (K * ‖v‖) * (δ⁻¹ * ∫ x in ball a (3 * δ), ‖f x‖ ∂μ) := by ring
  -- Conclude: the constant `I + J` is the limit of a family tending to zero.
  have hsum : Tendsto (fun δ : ℝ ↦ A δ + B δ + C δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hAlim.add hBlim).add hClim
  have hconst : Tendsto (fun _ : ℝ ↦ I + J) (𝓝[>] 0) (𝓝 0) :=
    hsum.congr' (by filter_upwards [self_mem_nhdsWithin] with δ hδ using (hid δ hδ).symm)
  have hIJ : I + J = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  exact eq_neg_of_add_eq_zero_left hIJ

/-- **The removable singularity lemma along a single direction.** Under the hypotheses of
`hasWeakFDerivOn_of_hasFDerivAt_compl_singleton`, let $y$ be a tuple of length $n = 1$ whose
entry is $u \in E$. Then $x \mapsto w(x) u$ is the weak derivative of $f$ along $y$ on $\Omega$.

This is the form in which a Sobolev space indexed by multi-indices asks for a first-order
derivative. -/
theorem hasWeakIteratedLineDerivOn_of_hasFDerivAt_compl_singleton {n : ℕ} {y : Fin n → E} {u : E}
    (hn : n = 1) (hy : ∀ i, y i = u) (hf : LocallyIntegrableOn f Ω μ)
    (hw : LocallyIntegrableOn w Ω μ)
    (hfd : ∀ x ∈ (Ω : Set E), x ≠ a → HasFDerivAt f (w x) x)
    (hlim : Tendsto (fun δ : ℝ ↦ δ⁻¹ * ∫ x in ball a δ, ‖f x‖ ∂μ) (𝓝[>] 0) (𝓝 0)) :
    HasWeakIteratedLineDerivOn y f (fun x ↦ w x u) Ω μ := by
  subst hn
  have h := (hasWeakFDerivOn_of_hasFDerivAt_compl_singleton hf hw hfd hlim).lineDeriv y
  simpa [hy 0] using h


end RemovableSingularity

/-! ### A sufficient condition for the smallness hypothesis -/

section Smallness

open Module

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Scaling of the integral of a power.** Let $\mu$ be an additive Haar measure on $E$, let
$d = \dim E$, and let $s \in \mathbb{R}$ and $\delta > 0$. Then
$$\int_{B(0, \delta)} \|x\|^s \, d\mu(x) = \delta^d \, \delta^s \int_{B(0, 1)} \|x\|^s \,
  d\mu(x).$$

The integrand is homogeneous of degree $s$ and the measure is homogeneous of degree $d$. The
identity has no integrability hypothesis. -/
theorem setIntegral_norm_rpow_ball_zero {s δ : ℝ} (hδ : 0 < δ) :
    ∫ x in ball (0 : E) δ, ‖x‖ ^ s ∂μ
      = δ ^ finrank ℝ E * (δ ^ s * ∫ x in ball (0 : E) 1, ‖x‖ ^ s ∂μ) := by
  have hne : (δ : ℝ) ^ finrank ℝ E ≠ 0 := by positivity
  have h := Measure.setIntegral_comp_smul_of_pos μ (fun y : E ↦ ‖y‖ ^ s) (ball (0 : E) 1) hδ
  rw [smul_unitBall_of_pos hδ] at h
  have hlhs : ∫ x in ball (0 : E) 1, ‖δ • x‖ ^ s ∂μ
      = δ ^ s * ∫ x in ball (0 : E) 1, ‖x‖ ^ s ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ, Real.mul_rpow hδ.le (norm_nonneg x)]
  rw [hlhs, smul_eq_mul] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Let $\mu$ be an additive Haar measure on $E$ with $d = \dim E \ge 1$, and let $s > -d$. Then
$x \mapsto \|x\|^s$ is integrable on the ball $B(0, t)$ for every $t \in \mathbb{R}$. -/
theorem integrableOn_norm_rpow_ball_zero (hd : 1 ≤ finrank ℝ E) {s : ℝ}
    (hs : -(finrank ℝ E : ℝ) < s) (t : ℝ) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ s) (ball (0 : E) t) μ := by
  refine integrableOn_ball_of_norm_le_rpow hd (C := 1) (α := -s) (by linarith)
    (Eventually.of_forall fun x ↦ ?_) (measurable_norm.pow measurable_const).aestronglyMeasurable
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) s), one_mul, neg_neg]

/-- **A sufficient condition for the smallness hypothesis** of
`hasWeakFDerivOn_of_hasFDerivAt_compl_singleton`. Let $\mu$ be an additive Haar measure on $E$
with $d = \dim E \ge 1$. Let $f : E \to F$ be almost everywhere strongly measurable, and let
$R > 0$, $C \in \mathbb{R}$ and $s > 1 - d$ be such that $\|f(x)\| \le C \|x\|^s$ for all
$x \in B(0, R)$. Then
$$\frac{1}{\delta} \int_{B(0, \delta)} \|f\| \, d\mu \to 0 \qquad \text{as } \delta \to 0^+.$$

Every radial singularity milder than $\|x\|^{1-d}$ satisfies the hypothesis. In particular every
logarithmic singularity does, since $|\log \|x\||^m \le C \|x\|^{-\varepsilon}$ near the origin
for every $\varepsilon > 0$. The statement is at the origin because a radial singularity sits
there; the general case follows by translation, since the measure is invariant under
translations. -/
theorem tendsto_inv_mul_setIntegral_norm_ball_zero (hd : 1 ≤ finrank ℝ E) {f : E → F} {C s R : ℝ}
    (hR : 0 < R) (hs : 1 - (finrank ℝ E : ℝ) < s) (hmeas : AEStronglyMeasurable f μ)
    (hle : ∀ x ∈ ball (0 : E) R, ‖f x‖ ≤ C * ‖x‖ ^ s) :
    Tendsto (fun δ : ℝ ↦ δ⁻¹ * ∫ x in ball (0 : E) δ, ‖f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hd' : (1 : ℝ) ≤ (finrank ℝ E : ℝ) := mod_cast hd
  have hsd : -(finrank ℝ E : ℝ) < s := by linarith
  have hq : 0 < (finrank ℝ E : ℝ) + s - 1 := by linarith
  set C' : ℝ := max C 0 with hC'def
  have hle' : ∀ x ∈ ball (0 : E) R, ‖f x‖ ≤ C' * ‖x‖ ^ s := fun x hx ↦
    le_trans (hle x hx)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg x) s))
  set G : ℝ := ∫ x in ball (0 : E) 1, ‖x‖ ^ s ∂μ with hGdef
  have hcmp : ∀ δ : ℝ, 0 < δ → δ ≤ R →
      δ⁻¹ * ∫ x in ball (0 : E) δ, ‖f x‖ ∂μ ≤ C' * G * δ ^ ((finrank ℝ E : ℝ) + s - 1) := by
    intro δ hδ hδR
    have hsub : ball (0 : E) δ ⊆ ball (0 : E) R := ball_subset_ball hδR
    have hpow : IntegrableOn (fun x : E ↦ C' * ‖x‖ ^ s) (ball (0 : E) δ) μ :=
      (integrableOn_norm_rpow_ball_zero hd hsd δ).const_mul C'
    have hfint : IntegrableOn f (ball (0 : E) δ) μ := by
      refine Integrable.mono' hpow hmeas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using hle' x (hsub hx)
    have hint : ∫ x in ball (0 : E) δ, ‖f x‖ ∂μ ≤ C' * (δ ^ finrank ℝ E * (δ ^ s * G)) := by
      rw [hGdef, ← setIntegral_norm_rpow_ball_zero hδ, ← integral_const_mul]
      refine integral_mono_ae hfint.norm hpow ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using hle' x (hsub hx)
    have hpow2 : δ ^ finrank ℝ E * δ ^ s * δ⁻¹ = δ ^ ((finrank ℝ E : ℝ) + s - 1) := by
      rw [← Real.rpow_natCast δ (finrank ℝ E), ← Real.rpow_neg_one δ, ← Real.rpow_add hδ,
        ← Real.rpow_add hδ]
      ring_nf
    calc δ⁻¹ * ∫ x in ball (0 : E) δ, ‖f x‖ ∂μ
        ≤ δ⁻¹ * (C' * (δ ^ finrank ℝ E * (δ ^ s * G))) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = C' * G * δ ^ ((finrank ℝ E : ℝ) + s - 1) := by rw [← hpow2]; ring
  refine squeeze_zero' (g := fun δ : ℝ ↦ C' * G * δ ^ ((finrank ℝ E : ℝ) + s - 1)) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    replace hδ : (0 : ℝ) < δ := hδ
    exact mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_ball fun x _ ↦ norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hR)] with δ hδ hδR
    exact hcmp δ hδ (le_of_lt hδR)
  · have hc := (Real.continuousAt_rpow_const (0 : ℝ) ((finrank ℝ E : ℝ) + s - 1)
      (Or.inr hq.le)).tendsto
    rw [Real.zero_rpow (ne_of_gt hq)] at hc
    simpa using (hc.mono_left nhdsWithin_le_nhds).const_mul (C' * G)


/-- The smallness criterion `tendsto_inv_mul_setIntegral_norm_ball_zero` with the bound required off
the origin only. Let $\mu$ be an additive Haar measure on $E$ with $d = \dim E \ge 1$. Let
$f : E \to F$ be almost everywhere strongly measurable, and let $R > 0$, $C \in \mathbb{R}$ and
$s > 1 - d$ be such that $\|f(x)\| \le C \|x\|^s$ for all $x \in B(0, R)$ with $x \neq 0$. Then
$\delta^{-1} \int_{B(0, \delta)} \|f\| \, d\mu \to 0$ as $\delta \to 0^+$. -/
theorem tendsto_inv_mul_setIntegral_norm_ball_zero_of_ne (hd : 1 ≤ finrank ℝ E)
    {f : E → F} {C s R : ℝ} (hR : 0 < R) (hs : 1 - (finrank ℝ E : ℝ) < s)
    (hmeas : AEStronglyMeasurable f μ) (hle : ∀ x ∈ ball (0 : E) R, x ≠ 0 → ‖f x‖ ≤ C * ‖x‖ ^ s) :
    Tendsto (fun δ : ℝ ↦ δ⁻¹ * ∫ x in ball (0 : E) δ, ‖f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  classical
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h0 : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]
    simp
  set f' : E → F := fun x ↦ if x = 0 then 0 else f x with hf'
  have hff' : f =ᵐ[μ] f' := h0.mono fun x hx ↦ by simp [hf', hx]
  have hmeas' : AEStronglyMeasurable f' μ := hmeas.congr hff'
  have hle' : ∀ x ∈ ball (0 : E) R, ‖f' x‖ ≤ max C 0 * ‖x‖ ^ s := fun x hx ↦ by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp only [hf', ite_true, norm_zero]
      positivity
    · simp only [hf', hx0, ite_false]
      exact (hle x hx hx0).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (norm_nonneg _) _))
  have h := tendsto_inv_mul_setIntegral_norm_ball_zero hd hR hs hmeas' hle'
  refine h.congr fun δ ↦ ?_
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae (hff'.symm.mono fun x hx ↦ by simp only [hx]))

end Smallness

/-!
### The radial powers $|x|^\lambda$ on $\mathbb{R}^d$: all weak derivatives on a ball

For $\lambda > k - d$, the classical derivatives $D^n |\cdot|^\lambda$ with $n \le k$ exist off the
origin and are $O(|x|^{\lambda - n})$. They are the weak derivatives of $|x|^\lambda$ on every ball
about the origin: the singularity at the origin is removable
(`hasWeakIteratedLineDerivOn_of_hasFDerivAt_compl_singleton`), because $\lambda - n > 1 - d$. This
is the computation behind Example 7.2.5 of [han2009theoretical].
-/

section RadialPower

open Module

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- Let $d > 0$ and $q > -d$. Then $x \mapsto |x|^q$ is integrable on the ball
$B(0, t) \subseteq \mathbb{R}^d$ for every $t \in \mathbb{R}$. -/
theorem integrableOn_normRpow (hd : 0 < d) {q : ℝ} (hq : -(d : ℝ) < q) (t : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q) (ball 0 t) volume := by
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  refine integrableOn_norm_rpow_ball_zero (by omega) ?_ t
  rw [hfr]
  exact hq

/-- Let $d > 0$, $\lambda \in \mathbb{R}$, $n \in \mathbb{N}$, and let $y$ be a tuple of $n$ vectors
of $\mathbb{R}^d$. Then $x \mapsto D^n |\cdot|^\lambda(x)(y)$ is almost everywhere strongly
measurable on $\mathbb{R}^d$.

The function is continuous off the origin, which is a null set. -/
theorem aestronglyMeasurable_iteratedFDeriv_normRpow_apply (hd : 0 < d) (lam : ℝ) (n : ℕ)
    (y : Fin n → 𝔼) :
    AEStronglyMeasurable (fun x : 𝔼 ↦ iteratedFDeriv ℝ n (fun z : 𝔼 ↦ ‖z‖ ^ lam) x y) volume := by
  have hfr : finrank ℝ 𝔼 = d := finrank_euclideanSpace_fin
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfr]; exact hd)
  have hcont : ContinuousOn (fun x : 𝔼 ↦ iteratedFDeriv ℝ n (fun z : 𝔼 ↦ ‖z‖ ^ lam) x y) {0}ᶜ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ 𝔼) ℝ y).continuous.comp_continuousOn
      (ContinuousOn.continuousOn_iteratedFDeriv (contDiffOn_normRpow lam n)
        isOpen_compl_singleton le_rfl)
  have h := hcont.aestronglyMeasurable (μ := volume) isOpen_compl_singleton.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem] at h
  rw [ae_iff]
  simp

/-- Let $\lambda \in \mathbb{R}$, $n \in \mathbb{N}$, and let $y$ be a tuple of $n$ vectors of
$\mathbb{R}^d$. There is a constant $C \ge 0$, which depends on $y$, such that
$$\|D^n |\cdot|^\lambda(x)(y)\| \le C |x|^{\lambda - n} \qquad \text{for all } x \neq 0.$$
-/
theorem exists_norm_iteratedFDeriv_normRpow_apply_le (lam : ℝ) (n : ℕ) (y : Fin n → 𝔼) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : 𝔼, x ≠ 0 →
      ‖iteratedFDeriv ℝ n (fun z : 𝔼 ↦ ‖z‖ ^ lam) x y‖ ≤ C * ‖x‖ ^ (lam - n) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_normRpow_le (E := 𝔼) lam n
  refine ⟨C * ∏ i, ‖y i‖, by positivity, fun x hx ↦ ?_⟩
  calc ‖iteratedFDeriv ℝ n (fun z : 𝔼 ↦ ‖z‖ ^ lam) x y‖
      ≤ ‖iteratedFDeriv ℝ n (fun z : 𝔼 ↦ ‖z‖ ^ lam) x‖ * ∏ i, ‖y i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ C * ‖x‖ ^ (lam - n) * ∏ i, ‖y i‖ :=
        mul_le_mul_of_nonneg_right (hC x hx) (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)
    _ = C * (∏ i, ‖y i‖) * ‖x‖ ^ (lam - n) := by ring

/-- Let $d > 0$, $n \in \mathbb{N}$ and $\lambda > n - d$, and let $y$ be a tuple of $n$ vectors of
$\mathbb{R}^d$. Then $x \mapsto D^n |\cdot|^\lambda(x)(y)$ is integrable on the ball $B(0, t)$
for every $t \in \mathbb{R}$. -/
theorem integrableOn_iteratedFDeriv_normRpow_apply (hd : 0 < d) {lam : ℝ} {n : ℕ}
    (hlam : (n : ℝ) - d < lam) (y : Fin n → 𝔼) (t : ℝ) :
    IntegrableOn (fun x : 𝔼 ↦ iteratedFDeriv ℝ n (fun z : 𝔼 ↦ ‖z‖ ^ lam) x y) (ball 0 t)
      volume := by
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedFDeriv_normRpow_apply_le (d := d) lam n y
  refine Integrable.mono' ((integrableOn_normRpow hd (q := lam - n) (by linarith) t).const_mul C)
    (aestronglyMeasurable_iteratedFDeriv_normRpow_apply hd lam n y).restrict ?_
  have hfr : finrank ℝ 𝔼 = d := finrank_euclideanSpace_fin
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfr]; exact hd)
  have h0 : ∀ᵐ x : 𝔼 ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_of_ae h0] with x hx
  exact hC x hx

/-- **The weak derivatives of $|x|^\lambda$ of every order $n \le k$ on a ball.** Let $d > 0$,
$k \in \mathbb{N}$, $\lambda > k - d$ and $t \in \mathbb{R}$. Then for every $n \le k$ and every
tuple $y$ of $n$ vectors of $\mathbb{R}^d$, the function $x \mapsto D^n |\cdot|^\lambda(x)(y)$
is the weak derivative of $x \mapsto |x|^\lambda$ along $y$ on the ball $B(0, t)$.

Here $D^n |\cdot|^\lambda$ is the classical derivative `iteratedFDeriv`, which exists off the
origin; its value at the origin does not matter. The proof is by induction on $n$ through the
composition rule `HasWeakIteratedLineDerivOn.cons`. The derivative of order $n + 1$ along
$z :: y$ is the first-order weak derivative in the direction $z$ of the derivative of order $n$
along $y$. The singularity of the latter at the origin is removable
(`hasWeakIteratedLineDerivOn_of_hasFDerivAt_compl_singleton`), because it is
$O(|x|^{\lambda - n})$ with $\lambda - n > 1 - d$. -/
theorem hasWeakIteratedLineDerivOn_iteratedFDeriv_normRpow (hd : 0 < d) {lam : ℝ} {k : ℕ}
    (hlam : (k : ℝ) - d < lam) (t : ℝ) :
    ∀ n ≤ k, ∀ y : Fin n → 𝔼,
      HasWeakIteratedLineDerivOn y (fun x : 𝔼 ↦ ‖x‖ ^ lam)
        (fun x ↦ iteratedFDeriv ℝ n (fun z : 𝔼 ↦ ‖z‖ ^ lam) x y) ⟨ball 0 t, isOpen_ball⟩
        volume := by
  have hfr : finrank ℝ 𝔼 = d := finrank_euclideanSpace_fin
  have hnt : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfr]; exact hd)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set v : 𝔼 → ℝ := fun z ↦ ‖z‖ ^ lam with hv
  intro n hn
  induction n with
  | zero =>
    intro y
    have h0 : (fun x ↦ iteratedFDeriv ℝ 0 v x y) = v := by
      funext x
      simp [iteratedFDeriv_zero_apply]
    rw [h0]
    exact HasWeakIteratedLineDerivOn.of_length_eq_zero rfl y
      (integrableOn_normRpow hd (q := lam) (by linarith) t).locallyIntegrableOn
  | succ n ih =>
    intro y
    have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
    set z := y 0 with hz
    set y' := Fin.tail y with hy'
    rw [hy]
    refine HasWeakIteratedLineDerivOn.cons (ih (by omega) y') ?_
    -- the first-order weak derivative of `D^n v (·) y'` in the direction `z`
    set w' : 𝔼 → ℝ := fun x ↦ iteratedFDeriv ℝ n v x y' with hw'
    set W : 𝔼 → 𝔼 →L[ℝ] ℝ := fun x ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ 𝔼) ℝ y').comp
        (fderiv ℝ (iteratedFDeriv ℝ n v) x) with hW
    have hWz : ∀ x, W x z = iteratedFDeriv ℝ (n + 1) v x (Fin.cons z y') := fun x ↦ by
      rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
      rfl
    have hWnorm : ∀ x, ‖W x‖ ≤ ‖iteratedFDeriv ℝ (n + 1) v x‖ * (∏ i, ‖y' i‖) := fun x ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
      rw [hW]
      simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
      calc ‖fderiv ℝ (iteratedFDeriv ℝ n v) x h y'‖
          ≤ ‖fderiv ℝ (iteratedFDeriv ℝ n v) x h‖ * (∏ i, ‖y' i‖) :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ (iteratedFDeriv ℝ n v) x‖ * ‖h‖ * (∏ i, ‖y' i‖) :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
              (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ (n + 1) v x‖ * (∏ i, ‖y' i‖) * ‖h‖ := by
            rw [norm_fderiv_iteratedFDeriv]; ring
    have hWcont : ContinuousOn W {0}ᶜ := by
      have h1 : ContinuousOn (fderiv ℝ (iteratedFDeriv ℝ n v)) {0}ᶜ := by
        rw [fderiv_iteratedFDeriv]
        exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ 𝔼) ℝ).continuous
          |>.comp_continuousOn (ContinuousOn.continuousOn_iteratedFDeriv
            (contDiffOn_normRpow lam (n + 1)) isOpen_compl_singleton le_rfl)
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ 𝔼) ℝ y').compL ℝ 𝔼 _ ℝ
        |>.continuous.comp_continuousOn h1)
    have h0ae : ∀ᵐ x : 𝔼 ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simp
    have hWmeas : AEStronglyMeasurable W volume := by
      have h := hWcont.aestronglyMeasurable (μ := volume) isOpen_compl_singleton.measurableSet
      rwa [Measure.restrict_eq_self_of_ae_mem] at h
    obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_normRpow_le (E := 𝔼) lam (n + 1)
    have hnk : ((n : ℝ) + 1) ≤ k := by exact_mod_cast hn
    have hWint : IntegrableOn W (ball 0 t) volume := by
      refine Integrable.mono' ((integrableOn_normRpow hd (q := lam - (n + 1)) (by linarith) t)
        |>.const_mul (C * ∏ i, ‖y' i‖)) hWmeas.restrict ?_
      filter_upwards [ae_restrict_of_ae h0ae] with x hx
      calc ‖W x‖ ≤ ‖iteratedFDeriv ℝ (n + 1) v x‖ * (∏ i, ‖y' i‖) := hWnorm x
        _ ≤ C * ‖x‖ ^ (lam - (n + 1 : ℕ)) * (∏ i, ‖y' i‖) :=
            mul_le_mul_of_nonneg_right (hC x hx) (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)
        _ = C * (∏ i, ‖y' i‖) * ‖x‖ ^ (lam - (n + 1)) := by push_cast; ring
    have hfd : ∀ x ∈ ((⟨ball 0 t, isOpen_ball⟩ : Opens 𝔼) : Set 𝔼), x ≠ 0 →
        HasFDerivAt w' (W x) x := fun x _ hx ↦ by
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n v) x :=
        ((contDiffOn_normRpow lam (n + 1)).contDiffAt
          (isOpen_compl_singleton.mem_nhds hx)).differentiableAt_iteratedFDeriv
          (by exact_mod_cast Nat.lt_succ_self n)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ 𝔼) ℝ y').hasFDerivAt.comp x
        hdiff.hasFDerivAt
    obtain ⟨C', -, hC'⟩ := exists_norm_iteratedFDeriv_normRpow_apply_le (d := d) lam n y'
    have hlim : Tendsto (fun δ : ℝ ↦ δ⁻¹ * ∫ x in ball (0 : 𝔼) δ, ‖w' x‖) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_mul_setIntegral_norm_ball_zero_of_ne (by omega) (R := 1) one_pos
        (s := lam - n) (by rw [hfr]; linarith)
        (aestronglyMeasurable_iteratedFDeriv_normRpow_apply hd lam n y')
        fun x _ hx ↦ hC' x hx
    have key := hasWeakIteratedLineDerivOn_of_hasFDerivAt_compl_singleton (a := (0 : 𝔼))
      (y := ![z]) (u := z) rfl (fun i ↦ by fin_cases i; rfl)
      (ih (by omega) y').locallyIntegrableOn_weakDeriv hWint.locallyIntegrableOn hfd hlim
    refine key.congr_ae (EventuallyEq.refl _ _) (Eventually.of_forall fun x ↦ ?_)
    exact hWz x

end RadialPower
