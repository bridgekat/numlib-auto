/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Numlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.ChartGraph
import Numlib.Analysis.Sobolev.Boundary.Trace.Data
import Numlib.MeasureTheory.Integral.IntegrableOn
import Numlib.MeasureTheory.Integral.IntervalIntegral

/-!
# The divergence theorem on the region above a graph

Let $g : \mathbb{R}^d \to \mathbb{R}$ be of class $C^1$, and let $\Omega = \{y \in \mathbb{R}^{d+1}
: y_{d+1} > g(y')\}$ be the region above its graph, where $y' = (y_1, \dots, y_d)$. For a vector
field $F : \mathbb{R}^{d+1} \to \mathbb{R}^{d+1}$ of class $C^1(\overline{\Omega})$ with compact
support, this file proves
$$\int_\Omega \operatorname{div} F \, dy = \int_{\mathbb{R}^d} \bigl\langle F(x', g(x')), (\nabla
  g(x'), -1) \bigr\rangle \, dx'.$$
The right-hand side is $\int_{\partial\Omega} \langle F, \nu \rangle \, d\sigma$ for the surface
measure with density $\sqrt{1 + |\nabla g|^2}$ and the outward normal
$\nu = (\nabla g, -1) / \sqrt{1 + |\nabla g|^2}$ of
`Numlib.Analysis.Sobolev.Boundary.Lipschitz.GraphMeasure`, because the two square roots cancel. The
results here are stated with the explicit integrals over $\mathbb{R}^d$, so that this file does not
depend on that module. The formula is then transported to the region above a graph after a rigid
motion $T$, and to a graph chart $(T, g)$ of a domain for a field supported in the chart ball. These
are the inputs of the divergence theorem on a bounded $C^1$ domain,
`IsContDiffDomain.integral_div_eq` in `Numlib.Analysis.Sobolev.Boundary.Lipschitz.ContDiffDomain`.
The result is Theorem 1.5.3.1 of [grisvard2011elliptic] in this setting; see also Evans, *Partial
Differential Equations*, Appendix C.2, [han2009theoretical] §7.6, and [brezis2011functional] §9.5,
Example 4.

## Main results

* `EuclideanSpace.integral_div_eq_zero_of_hasCompactSupport`: the integral of the divergence of a
  differentiable compactly supported field with integrable derivative is zero. It follows from the
  same fact for a directional derivative, `integral_fderiv_apply_eq_zero_of_hasCompactSupport` in
  `Numlib.Analysis.Calculus.LineDeriv.IntegrationByParts`.
* `EuclideanSpace.integral_epigraph_eq`: Fubini's theorem on $\Omega$, $\int_\Omega h =
  \int_{\mathbb{R}^d} \int_{g(x')}^\infty h(x', t) \, dt \, dx'$.
* `EuclideanSpace.integral_fderiv_last_epigraph`: $\int_\Omega \partial_{d+1} f =
  -\int_{\mathbb{R}^d} f(x', g(x')) \, dx'$.
* `EuclideanSpace.integral_fderiv_castSucc_epigraph`: $\int_\Omega \partial_i f =
  \int_{\mathbb{R}^d} f(x', g(x')) \, \partial_i g(x') \, dx'$ for $i \le d$.
* `EuclideanSpace.integral_div_epigraph`: the divergence theorem on $\Omega$.
* `EuclideanSpace.integral_div_graphEpigraph`: the divergence theorem on the region above a graph
  after a rigid motion.
* `IsBoundaryGraphAt.integral_div_eq_of_tsupport_subset`: the divergence theorem in a graph chart of
  a domain, for a field supported in the chart ball.

## Proof outline

The proof uses no Piola identity, no area formula and no Hausdorff measure. It applies Fubini's
theorem along the last coordinate. For the last component of $F$, it applies the fundamental theorem
of calculus on each vertical line. For a horizontal derivative $\partial_i$, it applies **Leibniz's
rule with a moving lower limit**. The substitution $t = g(x') + s$ straightens the lower limit: the
function $H(x') = \int_0^\infty f(x', g(x') + s) \, ds$ is differentiable by dominated
differentiation, because the derivative of the integrand is bounded by $M (1 + \|Dg\|)$ on $[0, R]$
and vanishes beyond, uniformly in $x'$. Its derivative is
$$\partial_i H(x') = \int_{g(x')}^\infty \partial_i f(x', t) \, dt + \partial_i g(x')
  \int_{g(x')}^\infty \partial_{d+1} f(x', t) \, dt.$$
The function $H$ has compact support, so $\int \partial_i H = 0$. The first term integrates over
$x'$ to $\int_\Omega \partial_i f$, and the second integral is $-f(x', g(x'))$ by the fundamental
theorem of calculus.

## Notation

* `EuclideanSpace.snocLast x' t`: the point $(x', t) \in \mathbb{R}^{d+1}$ with first coordinates
  $x' \in \mathbb{R}^d$ and last coordinate $t$; `EuclideanSpace.init y` is $y'$.
* `EuclideanSpace.epigraph g`: the region $\Omega$ above the graph of $g$.
* `EuclideanSpace.single (Fin.last d) 1` is the last basis vector $e_{d+1}$, and
  `EuclideanSpace.single i.castSucc 1` for `i : Fin d` is the horizontal basis vector $e_i$. The
  derivative $\partial_i f(y)$ is `fderiv ℝ f y` applied to $e_i$.

## Implementation notes

* The regularity hypotheses are `HasCompactSupport f`, `ContinuousOn f (closure (epigraph g))` and
  `ContDiffOnClosure ℝ 1 f (epigraph g)`, which together say that $f \in C^1(\overline{\Omega})$ has
  compact support. These suffice because the one-dimensional fundamental theorem of calculus needs
  only continuity on the closed interval and a derivative on the open interval, and dominated
  differentiation needs only a bound on the derivative over the support
  (`ContDiffOnClosure.exists_norm_fderiv_le_of_hasCompactSupport`). So the Green formulas of the
  textbooks for $C^1(\overline{\Omega})$ follow without an extension theorem from
  $C^1(\overline{\Omega})$ to $C^1(\mathbb{R}^{d+1})$.
* The class $C^1(\overline{\Omega})$ is local on the support
  (`ContDiffOnClosure.congr_set_of_tsupport_subset`). This moves a field supported in a chart ball
  from $\Omega$ to the region above the graph in the whole space.
* The region $\Omega$ lies *above* the graph, so the outward normal is
  $(\nabla g, -1) / \sqrt{1 + |\nabla g|^2}$, with last component negative.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

noncomputable section

section Integrability

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : Type*} [NormedAddCommGroup G]

end Integrability

/-! ### The integral of a derivative of a compactly supported function vanishes -/

section IntegralFDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

end IntegralFDeriv

/-- **The integral of the divergence of a compactly supported field vanishes.** Let
$F : \mathbb{R}^N \to \mathbb{R}^N$ be differentiable with compact support, and let its
derivative $DF$ be integrable. Then
$$\int_{\mathbb{R}^N} \operatorname{div} F \, dx = 0,$$
where $\operatorname{div} F = \sum_i \partial_i F_i$ is `EuclideanSpace.div F`. -/
theorem EuclideanSpace.integral_div_eq_zero_of_hasCompactSupport {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hF : Differentiable ℝ F)
    (hFc : HasCompactSupport F) (hF' : Integrable (fderiv ℝ F)) : ∫ x, div F x = 0 := by
  have hcoord : ∀ i : Fin N, ∀ x,
      fderiv ℝ F x (EuclideanSpace.single i 1) i
        = fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := fun i x ↦ by
    have h := ((EuclideanSpace.proj i).hasFDerivAt.comp x (hF x).hasFDerivAt).fderiv
    rw [show (fun y ↦ F y i) = (EuclideanSpace.proj i) ∘ F from rfl, h]
    rfl
  have hint : ∀ i : Fin N,
      Integrable fun x ↦ fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := fun i ↦ by
    refine hF'.norm.mono' (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [← hcoord]
    refine (PiLp.norm_apply_le _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [PiLp.norm_single, norm_one, mul_one]
  simp only [div, hcoord]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (fun x ↦ (EuclideanSpace.proj i).differentiableAt.comp x (hF x))
    (hFc.comp_left (g := fun v ↦ v i) rfl) (hint i)

namespace EuclideanSpace

variable {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}

/-! ### Fubini on the epigraph -/

/-- **Fubini's theorem on the region above a graph.** Let $g : \mathbb{R}^d \to \mathbb{R}$ be
continuous, let $G$ be a real normed space, and let $h : \mathbb{R}^{d+1} \to G$ be integrable
on $\Omega = \{y : y_{d+1} > g(y')\}$. Then
$$\int_\Omega h(y) \, dy = \int_{\mathbb{R}^d} \int_{g(x')}^\infty h(x', t) \, dt \, dx'.$$
-/
theorem integral_epigraph_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hg : Continuous g) {h : EuclideanSpace ℝ (Fin (d + 1)) → G}
    (hh : IntegrableOn h (epigraph g)) :
    ∫ y in epigraph g, h y = ∫ x', ∫ t in Ioi (g x'), h (snocLast x' t) := by
  have hmeas := (isOpen_epigraph hg).measurableSet
  rw [← integral_indicator hmeas, integral_lastInit _ ((integrable_indicator_iff hmeas).2 hh)]
  refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
  simp only
  rw [← integral_indicator measurableSet_Ioi]
  congr 1
  funext t
  rw [← epigraph_preimage_snocLast x']
  exact (Set.indicator_comp_right (fun t ↦ snocLast x' t) (g := h)).symm

/-- **Fubini's theorem on the region above a graph, for the Lebesgue integral.** Let
$g : \mathbb{R}^d \to \mathbb{R}$ be continuous, and let $h : \mathbb{R}^{d+1} \to [0, \infty]$
be almost everywhere measurable on $\Omega = \{y : y_{d+1} > g(y')\}$. Then
$$\int_\Omega h(y) \, dy = \int_{\mathbb{R}^d} \int_{g(x')}^\infty h(x', t) \, dt \, dx'.$$
-/
theorem lintegral_epigraph_eq (hg : Continuous g) {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (epigraph g))) :
    ∫⁻ y in epigraph g, h y = ∫⁻ x', ∫⁻ t in Ioi (g x'), h (snocLast x' t) := by
  have hmeas := (isOpen_epigraph hg).measurableSet
  rw [← lintegral_indicator hmeas, lintegral_lastInit _ ((aemeasurable_indicator_iff hmeas).2 hh)]
  refine lintegral_congr fun x' ↦ ?_
  rw [← lintegral_indicator measurableSet_Ioi]
  congr 1
  funext t
  rw [← epigraph_preimage_snocLast x']
  exact (Set.indicator_comp_right (fun t ↦ snocLast x' t) (g := h)).symm

variable {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}

/-- Let $g : \mathbb{R}^d \to \mathbb{R}$ be continuous, and let
$f : \mathbb{R}^{d+1} \to \mathbb{R}$ be of class $C^1(\overline{\Omega})$ with compact support,
where $\Omega = \{y : y_{d+1} > g(y')\}$. Then for every $w \in \mathbb{R}^{d+1}$ the
directional derivative $y \mapsto Df(y) w$ is integrable on $\Omega$.

The derivative is bounded on $\Omega$
(`ContDiffOnClosure.exists_norm_fderiv_le_of_hasCompactSupport`), continuous on the open set
$\Omega$, and zero outside the compact support. -/
theorem integrableOn_fderiv_apply_epigraph (hg : Continuous g) (hfc : HasCompactSupport f)
    (hf₁ : ContDiffOnClosure ℝ 1 f (epigraph g)) (w : EuclideanSpace ℝ (Fin (d + 1))) :
    IntegrableOn (fun y ↦ fderiv ℝ f y w) (epigraph g) := by
  obtain ⟨M, hM⟩ := hf₁.exists_norm_fderiv_le_of_hasCompactSupport hfc
  refine integrableOn_of_forall_norm_le_of_eq_zero (isOpen_epigraph hg).measurableSet
    hfc.measure_lt_top.ne ?_ (M := M * ‖w‖) (fun y hy ↦ ?_) (fun y _ hy ↦ ?_)
  · exact ((hf₁.1.continuousOn_fderiv_of_isOpen (isOpen_epigraph hg) le_rfl).clm_apply
      continuousOn_const).aestronglyMeasurable (isOpen_epigraph hg).measurableSet
  · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hM y hy)
  · rw [fderiv_of_notMem_tsupport ℝ hy]; rfl

/-- Let $G$ be a normed group and let $f : \mathbb{R}^{d+1} \to G$ have compact support. Then for
every function $g : \mathbb{R}^d \to \mathbb{R}$, the composition $x' \mapsto f(x', g(x'))$ with
the graph map has compact support. -/
theorem hasCompactSupport_comp_snocLast_graph {G : Type*} [NormedAddCommGroup G]
    {f : EuclideanSpace ℝ (Fin (d + 1)) → G} (hfc : HasCompactSupport f) :
    HasCompactSupport fun x' ↦ f (snocLast x' (g x')) := by
  obtain ⟨R₀, hR₀⟩ := hfc.isBounded.subset_closedBall 0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀) fun x' hx' ↦ ?_
  have h1 : snocLast x' (g x') ∈ tsupport f := subset_tsupport _ hx'
  have h2 := hR₀ h1
  rw [Metric.mem_closedBall, dist_zero_right] at h2 ⊢
  have h3 := (norm_init_le (snocLast x' (g x'))).trans h2
  rwa [init_snocLast] at h3

/-! ### The vertical component: the fundamental theorem of calculus on the vertical lines -/

/-- **The fundamental theorem of calculus on a vertical line.** Let
$g : \mathbb{R}^d \to \mathbb{R}$ be continuous, and let $f : \mathbb{R}^{d+1} \to \mathbb{R}$
have compact support, be continuous on $\overline{\Omega}$ and be of class
$C^1(\overline{\Omega})$, where $\Omega = \{y : y_{d+1} > g(y')\}$. Let $M$ be a bound with
$\|Df(y)\| \le M$ for all $y \in \Omega$. Then for every $x' \in \mathbb{R}^d$,
$$\int_{g(x')}^\infty \partial_{d+1} f(x', t) \, dt = -f(x', g(x')).$$

The integrand vanishes beyond the support. The function $t \mapsto f(x', t)$ is continuous on
$[g(x'), R]$, because the closed half-line lies in $\overline{\Omega}$, and differentiable on
$(g(x'), R)$, so `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` applies. -/
theorem integral_Ioi_fderiv_last_eq (hg : Continuous g) (hfc : HasCompactSupport f)
    (hf₀ : ContinuousOn f (closure (epigraph g))) (hf₁ : ContDiffOnClosure ℝ 1 f (epigraph g))
    {M : ℝ} (hM : ∀ y ∈ epigraph g, ‖fderiv ℝ f y‖ ≤ M) (x' : EuclideanSpace ℝ (Fin d)) :
    ∫ t in Ioi (g x'), fderiv ℝ f (snocLast x' t) (EuclideanSpace.single (Fin.last d) 1)
      = -f (snocLast x' (g x')) := by
  obtain ⟨R₀, hR₀⟩ := hfc.isBounded.subset_closedBall 0
  set R : ℝ := max (g x') R₀ + 1 with hR
  have hgR : g x' ≤ R := by linarith [le_max_left (g x') R₀]
  have hline : Continuous fun t ↦ snocLast x' t :=
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_snocLast x' t).continuousAt
  have hout : ∀ t, R ≤ t → snocLast x' t ∉ tsupport f := fun t ht hmem ↦ by
    have h1 := hR₀ hmem
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 := abs_apply_last_le (snocLast x' t)
    rw [snocLast_apply_last] at h2
    have h3 : R₀ < t := by linarith [le_max_right (g x') R₀]
    linarith [le_abs_self t]
  have hmeas : AEStronglyMeasurable
      (fun t ↦ fderiv ℝ f (snocLast x' t) (EuclideanSpace.single (Fin.last d) 1))
      (volume.restrict (Ioi (g x'))) := by
    have h1 : ContinuousOn (fderiv ℝ f) (epigraph g) :=
      hf₁.1.continuousOn_fderiv_of_isOpen (isOpen_epigraph hg) le_rfl
    exact ((h1.comp hline.continuousOn fun t ht ↦ (snocLast_mem_epigraph x' t).2 ht).clm_apply
      continuousOn_const).aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ t ∈ Ioi (g x'),
      ‖fderiv ℝ f (snocLast x' t) (EuclideanSpace.single (Fin.last d) 1)‖ ≤ M := fun t ht ↦ by
    have h1 := hM _ ((snocLast_mem_epigraph x' t).2 ht)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    exact h1
  -- the integrand vanishes above `R`
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    (fun t ht ↦ by
      have ht' : R ≤ t := by
        rcases ht with ⟨ht1, ht2⟩
        by_contra h
        exact ht2 ⟨ht1, (not_le.1 h).le⟩
      rw [fderiv_of_notMem_tsupport ℝ (hout t ht')]
      rfl),
    ← intervalIntegral.integral_of_le hgR]
  have hcont : ContinuousOn (fun t ↦ f (snocLast x' t)) (Icc (g x') R) :=
    hf₀.comp hline.continuousOn fun t ht ↦ (snocLast_mem_closure_epigraph hg x' t).2 ht.1
  have hderiv : ∀ t ∈ Ioo (g x') R, HasDerivWithinAt (fun t ↦ f (snocLast x' t))
      (fderiv ℝ f (snocLast x' t) (EuclideanSpace.single (Fin.last d) 1)) (Ioi t) t :=
    fun t ht ↦ by
      have hmem : snocLast x' t ∈ epigraph g := (snocLast_mem_epigraph x' t).2 ht.1
      have hdiff : DifferentiableAt ℝ f (snocLast x' t) :=
        (hf₁.1.differentiableOn one_ne_zero).differentiableAt
          ((isOpen_epigraph hg).mem_nhds hmem)
      exact (hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_snocLast x' t)).hasDerivWithinAt
  have hint : IntervalIntegrable
      (fun t ↦ fderiv ℝ f (snocLast x' t) (EuclideanSpace.single (Fin.last d) 1)) volume
      (g x') R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hgR]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) M ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hbound t ht.1
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hgR hcont hderiv hint,
    image_eq_zero_of_notMem_tsupport (hout R le_rfl), zero_sub]

/-- **The vertical component of the divergence theorem.** Let $g : \mathbb{R}^d \to \mathbb{R}$ be
of class $C^1$, and let $f : \mathbb{R}^{d+1} \to \mathbb{R}$ have compact support, be
continuous on $\overline{\Omega}$ and be of class $C^1(\overline{\Omega})$, where
$\Omega = \{y : y_{d+1} > g(y')\}$. Then
$$\int_\Omega \partial_{d+1} f(y) \, dy = -\int_{\mathbb{R}^d} f(x', g(x')) \, dx'.$$

The proof is Fubini's theorem (`EuclideanSpace.integral_epigraph_eq`) and the fundamental
theorem of calculus on each vertical line (`EuclideanSpace.integral_Ioi_fderiv_last_eq`). -/
theorem integral_fderiv_last_epigraph (hg : ContDiff ℝ 1 g) (hfc : HasCompactSupport f)
    (hf₀ : ContinuousOn f (closure (epigraph g))) (hf₁ : ContDiffOnClosure ℝ 1 f (epigraph g)) :
    ∫ y in epigraph g, fderiv ℝ f y (EuclideanSpace.single (Fin.last d) 1)
      = -∫ x', f (snocLast x' (g x')) := by
  obtain ⟨M, hM⟩ := hf₁.exists_norm_fderiv_le_of_hasCompactSupport hfc
  rw [integral_epigraph_eq hg.continuous (integrableOn_fderiv_apply_epigraph hg.continuous hfc
    hf₁ _), ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun x' ↦
    integral_Ioi_fderiv_last_eq hg.continuous hfc hf₀ hf₁ hM x')

/-! ### The horizontal components: Leibniz's rule with the moving lower limit -/
/-- **A horizontal component of the divergence theorem.** Let $g : \mathbb{R}^d \to \mathbb{R}$ be
of class $C^1$, let $1 \le i \le d$, and let $f : \mathbb{R}^{d+1} \to \mathbb{R}$ have compact
support, be continuous on $\overline{\Omega}$ and be of class $C^1(\overline{\Omega})$, where
$\Omega = \{y : y_{d+1} > g(y')\}$. Then
$$\int_\Omega \partial_i f(y) \, dy = \int_{\mathbb{R}^d} f(x', g(x')) \, \partial_i g(x') \,
  dx'.$$

The proof is Leibniz's rule with the moving lower limit for
$H(x') = \int_0^\infty f(x', g(x') + s) \, ds$, as described in the proof outline of the module.
The differentiation under the integral is Mathlib's
`hasFDerivAt_integral_of_dominated_of_fderiv_le`, the vanishing of $\int \partial_i H$ is
`integral_fderiv_apply_eq_zero_of_hasCompactSupport`, and the vertical integral is
`EuclideanSpace.integral_Ioi_fderiv_last_eq`. -/
theorem integral_fderiv_castSucc_epigraph (hg : ContDiff ℝ 1 g) (hfc : HasCompactSupport f)
    (hf₀ : ContinuousOn f (closure (epigraph g))) (hf₁ : ContDiffOnClosure ℝ 1 f (epigraph g))
    (i : Fin d) :
    ∫ y in epigraph g, fderiv ℝ f y (EuclideanSpace.single i.castSucc 1)
      = ∫ x', f (snocLast x' (g x')) * fderiv ℝ g x' (EuclideanSpace.single i 1) := by
  have hgc : Continuous g := hg.continuous
  have hopen : IsOpen (epigraph g) := isOpen_epigraph hgc
  -- the constants
  obtain ⟨M, hM⟩ := hf₁.exists_norm_fderiv_le_of_hasCompactSupport hfc
  obtain ⟨R₀, hR₀0, hR₀⟩ : ∃ R₀, 0 ≤ R₀ ∧ tsupport f ⊆ Metric.closedBall 0 R₀ := by
    obtain ⟨R, hR⟩ := hfc.isBounded.subset_closedBall 0
    exact ⟨max R 0, le_max_right _ _,
      hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  obtain ⟨Cg, hCg⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀)
    (hg.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨Cg', hCg'⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀) hgc.continuousOn
  obtain ⟨Mf, hMf⟩ := (hfc.inter_left isClosed_closure).exists_bound_of_continuousOn
    (hf₀.mono inter_subset_left)
  set R : ℝ := R₀ + Cg' with hRdef
  -- the map `Φ x' s = (x', g x' + s)`, its derivative `DΦ`, the integrand `F` and its derivative
  set Φ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun x' s ↦ snocLast x' (g x' + s) with hΦdef
  set DΦ : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    fun x' ↦ ((initLastL d).symm : EuclideanSpace ℝ (Fin d) × ℝ →L[ℝ] _).comp
      ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ g x')) with hDΦdef
  set F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x' s ↦ f (Φ x' s) with hFdef
  set F' : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun x' s ↦ (fderiv ℝ f (Φ x' s)).comp (DΦ x') with hF'def
  set H : EuclideanSpace ℝ (Fin d) → ℝ := fun x' ↦ ∫ s in Ioi (0 : ℝ), F x' s with hHdef
  -- pointwise facts
  have hΦmem : ∀ x' s, 0 < s → Φ x' s ∈ epigraph g := fun x' s hs ↦ by
    rw [hΦdef, snocLast_mem_epigraph]; linarith
  have hΦsupp : ∀ x' s, Φ x' s ∈ tsupport f → ‖x'‖ ≤ R₀ ∧ s ≤ R := fun x' s h ↦ by
    have h1 := hR₀ h
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 := norm_init_le (Φ x' s)
    have h3 := abs_apply_last_le (Φ x' s)
    rw [hΦdef, init_snocLast] at h2
    rw [hΦdef, snocLast_apply_last] at h3
    have h4 : ‖x'‖ ≤ R₀ := h2.trans h1
    have h5 := hCg' x' (by rwa [Metric.mem_closedBall, dist_zero_right])
    rw [Real.norm_eq_abs] at h5
    refine ⟨h4, ?_⟩
    have := le_abs_self (g x' + s)
    have := neg_abs_le (g x')
    linarith
  have hΦcont : ∀ x', Continuous (Φ x') := fun x' ↦ by
    have : Continuous fun s : ℝ ↦ (x', g x' + s) := by fun_prop
    exact (initLastL d).symm.continuous.comp this
  have hfderiv_cont : ContinuousOn (fderiv ℝ f) (epigraph g) :=
    hf₁.1.continuousOn_fderiv_of_isOpen hopen le_rfl
  have hDΦ : ∀ x' s, HasFDerivAt (Φ · s) (DΦ x') x' := fun x' s ↦ hasFDerivAt_snocLast_add hg x' s
  have hF'deriv : ∀ x' s, 0 < s → HasFDerivAt (F · s) (F' x' s) x' := fun x' s hs ↦ by
    have hdiff : DifferentiableAt ℝ f (Φ x' s) :=
      (hf₁.1.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds (hΦmem x' s hs))
    exact hdiff.hasFDerivAt.comp x' (hDΦ x' s)
  have hDΦnorm : ∀ x', ‖x'‖ ≤ R₀ → ‖DΦ x'‖ ≤ 1 + Cg := fun x' hx' ↦ by
    have hCgx : ‖fderiv ℝ g x'‖ ≤ Cg := hCg x' (by rwa [Metric.mem_closedBall, dist_zero_right])
    refine ContinuousLinearMap.opNorm_le_bound _
      (by linarith [norm_nonneg (fderiv ℝ g x')]) fun v ↦ ?_
    have h1 : DΦ x' v = snocLast v (fderiv ℝ g x' v) := rfl
    rw [h1]
    refine (norm_snocLast_le _ _).trans ?_
    have h2 : |fderiv ℝ g x' v| ≤ Cg * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
    nlinarith [norm_nonneg v]
  -- the bound on the derivative of `f` along `Φ`
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hΦmem 0 1 one_pos))
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0 (by simpa using hR₀0))
  set bound₀ : ℝ → ℝ := (Icc (0 : ℝ) R).indicator fun _ ↦ M with hbound₀def
  have hbound₀_int : Integrable bound₀ (volume.restrict (Ioi 0)) := by
    rw [hbound₀def]
    refine (integrable_indicator_iff measurableSet_Icc).2 ?_
    refine integrableOn_const (C := M) ?_
    rw [Measure.restrict_apply measurableSet_Icc]
    exact ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne
  have hbound₀_nonneg : ∀ s, 0 ≤ bound₀ s := fun s ↦ indicator_nonneg (fun _ _ ↦ hM0) s
  have hbound₀ : ∀ x' s, 0 < s → ‖fderiv ℝ f (Φ x' s)‖ ≤ bound₀ s := fun x' s hs ↦ by
    by_cases hsupp : Φ x' s ∈ tsupport f
    · have hs' : s ∈ Icc (0 : ℝ) R := ⟨hs.le, (hΦsupp x' s hsupp).2⟩
      rw [hbound₀def, indicator_of_mem hs']
      exact hM _ (hΦmem x' s hs)
    · rw [fderiv_of_notMem_tsupport ℝ hsupp, norm_zero]
      exact hbound₀_nonneg s
  set bound : ℝ → ℝ := fun s ↦ bound₀ s * (1 + Cg) with hbounddef
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) := hbound₀_int.mul_const _
  have hF'bound : ∀ x' s, 0 < s → ‖F' x' s‖ ≤ bound s := fun x' s hs ↦ by
    by_cases hsupp : Φ x' s ∈ tsupport f
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact mul_le_mul (hbound₀ x' s hs) (hDΦnorm x' (hΦsupp x' s hsupp).1) (norm_nonneg _)
        (hbound₀_nonneg s)
    · have : F' x' s = 0 := by
        rw [hF'def]; simp only; rw [fderiv_of_notMem_tsupport ℝ hsupp]; rfl
      rw [this, norm_zero, hbounddef]
      exact mul_nonneg (hbound₀_nonneg s) (by linarith)
  -- measurability and integrability of the integrand and of its derivative
  have hFmeas : ∀ x', AEStronglyMeasurable (F x') (volume.restrict (Ioi 0)) := fun x' ↦ by
    refine (hf₀.comp (hΦcont x').continuousOn fun s hs ↦ ?_).aestronglyMeasurable
      measurableSet_Ioi
    exact subset_closure (hΦmem x' s hs)
  have hFint : ∀ x', Integrable (F x') (volume.restrict (Ioi 0)) := fun x' ↦ by
    refine integrableOn_of_forall_norm_le_of_eq_zero measurableSet_Ioi
      (K := Icc 0 R) measure_Icc_lt_top.ne (hFmeas x') (M := max Mf 0) (fun s hs ↦ ?_)
      (fun s hs hsR ↦ ?_)
    · by_cases hsupp : Φ x' s ∈ tsupport f
      · exact (hMf _ ⟨subset_closure (hΦmem x' s hs), hsupp⟩).trans (le_max_left _ _)
      · rw [hFdef]; simp only; rw [image_eq_zero_of_notMem_tsupport hsupp, norm_zero]
        exact le_max_right _ _
    · have hsupp : Φ x' s ∉ tsupport f := fun h ↦ hsR ⟨le_of_lt hs, (hΦsupp x' s h).2⟩
      rw [hFdef]; simp only; rw [image_eq_zero_of_notMem_tsupport hsupp]
  have hF'meas : ∀ x', AEStronglyMeasurable (F' x') (volume.restrict (Ioi 0)) := fun x' ↦
    ((hfderiv_cont.comp (hΦcont x').continuousOn fun s hs ↦ hΦmem x' s hs).clm_comp
      continuousOn_const).aestronglyMeasurable measurableSet_Ioi
  have hF'int : ∀ x', Integrable (F' x') (volume.restrict (Ioi 0)) := fun x' ↦
    hbound_int.mono' (hF'meas x')
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ hF'bound x' s hs)
  -- differentiation under the integral sign
  have hHderiv : ∀ x', HasFDerivAt H (∫ s in Ioi (0 : ℝ), F' x' s) x' := fun x' ↦ by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (F := F) (F' := F')
      (bound := bound) (x₀ := x') univ_mem (Eventually.of_forall hFmeas) (hFint x') (hF'meas x')
      ?_ hbound_int ?_
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun s hs x _ ↦ hF'bound x s hs
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun s hs x _ ↦ hF'deriv x s hs
  have hHfderiv : ∀ x', fderiv ℝ H x' = ∫ s in Ioi (0 : ℝ), F' x' s := fun x' ↦
    (hHderiv x').fderiv
  -- the support of `H`
  have hHsupp : ∀ x', R₀ < ‖x'‖ → H x' = 0 := fun x' hx' ↦ by
    have : F x' = 0 := funext fun s ↦
      image_eq_zero_of_notMem_tsupport (f := f) fun h ↦ (hΦsupp x' s h).1.not_gt hx'
    rw [hHdef]; simp only; rw [this]; simp
  have hHc : HasCompactSupport H := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀)
      fun x' hx' ↦ ?_
    by_contra h
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at h
    exact hx' (hHsupp x' h)
  -- the partial derivative of `H` and its integrability
  have hHderiv_apply : ∀ x', fderiv ℝ H x' (EuclideanSpace.single i 1)
      = ∫ s in Ioi (0 : ℝ), F' x' s (EuclideanSpace.single i 1) := fun x' ↦ by
    rw [hHfderiv, ContinuousLinearMap.integral_apply (hF'int x')]
  have hHderiv_bound : ∀ x', ‖fderiv ℝ H x' (EuclideanSpace.single i 1)‖
      ≤ ∫ s in Ioi (0 : ℝ), bound s := fun x' ↦ by
    rw [hHderiv_apply]
    refine norm_integral_le_of_norm_le hbound_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
    calc ‖F' x' s (EuclideanSpace.single i 1)‖
        ≤ ‖F' x' s‖ * ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin d))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ bound s := by rw [PiLp.norm_single, norm_one, mul_one]; exact hF'bound x' s hs
  have hHderiv_int : Integrable fun x' ↦ fderiv ℝ H x' (EuclideanSpace.single i 1) := by
    have hK : IsCompact (tsupport fun x' ↦ fderiv ℝ H x' (EuclideanSpace.single i 1)) :=
      HasCompactSupport.fderiv_apply ℝ hHc _
    refine (IntegrableOn.of_bound hK.measure_lt_top
      (measurable_fderiv_apply_const ℝ H _).aestronglyMeasurable _
      (ae_of_all _ hHderiv_bound)).integrable_of_forall_notMem_eq_zero fun x' hx' ↦
      image_eq_zero_of_notMem_tsupport (f := fun x' ↦ fderiv ℝ H x' (EuclideanSpace.single i 1))
        hx'
  have hHzero : ∫ x', fderiv ℝ H x' (EuclideanSpace.single i 1) = 0 :=
    integral_fderiv_apply_eq_zero_of_hasCompactSupport (fun x' ↦ (hHderiv x').differentiableAt)
      hHc hHderiv_int
  -- the partial derivative of `H`, computed
  have hA_int : ∀ x' (w : EuclideanSpace ℝ (Fin (d + 1))),
      Integrable (fun s ↦ fderiv ℝ f (Φ x' s) w) (volume.restrict (Ioi 0)) := fun x' w ↦ by
    refine (hbound₀_int.mul_const ‖w‖).mono' ?_
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
    · exact ((hfderiv_cont.comp (hΦcont x').continuousOn fun s hs ↦ hΦmem x' s hs).clm_apply
        continuousOn_const).aestronglyMeasurable measurableSet_Ioi
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hbound₀ x' s hs) (norm_nonneg w))
  have hsplit : ∀ x', fderiv ℝ H x' (EuclideanSpace.single i 1)
      = (∫ s in Ioi (0 : ℝ), fderiv ℝ f (Φ x' s) (EuclideanSpace.single i.castSucc 1))
        + fderiv ℝ g x' (EuclideanSpace.single i 1)
          * ∫ s in Ioi (0 : ℝ), fderiv ℝ f (Φ x' s) (EuclideanSpace.single (Fin.last d) 1) :=
    fun x' ↦ by
      rw [hHderiv_apply, ← integral_const_mul,
        ← integral_add (hA_int x' _) ((hA_int x' _).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      simp only
      rw [hF'def]
      simp only [ContinuousLinearMap.comp_apply]
      rw [hDΦdef]
      simp only
      rw [snocLast_add_fderiv_apply_single, map_add, map_smul, smul_eq_mul]
  -- the two inner integrals, straightened back
  have hinner_i : ∀ x',
      ∫ s in Ioi (0 : ℝ), fderiv ℝ f (Φ x' s) (EuclideanSpace.single i.castSucc 1)
        = ∫ t in Ioi (g x'), fderiv ℝ f (snocLast x' t) (EuclideanSpace.single i.castSucc 1) :=
    fun x' ↦ integral_Ioi_comp_add_left
      (fun t ↦ fderiv ℝ f (snocLast x' t) (EuclideanSpace.single i.castSucc 1)) (g x')
  have hinner_N : ∀ x',
      ∫ s in Ioi (0 : ℝ), fderiv ℝ f (Φ x' s) (EuclideanSpace.single (Fin.last d) 1)
        = -f (snocLast x' (g x')) := fun x' ↦ by
    rw [integral_Ioi_comp_add_left
      (fun t ↦ fderiv ℝ f (snocLast x' t) (EuclideanSpace.single (Fin.last d) 1)) (g x')]
    exact integral_Ioi_fderiv_last_eq hgc hfc hf₀ hf₁ hM x'
  -- the boundary term is continuous with compact support
  have hD_cont : Continuous fun x' ↦
      fderiv ℝ g x' (EuclideanSpace.single i 1) * f (snocLast x' (g x')) := by
    refine ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hf₀.comp_continuous (continuous_snocLast_graph hgc) fun x' ↦ ?_)
    exact (snocLast_mem_closure_epigraph hgc x' _).2 le_rfl
  have hD_int : Integrable fun x' ↦
      fderiv ℝ g x' (EuclideanSpace.single i 1) * f (snocLast x' (g x')) :=
    hD_cont.integrable_of_hasCompactSupport
      (hasCompactSupport_comp_snocLast_graph hfc).mul_left
  -- assembling
  have key : ∀ x',
      (∫ t in Ioi (g x'), fderiv ℝ f (snocLast x' t) (EuclideanSpace.single i.castSucc 1))
        = fderiv ℝ H x' (EuclideanSpace.single i 1)
          + fderiv ℝ g x' (EuclideanSpace.single i 1) * f (snocLast x' (g x')) := fun x' ↦ by
    rw [hsplit, hinner_i, hinner_N]; ring
  rw [integral_epigraph_eq hgc (integrableOn_fderiv_apply_epigraph hgc hfc hf₁ _)]
  simp_rw [key]
  rw [integral_add hHderiv_int hD_int, hHzero, zero_add]
  exact integral_congr_ae (Eventually.of_forall fun x' ↦ mul_comm _ _)

/-! ### The divergence theorem on an epigraph -/

/-- For $v \in \mathbb{R}^{d+1}$ and $w \in \mathbb{R}^d$,
$$\langle v, (w, -1) \rangle = \sum_{i=1}^d v_i w_i - v_{d+1}.$$
-/
theorem inner_snocLast_neg_one (v : EuclideanSpace ℝ (Fin (d + 1)))
    (w : EuclideanSpace ℝ (Fin d)) :
    ⟪v, snocLast w (-1)⟫_ℝ = ∑ i : Fin d, v i.castSucc * w i + -v (Fin.last d) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_castSucc,
    snocLast_apply_castSucc, snocLast_apply_last, neg_mul, one_mul, mul_comm]

/-- **The divergence theorem on the region above a graph.** Let $g : \mathbb{R}^d \to \mathbb{R}$ be
of class $C^1$, let $\Omega = \{y : y_{d+1} > g(y')\}$, and let
$F : \mathbb{R}^{d+1} \to \mathbb{R}^{d+1}$ have compact support, be continuous on
$\overline{\Omega}$ and be of class $C^1(\overline{\Omega})$. Then
$$\int_\Omega \operatorname{div} F(y) \, dy = \int_{\mathbb{R}^d} \bigl\langle F(x', g(x')),
  (\nabla g(x'), -1) \bigr\rangle \, dx'.$$

The right-hand side is $\int_{\partial\Omega} \langle F, \nu \rangle \, d\sigma$ for the surface
measure with density $\sqrt{1 + |\nabla g|^2}$ and the outward normal
$(\nabla g, -1) / \sqrt{1 + |\nabla g|^2}$ of
`Numlib.Analysis.Sobolev.Boundary.Lipschitz.GraphMeasure`: the two square roots cancel. The
proof sums `EuclideanSpace.integral_fderiv_castSucc_epigraph` over the first $d$ components of
$F$ and adds `EuclideanSpace.integral_fderiv_last_epigraph` for the last one. -/
theorem integral_div_epigraph (hg : ContDiff ℝ 1 g)
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hFc : HasCompactSupport F) (hF₀ : ContinuousOn F (closure (epigraph g)))
    (hF₁ : ContDiffOnClosure ℝ 1 F (epigraph g)) :
    ∫ y in epigraph g, div F y
      = ∫ x', ⟪F (snocLast x' (g x')), snocLast (gradient g x') (-1)⟫_ℝ := by
  have hgc : Continuous g := hg.continuous
  have hopen : IsOpen (epigraph g) := isOpen_epigraph hgc
  -- the coordinate functions are of class `C¹(Ω̄)` with compact support
  have hcoord : ∀ j : Fin (d + 1), HasCompactSupport (fun y ↦ F y j)
      ∧ ContinuousOn (fun y ↦ F y j) (closure (epigraph g))
      ∧ ContDiffOnClosure ℝ 1 (fun y ↦ F y j) (epigraph g) := fun j ↦ by
    refine ⟨?_, (EuclideanSpace.proj j).continuous.comp_continuousOn hF₀,
      hF₁.continuousLinearMap_comp hopen (EuclideanSpace.proj j)⟩
    exact hFc.comp_left (g := fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v j) rfl
  have hdiv : ∀ y ∈ epigraph g,
      div F y = ∑ j, fderiv ℝ (fun y ↦ F y j) y (EuclideanSpace.single j 1) := fun y hy ↦ by
    have hdiff : DifferentiableAt ℝ F y :=
      (hF₁.1.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hy)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := ((EuclideanSpace.proj j).hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv
    rw [show (fun y ↦ F y j) = (EuclideanSpace.proj j) ∘ F from rfl, h]
    rfl
  rw [setIntegral_congr_fun hopen.measurableSet hdiv,
    integral_finsetSum _ fun j _ ↦ integrableOn_fderiv_apply_epigraph hgc (hcoord j).1
      (hcoord j).2.2 _,
    Fin.sum_univ_castSucc]
  simp_rw [fun i : Fin d ↦ integral_fderiv_castSucc_epigraph hg (hcoord i.castSucc).1
    (hcoord i.castSucc).2.1 (hcoord i.castSucc).2.2 i,
    integral_fderiv_last_epigraph hg (hcoord _).1 (hcoord _).2.1 (hcoord _).2.2]
  -- the boundary terms are continuous with compact support
  have hgraph : ∀ j, Continuous fun x' ↦ F (snocLast x' (g x')) j := fun j ↦
    (EuclideanSpace.proj j).continuous.comp (hF₀.comp_continuous (continuous_snocLast_graph hgc)
      fun x' ↦ (snocLast_mem_closure_epigraph hgc x' _).2 le_rfl)
  have hgraphc : ∀ j, HasCompactSupport fun x' ↦ F (snocLast x' (g x')) j := fun j ↦
    (hasCompactSupport_comp_snocLast_graph hFc).comp_left
      (g := fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v j) rfl
  have hint_i : ∀ i : Fin d, Integrable fun x' ↦
      F (snocLast x' (g x')) i.castSucc * fderiv ℝ g x' (EuclideanSpace.single i 1) := fun i ↦
    ((hgraph _).mul ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      |>.integrable_of_hasCompactSupport (hgraphc _).mul_right
  have hint_N : Integrable fun x' ↦ F (snocLast x' (g x')) (Fin.last d) :=
    (hgraph _).integrable_of_hasCompactSupport (hgraphc _)
  have hrhs : ∫ x', ⟪F (snocLast x' (g x')), snocLast (gradient g x') (-1)⟫_ℝ
      = ∫ x', (∑ i : Fin d, F (snocLast x' (g x')) i.castSucc
          * fderiv ℝ g x' (EuclideanSpace.single i 1)) + -F (snocLast x' (g x')) (Fin.last d) :=
    integral_congr_ae (Eventually.of_forall fun x' ↦ by
      simp only [inner_snocLast_neg_one, gradient_apply])
  rw [hrhs, integral_add (integrable_finsetSum _ fun i _ ↦ hint_i i) hint_N.fun_neg,
    integral_finsetSum _ fun i _ ↦ hint_i i, integral_neg]

/-! ### The rotated epigraph, and a graph chart of a domain -/

/-- **The divergence theorem on the region above a graph after a rigid motion.** Let $T$ be a rigid
motion of $\mathbb{R}^{d+1}$ with linear part $L$, let $g : \mathbb{R}^d \to \mathbb{R}$ be of
class $C^1$, let $\Omega = T^{-1}(\{y : y_{d+1} > g(y')\})$, and let
$F : \mathbb{R}^{d+1} \to \mathbb{R}^{d+1}$ have compact support, be continuous on
$\overline{\Omega}$ and be of class $C^1(\overline{\Omega})$. Then
$$\int_\Omega \operatorname{div} F(y) \, dy = \int_{\mathbb{R}^d} \bigl\langle F(T^{-1}(x',
  g(x'))), L^{-1}(\nabla g(x'), -1) \bigr\rangle \, dx'.$$

The rigid motion is `T : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (d + 1))`,
and $L^{-1}$ is `T.linearIsometryEquiv.symm`. The proof conjugates by $T$: the field
$G = L \circ F \circ T^{-1}$ is of class $C^1$ on the closure of the unrotated region with
compact support, $\operatorname{div} G \circ T = \operatorname{div} F$
(`EuclideanSpace.div_comp_affineIsometryEquiv`), $T$ preserves Lebesgue measure, and
`EuclideanSpace.integral_div_epigraph` applies to $G$. -/
theorem integral_div_graphEpigraph
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (hg : ContDiff ℝ 1 g)
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hFc : HasCompactSupport F) (hF₀ : ContinuousOn F (closure (T ⁻¹' epigraph g)))
    (hF₁ : ContDiffOnClosure ℝ 1 F (T ⁻¹' epigraph g)) :
    ∫ y in T ⁻¹' epigraph g, div F y
      = ∫ x', ⟪F (T.symm (snocLast x' (g x'))),
          T.linearIsometryEquiv.symm (snocLast (gradient g x') (-1))⟫_ℝ := by
  have hgc : Continuous g := hg.continuous
  have hopen : IsOpen (T ⁻¹' epigraph g) := (isOpen_epigraph hgc).preimage T.continuous
  set G : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun z ↦ T.linearIsometryEquiv (F (T.symm z)) with hGdef
  have hcl : closure (T ⁻¹' epigraph g) = T ⁻¹' closure (epigraph g) := by
    have := T.toHomeomorph.preimage_closure (epigraph g)
    rwa [AffineIsometryEquiv.coe_toHomeomorph, eq_comm] at this
  have hmaps : MapsTo T.symm (closure (epigraph g)) (closure (T ⁻¹' epigraph g)) :=
    fun z hz ↦ by rw [hcl]; simpa using hz
  have hGc : HasCompactSupport G := by
    have h1 : HasCompactSupport fun y ↦ T.linearIsometryEquiv (F y) :=
      hFc.comp_left (map_zero _)
    exact h1.comp_isClosedEmbedding T.symm.toHomeomorph.isClosedEmbedding
  have hG₀ : ContinuousOn G (closure (epigraph g)) :=
    T.linearIsometryEquiv.continuous.comp_continuousOn
      (hF₀.comp T.symm.continuous.continuousOn hmaps)
  have hG₁ : ContDiffOnClosure ℝ 1 G (epigraph g) := by
    have h1 := hF₁.comp_affineIsometryEquiv hopen T.symm
    have h2 : T.symm ⁻¹' (T ⁻¹' epigraph g) = epigraph g := by ext z; simp
    rw [h2] at h1
    exact h1.continuousLinearMap_comp (isOpen_epigraph hgc)
      (T.linearIsometryEquiv.toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
  have hdiv : ∀ y ∈ T ⁻¹' epigraph g, div F y = div G (T y) := fun y hy ↦ by
    have hdiff : DifferentiableAt ℝ F y :=
      (hF₁.1.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hy)
    rw [hGdef, div_comp_affineIsometryEquiv T (by simpa using hdiff), T.symm_apply_apply]
  rw [setIntegral_congr_fun hopen.measurableSet hdiv, T.setIntegral_comp (fun z ↦ div G z),
    integral_div_epigraph hg hGc hG₀ hG₁]
  refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
  simp only [hGdef]
  rw [LinearIsometryEquiv.inner_map_eq_flip]

end EuclideanSpace

/-- **The divergence theorem in a graph chart of a domain.** Let $\Omega \subseteq \mathbb{R}^{d+1}$
be open, let $x_0 \in \mathbb{R}^{d+1}$ and $r \in \mathbb{R}$, let $T$ be a rigid motion of
$\mathbb{R}^{d+1}$ with linear part $L$, and let $g : \mathbb{R}^d \to \mathbb{R}$ be of class
$C^1$ with
$$\Omega \cap B(x_0, r) = B(x_0, r) \cap T^{-1}(\{y : y_{d+1} > g(y')\}),$$
which is the condition of `IsBoundaryGraphAt`. Let $F : \mathbb{R}^{d+1} \to \mathbb{R}^{d+1}$
have support in $B(x_0, r)$, be continuous on $\overline{\Omega}$ and be of class
$C^1(\overline{\Omega})$. Then
$$\int_\Omega \operatorname{div} F(y) \, dy = \int_{\mathbb{R}^d} \bigl\langle F(T^{-1}(x',
  g(x'))), L^{-1}(\nabla g(x'), -1) \bigr\rangle \, dx'.$$

The support condition is `tsupport F ⊆ Metric.ball x₀ r`, on the closed support. The module
`Numlib.Analysis.Sobolev.Boundary.Lipschitz.ContDiffDomain` reads the right-hand side as
$\int \langle F, \nu \rangle \, d\sigma$ for `EuclideanSpace.graphNormal T g` and
`EuclideanSpace.graphMeasure T g (EuclideanSpace.graphDomain T g x₀ r)`. It vanishes where $F$
does, so no localization appears here. In the proof, $\operatorname{div} F$ vanishes outside the
ball, so both integrals over $\Omega$ and over the rotated region reduce to
$\Omega \cap B(x_0, r)$. The field $F$ is of class $C^1$ on the closure of the rotated region by
`ContDiffOnClosure.congr_set_of_tsupport_subset`, and
`EuclideanSpace.integral_div_graphEpigraph` applies. -/
theorem IsBoundaryGraphAt.integral_div_eq_of_tsupport_subset {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hΩ : IsOpen Ω) {x₀ : EuclideanSpace ℝ (Fin (d + 1))} {r : ℝ}
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (hg : ContDiff ℝ 1 g)
    (h : Ω ∩ Metric.ball x₀ r = Metric.ball x₀ r ∩ T ⁻¹' EuclideanSpace.epigraph g)
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hFs : tsupport F ⊆ Metric.ball x₀ r) (hF₀ : ContinuousOn F (closure Ω))
    (hF₁ : ContDiffOnClosure ℝ 1 F Ω) :
    ∫ y in Ω, EuclideanSpace.div F y
      = ∫ x', ⟪F (T.symm (EuclideanSpace.snocLast x' (g x'))),
          T.linearIsometryEquiv.symm (EuclideanSpace.snocLast (gradient g x') (-1))⟫_ℝ := by
  have hopen : IsOpen (T ⁻¹' EuclideanSpace.epigraph g) :=
    (EuclideanSpace.isOpen_epigraph hg.continuous).preimage T.continuous
  have hFc : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r)
      ((subset_tsupport F).trans (hFs.trans Metric.ball_subset_closedBall))
  have hsV : Ω ∩ Metric.ball x₀ r = T ⁻¹' EuclideanSpace.epigraph g ∩ Metric.ball x₀ r := by
    rw [h, inter_comm]
  obtain ⟨hF₀', hF₁'⟩ := hF₁.congr_set_of_tsupport_subset hΩ Metric.isOpen_ball hsV hFs hF₀
  have hdiv0 : ∀ y, y ∉ Metric.ball x₀ r → EuclideanSpace.div F y = 0 := fun y hy ↦ by
    have : fderiv ℝ F y = 0 := fderiv_of_notMem_tsupport ℝ fun h ↦ hy (hFs h)
    simp [EuclideanSpace.div, this]
  have e1 : ∫ y in Ω, EuclideanSpace.div F y
      = ∫ y in Ω ∩ Metric.ball x₀ r, EuclideanSpace.div F y :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet inter_subset_left
      fun y hy ↦ hdiv0 y fun h' ↦ hy.2 ⟨hy.1, h'⟩
  have e2 : ∫ y in T ⁻¹' EuclideanSpace.epigraph g, EuclideanSpace.div F y
      = ∫ y in T ⁻¹' EuclideanSpace.epigraph g ∩ Metric.ball x₀ r, EuclideanSpace.div F y :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hopen.measurableSet inter_subset_left
      fun y hy ↦ hdiv0 y fun h' ↦ hy.2 ⟨hy.1, h'⟩
  rw [e1, hsV, ← e2]
  exact EuclideanSpace.integral_div_graphEpigraph T hg hFc hF₀' hF₁'

end
