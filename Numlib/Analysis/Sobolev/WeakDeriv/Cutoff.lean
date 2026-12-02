/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Upstreaming candidate: general material with no numerical-analysis-specific content, written
to Mathlib conventions with a view to contributing it to Mathlib.
Natural home: `Mathlib.Analysis.Distribution.Sobolev`, beside the material of
`Numlib/Analysis/Sobolev/WeakDeriv/MultiIndex.lean` and `Numlib/Analysis/Sobolev/Density.lean`.
Keep it free of dependencies on the rest of `Numlib` other than other upstreaming candidates.
-/
import Numlib.Analysis.Calculus.ContDiff.ConstOffCompact
import Numlib.Analysis.MeanInequalities
import Numlib.Analysis.Normed.Lp.PiLp
import Numlib.Analysis.Normed.Operator.Embedding
import Numlib.Analysis.Sobolev.Density
import Numlib.Analysis.Sobolev.WeakDeriv.MultiIndex

/-!
# Cut-off functions and extension by zero in Sobolev spaces

This file collects the elementary tools that Chapter 9 of [brezis2011functional] uses in the proofs
of §9.2–§9.4 (§9.1, Remarks 1 and 4 (ii) and footnote 5; §9.2, step (a) of the proof of Theorem 9.7;
§9.3.B, the standing hypothesis; §9.4, Remark 25). The setting is an open set $\Omega$ of a
finite-dimensional real normed space $E$, with a measure $\mu$ that is in most results an additive
Haar measure. For a tuple $y = (y_1, \dots, y_n)$ of directions, a function $w$ is a **weak
derivative of $f$ along $y$** on $\Omega$ if $f$ and $w$ are locally integrable on $\Omega$ and
$\int_\Omega (D^n \varphi(x)\, y)\, f(x) \, d\mu = (-1)^n \int_\Omega \varphi(x)\, w(x) \, d\mu$ for
every test function $\varphi \in C_c^\infty(\Omega)$ (`HasWeakIteratedLineDerivOn`). For one
direction $y$ we write $w = \partial_y f$, and $\partial_y c(x) = Dc(x)\, y$ for a differentiable
$c$.

The main facts are the following. A weak derivative on every relatively compact open subset of
$\Omega$ is a weak derivative on $\Omega$. The test functions in the definition of a weak derivative
may be taken in $C_c^1(\Omega)$ (Remark 1). For a **cut-off** $\alpha$ of $\Omega$, a smooth
function that is bounded with bounded derivative and has support disjoint from $\partial\Omega$, and
for $u \in W^{1,p}(\Omega)$, the extension of $\alpha u$ by zero lies in $W^{1,p}(E)$ and has the
weak derivative $\alpha\, \partial_y u + (\partial_y \alpha) u$ extended by zero (Remark 4 (ii)).
The file also proves that $C^k$ functions that are constant off a compact set multiply
$W^{k,p}(\Omega)$, gives the pointwise gradient $\nabla u$ of $u \in W^{1,p}(\Omega)$ with its norms
and its algebra, the inclusions $L^p(\mu) \subseteq L^p(\nu)$ for $\nu \le \mu$ and
$L^p \subseteq L^q$ for $q \le p$ on a finite measure as bounded linear maps, the convergence
$\zeta_n u \to u$ in $W^{1,p}(\Omega)$ of the cut-off sequence $\zeta_n(x) = \zeta(x / (n + 1))$
(footnote 5), the local space $W^{k,p}_{\mathrm{loc}}(\Omega)$, the predicate "$\Omega$ is a
$W^{1,p}$-extension domain", and the invariance of the Sobolev seminorm and norm under a change of
the function on a null set.

## Main definitions

* `IsSobolevCutoff`: a smooth function $\alpha$ such that $\alpha$ and $D\alpha$ are bounded and the
  support of $\alpha$ is disjoint from $\partial\Omega$.
* `MeasureTheory.Lp.monoMeasureL`: the identity $L^p(\mu) \to L^p(\nu)$ for $\nu \le \mu$, a bounded
  linear map of norm at most $1$.
* `MeasureTheory.Lp.monoExponentL`: the inclusion $L^p(\mu) \to L^q(\mu)$ for $q \le p$ and a finite
  measure $\mu$.
* `MemSobolevMultiIndexLoc`: the local Sobolev space $W^{k,p}_{\mathrm{loc}}(\Omega)$.
* `HasSobolevExtensionOn`: a subspace $S$ of $W^{1,p}(\Omega)$, $\Omega \subseteq \mathbb{R}^N$, has
  a bounded linear extension operator $S \to W^{1,p}(\mathbb{R}^N)$.
* `IsSobolevExtensionDomain`: all of $W^{1,p}(\Omega)$ has a bounded linear extension operator.

## Main results

* `HasWeakIteratedLineDerivOn.of_forall_isCompact_closure_subset`: a weak derivative on every open
  $\Omega' \Subset \Omega$ is a weak derivative on $\Omega$.
* `HasWeakIteratedLineDerivOn.integral_smul_eq_of_contDiff_one`: the identity that defines a weak
  derivative holds for every $C^1$ test function with compact support in $\Omega$.
* `HasWeakIteratedLineDerivOn.indicator_mul` and `MemSobolevMultiIndex.indicator_mul`: for a cut-off
  $\alpha$ and $u \in W^{1,p}(\Omega)$, the extension of $\alpha u$ by zero lies in $W^{1,p}(E)$.
* `MemSobolevMultiIndex.mul_of_isContDiffConstOffCompact`: a $C^k$ function that is constant off a
  compact set multiplies $W^{k,p}(\Omega)$ into itself.
* `MemSobolevMultiIndex.indicator_mul_of_hasCompactSupport_sub`: the zero extension of $\theta f$
  lies in $W^{k,p}(E)$ for $f \in W^{k,p}(\Omega)$ and a smooth $\theta$ that is constant off a
  compact set and has support disjoint from $\partial\Omega$.
* `MeasureTheory.Lp.isContinuousEmbedding_monoExponentL`: $L^p(\mu) \hookrightarrow L^q(\mu)$ is a
  continuous embedding for $q \le p$ and a finite measure $\mu$.
* `MemSobolev.tendsto_sobolevNorm_cutoff_mul_sub` and `SobolevMultiIndex.tendsto_cutoff_smul`:
  $\zeta_n u \to u$ in $W^{1,p}(\Omega)$ for $1 \le p < \infty$ and any open $\Omega$.
* `MemSobolevMultiIndex.indicator_smul_of_tsupport_subset`: the zero extension of $\alpha v$ from
  $\Omega' \subseteq \Omega$ to $\Omega$ lies in $W^{k,p}(\Omega)$ for $v \in W^{k,p}(\Omega')$ and
  a smooth compactly supported $\alpha$ with $\operatorname{supp} \alpha \cap \Omega \subseteq
  \Omega'$.
* `MemSobolevMultiIndexLoc.smul_testFunction`: for $u \in W^{k,p}_{\mathrm{loc}}(\Omega)$ and a test
  function $\theta$ on $\Omega$, the zero extension of $\theta u$ lies in $W^{k,p}(E)$.
* `sobolevSeminorm_congr_ae` and `sobolevNorm_congr_ae`: the Sobolev seminorm and norm do not change
  when the function changes on a null set of $\Omega$.

## Implementation notes

* The statements about predicates are over a finite-dimensional real normed space $E$ with an
  additive Haar measure $\mu$. They use either `HasWeakIteratedLineDerivOn ![y] f w Ω μ` (one
  direction) or `HasWeakIteratedFDerivOn` (all directions at once, valued in multilinear maps), as
  in `Numlib.Analysis.Sobolev.Density.Mollification` and `Numlib.Analysis.Sobolev.Density`. The
  statements about the space are on `SobolevMultiIndex F b k p Ω μ` and on its abbreviation
  `SobolevEuclidean N k p Ω` of `Numlib.Analysis.Sobolev.WeakDeriv.MultiIndex`.
* A cut-off is required to be $C^\infty$, where [brezis2011functional] asks for $C^1$, because the
  test functions are $C_c^\infty$ and $\alpha \varphi$ has to be a test function again. The $C^1$
  form is not needed anywhere, because the partitions of unity of the extension theorem are smooth.
* The bounded operators between the spaces are in `Numlib.Analysis.Sobolev.WeakDeriv.Operators`,
  which continues this module: the restriction `SobolevMultiIndex.restrictL`, the zero extension
  `SobolevMultiIndex.extendZeroMulL`, the inclusions `SobolevMultiIndex.toLpₗ`,
  `SobolevMultiIndex.toLowerExponentL` and `SobolevMultiIndex.toLowerOrderL`, the partial derivative
  `SobolevMultiIndex.partialDerivL`, Lemma 9.5 of [brezis2011functional]
  (`SobolevMultiIndex.mem_zero_of_ae_eq_zero_compl_isCompact`), and the density of the restrictions
  of $C_c^\infty(\mathbb{R}^N)$ functions on an extension domain (Corollary 9.8 of
  [brezis2011functional]).
-/

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

noncomputable section

/-! ### Locality of the weak derivative -/

section Locality

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {μ : Measure E}
  {n : ℕ} {y : Fin n → E} {f w : E → F}

/-- The **locality of the weak derivative**. Let $E$ be finite-dimensional, let $\Omega \subseteq E$
be open, and let $y$ be a tuple of $n$ directions. Let $f$ and $w$ be locally integrable on
$\Omega$. If $w$ is a weak derivative of $f$ along $y$ on every open set $\Omega'$ whose closure
is compact and contained in $\Omega$, then $w$ is a weak derivative of $f$ along $y$ on
$\Omega$.

A test function on $\Omega$ has compact support, so it is a test function on such a set
$\Omega'$, and the identity on $\Omega'$ is the identity on $\Omega$. This is the step "fix an
open set $\Omega'$ with $\operatorname{supp} \varphi \subset \Omega' \subset\subset \Omega$" by
which [brezis2011functional] treats $p = \infty$ in Propositions 9.5 and 9.6: it reduces a
statement about $W^{1,\infty}$ to $W^{1,q}$, $q < \infty$, on relatively compact subsets. -/
theorem HasWeakIteratedLineDerivOn.of_forall_isCompact_closure_subset
    (hf : LocallyIntegrableOn f Ω μ) (hw : LocallyIntegrableOn w Ω μ)
    (h : ∀ Ω' : Opens E, IsCompact (closure (Ω' : Set E)) → closure (Ω' : Set E) ⊆ Ω →
      HasWeakIteratedLineDerivOn y f w Ω' μ) :
    HasWeakIteratedLineDerivOn y f w Ω μ where
  locallyIntegrableOn := hf
  locallyIntegrableOn_weakDeriv := hw
  integral_smul_eq φ := by
    obtain ⟨V, -, hVo, hφV, -, hVc, hVΩ, -⟩ :=
      φ.hasCompactSupport.exists_pos_forall_closedBall_subset Ω.isOpen φ.tsupport_subset
    have key := (h ⟨V, hVo⟩ hVc hVΩ).integral_smul_eq'
      ⟨φ, φ.contDiff, φ.hasCompactSupport, hφV⟩
    have e1 : ∫ x in (Ω : Set E), iteratedFDeriv ℝ n φ x y • f x ∂μ
        = ∫ x, iteratedFDeriv ℝ n φ x y • f x ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [show iteratedFDeriv ℝ n (φ : E → ℝ) x y = 0 from
          (φ.iteratedFDerivApply n y).eq_zero_of_notMem hx, zero_smul]
    have e2 : ∫ x in (Ω : Set E), φ x • w x ∂μ = ∫ x, φ x • w x ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [φ.eq_zero_of_notMem hx, zero_smul]
    rw [e1, e2]
    exact key

end Locality

/-! ### Remark 1: test functions of class $C^1$ -/

section TestFunctionOne

variable {X G : Type*} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- **Passing to the limit against a bounded factor.** Let $\nu$ be a measure on $X$, let
$b : X \to \mathbb{R}$ be almost everywhere strongly measurable with $|b(x)| \le M$ for all $x$,
and let $a_j$ and $a_0$ be integrable functions with values in a real normed space. If
$\|a_j - a_0\|_{L^1(\nu)} \to 0$, then
$$\int_X b\, a_j \, d\nu \to \int_X b\, a_0 \, d\nu.$$
-/
theorem MeasureTheory.tendsto_integral_smul_of_tendsto_eLpNorm_one {b : X → ℝ} {M : ℝ}
    (hb : ∀ x, |b x| ≤ M) (hbm : AEStronglyMeasurable b ν) {a : ℕ → X → G} {a₀ : X → G}
    (ha : ∀ j, Integrable (a j) ν) (ha₀ : Integrable a₀ ν)
    (hlim : Tendsto (fun j ↦ eLpNorm (fun x ↦ a j x - a₀ x) 1 ν) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x, b x • a j x ∂ν) atTop (𝓝 (∫ x, b x • a₀ x ∂ν)) := by
  have hint : ∀ c : X → G, Integrable c ν → Integrable (fun x ↦ b x • c x) ν := fun c hc ↦
    hc.bdd_smul M hbm (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hb x)
  have hup : Tendsto (fun j ↦ (ENNReal.ofReal M * eLpNorm (fun x ↦ a j x - a₀ x) 1 ν).toReal)
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = (0 : ℝ≥0∞).toReal by simp]
    refine (ENNReal.tendsto_toReal (by simp)).comp ?_
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun j ↦ norm_nonneg _) fun j ↦ ?_
  have hfin : ENNReal.ofReal M * eLpNorm (fun x ↦ a j x - a₀ x) 1 ν ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (memLp_one_iff_integrable.2 ((ha j).sub ha₀)).eLpNorm_ne_top
  have e : (∫ x, b x • a j x ∂ν) - ∫ x, b x • a₀ x ∂ν = ∫ x, b x • (a j x - a₀ x) ∂ν := by
    rw [← integral_sub (hint _ (ha j)) (hint _ ha₀)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [smul_sub])
  rw [e, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
  exact ENNReal.toReal_mono hfin (enorm_integral_smul_le_of_bound hb)

end TestFunctionOne

section ContDiffOne

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {Ω : Opens E} {μ : Measure E} [μ.IsAddHaarMeasure] {f w : E → F}

/-- **Test functions of class $C^1$.** Let $E$ be finite-dimensional with an additive Haar measure
$\mu$, let $F$ be a real Banach space, and let $w$ be a weak derivative of $f : E \to F$ along
the direction $y$ on the open set $\Omega$. Let $\varphi : E \to \mathbb{R}$ be of class $C^1$
with compact support contained in $\Omega$. Then
$$\int_\Omega (\partial_y \varphi)\, f \, d\mu = -\int_\Omega \varphi\, w \, d\mu.$$
So the test functions in the definition of $W^{1,p}$ may be taken in $C_c^1(\Omega)$ instead of
$C_c^\infty(\Omega)$. This is Remark 1 of [brezis2011functional], §9.1 ("to show this, use a
sequence of mollifiers").

The proof mollifies $f$, not $\varphi$. On a relatively compact open set
$V \supseteq \operatorname{supp} \varphi$, the local approximation
`HasWeakIteratedLineDerivOn.exists_seq_contDiff_tendsto_eLpNorm` gives smooth $g_j$ with
$g_j \to f$ and $\partial_y g_j \to w$ in $L^1(V)$. The classical integration by parts $\int
(\partial_y \varphi) g_j = -\int \varphi\, \partial_y g_j$
(`integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable`) holds for each $j$, and both sides
pass to the limit against the bounded factors $\partial_y \varphi$ and $\varphi$. -/
theorem HasWeakIteratedLineDerivOn.integral_smul_eq_of_contDiff_one {y : E}
    (h : HasWeakIteratedLineDerivOn ![y] f w Ω μ) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    ∫ x in (Ω : Set E), fderiv ℝ φ x y • f x ∂μ = -∫ x in (Ω : Set E), φ x • w x ∂μ := by
  -- a relatively compact open neighbourhood `V` of the support of `φ`
  obtain ⟨V, -, hVo, hφV, -, hVc, hVΩ, -⟩ :=
    hφc.exists_pos_forall_closedBall_subset Ω.isOpen hφΩ
  have hVΩ' : V ⊆ (Ω : Set E) := subset_closure.trans hVΩ
  -- the local approximation in `L^1(V)`
  obtain ⟨g, hgs, hg1, -, hgf, hgw⟩ := h.exists_seq_contDiff_tendsto_eLpNorm (p := 1)
    (locallyMemLpOn_one_iff.2 h.locallyIntegrableOn)
    (locallyMemLpOn_one_iff.2 h.locallyIntegrableOn_weakDeriv) le_rfl ENNReal.one_ne_top
    hVo hVc hVΩ
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_fin_one] at hgw
  -- the bounded factors
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hφ'c : Continuous fun x ↦ fderiv ℝ φ x y :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (hφc.fderiv_apply ℝ y).exists_bound_of_continuous hφ'c
  obtain ⟨M', hM'⟩ := hφc.exists_bound_of_continuous hφ.continuous
  -- vanishing of the test factors off `V`
  have hφ0 : ∀ x, x ∉ V → φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφV hm)
  have hφ'0 : ∀ x, x ∉ V → fderiv ℝ φ x y = 0 := fun x hx ↦ by
    have : x ∉ tsupport (fderiv ℝ φ) := fun hm ↦ hx (hφV ((tsupport_fderiv_subset ℝ) hm))
    rw [image_eq_zero_of_notMem_tsupport this]
    rfl
  -- integrability on `V`
  have hfV : Integrable f (μ.restrict V) :=
    (h.locallyIntegrableOn.integrableOn_compact_subset hVΩ hVc).mono_set subset_closure
  have hwV : Integrable w (μ.restrict V) :=
    (h.locallyIntegrableOn_weakDeriv.integrableOn_compact_subset hVΩ hVc).mono_set
      subset_closure
  have hgV : ∀ j, Integrable (g j) (μ.restrict V) := fun j ↦ memLp_one_iff_integrable.1 (hg1 j)
  have hgdV : ∀ j, Integrable (fun x ↦ fderiv ℝ (g j) x y) (μ.restrict V) := fun j ↦ by
    have hc : Continuous fun x ↦ fderiv ℝ (g j) x y :=
      ((hgs j).continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hc.continuousOn.integrableOn_compact hVc).mono_set subset_closure
  -- the classical identity for each `j`, on `V`
  have hclass : ∀ j, ∫ x in V, fderiv ℝ φ x y • g j x ∂μ
      = -∫ x in V, φ x • fderiv ℝ (g j) x y ∂μ := by
    intro j
    have hgd : Differentiable ℝ (g j) := (hgs j).differentiable (by simp)
    have hint : ∀ (b : E → ℝ) (c : E → F), Continuous b → (∀ x, x ∉ V → b x = 0) →
        Continuous c → Integrable (fun x ↦ b x • c x) μ := fun b c hb hb0 hc ↦ by
      refine (hb.smul hc).integrable_of_hasCompactSupport ?_
      refine hVc.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun x hx ↦ ?_)
      by_contra hxV
      exact hx (by simp [hb0 x hxV])
    have key := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := μ) (f := φ)
      (g := g j) (v := y) (hint _ _ hφ'c hφ'0 (hgs j).continuous)
      (hint _ _ hφ.continuous hφ0 (((hgs j).continuous_fderiv (by simp)).clm_apply
        continuous_const)) (hint _ _ hφ.continuous hφ0 (hgs j).continuous)
      (fun x _ ↦ hφd.differentiableAt) (fun x _ ↦ hgd.differentiableAt)
    have e1 : ∫ x in V, fderiv ℝ φ x y • g j x ∂μ = ∫ x, fderiv ℝ φ x y • g j x ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hφ'0 x hx, zero_smul]
    have e2 : ∫ x in V, φ x • fderiv ℝ (g j) x y ∂μ = ∫ x, φ x • fderiv ℝ (g j) x y ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hφ0 x hx, zero_smul]
    rw [e1, e2, key, neg_neg]
  -- the two limits
  have hlim1 : Tendsto (fun j ↦ ∫ x in V, fderiv ℝ φ x y • g j x ∂μ) atTop
      (𝓝 (∫ x in V, fderiv ℝ φ x y • f x ∂μ)) :=
    tendsto_integral_smul_of_tendsto_eLpNorm_one (fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
      hφ'c.aestronglyMeasurable hgV hfV hgf
  have hlim2 : Tendsto (fun j ↦ ∫ x in V, φ x • fderiv ℝ (g j) x y ∂μ) atTop
      (𝓝 (∫ x in V, φ x • w x ∂μ)) :=
    tendsto_integral_smul_of_tendsto_eLpNorm_one (fun x ↦ by simpa [Real.norm_eq_abs] using hM' x)
      hφ.continuous.aestronglyMeasurable hgdV hwV hgw
  have hlim := tendsto_nhds_unique hlim1 (by simpa only [hclass] using hlim2.neg)
  -- back to `Ω`
  have e1 : ∫ x in (Ω : Set E), fderiv ℝ φ x y • f x ∂μ = ∫ x in V, fderiv ℝ φ x y • f x ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hφ'0 x fun hxV ↦ hx (hVΩ' hxV), zero_smul],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hφ'0 x hx, zero_smul]]
  have e2 : ∫ x in (Ω : Set E), φ x • w x ∂μ = ∫ x in V, φ x • w x ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hφ0 x fun hxV ↦ hx (hVΩ' hxV), zero_smul],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hφ0 x hx, zero_smul]]
  rw [e1, e2, hlim]

/-- **The Leibniz rule for a $C^1$ factor**, at every exponent. Let $E$ be finite-dimensional with
an additive Haar measure $\mu$, and let $w$ be a weak derivative of the real function $f$ along
the direction $y$ on the open set $\Omega$. If $c : E \to \mathbb{R}$ is of class $C^1$ on
$\Omega$, then $c f$ has the weak derivative $c\, w + (\partial_y c) f$ along $y$ on $\Omega$.

By `HasWeakIteratedLineDerivOn.integral_smul_eq_of_contDiff_one` (Remark 1 of
[brezis2011functional]) the test functions may be taken in $C_c^1(\Omega)$, and $\varphi c$ is
such a function. Unlike `HasWeakIteratedLineDerivOn.mul`, no exponent enters: only the local
integrability of $f$ and $w$ is used. -/
theorem HasWeakIteratedLineDerivOn.mul_contDiffOn_one {y : E} {f w : E → ℝ}
    (h : HasWeakIteratedLineDerivOn ![y] f w Ω μ) {c : E → ℝ} (hc : ContDiffOn ℝ 1 c Ω) :
    HasWeakIteratedLineDerivOn ![y] (fun x ↦ c x * f x)
      (fun x ↦ c x * w x + fderiv ℝ c x y * f x) Ω μ := by
  have hcc : ContinuousOn c Ω := hc.continuousOn
  have hdc : ContinuousOn (fun x ↦ fderiv ℝ c x y) Ω :=
    ((hc.fderiv_of_isOpen Ω.isOpen (m := 0) le_rfl).continuousOn).clm_apply continuousOn_const
  have hlc : IsLocallyClosed (Ω : Set E) := Ω.isOpen.isLocallyClosed
  have hl1 : LocallyIntegrableOn (fun x ↦ c x * f x) Ω μ :=
    h.locallyIntegrableOn.continuousOn_mul hcc hlc
  have hl2 : LocallyIntegrableOn (fun x ↦ c x * w x + fderiv ℝ c x y * f x) Ω μ :=
    (h.locallyIntegrableOn_weakDeriv.continuousOn_mul hcc hlc).add
      (h.locallyIntegrableOn.continuousOn_mul hdc hlc)
  refine ⟨hl1, hl2, fun φ ↦ ?_⟩
  have key := h.integral_smul_eq_of_contDiff_one (φ.contDiff_mul_of_contDiffOn hc)
    φ.hasCompactSupport.mul_right (tsupport_mul_subset_left.trans φ.tsupport_subset)
  have hd : ∀ x ∈ (Ω : Set E), fderiv ℝ (fun x ↦ φ x * c x) x y
      = fderiv ℝ φ x y * c x + φ x * fderiv ℝ c x y := by
    intro x hx
    rw [fderiv_fun_mul ((φ.contDiff.differentiable (by simp)) x)
      ((hc.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx))]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, smul_eq_mul, pow_one] at key ⊢
  have I1 : IntegrableOn (fun x ↦ fderiv ℝ φ x y * (c x * f x)) Ω μ :=
    (hl1.integrable_smul_left_of_tsupport_subset (φ.fderivApply y).contDiff.continuous
      (φ.fderivApply y).hasCompactSupport (φ.fderivApply y).tsupport_subset).integrableOn
  have I2 : IntegrableOn (fun x ↦ φ x * (fderiv ℝ c x y * f x)) Ω μ :=
    ((h.locallyIntegrableOn.continuousOn_mul hdc hlc).integrable_smul_left_of_tsupport_subset
      φ.contDiff.continuous φ.hasCompactSupport φ.tsupport_subset).integrableOn
  have I3 : IntegrableOn (fun x ↦ φ x * (c x * w x)) Ω μ :=
    ((h.locallyIntegrableOn_weakDeriv.continuousOn_mul hcc
      hlc).integrable_smul_left_of_tsupport_subset
      φ.contDiff.continuous φ.hasCompactSupport φ.tsupport_subset).integrableOn
  have e1 : ∫ x in (Ω : Set E), fderiv ℝ (fun x ↦ φ x * c x) x y * f x ∂μ
      = (∫ x in (Ω : Set E), fderiv ℝ φ x y * (c x * f x) ∂μ)
        + ∫ x in (Ω : Set E), φ x * (fderiv ℝ c x y * f x) ∂μ := by
    rw [← integral_add I1 I2]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    rw [hd x hx]
    ring
  have e2 : ∫ x in (Ω : Set E), φ x * (c x * w x + fderiv ℝ c x y * f x) ∂μ
      = (∫ x in (Ω : Set E), φ x * (c x * w x) ∂μ)
        + ∫ x in (Ω : Set E), φ x * (fderiv ℝ c x y * f x) ∂μ := by
    rw [← integral_add I3 I2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only
    ring
  have e3 : ∫ x in (Ω : Set E), φ x * c x * w x ∂μ = ∫ x in (Ω : Set E), φ x * (c x * w x) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by simp only; ring)
  rw [e1, e3] at key
  rw [e2]
  linear_combination key

end ContDiffOne

/-! ### Cut-off functions and the zero extension of $\alpha u$ -/

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} {α : E → ℝ}

/-- A **Sobolev cut-off** for the open set $\Omega \subseteq E$ is a function
$\alpha : E \to \mathbb{R}$ of class $C^\infty$ such that $\alpha$ and $D\alpha$ are bounded on
$E$ and the support of $\alpha$ is disjoint from the frontier $\partial\Omega$.

This is the hypothesis of the last sentence of Remark 4 (ii) in Chapter 9 of
[brezis2011functional], "$\alpha \in C^1(\mathbb{R}^N) \cap L^\infty(\mathbb{R}^N)$ with
$\nabla\alpha \in L^\infty$ and $\operatorname{supp} \alpha \subset \mathbb{R}^N \setminus
\partial\Omega$", with $C^\infty$ in place of $C^1$. The function $\theta_0$ of the partition of
unity in the proof of the extension theorem satisfies it. The first form of the remark,
$\alpha \in C_c^1(\Omega)$, is covered by `IsSobolevCutoff.of_hasCompactSupport`. -/
structure IsSobolevCutoff (Ω : Opens E) (α : E → ℝ) : Prop where
  /-- A cut-off is of class $C^\infty$. -/
  contDiff : ContDiff ℝ ∞ α
  /-- There is a number $M$ with $|\alpha(x)| \le M$ and $\|D\alpha(x)\| \le M$ for all $x$. -/
  exists_bound : ∃ M : ℝ, ∀ x, |α x| ≤ M ∧ ‖fderiv ℝ α x‖ ≤ M
  /-- The closed support of a cut-off is disjoint from the frontier of $\Omega$. -/
  disjoint_frontier : Disjoint (tsupport α) (frontier (Ω : Set E))

namespace IsSobolevCutoff

/-- A cut-off is continuous. -/
theorem continuous (hα : IsSobolevCutoff Ω α) : Continuous α := hα.contDiff.continuous

/-- For a cut-off $\alpha$ and a direction $y$, the function $x \mapsto D\alpha(x)\, y$ is of class
$C^\infty$. -/
theorem contDiff_fderiv_apply (hα : IsSobolevCutoff Ω α) (y : E) :
    ContDiff ℝ ∞ fun x ↦ fderiv ℝ α x y :=
  (hα.contDiff.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- The bound of a cut-off can be taken nonnegative: there is $M \ge 0$ with $|\alpha(x)| \le M$ and
$\|D\alpha(x)\| \le M$ for all $x$. -/
theorem exists_nonneg_bound (hα : IsSobolevCutoff Ω α) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |α x| ≤ M ∧ ‖fderiv ℝ α x‖ ≤ M :=
  let ⟨M, hM⟩ := hα.exists_bound
  ⟨M, (abs_nonneg _).trans (hM 0).1, hM⟩

/-- For a cut-off $\alpha$ of $\Omega$, the set $\operatorname{supp} \alpha \cap \overline{\Omega}$
is contained in $\Omega$. -/
theorem tsupport_inter_closure_subset (hα : IsSobolevCutoff Ω α) :
    tsupport α ∩ closure (Ω : Set E) ⊆ Ω := by
  rintro x ⟨hxα, hxc⟩
  by_contra hxΩ
  exact hα.disjoint_frontier.notMem_of_mem_left hxα ⟨hxc, fun h ↦ hxΩ (Ω.isOpen.interior_eq ▸ h)⟩

/-- A function $\alpha$ of class $C^\infty$ with compact support contained in $\Omega$ is a cut-off
for $\Omega$. This is the first form of Remark 4 (ii) in Chapter 9 of [brezis2011functional],
$\alpha \in C_c^1(\Omega)$, which is used for the functions $\theta_i$, $i \ge 1$, in the proof
of the extension theorem. -/
theorem of_hasCompactSupport (hα : ContDiff ℝ ∞ α) (hαc : HasCompactSupport α)
    (hαΩ : tsupport α ⊆ Ω) : IsSobolevCutoff Ω α where
  contDiff := hα
  exists_bound := by
    obtain ⟨M₁, hM₁⟩ := hαc.exists_bound_of_continuous hα.continuous
    obtain ⟨M₂, hM₂⟩ := (hαc.fderiv ℝ).exists_bound_of_continuous (hα.continuous_fderiv (by simp))
    exact ⟨max M₁ M₂, fun x ↦ ⟨((Real.norm_eq_abs (α x)).symm.trans_le (hM₁ x)).trans
      (le_max_left _ _), (hM₂ x).trans (le_max_right _ _)⟩⟩
  disjoint_frontier := Set.disjoint_left.2 fun x hx hxf ↦
    hxf.2 (Ω.isOpen.interior_eq.symm ▸ hαΩ hx)

end IsSobolevCutoff

end Cutoff

section ZeroExtension

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} {μ : Measure E} {α : E → ℝ}

/-- **The zero extension of $g u$ is locally integrable on the whole space.** Let $E$ be
finite-dimensional, let $\alpha$ be a cut-off for the open set $\Omega$, and let
$g : E \to \mathbb{R}$ be continuous with $\operatorname{supp} g \subseteq \operatorname{supp}
\alpha$. If $u$ is locally integrable on $\Omega$, then the function equal to $g u$ on $\Omega$
and to $0$ off $\Omega$ is locally integrable on $E$.

Near a point of $\Omega$ the function $g$ is bounded and $u$ is integrable. Near a frontier
point of $\Omega$ the function $g$ vanishes, and outside the closure of $\Omega$ the extension
vanishes. -/
theorem IsSobolevCutoff.locallyIntegrable_indicator_smul (hα : IsSobolevCutoff Ω α) {g : E → ℝ}
    (hg : Continuous g) (hgα : tsupport g ⊆ tsupport α) {u : E → F}
    (hu : LocallyIntegrableOn u Ω μ) :
    LocallyIntegrable ((Ω : Set E).indicator fun x ↦ g x • u x) μ := by
  intro x
  by_cases hx : x ∈ (Ω : Set E)
  · obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
    have hball : closedBall x (ε / 2) ⊆ Ω :=
      (closedBall_subset_ball (half_lt_self hε)).trans hεΩ
    refine ⟨closedBall x (ε / 2), closedBall_mem_nhds x (half_pos hε), ?_⟩
    obtain ⟨C, hC⟩ := (isCompact_closedBall x (ε / 2)).exists_bound_of_continuousOn
      hg.continuousOn
    have hint : IntegrableOn (fun z ↦ g z • u z) (closedBall x (ε / 2)) μ :=
      (hu.integrableOn_compact_subset hball (isCompact_closedBall _ _)).bdd_smul C
        hg.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_closedBall).mono fun z hz ↦ hC z hz)
    exact hint.congr_fun (fun z hz ↦ (Set.indicator_of_mem (hball hz) fun x ↦ g x • u x).symm)
      measurableSet_closedBall
  · set V : Set E := (tsupport g)ᶜ ∪ (closure (Ω : Set E))ᶜ with hVdef
    have hVo : IsOpen V :=
      (isOpen_compl_iff.2 (isClosed_tsupport g)).union isClosed_closure.isOpen_compl
    refine ⟨V, hVo.mem_nhds ?_, ?_⟩
    · by_cases hxc : x ∈ closure (Ω : Set E)
      · exact Or.inl fun hxg ↦ hx (hα.tsupport_inter_closure_subset ⟨hgα hxg, hxc⟩)
      · exact Or.inr hxc
    · refine (integrable_zero _ _ _).congr ?_
      filter_upwards [self_mem_ae_restrict hVo.measurableSet] with z hzV
      by_cases hz : z ∈ (Ω : Set E)
      · rw [Set.indicator_of_mem hz]
        rcases hzV with hzg | hzc
        · rw [image_eq_zero_of_notMem_tsupport hzg, zero_smul]
          rfl
        · exact absurd (subset_closure hz) hzc
      · rw [Set.indicator_of_notMem hz]
        rfl

/-- **The zero extension of $\alpha u$ is locally integrable on the whole space.** Let $E$ be
finite-dimensional and let $\alpha$ be a cut-off for the open set $\Omega$. If $u$ is locally
integrable on $\Omega$, then the function equal to $\alpha u$ on $\Omega$ and to $0$ off
$\Omega$ is locally integrable on $E$. -/
theorem IsSobolevCutoff.locallyIntegrable_indicator_mul (hα : IsSobolevCutoff Ω α) {u : E → F}
    (hu : LocallyIntegrableOn u Ω μ) :
    LocallyIntegrable ((Ω : Set E).indicator fun x ↦ α x • u x) μ :=
  hα.locallyIntegrable_indicator_smul hα.continuous le_rfl hu

omit [MeasurableSpace E] [BorelSpace E] in
/-- **A cut-off times a test function on $E$ is a test function on $\Omega$**, after a change off
$\Omega$. Let $E$ be finite-dimensional, let $\alpha$ be a cut-off for the open set $\Omega$,
and let $\varphi : E \to \mathbb{R}$ be of class $C^\infty$ with compact support. Then there is
a test function $\psi \in C_c^\infty(\Omega)$ with $\psi = \alpha \varphi$ on $\Omega$.

The set $\operatorname{supp}(\alpha \varphi) \cap \overline{\Omega}$ is a compact subset of
$\Omega$, because the support of $\alpha$ misses the frontier. A smooth function $\chi$ that is
$1$ on this set and supported in $\Omega$ gives $\psi = \chi \alpha \varphi$. This is the one
technical point of the zero-extension argument of Remark 4 (ii) in Chapter 9 of
[brezis2011functional] when $\alpha$ is only supported off $\partial\Omega$. -/
theorem IsSobolevCutoff.exists_testFunction_mul_eqOn (hα : IsSobolevCutoff Ω α) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∃ ψ : 𝓓(Ω, ℝ), ∀ x ∈ (Ω : Set E), ψ x = α x * φ x := by
  set K : Set E := tsupport (fun x ↦ α x * φ x) ∩ closure (Ω : Set E) with hKdef
  have hK : IsCompact K :=
    (hφc.mul_left.of_isClosed_subset isClosed_closure le_rfl).inter_right isClosed_closure
  have hKΩ : K ⊆ Ω := fun x hx ↦
    hα.tsupport_inter_closure_subset ⟨tsupport_mul_subset_left hx.1, hx.2⟩
  obtain ⟨χ, hχ, hχ1, hχΩ, -⟩ := hK.exists_contDiff_eqOn_one Ω.isOpen hKΩ
  refine ⟨⟨fun x ↦ χ x * (α x * φ x), hχ.mul (hα.contDiff.mul hφ), ?_, ?_⟩, fun x hx ↦ ?_⟩
  · exact hφc.mul_left.mul_left
  · exact tsupport_mul_subset_left.trans hχΩ
  · change χ x * (α x * φ x) = α x * φ x
    by_cases hxK : x ∈ K
    · rw [hχ1 hxK, Pi.one_apply, one_mul]
    · have : α x * φ x = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun x ↦ α x * φ x)
          fun h ↦ hxK ⟨h, subset_closure hx⟩
      rw [this, mul_zero]

omit [FiniteDimensional ℝ E] in
/-- Let $\alpha$ be a cut-off for the open set $\Omega$, let $g : E \to \mathbb{R}$ be continuous
with compact support and $\operatorname{supp} g \subseteq \operatorname{supp} \alpha$, and let
$u$ be locally integrable on $\Omega$. Then $g u$ is integrable on $\Omega$. The reason is that
on $\Omega$ the product vanishes outside the compact set $\operatorname{supp} g \cap
\overline{\Omega} \subseteq \Omega$. -/
theorem IsSobolevCutoff.integrableOn_mul_of_locallyIntegrableOn (hα : IsSobolevCutoff Ω α)
    {u : E → F} (hu : LocallyIntegrableOn u Ω μ) {g : E → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgα : tsupport g ⊆ tsupport α) :
    IntegrableOn (fun x ↦ g x • u x) Ω μ := by
  set K : Set E := tsupport g ∩ closure (Ω : Set E) with hKdef
  have hK : IsCompact K := hgc.inter_right isClosed_closure
  have hKΩ : K ⊆ Ω := fun x hx ↦ hα.tsupport_inter_closure_subset ⟨hgα hx.1, hx.2⟩
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
  have hint : IntegrableOn (fun x ↦ g x • u x) K μ :=
    (hu.integrableOn_compact_subset hKΩ hK).bdd_smul C hg.aestronglyMeasurable
      (Eventually.of_forall hC)
  refine hint.of_forall_sdiff_eq_zero Ω.isOpen.measurableSet fun x hx ↦ ?_
  have : g x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx.2 ⟨h, subset_closure hx.1⟩
  rw [this, zero_smul]

/-- **Extension by zero of $\alpha u$.** Let $E$ be finite-dimensional, let $\Omega \subseteq E$ be
open, and let $w$ be a weak derivative of $u$ along the direction $y$ on $\Omega$. Let $\alpha$
be a cut-off for $\Omega$. Write $\bar v$ for the extension of a function $v$ on $\Omega$ by
zero. Then, on the whole space $E$, the function $\overline{\alpha u}$ has the weak derivative
$$\overline{\alpha w + (\partial_y \alpha) u}$$
along $y$. This is Remark 4 (ii) in Chapter 9 of [brezis2011functional].

The proof is the one of the source. For a test function $\varphi$ on $E$, the function
$\alpha \varphi$ agrees on $\Omega$ with a test function $\psi$ on $\Omega$
(`IsSobolevCutoff.exists_testFunction_mul_eqOn`), and $\int_\Omega \alpha u\, \partial_y
\varphi = \int_\Omega u\, \partial_y \psi - \int_\Omega u\, (\partial_y \alpha) \varphi =
-\int_\Omega (\alpha w + (\partial_y \alpha) u) \varphi$. Footnote 3 of the source ("in general
$\bar u \notin W^{1,p}(\mathbb{R}^N)$") is the reason for the cut-off. -/
theorem HasWeakIteratedLineDerivOn.indicator_mul {y : E} {u w : E → F}
    (hu : HasWeakIteratedLineDerivOn ![y] u w Ω μ) (hα : IsSobolevCutoff Ω α) :
    HasWeakIteratedLineDerivOn ![y] ((Ω : Set E).indicator fun x ↦ α x • u x)
      ((Ω : Set E).indicator fun x ↦ α x • w x + fderiv ℝ α x y • u x) ⊤ μ where
  locallyIntegrableOn :=
    (hα.locallyIntegrable_indicator_mul hu.locallyIntegrableOn).locallyIntegrableOn _
  locallyIntegrableOn_weakDeriv := by
    have h1 := hα.locallyIntegrable_indicator_mul hu.locallyIntegrableOn_weakDeriv
    have h2 := hα.locallyIntegrable_indicator_smul (hα.contDiff_fderiv_apply y).continuous
      (tsupport_fderiv_apply_subset ℝ y) hu.locallyIntegrableOn
    refine ((h1.add h2).congr (Eventually.of_forall fun x ↦ ?_)).locallyIntegrableOn _
    by_cases hx : x ∈ (Ω : Set E) <;> simp [hx]
  integral_smul_eq φ := by
    obtain ⟨ψ, hψ⟩ := hα.exists_testFunction_mul_eqOn φ.contDiff φ.hasCompactSupport
    have hψd : ∀ x ∈ (Ω : Set E),
        fderiv ℝ ψ x y = fderiv ℝ α x y * φ x + α x * fderiv ℝ φ x y := by
      intro x hx
      have heq : (ψ : E → ℝ) =ᶠ[𝓝 x] fun z ↦ α z * φ z :=
        Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx) fun z hz ↦ hψ z hz
      rw [heq.fderiv_eq, fderiv_fun_mul (hα.contDiff.differentiable (by simp) x)
        (φ.contDiff.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    have hmeas := Ω.isOpen.measurableSet
    have I1 : IntegrableOn (fun x ↦ fderiv ℝ ψ x y • u x) Ω μ := by
      have := (hu.integrable_smul (ψ.fderivApply y)).integrableOn (s := (Ω : Set E))
      simpa only [TestFunction.fderivApply_apply] using this
    have I2 : IntegrableOn (fun x ↦ (fderiv ℝ α x y * φ x) • u x) Ω μ :=
      hα.integrableOn_mul_of_locallyIntegrableOn hu.locallyIntegrableOn
        ((hα.contDiff_fderiv_apply y).continuous.mul φ.contDiff.continuous)
        φ.hasCompactSupport.mul_left
        (tsupport_mul_subset_left.trans (tsupport_fderiv_apply_subset ℝ y))
    have I3 : IntegrableOn (fun x ↦ ψ x • w x) Ω μ :=
      (hu.integrable_smul_weakDeriv ψ).integrableOn
    have hL : ∫ x in ((⊤ : Opens E) : Set E), iteratedFDeriv ℝ 1 (φ : E → ℝ) x ![y] •
        ((Ω : Set E).indicator fun x ↦ α x • u x) x ∂μ
        = ∫ x in (Ω : Set E), fderiv ℝ ψ x y • u x ∂μ
          - ∫ x in (Ω : Set E), (fderiv ℝ α x y * φ x) • u x ∂μ := by
      rw [Measure.restrict_coe_top, ← integral_sub I1 I2, ← integral_indicator hmeas]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ (Ω : Set E)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, iteratedFDeriv_one_apply,
          Matrix.cons_val_zero, hψd x hx, add_smul, add_sub_cancel_left, smul_smul, mul_comm]
      · simp [Set.indicator_of_notMem hx]
    have hR : ∫ x in ((⊤ : Opens E) : Set E), φ x •
        ((Ω : Set E).indicator fun x ↦ α x • w x + fderiv ℝ α x y • u x) x ∂μ
        = ∫ x in (Ω : Set E), ψ x • w x ∂μ
          + ∫ x in (Ω : Set E), (fderiv ℝ α x y * φ x) • u x ∂μ := by
      rw [Measure.restrict_coe_top, ← integral_add I3 I2, ← integral_indicator hmeas]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ (Ω : Set E)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hψ x hx, smul_add, smul_smul,
          smul_smul, mul_comm (φ x) (α x), mul_comm (φ x)]
      · simp [Set.indicator_of_notMem hx]
    rw [hL, hR, pow_one, neg_one_smul, neg_add, sub_eq_add_neg]
    congr 1
    have := hu.integral_smul_eq ψ
    simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, pow_one, neg_one_smul] at this
    exact this

end ZeroExtension

section MemIndicator

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} {μ : Measure E} {α : E → ℝ} {p : ℝ≥0∞}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Let $s$ be a measurable set, let $g$ be a real function with $|g(x)| \le M$ for $x \in s$, and
let $g$ and $u$ be almost everywhere strongly measurable for $\mu$ restricted to $s$. Then the
function $\mathbf{1}_s\, g u$, equal to $g u$ on $s$ and to $0$ off $s$, satisfies
$$\|\mathbf{1}_s\, g u\|_{L^p(\mu)} \le \max(M, 0)\, \|u\|_{L^p(s)}.$$
-/
theorem eLpNorm_indicator_smul_le_of_forall_norm_le {s : Set E} (hs : MeasurableSet s)
    {g : E → ℝ} {M : ℝ} (hM : ∀ x ∈ s, ‖g x‖ ≤ M) (hg : AEStronglyMeasurable g (μ.restrict s))
    {u : E → F} (hu : AEStronglyMeasurable u (μ.restrict s)) :
    eLpNorm (s.indicator fun x ↦ g x • u x) p μ
      ≤ ENNReal.ofReal M * eLpNorm u p (μ.restrict s) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun x ↦ g x • u x) (hg.smul hu) ?_ p
  filter_upwards [self_mem_ae_restrict hs] with x hx
  simp only [norm_smul]
  exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Let $s$ be a measurable set, let $g$ be a real function that is almost everywhere strongly
measurable on $s$ with $|g(x)| \le M$ for $x \in s$, and let $u \in L^p(s)$. Then the function
$\mathbf{1}_s\, g u$, equal to $g u$ on $s$ and to $0$ off $s$, lies in $L^p(\mu)$. -/
theorem memLp_indicator_smul_of_forall_norm_le {s : Set E} (hs : MeasurableSet s) {g : E → ℝ}
    {M : ℝ} (hM : ∀ x ∈ s, ‖g x‖ ≤ M) (hg : AEStronglyMeasurable g (μ.restrict s)) {u : E → F}
    (hu : MemLp u p (μ.restrict s)) : MemLp (s.indicator fun x ↦ g x • u x) p μ := by
  rw [memLp_indicator_iff_restrict hs.nullMeasurableSet]
  have hgtop : MemLp g ⊤ (μ.restrict s) :=
    memLp_top_of_bound hg M ((ae_restrict_mem hs).mono hM)
  exact hgtop.smul hu

/-- **Remark 4 (ii), membership form.** Let $E$ be finite-dimensional with a locally finite measure
$\mu$, let $b$ be a basis of $E$ indexed by a finite linearly ordered type, and let $p \ge 1$.
If $u \in W^{1,p}(\Omega)$ and $\alpha$ is a cut-off for $\Omega$, then the extension of
$\alpha u$ by zero lies in $W^{1,p}(E)$. This is Remark 4 (ii) in Chapter 9 of
[brezis2011functional].

The Sobolev spaces are `MemSobolevMultiIndex` for the basis $b$. For each direction this is
`HasWeakIteratedLineDerivOn.indicator_mul`, after the multi-index $e_i$ is read as the single
direction $b_i$. The $L^p$ memberships follow from the bounds on $\alpha$ and $D\alpha$. -/
theorem MemSobolevMultiIndex.indicator_mul [IsLocallyFiniteMeasure μ] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {b : Basis ι ℝ E} {u : E → F} (hp : 1 ≤ p)
    (hu : MemSobolevMultiIndex b u 1 p Ω μ) (hα : IsSobolevCutoff Ω α) :
    MemSobolevMultiIndex b ((Ω : Set E).indicator fun x ↦ α x • u x) 1 p ⊤ μ := by
  obtain ⟨M, hM0, hM⟩ := hα.exists_nonneg_bound
  have hmeas := Ω.isOpen.measurableSet
  have hαm : AEStronglyMeasurable α (μ.restrict Ω) := hα.continuous.aestronglyMeasurable
  have hαM : ∀ x ∈ (Ω : Set E), ‖α x‖ ≤ M := fun x _ ↦ (Real.norm_eq_abs _).trans_le (hM x).1
  have hmem : MemLp ((Ω : Set E).indicator fun x ↦ α x • u x) p μ :=
    memLp_indicator_smul_of_forall_norm_le hmeas hαM hαm hu.memLp
  refine ⟨by simpa [Measure.restrict_coe_top] using hmem, fun β hβ ↦ ?_⟩
  rcases MultiIndexLE.eq_zero_or_exists_eq_single ⟨β, hβ⟩ with h0 | ⟨i, hi⟩
  · obtain rfl : β = 0 := congrArg Subtype.val h0
    refine ⟨_, HasWeakIteratedLineDerivOn.of_length_eq_zero (by simp) _
      ((hmem.locallyIntegrable hp).locallyIntegrableOn _), ?_⟩
    simpa [Measure.restrict_coe_top] using hmem
  · obtain rfl : β = Pi.single i 1 := congrArg Subtype.val hi
    obtain ⟨w, hw, hwp⟩ := hu.2 (Pi.single i 1) (by simp)
    have hw' : HasWeakIteratedLineDerivOn ![b i] u w Ω μ :=
      hw.of_perm (multiIndexTuple_single_perm (b : ι → E) i)
    refine ⟨_, (hw'.indicator_mul hα).of_perm (multiIndexTuple_single_perm (b : ι → E) i).symm,
      ?_⟩
    have h1 : MemLp ((Ω : Set E).indicator fun x ↦ α x • w x) p μ :=
      memLp_indicator_smul_of_forall_norm_le hmeas hαM hαm hwp
    have h2 : MemLp ((Ω : Set E).indicator fun x ↦ fderiv ℝ α x (b i) • u x) p μ :=
      memLp_indicator_smul_of_forall_norm_le hmeas (M := M * ‖b i‖)
        (fun x _ ↦ ((fderiv ℝ α x).le_opNorm (b i)).trans
          (mul_le_mul_of_nonneg_right (hM x).2 (norm_nonneg _)))
        (hα.contDiff_fderiv_apply (b i)).continuous.aestronglyMeasurable hu.memLp
    rw [Measure.restrict_coe_top]
    refine MemLp.ae_eq ?_ (h1.add h2)
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ (Ω : Set E) <;> simp [hx]

end MemIndicator

/-!
### Multipliers: functions of class $C^k$ constant off a compact set, and cut-offs at every order
-/

section MulAbs

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞}

/-- Let $c$ be a real function on $E$ that is almost everywhere strongly measurable on $\Omega$ with
$|c(x)| \le C$ for $x \in \Omega$. If $w \in L^p(\Omega)$, then $c\, w \in L^p(\Omega)$. -/
theorem _root_.MeasureTheory.MemLp.mul_of_forall_abs_le {c w : E → ℝ}
    (hc : AEStronglyMeasurable c (μ.restrict (Ω : Set E))) {C : ℝ}
    (hC : ∀ x ∈ (Ω : Set E), |c x| ≤ C) (hw : MemLp w p (μ.restrict (Ω : Set E))) :
    MemLp (fun x ↦ c x * w x) p (μ.restrict (Ω : Set E)) :=
  hw.of_ae_norm_le_mul (hc.mul hw.aestronglyMeasurable)
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hC x hx) (abs_nonneg _))

end MulAbs

section Multiplier

open SobolevMultiIndex

section Euclidean

variable {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))

/-- Let $\Omega \subseteq \mathbb{R}^N$ be open and let $u : \mathbb{R}^N \to \mathbb{R}$ be of
class $C^1$ on $\Omega$. Then for every $i$ the classical partial derivative
$x \mapsto Du(x)\, e_i$ is a weak derivative of $u$ along $e_i$ on $\Omega$, for the Lebesgue
measure. -/
theorem ContDiffOn.hasWeakIteratedLineDerivOn_single {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) (i : Fin N) :
    HasWeakIteratedLineDerivOn ![EuclideanSpace.single i 1] u
      (fun x ↦ fderiv ℝ u x (EuclideanSpace.single i 1)) Ω volume := by
  have h := (ContDiffOn.hasWeakIteratedFDerivOn (μ := volume) hu (m := 1) le_rfl).lineDeriv
    ![EuclideanSpace.single i 1]
  exact h.congr_ae (Filter.EventuallyEq.refl _ _) (Eventually.of_forall fun x ↦ by
    simp [iteratedFDeriv_one_apply])

end Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] {ι : Type*} [Fintype ι] [LinearOrder ι]
  {b : Basis ι ℝ E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens E} {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **Multiplication by a multiplier preserves $W^{k,p}(\Omega)$.** Let $E$ be finite-dimensional
with an additive Haar measure $\mu$, let $b$ be a basis of $E$, and let $1 \le p \le \infty$.
Let $c : E \to \mathbb{R}$ be of class $C^k$ and constant off a compact set
(`IsContDiffConstOffCompact`). If the real function $f$ lies in $W^{k,p}(\Omega)$, then
$c f \in W^{k,p}(\Omega)$.

The Sobolev spaces are `MemSobolevMultiIndex` for the basis $b$. The proof is an induction on
$k$ through `memSobolevMultiIndex_succ_iff` and the Leibniz rule $\partial_i (c f) = c\,
\partial_i f + (\partial_i c) f$ for the $C^1$ factor $c$
(`HasWeakIteratedLineDerivOn.mul_contDiffOn_one`). The $L^p$ memberships follow from the bounds
on $c$ and $\partial_i c$. -/
theorem MemSobolevMultiIndex.mul_of_isContDiffConstOffCompact (k : ℕ) :
    ∀ {c f : E → ℝ}, IsContDiffConstOffCompact k c → MemSobolevMultiIndex b f k p Ω μ →
    MemSobolevMultiIndex b (fun x ↦ c x * f x) k p Ω μ := by
  induction k with
  | zero =>
    intro c f hc hf
    rw [memSobolevMultiIndex_zero_iff] at hf ⊢
    obtain ⟨C, hC⟩ := hc.exists_bound
    exact MemLp.mul_of_forall_abs_le hc.continuous.aestronglyMeasurable (fun x _ ↦ hC x) hf
  | succ k ih =>
    intro c f hc hf
    obtain ⟨hf0, hfd⟩ := memSobolevMultiIndex_succ_iff.1 hf
    refine memSobolevMultiIndex_succ_iff.2 ⟨ih (hc.of_le (Nat.le_succ k)) hf0, fun i ↦ ?_⟩
    obtain ⟨w, hw, hwm⟩ := hfd i
    have hc1 : ContDiffOn ℝ 1 c Ω :=
      (hc.contDiff.of_le (by exact_mod_cast Nat.le_add_left 1 k)).contDiffOn
    refine ⟨fun x ↦ c x * w x + fderiv ℝ c x (b i) * f x, hw.mul_contDiffOn_one hc1, ?_⟩
    have h1 := ih (hc.of_le (Nat.le_succ k)) hwm
    have h2 := ih (hc.fderiv_apply (b i)) hf0
    exact h1.add h2

/-- Let $E$ be finite-dimensional with an additive Haar measure, and let $1 \le p \le \infty$. For a
finite family of real functions $c_i$ of class $C^k$ that are constant off a compact set, and
real functions $f_i \in W^{k,p}(\Omega)$, the sum $\sum_i c_i f_i$ lies in $W^{k,p}(\Omega)$. -/
theorem MemSobolevMultiIndex.sum_mul_of_isContDiffConstOffCompact {k : ℕ} {κ : Type*}
    (s : Finset κ) {c : κ → E → ℝ} {f : κ → E → ℝ} (hc : ∀ i ∈ s, IsContDiffConstOffCompact k (c i))
    (hf : ∀ i ∈ s, MemSobolevMultiIndex b (f i) k p Ω μ) :
    MemSobolevMultiIndex b (fun x ↦ ∑ i ∈ s, c i x * f i x) k p Ω μ := by
  have := MemSobolevMultiIndex.finset_sum s (f := fun i x ↦ c i x * f i x) fun i hi ↦
    MemSobolevMultiIndex.mul_of_isContDiffConstOffCompact k (hc i hi) (hf i hi)
  refine this.congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Finset.sum_apply]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] [Fact (1 ≤ p)]
  [μ.IsAddHaarMeasure] in
/-- Let $\theta : E \to \mathbb{R}$ be of class $C^\infty$, let $\theta - \kappa$ have compact
support for a constant $\kappa$, and let the support of $\theta$ be disjoint from
$\partial\Omega$. Then $\theta$ is a Sobolev cut-off for $\Omega$: $\theta$ and $D\theta$ are
bounded. -/
theorem IsSobolevCutoff.of_hasCompactSupport_sub {θ : E → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {κ : ℝ} (hθκ : HasCompactSupport fun x ↦ θ x - κ)
    (hθΓ : Disjoint (tsupport θ) (frontier (Ω : Set E))) : IsSobolevCutoff Ω θ where
  contDiff := hθ
  exists_bound := by
    obtain ⟨C₁, hC₁⟩ :=
      (IsContDiffConstOffCompact.mk (n := 1) (hθ.of_le (by simp)) ⟨κ, hθκ⟩).exists_bound
    obtain ⟨C₂, hC₂⟩ := (hθκ.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      ((hθ.sub contDiff_const).continuous_fderiv (by simp))
    refine ⟨max C₁ C₂, fun x ↦ ⟨(hC₁ x).trans (le_max_left _ _), ?_⟩⟩
    have := hC₂ x
    rw [fderiv_sub_const] at this
    exact this.trans (le_max_right _ _)
  disjoint_frontier := hθΓ

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] [Fact (1 ≤ p)]
  [μ.IsAddHaarMeasure] in
/-- If the support of $\theta$ is disjoint from $\partial\Omega$, then for every direction $y$ the
support of $x \mapsto D\theta(x)\, y$ is disjoint from $\partial\Omega$. -/
theorem tsupport_fderiv_apply_disjoint_frontier {θ : E → ℝ}
    (hθΓ : Disjoint (tsupport θ) (frontier (Ω : Set E))) (y : E) :
    Disjoint (tsupport fun x ↦ fderiv ℝ θ x y) (frontier (Ω : Set E)) :=
  hθΓ.mono_left (tsupport_fderiv_apply_subset ℝ y)

/-- **The zero extension of $\theta f$, at every order and exponent.** Let $E$ be finite-dimensional
with an additive Haar measure, let $b$ be a basis of $E$, and let $1 \le p \le \infty$. Let
$\theta : E \to \mathbb{R}$ be of class $C^\infty$, constant off a compact set, with support
disjoint from $\partial\Omega$. If the real function $f$ lies in $W^{k,p}(\Omega)$, then the
extension of $\theta f$ by zero lies in $W^{k,p}(E)$. This is Remark 4 (ii) in Chapter 9 of
[brezis2011functional], iterated.

Examples of $\theta$ are the function $\theta_0 = 1 - \sum_i \theta_i$ of a partition of unity,
and a function $\theta_i$ with compact support in $\Omega$. The proof is an induction on $k$
through `memSobolevMultiIndex_succ_iff`. The derivative of the extension is the extension of
$\theta\, \partial_i f + (\partial_i \theta) f$ (`HasWeakIteratedLineDerivOn.indicator_mul`). -/
theorem MemSobolevMultiIndex.indicator_mul_of_hasCompactSupport_sub (k : ℕ) :
    ∀ {θ f : E → ℝ}, ContDiff ℝ ∞ θ → (∃ κ : ℝ, HasCompactSupport fun x ↦ θ x - κ) →
    Disjoint (tsupport θ) (frontier (Ω : Set E)) → MemSobolevMultiIndex b f k p Ω μ →
    MemSobolevMultiIndex b ((Ω : Set E).indicator fun x ↦ θ x * f x) k p ⊤ μ := by
  induction k with
  | zero =>
    rintro θ f hθ ⟨κ, hθκ⟩ hθΓ hf
    rw [memSobolevMultiIndex_zero_iff] at hf ⊢
    have hcut := IsSobolevCutoff.of_hasCompactSupport_sub (Ω := Ω) hθ hθκ hθΓ
    obtain ⟨M, hM⟩ := hcut.exists_bound
    have := memLp_indicator_smul_of_forall_norm_le (μ := μ) Ω.isOpen.measurableSet
      (g := θ) (M := M) (fun x _ ↦ (Real.norm_eq_abs _).trans_le (hM x).1)
      hcut.continuous.aestronglyMeasurable hf
    rw [Opens.coe_top, Measure.restrict_univ]
    exact this
  | succ k ih =>
    rintro θ f hθ ⟨κ, hθκ⟩ hθΓ hf
    have hcut := IsSobolevCutoff.of_hasCompactSupport_sub (Ω := Ω) hθ hθκ hθΓ
    obtain ⟨hf0, hfd⟩ := memSobolevMultiIndex_succ_iff.1 hf
    refine memSobolevMultiIndex_succ_iff.2 ⟨ih hθ ⟨κ, hθκ⟩ hθΓ hf0, fun i ↦ ?_⟩
    obtain ⟨w, hw, hwm⟩ := hfd i
    refine ⟨(Ω : Set E).indicator fun x ↦ θ x * w x + fderiv ℝ θ x (b i) * f x, ?_, ?_⟩
    · have := hw.indicator_mul hcut
      simpa only [smul_eq_mul] using this
    · have hθ' : ContDiff ℝ ∞ fun x ↦ fderiv ℝ θ x (b i) := hcut.contDiff_fderiv_apply _
      have hθ'c : HasCompactSupport fun x ↦ fderiv ℝ θ x (b i) - 0 := by
        have := hθκ.fderiv_apply (𝕜 := ℝ) (b i)
        have e : (fun x ↦ fderiv ℝ θ x (b i) - 0)
            = fun x ↦ fderiv ℝ (fun x ↦ θ x - κ) x (b i) := by
          funext x
          simp only [fderiv_sub_const, sub_zero]
        rw [e]
        exact this
      have h1 := ih hθ ⟨κ, hθκ⟩ hθΓ hwm
      have h2 := ih hθ' ⟨0, hθ'c⟩ (tsupport_fderiv_apply_disjoint_frontier hθΓ _) hf0
      refine (h1.add h2).congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.add_apply]
      by_cases hx : x ∈ (Ω : Set E)
      · simp only [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx, add_zero]

end Multiplier

section PiLpNorm

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]

/-- **The $\ell^p$ norm is at most the $\ell^1$ norm.** For $p \ge 1$ and $x$ in a finite product of
seminormed groups with the $\ell^p$ norm, $\|x\| \le \sum_i \|x_i\|$. The proof writes $x$ as
the sum of its coordinates and uses the triangle inequality. -/
theorem PiLp.norm_le_sum_norm {β : ι → Type*} [∀ i, SeminormedAddCommGroup (β i)]
    (x : PiLp p β) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  classical
  have e : x = ∑ i, PiLp.single p i (x i) := by
    refine PiLp.ext fun j ↦ ?_
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.ofLp_single]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ Pi.single_eq_of_ne hij.symm _) (by simp),
      Pi.single_eq_same]
  calc ‖x‖ = ‖∑ i, PiLp.single p i (x i)‖ := by rw [← e]
    _ ≤ ∑ i, ‖PiLp.single p i (x i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖x i‖ := by simp only [PiLp.norm_single]

end PiLpNorm

/-! ### The $L^p$ norm as an integral -/

namespace MeasureTheory

/-- For $0 < p < \infty$ and $g \in L^p(\mu)$,
$$\|g\|_{L^p}^p = \int \|g(x)\|^p \, d\mu.$$
-/
theorem Lp.norm_rpow_eq_integral {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp' : p ≠ ⊤) (g : Lp F p μ) :
    ‖g‖ ^ p.toReal = ∫ x, ‖g x‖ ^ p.toReal ∂μ := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  rw [Lp.norm_def, (Lp.memLp g).eLpNorm_eq_integral_rpow_norm hp0 hp',
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), inv_mul_cancel₀ hpr.ne',
    Real.rpow_one]

end MeasureTheory

/-! ### The pointwise gradient of $u \in W^{1,p}(\Omega)$: norms and algebra -/

section GradFnApi

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {b : Basis ι ℝ E} {p : ℝ≥0∞}
  {Ω : Opens E} {μ : Measure E}

namespace SobolevMultiIndex

/-- For $u \in W^{1,p}(\Omega)$ and every $x$, $|\nabla u(x)| \le \sum_i \|\partial_i u(x)\|$. Here
$\nabla u(x) = (\partial_i u(x))_i$ has the Euclidean norm, and $\partial_i u$ is the chosen
representative of the weak derivative for the multi-index $e_i$. -/
theorem norm_gradFn_le_sum (u : SobolevMultiIndex F b 1 p Ω μ) (x : E) :
    ‖gradFn u x‖ ≤ ∑ i, ‖weakDeriv u (MultiIndexLE.single i) x‖ :=
  PiLp.norm_le_sum_norm _

/-- For $u \in W^{1,p}(\Omega)$, every $x$ and every $i$, $\|\partial_i u(x)\| \le |\nabla u(x)|$.
-/
theorem norm_le_norm_gradFn (u : SobolevMultiIndex F b 1 p Ω μ) (x : E) (i : ι) :
    ‖weakDeriv u (MultiIndexLE.single i) x‖ ≤ ‖gradFn u x‖ :=
  PiLp.norm_apply_le (gradFn u x) i

/-- For $u, v \in W^{1,p}(\Omega)$, $\nabla(u + v) = \nabla u + \nabla v$ almost everywhere on
$\Omega$. -/
theorem gradFn_add (u v : SobolevMultiIndex F b 1 p Ω μ) :
    gradFn (u + v) =ᵐ[μ.restrict (Ω : Set E)] gradFn u + gradFn v := by
  have h : ∀ i, (weakDeriv (u + v) (MultiIndexLE.single i) : E → F) =ᵐ[μ.restrict (Ω : Set E)]
      weakDeriv u (MultiIndexLE.single i) + weakDeriv v (MultiIndexLE.single i) := fun i ↦
    Lp.coeFn_add _ _
  filter_upwards [ae_all_iff.2 h] with x hx
  ext i
  simp [gradFn, hx i]

/-- For $v \in W^{1,p}(\Omega)$ and $c \in \mathbb{R}$, $\nabla(c v) = c\, \nabla v$ almost
everywhere on $\Omega$. -/
theorem gradFn_smul (c : ℝ) (v : SobolevMultiIndex F b 1 p Ω μ) :
    gradFn (c • v) =ᵐ[μ.restrict (Ω : Set E)] c • gradFn v := by
  have h : ∀ i, (weakDeriv (c • v) (MultiIndexLE.single i) : E → F) =ᵐ[μ.restrict (Ω : Set E)]
      c • (weakDeriv v (MultiIndexLE.single i) : E → F) := fun i ↦ Lp.coeFn_smul _ _
  filter_upwards [ae_all_iff.2 h] with x hx
  ext i
  simp [gradFn, hx i]

/-- For $u, v \in W^{1,p}(\Omega)$, $\nabla(u - v) = \nabla u - \nabla v$ almost everywhere on
$\Omega$. -/
theorem gradFn_sub (u v : SobolevMultiIndex F b 1 p Ω μ) :
    gradFn (u - v) =ᵐ[μ.restrict (Ω : Set E)] gradFn u - gradFn v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v]
  filter_upwards [gradFn_add u ((-1 : ℝ) • v), gradFn_smul (-1) v] with x h1 h2
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, neg_one_smul, Pi.sub_apply, sub_eq_add_neg]

/-- For $u, v \in W^{1,p}(\Omega)$ and $a, c \in \mathbb{R}$, $\nabla(a u + c v) = a\, \nabla u +
c\, \nabla v$ almost everywhere on $\Omega$. -/
theorem gradFn_combo (a c : ℝ) (u v : SobolevMultiIndex F b 1 p Ω μ) :
    gradFn (a • u + c • v) =ᵐ[μ.restrict (Ω : Set E)] a • gradFn u + c • gradFn v := by
  filter_upwards [gradFn_add (a • u) (c • v), gradFn_smul a u, gradFn_smul c v] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  rfl

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- For $v \in W^{1,p}(\Omega)$, the pointwise gradient $\nabla v$ lies in $L^p(\Omega; F^\iota)$,
where $F^\iota$ has the Euclidean norm and $F$ has its Borel $\sigma$-algebra and is second
countable. This is Exercise 8.8.2 of [han2009theoretical]. -/
theorem memLp_gradFn (v : SobolevMultiIndex F b 1 p Ω μ) :
    MemLp (gradFn v) p (μ.restrict (Ω : Set E)) := by
  have hsum : MemLp (fun x ↦ ∑ i, ‖weakDeriv v (MultiIndexLE.single i) x‖) p
      (μ.restrict (Ω : Set E)) :=
    memLp_finsetSum (Finset.univ : Finset ι) fun i _ ↦
      (Lp.memLp (weakDeriv v (MultiIndexLE.single i))).norm
  exact hsum.of_le (aestronglyMeasurable_gradFn v) (Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]
    exact norm_gradFn_le_sum v x)

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
/-- Let $p \ge 1$, $p \ne \infty$, and $v \in W^{1,p}(\Omega)$. If $\nabla v = 0$ almost everywhere
on $\Omega$, then every $\partial_i v$ is $0$ in $L^p(\Omega)$, so the gradient norm $\|\nabla
v\|_{L^p} = (\sum_i \|\partial_i v\|_{L^p(\Omega)}^p)^{1/p}$ (`SobolevMultiIndex.gradNorm`) is
$0$. -/
theorem gradNorm_eq_zero_of_gradFn_ae_eq_zero [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
    {v : SobolevMultiIndex F b 1 p Ω μ} (h : gradFn v =ᵐ[μ.restrict (Ω : Set E)] 0) :
    gradNorm v = 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hi : ∀ i, weakDeriv v (MultiIndexLE.single i) = 0 := fun i ↦ by
    refine Lp.ext ?_
    filter_upwards [h, Lp.coeFn_zero F p (μ.restrict (Ω : Set E))] with x hx hx0
    rw [hx0, Pi.zero_apply]
    have := congrArg (fun z : PiLp 2 fun _ : ι ↦ F ↦ z i) hx
    simpa using this
  rw [gradNorm_eq_sum hp']
  simp only [hi, norm_zero, Real.zero_rpow hpr.ne', Finset.sum_const_zero]
  exact Real.zero_rpow (by positivity)

/-- **The $\ell^p$ gradient norm against the Euclidean one.** Let $1 \le p < \infty$, let $F$ have
its Borel $\sigma$-algebra and be second countable, and let $v \in W^{1,p}(\Omega)$. Then
$$\|\nabla v\|_{L^p}^p = \sum_i \int_\Omega \|\partial_i v\|^p \, d\mu \le \#\iota \int_\Omega
  |\nabla v|^p \, d\mu,$$
where $\|\nabla v\|_{L^p}$ is `SobolevMultiIndex.gradNorm` and $|\nabla v(x)|$ is the Euclidean
norm of the pointwise gradient. -/
theorem gradNorm_rpow_le_integral [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
    (v : SobolevMultiIndex F b 1 p Ω μ) :
    gradNorm v ^ p.toReal
      ≤ (Fintype.card ι : ℝ) * ∫ x in (Ω : Set E), ‖gradFn v x‖ ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hint : Integrable (fun x ↦ ‖gradFn v x‖ ^ p.toReal) (μ.restrict (Ω : Set E)) :=
    (memLp_gradFn v).integrable_norm_rpow hp0 hp'
  rw [gradNorm_eq_sum hp', ← Real.rpow_mul
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _), one_div_mul_cancel hpr.ne',
    Real.rpow_one]
  calc ∑ i, ‖weakDeriv v (MultiIndexLE.single i)‖ ^ p.toReal
      = ∑ i : ι, ∫ x in (Ω : Set E), ‖weakDeriv v (MultiIndexLE.single i) x‖ ^ p.toReal ∂μ :=
        Finset.sum_congr rfl fun i _ ↦ Lp.norm_rpow_eq_integral hp0 hp' _
    _ ≤ ∑ _i : ι, ∫ x in (Ω : Set E), ‖gradFn v x‖ ^ p.toReal ∂μ := by
        refine Finset.sum_le_sum fun i _ ↦ integral_mono
          ((Lp.memLp _).integrable_norm_rpow hp0 hp') hint fun x ↦ ?_
        exact Real.rpow_le_rpow (norm_nonneg _) (norm_le_norm_gradFn v x i) hpr.le
    _ = (Fintype.card ι : ℝ) * ∫ x in (Ω : Set E), ‖gradFn v x‖ ^ p.toReal ∂μ := by
        simp

/-- **The Euclidean gradient norm against the $\ell^p$ one.** Let $1 \le p < \infty$, let $F$ have
its Borel $\sigma$-algebra and be second countable, and let $v \in W^{1,p}(\Omega)$. Then
$$\int_\Omega |\nabla v|^p \, d\mu \le (\#\iota)^p \sum_i \int_\Omega \|\partial_i v\|^p \,
  d\mu = (\#\iota)^p\, \|\nabla v\|_{L^p}^p,$$
where $\|\nabla v\|_{L^p}$ is `SobolevMultiIndex.gradNorm` and $|\nabla v(x)|$ is the Euclidean
norm of the pointwise gradient. -/
theorem integral_norm_gradFn_rpow_le [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
    (v : SobolevMultiIndex F b 1 p Ω μ) :
    ∫ x in (Ω : Set E), ‖gradFn v x‖ ^ p.toReal ∂μ
      ≤ (Fintype.card ι : ℝ) ^ p.toReal * gradNorm v ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hr1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp' Fact.out
  have hint : ∀ i, Integrable
      (fun x ↦ ‖weakDeriv v (MultiIndexLE.single i) x‖ ^ p.toReal) (μ.restrict (Ω : Set E)) :=
    fun i ↦ (Lp.memLp _).integrable_norm_rpow hp0 hp'
  rw [gradNorm_eq_sum hp', ← Real.rpow_mul
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _), one_div_mul_cancel hpr.ne',
    Real.rpow_one]
  calc ∫ x in (Ω : Set E), ‖gradFn v x‖ ^ p.toReal ∂μ
      ≤ ∫ x in (Ω : Set E), (Fintype.card ι : ℝ) ^ p.toReal
          * ∑ i, ‖weakDeriv v (MultiIndexLE.single i) x‖ ^ p.toReal ∂μ := by
        refine integral_mono ((memLp_gradFn v).integrable_norm_rpow hp0 hp')
          ((integrable_finsetSum _ fun i _ ↦ hint i).const_mul _) fun x ↦ ?_
        calc ‖gradFn v x‖ ^ p.toReal
            ≤ (∑ i, ‖weakDeriv v (MultiIndexLE.single i) x‖) ^ p.toReal :=
              Real.rpow_le_rpow (norm_nonneg _) (norm_gradFn_le_sum v x) hpr.le
          _ ≤ (Fintype.card ι : ℝ) ^ p.toReal
              * ∑ i, ‖weakDeriv v (MultiIndexLE.single i) x‖ ^ p.toReal := by
              have := Real.sum_rpow_le_card_rpow_mul_sum Finset.univ
                (a := fun i ↦ ‖weakDeriv v (MultiIndexLE.single i) x‖)
                (fun i _ ↦ norm_nonneg _) hr1
              simpa using this
    _ = (Fintype.card ι : ℝ) ^ p.toReal
          * ∑ i, ‖weakDeriv v (MultiIndexLE.single i)‖ ^ p.toReal := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ (Lp.norm_rpow_eq_integral hp0 hp' _).symm

end SobolevMultiIndex

end GradFnApi

section GradFnInner

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {b : Basis ι ℝ E} {p : ℝ≥0∞}
  {Ω : Opens E} {μ : Measure E}

/-- For $u, v \in W^{1,p}(\Omega)$ with values in a real inner product space and every $x$, $\langle
\nabla u(x), \nabla v(x) \rangle = \sum_i \langle \partial_i u(x), \partial_i v(x) \rangle$. -/
theorem SobolevMultiIndex.inner_gradFn (u v : SobolevMultiIndex F b 1 p Ω μ) (x : E) :
    ⟪gradFn u x, gradFn v x⟫_ℝ = ∑ i, ⟪weakDeriv u (MultiIndexLE.single i) x,
      weakDeriv v (MultiIndexLE.single i) x⟫_ℝ :=
  PiLp.inner_apply _ _

end GradFnInner

/-! ### $L^p$ of a smaller measure -/

namespace MeasureTheory.Lp

variable {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ ν : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The identity $L^p(\mu) \to L^p(\nu)$ for a measure $\nu \le \mu$**, for $p \ge 1$. It is a
bounded linear map of norm at most $1$: a function in $L^p(\mu)$ is in $L^p(\nu)$, its
$L^p(\nu)$ norm is at most its $L^p(\mu)$ norm, and functions that are equal $\mu$-almost
everywhere are equal $\nu$-almost everywhere.

For $\nu = \mu$ restricted to a set $s$, this is the restriction to $s$. For $\nu = \mu$
restricted to $\Omega'$ and $\mu$ restricted to $\Omega \supseteq \Omega'$, it is the
restriction $L^p(\Omega) \to L^p(\Omega')$ from which `SobolevMultiIndex.restrictL` is built. -/
def monoMeasureL (hνμ : ν ≤ μ) : Lp G p μ →L[ℝ] Lp G p ν :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_measure hνμ).toLp f
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ ((Lp.coeFn_add f g).filter_mono (ae_mono hνμ))
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ ((Lp.coeFn_smul c f).filter_mono (ae_mono hνμ)) }
    1 fun f ↦ by
      change ‖((Lp.memLp f).mono_measure hνμ).toLp f‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ hνμ)

/-- `MeasureTheory.Lp.monoMeasureL` maps the class of $f$ in $L^p(\mu)$ to the class of the same
function in $L^p(\nu)$. -/
theorem monoMeasureL_apply (hνμ : ν ≤ μ) (f : Lp G p μ) :
    monoMeasureL hνμ f = ((Lp.memLp f).mono_measure hνμ).toLp f :=
  rfl

/-- The image of $f$ under `MeasureTheory.Lp.monoMeasureL` is equal to $f$ $\nu$-almost everywhere.
-/
theorem coeFn_monoMeasureL (hνμ : ν ≤ μ) (f : Lp G p μ) : monoMeasureL hνμ f =ᵐ[ν] f := by
  rw [monoMeasureL_apply]
  exact MemLp.coeFn_toLp _

/-- For every $f \in L^p(\mu)$, the $L^p(\nu)$ norm of its image under
`MeasureTheory.Lp.monoMeasureL` is at most $\|f\|_{L^p(\mu)}$. -/
theorem norm_monoMeasureL_apply_le (hνμ : ν ≤ μ) (f : Lp G p μ) : ‖monoMeasureL hνμ f‖ ≤ ‖f‖ := by
  rw [monoMeasureL_apply, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ hνμ)

/-- The operator norm of `MeasureTheory.Lp.monoMeasureL` is at most $1$. -/
theorem norm_monoMeasureL_le (hνμ : ν ≤ μ) : ‖(monoMeasureL hνμ : Lp G p μ →L[ℝ] Lp G p ν)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end MeasureTheory.Lp

/-! ### $L^p \subseteq L^q$ on a finite measure, as a bounded linear map -/

section MonoExponent

variable {α G : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup G]
  [NormedSpace ℝ G] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

namespace MeasureTheory.Lp

variable (G p q μ) in
/-- **The inclusion $L^p(\mu) \subseteq L^q(\mu)$ for $1 \le q \le p \le \infty$ and a finite
measure $\mu$**, as a bounded linear map of norm at most $\mu(X)^{1/q - 1/p}$. At $p = \infty$
the exponent is $1/q$. -/
def monoExponentL [IsFiniteMeasure μ] (hqp : q ≤ p) : Lp G p μ →L[ℝ] Lp G q μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent hqp).toLp f
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_add f g)
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_smul c f) }
    (μ univ ^ (1 / q.toReal - 1 / p.toReal)).toReal fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul,
        mul_comm]
      have hexp : 0 ≤ 1 / q.toReal - 1 / p.toReal := by
        rw [sub_nonneg]
        rcases eq_or_ne p ⊤ with rfl | hp
        · simp
        · exact one_div_le_one_div_of_le
            (ENNReal.toReal_pos (one_pos.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne'
              (ne_top_of_le_ne_top hp hqp)) (ENNReal.toReal_mono hp hqp)
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
        (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ univ))) ?_
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp (Lp.aestronglyMeasurable f)

/-- The inclusion $L^p(\mu) \subseteq L^q(\mu)$ maps $f$ to a function equal to $f$ almost
everywhere. -/
theorem coeFn_monoExponentL [IsFiniteMeasure μ] (hqp : q ≤ p) (f : Lp G p μ) :
    monoExponentL G μ p q hqp f =ᵐ[μ] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hqp)

/-- The inclusion $L^p(\mu) \subseteq L^q(\mu)$ is injective. -/
theorem monoExponentL_injective [IsFiniteMeasure μ] (hqp : q ≤ p) :
    Function.Injective (monoExponentL G μ p q hqp) := fun f g hfg ↦
  Lp.ext ((coeFn_monoExponentL hqp f).symm.trans ((Lp.ext_iff.1 hfg).trans
    (coeFn_monoExponentL hqp g)))

/-- **$L^p(\mu) \hookrightarrow L^q(\mu)$ is a continuous embedding** for $1 \le q \le p \le \infty$
and a finite measure $\mu$: the inclusion is injective and bounded. -/
theorem isContinuousEmbedding_monoExponentL [IsFiniteMeasure μ] (hqp : q ≤ p) :
    IsContinuousEmbedding (monoExponentL G μ p q hqp).toLinearMap :=
  ⟨monoExponentL_injective hqp, _, (monoExponentL G μ p q hqp).le_opNorm⟩

end MeasureTheory.Lp

end MonoExponent

/-! ### The norm of $W^{k,p}(\Omega)$ against the norms of the weak derivatives -/

section NormSum

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {b : Basis ι ℝ E} {k : ℕ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens E} {μ : Measure E}

namespace SobolevMultiIndex

/-- For $p \ge 1$ and $u \in W^{k,p}(\Omega)$, $\|u\|_{W^{k,p}(\Omega)} \le \sum_{|\alpha| \le k}
\|\partial^\alpha u\|_{L^p(\Omega)}$. -/
theorem norm_le_sum_norm_weakDeriv (u : SobolevMultiIndex F b k p Ω μ) :
    ‖u‖ ≤ ∑ α, ‖weakDeriv u α‖ := by
  rw [← Submodule.norm_coe]
  exact PiLp.norm_le_sum_norm _

end SobolevMultiIndex

end NormSum

section Loc

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {b : Basis ι ℝ E} {f : E → F} {k : ℕ} {p : ℝ≥0∞}
  {Ω Ω' : Opens E} {μ : Measure E}

omit [OpensMeasurableSpace E] in
/-- If $f \in W^{k,p}(\Omega)$ and $\Omega' \subseteq \Omega$ is open, then
$f \in W^{k,p}(\Omega')$. -/
theorem MemSobolevMultiIndex.mono_set (h : MemSobolevMultiIndex b f k p Ω μ) (hΩ : Ω' ≤ Ω) :
    MemSobolevMultiIndex b f k p Ω' μ :=
  ⟨h.1.mono_measure (Measure.restrict_mono hΩ le_rfl), fun α hα ↦
    let ⟨w, hw, hwp⟩ := h.2 α hα
    ⟨w, hw.mono hΩ, hwp.mono_measure (Measure.restrict_mono hΩ le_rfl)⟩⟩

variable (b f k p Ω μ) in
/-- **The local Sobolev space $W^{k,p}_{\mathrm{loc}}(\Omega)$**: $f$ lies in
$W^{k,p}_{\mathrm{loc}}(\Omega)$ if $f \in W^{k,p}(\omega)$ for every open set $\omega$ whose
closure is a compact subset of $\Omega$ ($\omega \Subset \Omega$).

This is the reading "$u \in H^{m+2}(\omega)$ for every $\omega \subset\subset \Omega$" of Remark
25 in Chapter 9 of [brezis2011functional]. The space $W^{k,p}(\omega)$ is `MemSobolevMultiIndex`
for the basis $b$. -/
def MemSobolevMultiIndexLoc : Prop :=
  ∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
    MemSobolevMultiIndex b f k p V μ

omit [OpensMeasurableSpace E] in
/-- A function of $W^{k,p}(\Omega)$ lies in $W^{k,p}_{\mathrm{loc}}(\Omega)$. -/
theorem MemSobolevMultiIndex.memSobolevMultiIndexLoc (h : MemSobolevMultiIndex b f k p Ω μ) :
    MemSobolevMultiIndexLoc b f k p Ω μ := fun _ _ hV ↦
  h.mono_set (subset_closure.trans hV)

namespace MemSobolevMultiIndexLoc

omit [OpensMeasurableSpace E] in
/-- If $f \in W^{k,p}_{\mathrm{loc}}(\Omega)$ and $k' \le k$, then
$f \in W^{k',p}_{\mathrm{loc}}(\Omega)$. -/
theorem mono_order {k' : ℕ} (h : MemSobolevMultiIndexLoc b f k p Ω μ) (hk : k' ≤ k) :
    MemSobolevMultiIndexLoc b f k' p Ω μ := fun V hVc hVΩ ↦
  (h V hVc hVΩ).mono_order hk

omit [OpensMeasurableSpace E] in
/-- If $f \in W^{k,p}_{\mathrm{loc}}(\Omega)$ and $\Omega' \subseteq \Omega$ is open, then
$f \in W^{k,p}_{\mathrm{loc}}(\Omega')$. -/
theorem mono_set (h : MemSobolevMultiIndexLoc b f k p Ω μ) (hΩ : Ω' ≤ Ω) :
    MemSobolevMultiIndexLoc b f k p Ω' μ := fun V hVc hVΩ ↦
  h V hVc (hVΩ.trans hΩ)

omit [OpensMeasurableSpace E] in
/-- If $f \in W^{k,p}_{\mathrm{loc}}(\Omega)$ and $f' = f$ almost everywhere on $\Omega$, then
$f' \in W^{k,p}_{\mathrm{loc}}(\Omega)$. -/
theorem congr_ae {f' : E → F} (h : MemSobolevMultiIndexLoc b f k p Ω μ)
    (hf : f =ᵐ[μ.restrict (Ω : Set E)] f') : MemSobolevMultiIndexLoc b f' k p Ω μ :=
  fun V hVc hVΩ ↦ (h V hVc hVΩ).congr_ae
    (ae_mono (Measure.restrict_mono (subset_closure.trans hVΩ) le_rfl) hf)

end MemSobolevMultiIndexLoc

section Classical

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- **A function of class $C^n$ on $\Omega$ lies in $W^{m,p}_{\mathrm{loc}}(\Omega)$ for every
$m \le n$.** Let $E$ be finite-dimensional with an additive Haar measure, and let $f$ be of
class $C^n$ on the open set $\Omega$, where $n$ may be infinite. Then
$f \in W^{m,p}_{\mathrm{loc}}(\Omega)$ for every natural number $m \le n$ and every $p$.

On an open set $V$ with compact closure in $\Omega$, the derivatives of order at most $m$ are
continuous on the compact set $\overline{V}$, hence bounded, hence in $L^p(V)$. The classical
derivatives are the weak ones (`ContDiffOn.hasWeakIteratedFDerivOn`). -/
theorem _root_.ContDiffOn.memSobolevMultiIndexLoc {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f Ω)
    {m : ℕ} (hm : (m : WithTop ℕ∞) ≤ n) : MemSobolevMultiIndexLoc b f m p Ω μ := by
  intro V hVc hVΩ
  have hVm : MeasurableSet (V : Set E) := V.isOpen.measurableSet
  have hVΩ' : (V : Set E) ⊆ Ω := subset_closure.trans hVΩ
  have : IsFiniteMeasure (μ.restrict (V : Set E)) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  have hbound : ∀ j : ℕ, (j : WithTop ℕ∞) ≤ n →
      MemLp (iteratedFDeriv ℝ j f) p (μ.restrict (V : Set E)) := by
    intro j hj
    have hc : ContinuousOn (iteratedFDeriv ℝ j f) Ω := hf.continuousOn_iteratedFDeriv hj
    obtain ⟨C, hC⟩ := hVc.exists_bound_of_continuousOn (hc.mono hVΩ)
    refine MemLp.of_bound ((hc.mono hVΩ').aestronglyMeasurable hVm) C ?_
    filter_upwards [ae_restrict_mem hVm] with x hx
    exact hC x (subset_closure hx)
  have hf0 : MemLp f p (μ.restrict (V : Set E)) := by
    obtain ⟨C, hC⟩ := hVc.exists_bound_of_continuousOn (hf.continuousOn.mono hVΩ)
    refine MemLp.of_bound ((hf.continuousOn.mono hVΩ').aestronglyMeasurable hVm) C ?_
    filter_upwards [ae_restrict_mem hVm] with x hx
    exact hC x (subset_closure hx)
  refine MemSobolev.memSobolevMultiIndex ⟨hf0, fun j hj ↦ ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ n := (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ m).trans hm
  exact ⟨iteratedFDeriv ℝ j f, (hf.mono hVΩ').hasWeakIteratedFDerivOn hj', hbound j hj'⟩

end Classical


end Loc

/-!
### Extension domains

The abstract hypothesis under which the embedding and compactness theorems on a domain are stated
once: a bounded linear extension operator $W^{1,p}(\Omega) \to W^{1,p}(\mathbb{R}^N)$ exists on a
subspace $S$. Its instances are the half space, the $C^1$ chart domains with bounded boundary (the
extension theorem), and $W_0^{1,p}(\Omega)$ on any open set (extension by zero).
-/

section ExtensionDomain

variable {N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens (EuclideanSpace ℝ (Fin N))}

/-- **A subspace $S$ of $W^{1,p}(\Omega)$ has a Sobolev extension operator**, for an open set
$\Omega \subseteq \mathbb{R}^N$ and $p \ge 1$, if there is a bounded linear map
$P : S \to W^{1,p}(\mathbb{R}^N)$ with $P u = u$ almost everywhere on $\Omega$ for every
$u \in S$.

This is the standing hypothesis of §9.3.B of [brezis2011functional] in the form that its
consequences use: the $L^p$ bound of Theorem 9.7 is not part of it, only the $W^{1,p}$ bound.
The subspace form is the primary one because $W_0^{1,p}(\Omega)$ has such an operator on every
open set (extension by zero, Remark 20), while $W^{1,p}(\Omega)$ itself needs a regular
boundary. -/
def HasSobolevExtensionOn (S : Submodule ℝ (SobolevEuclidean N 1 p Ω)) : Prop :=
  ∃ P : S →L[ℝ] SobolevEuclidean N 1 p ⊤, ∀ u : S,
    SobolevMultiIndex.fn (P u) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      SobolevMultiIndex.fn (u : SobolevEuclidean N 1 p Ω)

variable (N p Ω) in
/-- **$\Omega$ is a $W^{1,p}$-extension domain** if all of $W^{1,p}(\Omega)$ has a Sobolev extension
operator, that is, `HasSobolevExtensionOn ⊤`. This is the standard name in the literature for
the standing hypothesis of §9.3.B of [brezis2011functional]. Its instances are the half space
and the $C^1$ chart domains with bounded boundary of Theorem 9.7; a Lipschitz domain would be
one more instance. -/
def IsSobolevExtensionDomain : Prop :=
  HasSobolevExtensionOn (⊤ : Submodule ℝ (SobolevEuclidean N 1 p Ω))

end ExtensionDomain

/-! ### Comparison with the tensor norm at order one -/

section Compare

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {ι : Type*} [Fintype ι] [LinearOrder ι] {b : Basis ι ℝ E} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {Ω : Opens E} {μ : Measure E} [μ.IsAddHaarMeasure]

omit [Fact (1 ≤ p)] [μ.IsAddHaarMeasure] in
/-- Let $E$ be finite-dimensional and let $F$ be complete. If $f = g$ almost everywhere on $\Omega$,
then the Sobolev seminorms of order $k$ of $f$ and $g$ on $\Omega$ are equal. The chosen weak
derivatives of two functions that are equal almost everywhere are equal almost everywhere, or
both absent. -/
theorem sobolevSeminorm_congr_ae {k : ℕ} {f g : E → F} (hfg : f =ᵐ[μ.restrict (Ω : Set E)] g) :
    sobolevSeminorm f k p Ω μ = sobolevSeminorm g k p Ω μ := by
  by_cases h : ∃ w, HasWeakIteratedFDerivOn k f w Ω μ
  · obtain ⟨w, hw⟩ := h
    unfold sobolevSeminorm
    rw [eLpNorm_congr_ae
        ((ae_restrict_iff' Ω.isOpen.measurableSet).2 hw.weakIteratedFDeriv_ae_eq),
      eLpNorm_congr_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).2
        (hw.congr_ae hfg (Filter.EventuallyEq.refl _ _)).weakIteratedFDeriv_ae_eq)]
  · have h' : ¬ ∃ w, HasWeakIteratedFDerivOn k g w Ω μ := fun ⟨w, hw⟩ ↦
      h ⟨w, hw.congr_ae hfg.symm (Filter.EventuallyEq.refl _ _)⟩
    simp only [sobolevSeminorm, weakIteratedFDeriv, dite_eq_right h, dite_eq_right h']

omit [Fact (1 ≤ p)] [μ.IsAddHaarMeasure] in
/-- Let $E$ be finite-dimensional and let $F$ be complete. If $f = g$ almost everywhere on $\Omega$,
then the Sobolev norms of order $k$ of $f$ and $g$ on $\Omega$ are equal. The chosen weak
derivatives of two functions that are equal almost everywhere are equal almost everywhere, or
both absent. -/
theorem sobolevNorm_congr_ae {k : ℕ} {f g : E → F} (hfg : f =ᵐ[μ.restrict (Ω : Set E)] g) :
    sobolevNorm f k p Ω μ = sobolevNorm g k p Ω μ := by
  have key : ∀ n : ℕ, eLpNorm (weakIteratedFDeriv n f Ω μ) p (μ.restrict (Ω : Set E))
      = eLpNorm (weakIteratedFDeriv n g Ω μ) p (μ.restrict (Ω : Set E)) := fun _ ↦
    sobolevSeminorm_congr_ae hfg
  rcases eq_or_ne p ⊤ with rfl | hp
  · simp only [sobolevNorm, key, ↓reduceIte]
  · simp only [sobolevNorm, hp, key, ↓reduceIte]

namespace SobolevMultiIndex

omit [FiniteDimensional ℝ E] [CompleteSpace F] [Fact (1 ≤ p)] [μ.IsAddHaarMeasure] in
/-- For $u, v \in W^{k,p}(\Omega)$, the function of $u - v$ is the difference of the functions of
$u$ and $v$, almost everywhere on $\Omega$. -/
theorem fn_sub {k : ℕ} (u v : SobolevMultiIndex F b k p Ω μ) :
    fn (u - v) =ᵐ[μ.restrict (Ω : Set E)] fn u - fn v :=
  Lp.coeFn_sub (weakDeriv u 0) (weakDeriv v 0)

/-- **The norm of $W^{1,p}(\Omega)$ in the multi-index form is bounded by the tensor Sobolev norm.**
Let $E$ be finite-dimensional with an additive Haar measure, let $F$ be complete, and let
$1 \le p < \infty$. For $u \in W^{1,p}(\Omega)$,
$$\|u\|_{W^{1,p}(\Omega)} \le \Big(1 + \sum_i \|\mathrm{ev}_{b_i}\|\Big) \|u\|_{1,p,\Omega},$$
where $\mathrm{ev}_{b_i}$ evaluates a $1$-linear map at $b_i$, and $\|u\|_{1,p,\Omega}$ is
`sobolevNorm` of `Numlib.Analysis.Sobolev.Domain`.

The function is the derivative of order $0$, and each partial derivative $\partial_i u$ is the
weak derivative tensor of order one evaluated at $b_i$. The left side is the real norm mapped to
$[0, \infty]$. -/
theorem ofReal_norm_le_sobolevNorm (hp' : p ≠ ⊤) (u : SobolevMultiIndex F b 1 p Ω μ) :
    ENNReal.ofReal ‖u‖ ≤ (1 + ∑ i, ‖ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ E) F
      ![b i]‖ₑ) * sobolevNorm (fn u) 1 p Ω μ := by
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hf : MemSobolev (fn u) 1 p Ω μ := (memSobolevMultiIndex u).memSobolev
  have h0 : eLpNorm (fn u) p (μ.restrict (Ω : Set E)) ≤ sobolevNorm (fn u) 1 p Ω μ := by
    have hW := hasWeakIteratedFDerivOn_zero (μ := μ) (hf.memLp.locallyIntegrableOn hp)
    have hae : ∀ᵐ x ∂μ.restrict (Ω : Set E),
        ‖weakIteratedFDeriv 0 (fn u) Ω μ x‖ = ‖fn u x‖ := by
      filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).2 hW.weakIteratedFDeriv_ae_eq]
        with x hx
      rw [hx]
      exact LinearIsometryEquiv.norm_map _ _
    rw [← eLpNorm_congr_norm_ae (hf.memLp_weakIteratedFDeriv (Nat.zero_le 1)).aestronglyMeasurable
      hf.memLp.aestronglyMeasurable hae]
    exact eLpNorm_weakIteratedFDeriv_le_sobolevNorm hp hp' (Nat.zero_le 1)
  have hi : ∀ i, eLpNorm (weakDeriv u (MultiIndexLE.single i)) p (μ.restrict (Ω : Set E))
      ≤ ‖ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ E) F ![b i]‖ₑ
        * sobolevNorm (fn u) 1 p Ω μ := by
    intro i
    have h1 := (hasWeakIteratedLineDerivOn u (MultiIndexLE.single i)).of_perm
      (multiIndexTuple_single_perm (b : ι → E) i)
    have h2 := (hf.hasWeakIteratedFDerivOn (n := 1) le_rfl).lineDeriv ![b i]
    have hae : (weakDeriv u (MultiIndexLE.single i) : E → F) =ᵐ[μ.restrict (Ω : Set E)]
        fun x ↦ ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ E) F ![b i]
          (weakIteratedFDeriv 1 (fn u) Ω μ x) :=
      (ae_restrict_iff' Ω.isOpen.measurableSet).2 (h1.ae_eq h2)
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_comp_continuousLinearMap_le _ _ p).trans ?_
    gcongr
    exact eLpNorm_weakIteratedFDeriv_le_sobolevNorm hp hp' le_rfl
  have hterm : ∀ β : MultiIndexLE ι 1, ENNReal.ofReal ‖weakDeriv u β‖
      = eLpNorm (weakDeriv u β) p (μ.restrict (Ω : Set E)) := fun β ↦ by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  calc ENNReal.ofReal ‖u‖ ≤ ENNReal.ofReal (∑ β, ‖weakDeriv u β‖) :=
        ENNReal.ofReal_le_ofReal (norm_le_sum_norm_weakDeriv u)
    _ = ∑ β, eLpNorm (weakDeriv u β) p (μ.restrict (Ω : Set E)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        exact Finset.sum_congr rfl fun β _ ↦ hterm β
    _ = eLpNorm (fn u) p (μ.restrict (Ω : Set E))
          + ∑ i, eLpNorm (weakDeriv u (MultiIndexLE.single i)) p (μ.restrict (Ω : Set E)) :=
        MultiIndexLE.sum_univ_one _
    _ ≤ sobolevNorm (fn u) 1 p Ω μ + ∑ i, ‖ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ E) F
          ![b i]‖ₑ * sobolevNorm (fn u) 1 p Ω μ :=
        add_le_add h0 (Finset.sum_le_sum fun i _ ↦ hi i)
    _ = _ := by rw [add_mul, one_mul, Finset.sum_mul]

omit [μ.IsAddHaarMeasure] in
/-- **The norm of $W^{k,p}(\Omega)$ in the multi-index form is bounded by the tensor Sobolev norm**,
at every order. Let $E$ be finite-dimensional, let $F$ be complete, and let $1 \le p < \infty$.
Write $\|u\|_{k,p,\Omega}$ for `sobolevNorm`, and for a multi-index $\alpha$ write
$\mathrm{ev}_\alpha$ for the evaluation of a multilinear map of order $|\alpha|$ at the tuple of
directions that names $\alpha$ (`multiIndexTuple`). For $u \in W^{k,p}(\Omega)$,
$$\|u\|_{W^{k,p}(\Omega)} \le \Big(\sum_{|\alpha| \le k} \|\mathrm{ev}_\alpha\|\Big)
  \|u\|_{k,p,\Omega}.$$

Each $\partial^\alpha u$ is the weak derivative tensor of order $|\alpha|$ evaluated at that
tuple. The case of order one is `SobolevMultiIndex.ofReal_norm_le_sobolevNorm`. The left side is
the real norm mapped to $[0, \infty]$. -/
theorem ofReal_norm_le_sobolevNorm_of_order {k : ℕ} (hp' : p ≠ ⊤)
    (u : SobolevMultiIndex F b k p Ω μ) :
    ENNReal.ofReal ‖u‖ ≤ (∑ α : MultiIndexLE ι k, ‖ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin (∑ i, α.1 i) ↦ E) F (multiIndexTuple (b : ι → E) α.1)‖ₑ)
      * sobolevNorm (SobolevMultiIndex.fn u) k p Ω μ := by
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hf : MemSobolev (SobolevMultiIndex.fn u) k p Ω μ :=
    (SobolevMultiIndex.memSobolevMultiIndex u).memSobolev
  have hα : ∀ α : MultiIndexLE ι k, eLpNorm (SobolevMultiIndex.weakDeriv u α) p
      (μ.restrict (Ω : Set E)) ≤ ‖ContinuousMultilinearMap.apply ℝ (fun _ : Fin (∑ i, α.1 i) ↦ E)
        F (multiIndexTuple (b : ι → E) α.1)‖ₑ * sobolevNorm (SobolevMultiIndex.fn u) k p Ω μ := by
    intro α
    have h1 := SobolevMultiIndex.hasWeakIteratedLineDerivOn u α
    have h2 := (hf.hasWeakIteratedFDerivOn (n := ∑ i, α.1 i) α.2).lineDeriv
      (multiIndexTuple (b : ι → E) α.1)
    have hae : (SobolevMultiIndex.weakDeriv u α : E → F) =ᵐ[μ.restrict (Ω : Set E)]
        fun x ↦ ContinuousMultilinearMap.apply ℝ (fun _ : Fin (∑ i, α.1 i) ↦ E) F
          (multiIndexTuple (b : ι → E) α.1)
          (weakIteratedFDeriv (∑ i, α.1 i) (SobolevMultiIndex.fn u) Ω μ x) :=
      (ae_restrict_iff' Ω.isOpen.measurableSet).2 (h1.ae_eq h2)
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_comp_continuousLinearMap_le _ _ p).trans ?_
    gcongr
    exact eLpNorm_weakIteratedFDeriv_le_sobolevNorm hp hp' α.2
  have hterm : ∀ α : MultiIndexLE ι k, ENNReal.ofReal ‖SobolevMultiIndex.weakDeriv u α‖
      = eLpNorm (SobolevMultiIndex.weakDeriv u α) p (μ.restrict (Ω : Set E)) := fun α ↦ by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  calc ENNReal.ofReal ‖u‖ ≤ ENNReal.ofReal (∑ α, ‖SobolevMultiIndex.weakDeriv u α‖) :=
        ENNReal.ofReal_le_ofReal (SobolevMultiIndex.norm_le_sum_norm_weakDeriv u)
    _ = ∑ α, eLpNorm (SobolevMultiIndex.weakDeriv u α) p (μ.restrict (Ω : Set E)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        exact Finset.sum_congr rfl fun α _ ↦ hterm α
    _ ≤ ∑ α : MultiIndexLE ι k, ‖ContinuousMultilinearMap.apply ℝ (fun _ : Fin (∑ i, α.1 i) ↦ E) F
          (multiIndexTuple (b : ι → E) α.1)‖ₑ * sobolevNorm (SobolevMultiIndex.fn u) k p Ω μ :=
        Finset.sum_le_sum fun α _ ↦ hα α
    _ = _ := by rw [Finset.sum_mul]

omit [Fact (1 ≤ p)] in
/-- Let $E$ be finite-dimensional with an additive Haar measure, and let $F$ be complete. A function
$v$ of class $C^k$ with compact support is, almost everywhere on $\Omega$, the function of an
element of $W^{k,p}(\Omega)$. The case of class $C^\infty$ is
`ContDiff.exists_sobolevMultiIndex_of_hasCompactSupport`. -/
theorem _root_.ContDiff.exists_sobolevMultiIndex_of_hasCompactSupport' {k : ℕ} {v : E → F}
    (hv : ContDiff ℝ k v) (hvc : HasCompactSupport v) :
    ∃ u : SobolevMultiIndex F b k p Ω μ, SobolevMultiIndex.fn u =ᵐ[μ.restrict (Ω : Set E)] v := by
  refine MemSobolevMultiIndex.exists_sobolevMultiIndex (MemSobolev.memSobolevMultiIndex ?_)
  refine ⟨(hv.continuous.memLp_of_hasCompactSupport hvc).restrict _, fun n hn ↦ ⟨_,
    ContDiffOn.hasWeakIteratedFDerivOn hv.contDiffOn (by exact_mod_cast hn), ?_⟩⟩
  exact ((hv.continuous_iteratedFDeriv (m := n) (by exact_mod_cast hn)).memLp_of_hasCompactSupport
    (hvc.iteratedFDeriv n)).restrict _

omit [Fact (1 ≤ p)] in
/-- Let $E$ be finite-dimensional with an additive Haar measure, and let $F$ be complete. A function
$v$ of class $C^\infty$ with compact support is, almost everywhere on $\Omega$, the function of
an element of $W^{k,p}(\Omega)$. -/
theorem _root_.ContDiff.exists_sobolevMultiIndex_of_hasCompactSupport {k : ℕ} {v : E → F}
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    ∃ u : SobolevMultiIndex F b k p Ω μ, fn u =ᵐ[μ.restrict (Ω : Set E)] v :=
  (hv.of_le (by simp)).exists_sobolevMultiIndex_of_hasCompactSupport' hvc

/-- **A smooth function is the function of an element of $W^{k,p}(\Omega)$ for a bounded open set
$\Omega$.** Let $\Omega \subseteq \mathbb{R}^N$ be open and bounded, and let
$\varphi : \mathbb{R}^N \to \mathbb{R}$ be of class $C^\infty$. Then there is
$u \in W^{k,p}(\Omega)$ whose function equals $\varphi$ almost everywhere on $\Omega$. The proof
multiplies $\varphi$ by a smooth compactly supported function equal to $1$ on
$\overline{\Omega}$. -/
theorem _root_.SobolevEuclidean.exists_fn_ae_eq_of_contDiff {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {k : ℕ} {p : ℝ≥0∞}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ u : SobolevEuclidean N k p Ω,
      fn u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] φ := by
  obtain ⟨R, -, hR⟩ := hb.subset_ball_lt 0 0
  have hcl : closure (Ω : Set (EuclideanSpace ℝ (Fin N))) ⊆ closedBall 0 R :=
    closure_minimal (hR.trans ball_subset_closedBall) isClosed_closedBall
  obtain ⟨χ, hχ, hχ1, hχs, -⟩ := hb.isCompact_closure.exists_contDiff_eqOn_one
    (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin N))) (ε := R + 1))
    (hcl.trans (closedBall_subset_ball (by linarith)))
  have hχc : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (R + 1))
      ((subset_tsupport χ).trans (hχs.trans ball_subset_closedBall))
  obtain ⟨u, hu⟩ := (hχ.mul hφ).exists_sobolevMultiIndex_of_hasCompactSupport
    (b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis) (k := k) (p := p) (Ω := Ω)
    (μ := volume) hχc.mul_right
  refine ⟨u, hu.trans ?_⟩
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [hχ1 (subset_closure hx), Pi.one_apply, one_mul]

end SobolevMultiIndex

end Compare
/-! ### The cut-off sequence $\zeta_n u \to u$ -/

section CutoffSequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] {ι : Type*} [Fintype ι] [LinearOrder ι]
  {b : Basis ι ℝ E} {p : ℝ≥0∞} {Ω : Opens E} {μ : Measure E}

omit [FiniteDimensional ℝ E] in
/-- **The Leibniz rule for a smooth factor.** Let $w$ be a weak derivative of the real function $u$
along the direction $y$ on $\Omega$, and let $g : E \to \mathbb{R}$ be of class $C^\infty$. Then
$g u$ has the weak derivative $g\, w + (\partial_y g) u$ along $y$ on $\Omega$, with
$\partial_y g(x) = Dg(x)\, y$. This is `HasWeakIteratedLineDerivOn.mul_contDiff` with the
factors in the other order. -/
theorem HasWeakIteratedLineDerivOn.contDiff_mul {u w : E → ℝ} {y : E}
    (h : HasWeakIteratedLineDerivOn ![y] u w Ω μ) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    HasWeakIteratedLineDerivOn ![y] (fun x ↦ g x * u x)
      (fun x ↦ g x * w x + fderiv ℝ g x y * u x) Ω μ :=
  (h.mul_contDiff rfl hg).congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    (Eventually.of_forall fun x ↦ by
      change w x * g x + u x * iteratedFDeriv ℝ 1 g x ![y] = g x * w x + fderiv ℝ g x y * u x
      rw [iteratedFDeriv_one_apply, Matrix.cons_val_zero]
      ring)

/-- **The Leibniz rule for a smooth factor, in the tensor form at order one.** Let $E$ be
finite-dimensional, let $w$ be a first-order weak derivative of the real function $f$ on
$\Omega$ (a $1$-linear map at each point), and let $g : E \to \mathbb{R}$ be of class
$C^\infty$. Then $g f$ has the first-order weak derivative $g\, w + f\, D^1 g$ on $\Omega$,
where $D^1 g$ is the classical derivative of $g$ as a $1$-linear map. This is
`HasWeakIteratedLineDerivOn.mul_contDiff` in every direction at once. -/
theorem HasWeakIteratedFDerivOn.contDiff_mul_one {f : E → ℝ} {w : E → E [×1]→L[ℝ] ℝ}
    (h : HasWeakIteratedFDerivOn 1 f w Ω μ) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    HasWeakIteratedFDerivOn 1 (fun x ↦ g x * f x)
      (fun x ↦ g x • w x + f x • iteratedFDeriv ℝ 1 g x) Ω μ where
  locallyIntegrableOn := by
    simpa only [mul_comm] using h.locallyIntegrableOn.mul_continuous hg.continuous
  locallyIntegrableOn_weakDeriv :=
    (h.locallyIntegrableOn_weakDeriv.continuousOn_smul Ω.isOpen.isLocallyClosed
      hg.continuous.continuousOn).add (h.locallyIntegrableOn.smul_continuousOn
        Ω.isOpen.isLocallyClosed
        (hg.iteratedFDeriv_right (m := ∞) (i := 1) (by simp)).continuous.continuousOn)
  integral_smul_eq φ y := by
    have key := ((h.lineDeriv y).mul_contDiff rfl hg).integral_smul_eq φ
    have e1 : ∫ x in (Ω : Set E), iteratedFDeriv ℝ 1 φ x y • (g x * f x) ∂μ
        = ∫ x in (Ω : Set E), iteratedFDeriv ℝ 1 φ x y • (f x * g x) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [mul_comm (g x)])
    have e2 : ∫ x in (Ω : Set E), φ x • (g x • w x + f x • iteratedFDeriv ℝ 1 g x) y ∂μ
        = ∫ x in (Ω : Set E), φ x • (w x y * g x + f x * iteratedFDeriv ℝ 1 g x y) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring)
    rw [e1, e2, key]

variable [IsLocallyFiniteMeasure μ]

omit [FiniteDimensional ℝ E] in
/-- **A smooth factor, bounded with bounded derivative, preserves $W^{1,p}(\Omega)$.** Let $\mu$ be
locally finite and $p \ge 1$. If $u \in W^{1,p}(\Omega)$ is real and $g : E \to \mathbb{R}$ is
of class $C^\infty$ with $|g(x)| \le M$ and $\|Dg(x)\| \le M$ for all $x$, then
$g u \in W^{1,p}(\Omega)$. The weak derivatives are $g\, \partial_i u + (\partial_i g) u$
(`HasWeakIteratedLineDerivOn.contDiff_mul`). -/
theorem MemSobolevMultiIndex.contDiff_mul {u : E → ℝ} (hp : 1 ≤ p)
    (hu : MemSobolevMultiIndex b u 1 p Ω μ) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M ∧ ‖fderiv ℝ g x‖ ≤ M) :
    MemSobolevMultiIndex b (fun x ↦ g x * u x) 1 p Ω μ := by
  have hum : AEStronglyMeasurable u (μ.restrict (Ω : Set E)) := hu.memLp.aestronglyMeasurable
  have hgm : AEStronglyMeasurable g (μ.restrict (Ω : Set E)) := hg.continuous.aestronglyMeasurable
  have hbound : ∀ {f : E → ℝ}, MemLp f p (μ.restrict (Ω : Set E)) →
      MemLp (fun x ↦ g x * f x) p (μ.restrict (Ω : Set E)) := fun {f} hf ↦
    (hf.const_mul M).of_le (hgm.mul hf.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hM x).1.trans (le_abs_self M)) (abs_nonneg _))
  have hgu := hbound hu.memLp
  refine ⟨hgu, fun β hβ ↦ ?_⟩
  rcases MultiIndexLE.eq_zero_or_exists_eq_single ⟨β, hβ⟩ with h0 | ⟨i, hi⟩
  · obtain rfl : β = 0 := congrArg Subtype.val h0
    exact ⟨_, HasWeakIteratedLineDerivOn.of_length_eq_zero (by simp) _
      (hgu.locallyIntegrableOn hp), hgu⟩
  · obtain rfl : β = Pi.single i 1 := congrArg Subtype.val hi
    obtain ⟨w, hw, hwp⟩ := hu.2 (Pi.single i 1) (by simp)
    have hw' : HasWeakIteratedLineDerivOn ![b i] u w Ω μ :=
      hw.of_perm (multiIndexTuple_single_perm (b : ι → E) i)
    refine ⟨_, (hw'.contDiff_mul hg).of_perm (multiIndexTuple_single_perm (b : ι → E) i).symm,
      (hbound hwp).add ((hu.memLp.const_mul (M * ‖b i‖)).of_le
        (((hg.fderiv_right (m := ∞) le_rfl).clm_apply
          contDiff_const).continuous.aestronglyMeasurable.mul hum)
        (Eventually.of_forall fun x ↦ ?_))⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right (((fderiv ℝ g x).le_opNorm (b i)).trans ?_) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_right (hM x).2 (norm_nonneg _)).trans (le_abs_self _)

variable [μ.IsAddHaarMeasure]

omit [IsLocallyFiniteMeasure μ] in
/-- Let $E$ be finite-dimensional with an additive Haar measure $\mu$, let $p \ne \infty$, let $s$
be measurable, and let $f \in L^p(s)$. If $r_j \to \infty$, then
$$\|\mathbf{1}_{E \setminus B(0, r_j)}\, f\|_{L^p(s)} \to 0.$$
This is `MeasureTheory.MemLp.tendsto_eLpNorm_indicator_compl_ball` for the measure restricted to
$s$. -/
theorem MeasureTheory.MemLp.tendsto_eLpNorm_indicator_compl_ball_restrict {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (hp' : p ≠ ⊤) {s : Set E} (hs : MeasurableSet s)
    {f : E → G}
    (hf : MemLp f p (μ.restrict s)) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun j ↦ eLpNorm ((ball (0 : E) (r j))ᶜ.indicator f) p (μ.restrict s)) atTop
      (𝓝 0) := by
  refine (((memLp_indicator_iff_restrict hs.nullMeasurableSet).2
    hf).tendsto_eLpNorm_indicator_compl_ball hp' hr).congr fun j ↦ ?_
  rw [Set.indicator_indicator, eLpNorm_indicator_eq_eLpNorm_restrict
    (measurableSet_ball.compl.inter hs).nullMeasurableSet, eLpNorm_indicator_eq_eLpNorm_restrict
    measurableSet_ball.compl.nullMeasurableSet, Measure.restrict_restrict measurableSet_ball.compl]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsLocallyFiniteMeasure μ] [μ.IsAddHaarMeasure] in
/-- Let $c : E \to [0, 1]$ be continuous with $c = 1$ on the open ball $B(0, R)$, and let $f$ be
almost everywhere strongly measurable on $\Omega$. Then
$$\|(c - 1) f\|_{L^p(\Omega)} \le \|\mathbf{1}_{E \setminus B(0, R)}\, f\|_{L^p(\Omega)}.$$
-/
theorem eLpNorm_sub_one_mul_le_of_eqOn_ball {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : E → ℝ} (hc : Continuous c) (hc01 : ∀ x, c x ∈ Icc (0 : ℝ) 1) {R : ℝ}
    (hcR : ∀ x ∈ ball (0 : E) R, c x = 1) {f : E → G}
    (hf : AEStronglyMeasurable f (μ.restrict (Ω : Set E))) :
    eLpNorm (fun x ↦ (c x - 1) • f x) p (μ.restrict (Ω : Set E))
      ≤ eLpNorm ((ball (0 : E) R)ᶜ.indicator f) p (μ.restrict (Ω : Set E)) := by
  refine eLpNorm_mono_ae ((hc.sub continuous_const).aestronglyMeasurable.smul hf)
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ ball (0 : E) R
  · simp [hcR x hx]
  · rw [Set.indicator_of_mem (Set.mem_compl hx), norm_smul, Real.norm_eq_abs]
    refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [(hc01 x).1, (hc01 x).2]

/-- **The cut-off sequence approximates in $W^{1,p}(\Omega)$, tensor form**, for any open set
$\Omega$ and $1 \le p < \infty$. Let $E$ be finite-dimensional with a locally finite additive
Haar measure. Let $\zeta : E \to [0, 1]$ be of class $C^\infty$, equal to $1$ on the closed ball
$\bar B(0, 1)$ and supported in $\bar B(0, 2)$, and put $\zeta_n(x) = \zeta(x / (n + 1))$. Then
for every real $f \in W^{1,p}(\Omega)$:
* every $\zeta_n f$ lies in $W^{1,p}(\Omega)$;
* $\|\zeta_n f - f\|_{W^{1,p}(\Omega)} \to 0$ as $n \to \infty$.

This is footnote 5 of [brezis2011functional], §9.1, the sequence $\zeta_n u$ of Corollary 9.8,
Theorem 9.17 and Proposition 9.18. The Sobolev space and norm are `MemSobolev` and `sobolevNorm`
of `Numlib.Analysis.Sobolev.Domain`; the form for the space `SobolevMultiIndex` is
`SobolevMultiIndex.tendsto_cutoff_smul`. A function $\zeta$ exists by
`exists_contDiff_eqOn_one_closedBall_one`. The weak gradient of $\zeta_n f$ is
$\zeta_n \nabla f + f \nabla \zeta_n$ (`HasWeakIteratedFDerivOn.contDiff_mul_one`). The terms
$(\zeta_n - 1) f$ and $(\zeta_n - 1) \nabla f$ are bounded by the $L^p$ mass outside
$B(0, n + 1)$ (`MeasureTheory.MemLp.tendsto_eLpNorm_indicator_compl_ball_restrict`), and
$\|\nabla \zeta_n\|_\infty \le \|\nabla \zeta\|_\infty / (n + 1)$. -/
theorem MemSobolev.tendsto_sobolevNorm_cutoff_mul_sub (hp : 1 ≤ p) (hp' : p ≠ ⊤) {ζ : E → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζ01 : ∀ x, ζ x ∈ Icc (0 : ℝ) 1) (hζ1 : EqOn ζ 1 (closedBall 0 1))
    (hζs : tsupport ζ ⊆ closedBall 0 2) {f : E → ℝ} (hf : MemSobolev f 1 p Ω μ) :
    (∀ n : ℕ, MemSobolev (fun x ↦ ζ ((n + 1 : ℝ)⁻¹ • x) * f x) 1 p Ω μ) ∧
      Tendsto (fun n : ℕ ↦ sobolevNorm (fun x ↦ ζ ((n + 1 : ℝ)⁻¹ • x) * f x - f x) 1 p Ω μ)
        atTop (𝓝 0) := by
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hζc : HasCompactSupport ζ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 2) (isClosed_tsupport ζ) hζs
  obtain ⟨Mζ, hMζ0, hMζ⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖fderiv ℝ ζ x‖ ≤ M := by
    obtain ⟨M, hM⟩ := (hζc.fderiv ℝ).exists_bound_of_continuous (hζ.continuous_fderiv (by simp))
    exact ⟨max M 0, le_max_right _ _, fun x ↦ (hM x).trans (le_max_left _ _)⟩
  -- the cut-offs `ζ_n`
  set R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1 with hRdef
  have hRpos : ∀ n, 0 < R n := fun n ↦ by simp only [hRdef]; positivity
  set c : ℕ → E → ℝ := fun n x ↦ ζ ((R n)⁻¹ • x) with hcdef
  have hcs : ∀ n, ContDiff ℝ ∞ (c n) := fun n ↦ hζ.comp (contDiff_id.const_smul _)
  have hc01 : ∀ n x, c n x ∈ Icc (0 : ℝ) 1 := fun n x ↦ hζ01 _
  have hcd : ∀ n x, fderiv ℝ (c n) x = (R n)⁻¹ • fderiv ℝ ζ ((R n)⁻¹ • x) := fun n x ↦ by
    have h : HasFDerivAt (c n) ((fderiv ℝ ζ ((R n)⁻¹ • x)).comp
        ((R n)⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
      ((hζ.differentiable (by simp)) _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul _)
    rw [h.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  have hcdn : ∀ n x, ‖iteratedFDeriv ℝ 1 (c n) x‖ ≤ (R n)⁻¹ * Mζ := fun n x ↦ by
    rw [norm_iteratedFDeriv_one, hcd, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hRpos n)]
    exact mul_le_mul_of_nonneg_left (hMζ _) (inv_pos.2 (hRpos n)).le
  have hc1 : ∀ n, ∀ x ∈ ball (0 : E) (R n), c n x = 1 := fun n x hx ↦ by
    refine hζ1 (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hRpos n), inv_mul_le_iff₀ (hRpos n),
      mul_one]
    exact (mem_ball_zero_iff.1 hx).le
  have hcbound : ∀ n, MemLp (c n) ⊤ (μ.restrict (Ω : Set E)) := fun n ↦
    memLp_top_of_bound (hcs n).continuous.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [(hc01 n x).1], (hc01 n x).2⟩)
  -- the weak gradients
  obtain ⟨w, hw, hwp⟩ := hf.exists_hasWeakIteratedFDerivOn (n := 1) le_rfl
  have hwn : ∀ n, HasWeakIteratedFDerivOn 1 (fun x ↦ c n x * f x)
      (fun x ↦ c n x • w x + f x • iteratedFDeriv ℝ 1 (c n) x) Ω μ := fun n ↦
    hw.contDiff_mul_one (hcs n)
  have hwn' : ∀ n, HasWeakIteratedFDerivOn 1 (fun x ↦ c n x * f x - f x)
      (fun x ↦ (c n x - 1) • w x + f x • iteratedFDeriv ℝ 1 (c n) x) Ω μ := fun n ↦
    ((hwn n).sub hw).congr_ae (Eventually.of_forall fun x ↦ rfl)
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.sub_apply, sub_smul, one_smul]
        abel)
  have hfD : ∀ n, MemLp (fun x ↦ f x • iteratedFDeriv ℝ 1 (c n) x) p (μ.restrict (Ω : Set E)) :=
    fun n ↦ by
    refine (hf.memLp.const_mul ((R n)⁻¹ * Mζ)).of_le
      (hf.memLp.aestronglyMeasurable.smul ((hcs n).iteratedFDeriv_right (m := ∞) (i := 1)
        (by simp)).continuous.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (R n)⁻¹ * Mζ), mul_comm]
    exact mul_le_mul_of_nonneg_right (hcdn n x) (abs_nonneg _)
  -- membership
  have hmem : ∀ n, MemSobolev (fun x ↦ c n x * f x) 1 p Ω μ := fun n ↦ by
    have h0 : MemLp (fun x ↦ c n x * f x) p (μ.restrict (Ω : Set E)) :=
      (hcbound n).smul hf.memLp
    refine ⟨h0, fun m hm ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by exact_mod_cast hm) with rfl | rfl
    · exact ((memSobolev_zero_order hp).2 h0).2 0 le_rfl
    · exact ⟨_, hwn n, ((hcbound n).smul hwp).add (hfD n)⟩
  refine ⟨hmem, ?_⟩
  -- the estimates
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hind0 := hf.memLp.tendsto_eLpNorm_indicator_compl_ball_restrict hp' hΩm hR
  have hind1 := hwp.tendsto_eLpNorm_indicator_compl_ball_restrict hp' hΩm hR
  have hE0 : Tendsto (fun n ↦ eLpNorm (weakIteratedFDeriv 0 (fun x ↦ c n x * f x - f x) Ω μ) p
      (μ.restrict (Ω : Set E))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hind0
      (fun _ ↦ zero_le) fun n ↦ ?_
    have hloc : LocallyIntegrableOn (fun x ↦ c n x * f x - f x) Ω μ :=
      (hwn' n).locallyIntegrableOn
    have hfm := hf.memLp.aestronglyMeasurable
    have hm1 : AEStronglyMeasurable (fun x ↦ c n x * f x - f x) (μ.restrict (Ω : Set E)) :=
      ((hcs n).continuous.aestronglyMeasurable.mul hfm).sub hfm
    rw [(hasWeakIteratedFDerivOn_zero hloc).eLpNorm_weakIteratedFDeriv,
      eLpNorm_congr_norm_ae (g := fun x ↦ (c n x - 1) • f x)
        ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.continuous.comp_aestronglyMeasurable hm1)
        (((hcs n).continuous.sub continuous_const).aestronglyMeasurable.smul hfm)
        (Eventually.of_forall fun x ↦ by
          rw [LinearIsometryEquiv.norm_map, sub_smul, one_smul, smul_eq_mul])]
    exact eLpNorm_sub_one_mul_le_of_eqOn_ball (hcs n).continuous (hc01 n) (hc1 n)
      hf.memLp.aestronglyMeasurable
  have hE1 : Tendsto (fun n ↦ eLpNorm (weakIteratedFDeriv 1 (fun x ↦ c n x * f x - f x) Ω μ) p
      (μ.restrict (Ω : Set E))) atTop (𝓝 0) := by
    have hB : Tendsto (fun n ↦ ENNReal.ofReal ((R n)⁻¹ * Mζ)
        * eLpNorm f p (μ.restrict (Ω : Set E))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ (R n)⁻¹ * Mζ) atTop (𝓝 0) := by
        simpa [hRdef, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const Mζ
      have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1)
        (Or.inr hf.memLp.eLpNorm_ne_top)
      simpa using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hind1.add hB) (fun _ ↦ zero_le) fun n ↦ ?_
    rw [(hwn' n).eLpNorm_weakIteratedFDeriv]
    refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
    · exact eLpNorm_sub_one_mul_le_of_eqOn_ball (hcs n).continuous (hc01 n) (hc1 n)
        hwp.aestronglyMeasurable
    · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (f := fun x ↦ f x • iteratedFDeriv ℝ 1 (c n) x) (g := f) (c := (R n)⁻¹ * Mζ)
        (hfD n).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_) p
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hcdn n x) (norm_nonneg _)
  -- the convergence of the Sobolev norm
  have hsum : Tendsto (fun n ↦ (1 + 1 : ℝ≥0∞) *
      (eLpNorm (weakIteratedFDeriv 0 (fun x ↦ c n x * f x - f x) Ω μ) p (μ.restrict (Ω : Set E))
        + eLpNorm (weakIteratedFDeriv 1 (fun x ↦ c n x * f x - f x) Ω μ) p
          (μ.restrict (Ω : Set E)))) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (hE0.add hE1) (Or.inr (by simp))
  have key : ∀ n, sobolevNorm (fun x ↦ c n x * f x - f x) 1 p Ω μ ≤ (1 + 1 : ℝ≥0∞) *
      (eLpNorm (weakIteratedFDeriv 0 (fun x ↦ c n x * f x - f x) Ω μ) p (μ.restrict (Ω : Set E))
        + eLpNorm (weakIteratedFDeriv 1 (fun x ↦ c n x * f x - f x) Ω μ) p
          (μ.restrict (Ω : Set E))) := fun n ↦ by
    have := sobolevNorm_le_of_forall_eLpNorm_le (f := fun x ↦ c n x * f x - f x) (k := 1)
      (Ω := Ω) (μ := μ) hp hp'
      (c := eLpNorm (weakIteratedFDeriv 0 (fun x ↦ c n x * f x - f x) Ω μ) p
          (μ.restrict (Ω : Set E))
        + eLpNorm (weakIteratedFDeriv 1 (fun x ↦ c n x * f x - f x) Ω μ) p
          (μ.restrict (Ω : Set E))) fun m hm ↦ ?_
    · simpa using this
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
    · exact le_add_right le_rfl
    · exact le_add_left le_rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le) key

namespace SobolevMultiIndex

variable [Fact (1 ≤ p)]

/-- **The cut-off sequence approximates in $W^{1,p}(\Omega)$**, for any open set $\Omega$ and
$1 \le p < \infty$. Let $E$ be finite-dimensional with a locally finite additive Haar measure.
Let $\zeta : E \to [0, 1]$ be of class $C^\infty$, equal to $1$ on $\bar B(0, 1)$ and supported
in $\bar B(0, 2)$, and put $\zeta_n(x) = \zeta(x / (n + 1))$. Then for every
$u \in W^{1,p}(\Omega)$ with real values there is a sequence $v_n \in W^{1,p}(\Omega)$ such
that:
* the function of $v_n$ is $\zeta_n u$ almost everywhere on $\Omega$;
* for almost every $x \in \Omega$ with $\|x\| > 2(n + 1)$, the function of $v_n$ vanishes at
  $x$;
* $v_n \to u$ in $W^{1,p}(\Omega)$.

This is footnote 5 of [brezis2011functional], §9.1, and the sequence $\zeta_n u$ used in
Corollary 9.8, Theorem 9.17 and Proposition 9.18. A function $\zeta$ exists by
`exists_contDiff_eqOn_one_closedBall_one`. The weak derivatives of $v_n$ are $\zeta_n\,
\partial_i u + (\partial_i \zeta_n) u$ (`MemSobolevMultiIndex.contDiff_mul`). The terms
$(\zeta_n - 1) u$ and $(\zeta_n - 1)\, \partial_i u$ are bounded by the $L^p$ mass outside
$B(0, n + 1)$ (`MeasureTheory.MemLp.tendsto_eLpNorm_indicator_compl_ball_restrict`), and
$\|\nabla \zeta_n\|_\infty \le \|\nabla \zeta\|_\infty / (n + 1)$. -/
theorem tendsto_cutoff_smul (hp' : p ≠ ⊤) {ζ : E → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hζ01 : ∀ x, ζ x ∈ Icc (0 : ℝ) 1) (hζ1 : EqOn ζ 1 (closedBall 0 1))
    (hζs : tsupport ζ ⊆ closedBall 0 2) (u : SobolevMultiIndex ℝ b 1 p Ω μ) :
    ∃ v : ℕ → SobolevMultiIndex ℝ b 1 p Ω μ,
      (∀ n : ℕ, fn (v n) =ᵐ[μ.restrict (Ω : Set E)] fun x ↦ ζ ((n + 1 : ℝ)⁻¹ • x) * fn u x) ∧
      (∀ n : ℕ, ∀ᵐ x ∂μ.restrict (Ω : Set E), 2 * (n + 1 : ℝ) < ‖x‖ → fn (v n) x = 0) ∧
      Tendsto v atTop (𝓝 u) := by
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hζc : HasCompactSupport ζ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 2) (isClosed_tsupport ζ) hζs
  obtain ⟨Mζ, hMζ0, hMζ⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖fderiv ℝ ζ x‖ ≤ M := by
    obtain ⟨M, hM⟩ := (hζc.fderiv ℝ).exists_bound_of_continuous (hζ.continuous_fderiv (by simp))
    exact ⟨max M 0, le_max_right _ _, fun x ↦ (hM x).trans (le_max_left _ _)⟩
  -- the cut-offs `ζ_n`
  set R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1 with hRdef
  have hRpos : ∀ n, 0 < R n := fun n ↦ by simp only [hRdef]; positivity
  have hRinv1 : ∀ n, (R n)⁻¹ ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (by simp [hRdef])
  set c : ℕ → E → ℝ := fun n x ↦ ζ ((R n)⁻¹ • x) with hcdef
  have hcs : ∀ n, ContDiff ℝ ∞ (c n) := fun n ↦ hζ.comp (contDiff_id.const_smul _)
  have hc01 : ∀ n x, c n x ∈ Icc (0 : ℝ) 1 := fun n x ↦ hζ01 _
  have hcd : ∀ n x, fderiv ℝ (c n) x = (R n)⁻¹ • fderiv ℝ ζ ((R n)⁻¹ • x) := fun n x ↦ by
    have h : HasFDerivAt (c n) ((fderiv ℝ ζ ((R n)⁻¹ • x)).comp
        ((R n)⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
      ((hζ.differentiable (by simp)) _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul _)
    rw [h.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  have hcdn : ∀ n x, ‖fderiv ℝ (c n) x‖ ≤ (R n)⁻¹ * Mζ := fun n x ↦ by
    rw [hcd, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hRpos n)]
    exact mul_le_mul_of_nonneg_left (hMζ _) (inv_pos.2 (hRpos n)).le
  have hcM : ∀ n x, |c n x| ≤ max 1 Mζ ∧ ‖fderiv ℝ (c n) x‖ ≤ max 1 Mζ := fun n x ↦
    ⟨(abs_le.2 ⟨by linarith [(hc01 n x).1], (hc01 n x).2⟩).trans (le_max_left _ _),
      (hcdn n x).trans ((mul_le_of_le_one_left hMζ0 (hRinv1 n)).trans (le_max_right _ _))⟩
  have hc1 : ∀ n, ∀ x ∈ ball (0 : E) (R n), c n x = 1 := fun n x hx ↦ by
    refine hζ1 (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hRpos n), inv_mul_le_iff₀ (hRpos n),
      mul_one]
    exact (mem_ball_zero_iff.1 hx).le
  have hc0 : ∀ n x, 2 * R n < ‖x‖ → c n x = 0 := fun n x hx ↦ by
    refine image_eq_zero_of_notMem_tsupport (f := ζ) (x := (R n)⁻¹ • x) fun hmem ↦ ?_
    have h := mem_closedBall_zero_iff.1 (hζs hmem)
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hRpos n), inv_mul_le_iff₀ (hRpos n)]
      at h
    linarith
  -- the elements `v n`
  have hmem : ∀ n, MemSobolevMultiIndex b (fun x ↦ c n x * fn u x) 1 p Ω μ := fun n ↦
    (memSobolevMultiIndex u).contDiff_mul hp (hcs n) (hcM n)
  choose v hv using fun n ↦ (hmem n).exists_sobolevMultiIndex
  refine ⟨v, hv, fun n ↦ ?_, ?_⟩
  · filter_upwards [hv n] with x hx hxn
    rw [hx, hc0 n x hxn, zero_mul]
  -- the weak derivatives of `v n`
  have hperm := fun i ↦ multiIndexTuple_single_perm (b : ι → E) i
  have hwu : ∀ i, HasWeakIteratedLineDerivOn ![b i] (fn u) (weakDeriv u (MultiIndexLE.single i))
      Ω μ := fun i ↦ (hasWeakIteratedLineDerivOn u (MultiIndexLE.single i)).of_perm (hperm i)
  have hwv : ∀ n i, weakDeriv (v n) (MultiIndexLE.single i) =ᵐ[μ.restrict (Ω : Set E)] fun x ↦
      c n x * weakDeriv u (MultiIndexLE.single i) x + fderiv ℝ (c n) x (b i) * fn u x := by
    intro n i
    have h1 : HasWeakIteratedLineDerivOn ![b i] (fun x ↦ c n x * fn u x)
        (weakDeriv (v n) (MultiIndexLE.single i)) Ω μ :=
      ((hasWeakIteratedLineDerivOn (v n) (MultiIndexLE.single i)).of_perm (hperm i)).congr_ae
        (hv n) (EventuallyEq.refl _ _)
    exact (ae_restrict_iff' hΩm).2 (h1.ae_eq ((hwu i).contDiff_mul (hcs n)))
  -- the estimates
  have hind : ∀ f : E → ℝ, MemLp f p (μ.restrict (Ω : Set E)) →
      Tendsto (fun n ↦ eLpNorm ((ball (0 : E) (R n))ᶜ.indicator f) p (μ.restrict (Ω : Set E)))
        atTop (𝓝 0) := fun f hf ↦
    hf.tendsto_eLpNorm_indicator_compl_ball_restrict hp' hΩm
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hE0 : Tendsto (fun n ↦ eLpNorm (weakDeriv (v n - u) 0) p (μ.restrict (Ω : Set E))) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hind _ (memLp u))
      (fun _ ↦ zero_le) fun n ↦ ?_
    have e : weakDeriv (v n - u) 0 = weakDeriv (v n) 0 - weakDeriv u 0 := rfl
    have h : weakDeriv (v n - u) 0 =ᵐ[μ.restrict (Ω : Set E)] fun x ↦ (c n x - 1) • fn u x := by
      rw [e]
      filter_upwards [Lp.coeFn_sub (weakDeriv (v n) 0) (weakDeriv u 0), hv n] with x hx hxv
      rw [hx, Pi.sub_apply, weakDeriv_zero, weakDeriv_zero, hxv, smul_eq_mul]
      ring
    rw [eLpNorm_congr_ae h]
    exact eLpNorm_sub_one_mul_le_of_eqOn_ball (hcs n).continuous (hc01 n) (hc1 n)
      (memLp u).aestronglyMeasurable
  have hEi : ∀ i, Tendsto (fun n ↦ eLpNorm (weakDeriv (v n - u) (MultiIndexLE.single i)) p
      (μ.restrict (Ω : Set E))) atTop (𝓝 0) := by
    intro i
    have hB : Tendsto (fun n ↦ ENNReal.ofReal ((R n)⁻¹ * (Mζ * ‖b i‖))
        * eLpNorm (fn u) p (μ.restrict (Ω : Set E))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ (R n)⁻¹ * (Mζ * ‖b i‖)) atTop (𝓝 0) := by
        simpa [hRdef, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (Mζ * ‖b i‖)
      have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1)
        (Or.inr (memLp u).eLpNorm_ne_top)
      simpa using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hind _ (Lp.memLp (weakDeriv u (MultiIndexLE.single i)))).add hB)
      (fun _ ↦ zero_le) fun n ↦ ?_
    have e : weakDeriv (v n - u) (MultiIndexLE.single i)
        = weakDeriv (v n) (MultiIndexLE.single i) - weakDeriv u (MultiIndexLE.single i) := rfl
    have h : weakDeriv (v n - u) (MultiIndexLE.single i) =ᵐ[μ.restrict (Ω : Set E)]
        (fun x ↦ (c n x - 1) • weakDeriv u (MultiIndexLE.single i) x)
          + fun x ↦ fderiv ℝ (c n) x (b i) * fn u x := by
      rw [e]
      filter_upwards [Lp.coeFn_sub (weakDeriv (v n) (MultiIndexLE.single i))
        (weakDeriv u (MultiIndexLE.single i)), hwv n i] with x hx hxv
      rw [hx, Pi.sub_apply, hxv, Pi.add_apply, smul_eq_mul]
      ring
    rw [eLpNorm_congr_ae h]
    refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
    · exact eLpNorm_sub_one_mul_le_of_eqOn_ball (hcs n).continuous (hc01 n) (hc1 n)
        (Lp.memLp _).aestronglyMeasurable
    · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun x ↦ fderiv ℝ (c n) x (b i) * fn u x)
        (g := fn u) (c := (R n)⁻¹ * (Mζ * ‖b i‖)) ?_ (Eventually.of_forall fun x ↦ ?_) p
      · exact (((hcs n).fderiv_right (m := ∞) le_rfl).clm_apply
          contDiff_const).continuous.aestronglyMeasurable.mul (memLp u).aestronglyMeasurable
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right (((fderiv ℝ (c n) x).le_opNorm (b i)).trans ?_)
        (norm_nonneg _)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcdn n x) (norm_nonneg _)
  -- the convergence
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Tendsto (fun n ↦ (eLpNorm (weakDeriv (v n - u) 0) p (μ.restrict (Ω : Set E))).toReal
      + ∑ i, (eLpNorm (weakDeriv (v n - u) (MultiIndexLE.single i)) p
        (μ.restrict (Ω : Set E))).toReal) atTop (𝓝 0) := by
    have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE0
    have hi := fun i ↦ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hEi i)
    simp only [Function.comp_def, ENNReal.toReal_zero] at h0 hi
    simpa using h0.add (tendsto_finsetSum Finset.univ fun i _ ↦ hi i)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum
  calc ‖v n - u‖ ≤ ∑ α, ‖weakDeriv (v n - u) α‖ := norm_le_sum_norm_weakDeriv _
    _ = _ := by
      rw [MultiIndexLE.sum_univ_one]
      simp only [Lp.norm_def]

end SobolevMultiIndex

end CutoffSequence

/-! ### Zero extension across the edge of a chart, at every order -/

section IndicatorSmul

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω Ω' : Opens E}
  {μ : Measure E} {α : E → ℝ}

omit [NormedSpace ℝ E] in
/-- **The zero extension of $\alpha v$ off $\Omega'$ is locally integrable on $\Omega$.** Let $E$ be
a proper space, let $\Omega$ and $\Omega'$ be open, let $\alpha : E \to \mathbb{R}$ be
continuous with $\operatorname{supp} \alpha \cap \Omega \subseteq \Omega'$, and let $v$ be
locally integrable on $\Omega'$. Then the function equal to $\alpha v$ on $\Omega'$ and to $0$
off $\Omega'$ is locally integrable on $\Omega$.

Near a point of $\Omega'$ the function $\alpha$ is bounded and $v$ is integrable. Near a point
of $\Omega \setminus \Omega'$ the function $\alpha$ vanishes. -/
theorem LocallyIntegrableOn.indicator_smul_of_tsupport_inter_subset [ProperSpace E]
    (hα : Continuous α) (hαΩ' : tsupport α ∩ Ω ⊆ Ω') {v : E → F}
    (hv : LocallyIntegrableOn v Ω' μ) :
    LocallyIntegrableOn ((Ω' : Set E).indicator fun x ↦ α x • v x) Ω μ := by
  intro x hx
  by_cases hxΩ' : x ∈ (Ω' : Set E)
  · obtain ⟨ε, hε, hεΩ'⟩ := Metric.isOpen_iff.1 Ω'.isOpen x hxΩ'
    have hball : closedBall x (ε / 2) ⊆ Ω' :=
      (closedBall_subset_ball (half_lt_self hε)).trans hεΩ'
    refine ⟨closedBall x (ε / 2), nhdsWithin_le_nhds (closedBall_mem_nhds x (half_pos hε)), ?_⟩
    obtain ⟨C, hC⟩ := (isCompact_closedBall x (ε / 2)).exists_bound_of_continuousOn
      hα.continuousOn
    have hint : IntegrableOn (fun z ↦ α z • v z) (closedBall x (ε / 2)) μ :=
      (hv.integrableOn_compact_subset hball (isCompact_closedBall _ _)).bdd_smul C
        hα.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_closedBall).mono fun z hz ↦ hC z hz)
    exact hint.congr_fun (fun z hz ↦ (Set.indicator_of_mem (hball hz) fun x ↦ α x • v x).symm)
      measurableSet_closedBall
  · have hxα : x ∉ tsupport α := fun h ↦ hxΩ' (hαΩ' ⟨h, hx⟩)
    refine ⟨(tsupport α)ᶜ, nhdsWithin_le_nhds ((isClosed_tsupport α).isOpen_compl.mem_nhds hxα),
      ?_⟩
    refine (integrable_zero _ _ _).congr ?_
    filter_upwards [self_mem_ae_restrict (isClosed_tsupport α).isOpen_compl.measurableSet]
      with z hz
    by_cases hzΩ' : z ∈ (Ω' : Set E)
    · rw [Set.indicator_of_mem hzΩ', image_eq_zero_of_notMem_tsupport hz, zero_smul]
      rfl
    · rw [Set.indicator_of_notMem hzΩ']
      rfl

omit [NormedSpace ℝ E] in
/-- **The zero extension of $\alpha v$ off $\Omega'$ lies in $L^p(\Omega)$.** Let $\Omega$ and
$\Omega'$ be open, let $\alpha : E \to \mathbb{R}$ be continuous with $|\alpha(x)| \le M$ for
all $x$, and let $v \in L^p(\Omega')$. Then the function equal to $\alpha v$ on $\Omega'$ and to
$0$ off $\Omega'$ lies in $L^p(\Omega)$. No inclusion between $\Omega'$ and $\Omega$ is assumed. -/
theorem MeasureTheory.MemLp.indicator_smul_of_le {p : ℝ≥0∞} (hα : Continuous α)
    {M : ℝ} (hM : ∀ x, |α x| ≤ M) {v : E → F} (hv : MemLp v p (μ.restrict (Ω' : Set E))) :
    MemLp ((Ω' : Set E).indicator fun x ↦ α x • v x) p (μ.restrict (Ω : Set E)) :=
  (memLp_indicator_smul_of_forall_norm_le Ω'.isOpen.measurableSet
    (fun x _ ↦ (Real.norm_eq_abs _).trans_le (hM x)) hα.aestronglyMeasurable hv).mono_measure
    Measure.restrict_le_self

/-- **Zero extension across the edge of a chart, at order one.** Let $E$ be a proper space, let
$\Omega' \subseteq \Omega$ be open, and let $\alpha : E \to \mathbb{R}$ be of class $C^\infty$
with $\operatorname{supp} \alpha \cap \Omega \subseteq \Omega'$. Let $w$ be a weak derivative of
$v$ along the direction $z$ on $\Omega'$. Then the function equal to $\alpha v$ on $\Omega'$ and
to $0$ off $\Omega'$ has, on $\Omega$, the weak derivative along $z$ equal to
$\alpha w + (\partial_z \alpha) v$ on $\Omega'$ and to $0$ off $\Omega'$.

For a test function $\varphi$ on $\Omega$, the function $\alpha \varphi$ is a test function on
$\Omega'$, and $\int_{\Omega'} \alpha v\, \partial_z \varphi = \int_{\Omega'} v\, \partial_z
(\alpha \varphi) - \int_{\Omega'} v\, (\partial_z \alpha) \varphi = -\int_{\Omega'} (\alpha w +
(\partial_z \alpha) v) \varphi$. Remark 4 (ii) in Chapter 9 of [brezis2011functional]
(`HasWeakIteratedLineDerivOn.indicator_mul`) is the case $\Omega = E$ for a cut-off supported
off $\partial\Omega'$. Here $\alpha$ may reach $\partial\Omega' \cap \partial\Omega$, and this
is why the extension is only to $\Omega$. -/
theorem HasWeakIteratedLineDerivOn.indicator_smul_of_tsupport_inter_subset [ProperSpace E]
    (hΩ' : Ω' ≤ Ω) (hα : ContDiff ℝ ∞ α) (hαΩ' : tsupport α ∩ Ω ⊆ Ω') {z : E} {v w : E → F}
    (h : HasWeakIteratedLineDerivOn ![z] v w Ω' μ) :
    HasWeakIteratedLineDerivOn ![z] ((Ω' : Set E).indicator fun x ↦ α x • v x)
      ((Ω' : Set E).indicator fun x ↦ α x • w x + fderiv ℝ α x z • v x) Ω μ where
  locallyIntegrableOn :=
    LocallyIntegrableOn.indicator_smul_of_tsupport_inter_subset hα.continuous hαΩ'
      h.locallyIntegrableOn
  locallyIntegrableOn_weakDeriv := by
    have h1 := LocallyIntegrableOn.indicator_smul_of_tsupport_inter_subset hα.continuous hαΩ'
      h.locallyIntegrableOn_weakDeriv
    have h2 := LocallyIntegrableOn.indicator_smul_of_tsupport_inter_subset
      ((hα.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).continuous
      (fun x hx ↦ hαΩ' ⟨tsupport_fderiv_apply_subset ℝ z hx.1, hx.2⟩) h.locallyIntegrableOn
    refine (h1.add h2).congr (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ (Ω' : Set E) <;> simp [hx]
  integral_smul_eq φ := by
    have hmeas := Ω'.isOpen.measurableSet
    set ψ : 𝓓(Ω', ℝ) := ⟨fun x ↦ α x * φ x, hα.mul φ.contDiff, φ.hasCompactSupport.mul_left,
      fun x hx ↦ hαΩ' ⟨tsupport_mul_subset_left hx,
        φ.tsupport_subset (tsupport_mul_subset_right hx)⟩⟩ with hψdef
    have hψ : ∀ x, ψ x = α x * φ x := fun x ↦ rfl
    have hψd : ∀ x, fderiv ℝ ψ x z = fderiv ℝ α x z * φ x + α x * fderiv ℝ φ x z := by
      intro x
      change fderiv ℝ (fun x ↦ α x * φ x) x z = _
      rw [fderiv_fun_mul (hα.differentiable (by simp) x) (φ.contDiff.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    have I1 : IntegrableOn (fun x ↦ fderiv ℝ ψ x z • v x) Ω' μ := by
      have := (h.integrable_smul (ψ.fderivApply z)).integrableOn (s := (Ω' : Set E))
      simpa only [TestFunction.fderivApply_apply] using this
    have I2 : IntegrableOn (fun x ↦ (fderiv ℝ α x z * φ x) • v x) Ω' μ :=
      (h.locallyIntegrableOn.integrable_smul_left_of_tsupport_subset
        (((hα.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).continuous.mul
          φ.contDiff.continuous) φ.hasCompactSupport.mul_left
        (fun x hx ↦ hαΩ' ⟨tsupport_fderiv_apply_subset ℝ z (tsupport_mul_subset_left hx),
          φ.tsupport_subset (tsupport_mul_subset_right hx)⟩)).integrableOn
    have I3 : IntegrableOn (fun x ↦ ψ x • w x) Ω' μ :=
      (h.integrable_smul_weakDeriv ψ).integrableOn
    have hΩΩ' : (Ω : Set E) ∩ Ω' = Ω' := Set.inter_eq_right.2 hΩ'
    have hL : ∫ x in (Ω : Set E), iteratedFDeriv ℝ 1 (φ : E → ℝ) x ![z] •
        ((Ω' : Set E).indicator fun x ↦ α x • v x) x ∂μ
        = ∫ x in (Ω' : Set E), fderiv ℝ ψ x z • v x ∂μ
          - ∫ x in (Ω' : Set E), (fderiv ℝ α x z * φ x) • v x ∂μ := by
      have e : (fun x ↦ iteratedFDeriv ℝ 1 (φ : E → ℝ) x ![z] •
          ((Ω' : Set E).indicator fun x ↦ α x • v x) x)
          = (Ω' : Set E).indicator fun x ↦ iteratedFDeriv ℝ 1 (φ : E → ℝ) x ![z] • (α x • v x) := by
        funext x
        by_cases hx : x ∈ (Ω' : Set E) <;> simp [hx]
      rw [e, setIntegral_indicator hmeas, hΩΩ', ← integral_sub I1 I2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [iteratedFDeriv_one_apply, Matrix.cons_val_zero, hψd x, add_smul, add_sub_cancel_left,
        smul_smul, mul_comm]
    have hR : ∫ x in (Ω : Set E), φ x •
        ((Ω' : Set E).indicator fun x ↦ α x • w x + fderiv ℝ α x z • v x) x ∂μ
        = ∫ x in (Ω' : Set E), ψ x • w x ∂μ
          + ∫ x in (Ω' : Set E), (fderiv ℝ α x z * φ x) • v x ∂μ := by
      have e : (fun x ↦ φ x • ((Ω' : Set E).indicator fun x ↦ α x • w x + fderiv ℝ α x z • v x) x)
          = (Ω' : Set E).indicator fun x ↦ φ x • (α x • w x + fderiv ℝ α x z • v x) := by
        funext x
        by_cases hx : x ∈ (Ω' : Set E) <;> simp [hx]
      rw [e, setIntegral_indicator hmeas, hΩΩ', ← integral_add I3 I2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hψ x, smul_add, smul_smul, smul_smul, mul_comm (φ x) (α x), mul_comm (φ x)]
    rw [hL, hR, pow_one, neg_one_smul, neg_add, sub_eq_add_neg]
    congr 1
    have := h.integral_smul_eq ψ
    simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, pow_one, neg_one_smul] at this
    exact this

variable [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F] {ι : Type*} [Fintype ι]
  [LinearOrder ι] {b : Basis ι ℝ E} {p : ℝ≥0∞} [IsLocallyFiniteMeasure μ]

/-- **The zero extension of $\alpha v$ off $\Omega'$ has weak derivatives of every order on
$\Omega$.** Let $E$ be finite-dimensional with a locally finite measure, let $F$ be complete,
let $p \ge 1$, and let $\Omega' \subseteq \Omega$ be open. Let $m$ be a natural number, $y$ a
tuple of $m$ directions, and $\alpha : E \to \mathbb{R}$ of class $C^\infty$ with compact
support and $\operatorname{supp} \alpha \cap \Omega \subseteq \Omega'$. Let $v$ have, for every
$m' \le m$ and every tuple $y'$ of $m'$ directions, a weak derivative along $y'$ on $\Omega'$
that lies in $L^p(\Omega')$. Then the function equal to $\alpha v$ on $\Omega'$ and to $0$ off
$\Omega'$ has a weak derivative along $y$ on $\Omega$ that lies in $L^p(\Omega)$.

This is the induction of Remark 25 in Chapter 9 of [brezis2011functional], one direction at a
time: $\partial_z (\alpha v) = \alpha\, \partial_z v + (\partial_z \alpha) v$ extended by zero
(`HasWeakIteratedLineDerivOn.indicator_smul_of_tsupport_inter_subset`), and both terms have the
same form with one order less. -/
theorem HasWeakIteratedLineDerivOn.exists_indicator_smul_of_forall_tuple (hp : 1 ≤ p)
    (hΩ' : Ω' ≤ Ω) : ∀ (m : ℕ) (y : Fin m → E) (α : E → ℝ), ContDiff ℝ ∞ α →
      HasCompactSupport α → tsupport α ∩ Ω ⊆ Ω' → ∀ v : E → F,
      (∀ (m' : ℕ) (y' : Fin m' → E), m' ≤ m → ∃ w : E → F,
        HasWeakIteratedLineDerivOn y' v w Ω' μ ∧ MemLp w p (μ.restrict (Ω' : Set E))) →
      ∃ w : E → F, HasWeakIteratedLineDerivOn y ((Ω' : Set E).indicator fun x ↦ α x • v x) w Ω μ ∧
        MemLp w p (μ.restrict (Ω : Set E)) := by
  intro m
  induction m with
  | zero =>
    intro y α hα hαc hαΩ' v hv
    obtain ⟨w₀, hw₀, hw₀p⟩ := hv 0 ![] le_rfl
    have hvp : MemLp v p (μ.restrict (Ω' : Set E)) :=
      hw₀p.ae_eq ((ae_restrict_iff' Ω'.isOpen.measurableSet).2 (hw₀.ae_eq_of_length_eq_zero rfl))
    obtain ⟨M, hM⟩ := hαc.exists_bound_of_continuous hα.continuous
    have hmem : MemLp ((Ω' : Set E).indicator fun x ↦ α x • v x) p (μ.restrict (Ω : Set E)) :=
      hvp.indicator_smul_of_le hα.continuous (fun x ↦ (Real.norm_eq_abs _).symm.trans_le (hM x))
    exact ⟨_, HasWeakIteratedLineDerivOn.of_length_eq_zero rfl y (hmem.locallyIntegrableOn hp),
      hmem⟩
  | succ m ih =>
    intro y α hα hαc hαΩ' v hv
    obtain ⟨g, hg, hgp⟩ := hv 1 ![y 0] (by omega)
    have hg' : ∀ (m' : ℕ) (y' : Fin m' → E), m' ≤ m → ∃ w : E → F,
        HasWeakIteratedLineDerivOn y' g w Ω' μ ∧ MemLp w p (μ.restrict (Ω' : Set E)) := by
      intro m' y' hm'
      obtain ⟨u, hu, hup⟩ := hv (m' + 1) (Fin.cons (y 0) y') (by omega)
      exact ⟨u, hg.of_cons' hu, hup⟩
    have hv' : ∀ (m' : ℕ) (y' : Fin m' → E), m' ≤ m → ∃ w : E → F,
        HasWeakIteratedLineDerivOn y' v w Ω' μ ∧ MemLp w p (μ.restrict (Ω' : Set E)) :=
      fun m' y' hm' ↦ hv m' y' (by omega)
    obtain ⟨w₁, hw₁, hw₁p⟩ := ih (Fin.tail y) α hα hαc hαΩ' g hg'
    obtain ⟨w₂, hw₂, hw₂p⟩ := ih (Fin.tail y) (fun x ↦ fderiv ℝ α x (y 0))
      ((hα.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const) (hαc.fderiv_apply ℝ (y 0))
      (fun x hx ↦ hαΩ' ⟨tsupport_fderiv_apply_subset ℝ (y 0) hx.1, hx.2⟩) v hv'
    have h1 := hg.indicator_smul_of_tsupport_inter_subset hΩ' hα hαΩ'
    have h2 : HasWeakIteratedLineDerivOn (Fin.tail y)
        ((Ω' : Set E).indicator fun x ↦ α x • g x + fderiv ℝ α x (y 0) • v x) (w₁ + w₂) Ω μ := by
      refine (hw₁.add hw₂).congr_ae (Eventually.of_forall fun x ↦ ?_) (EventuallyEq.refl _ _)
      by_cases hx : x ∈ (Ω' : Set E) <;> simp [hx]
    refine ⟨w₁ + w₂, ?_, hw₁p.add hw₂p⟩
    have := h1.cons' h2
    rwa [Fin.cons_self_tail] at this

/-- **Zero extension across the edge of a chart, at every order.** Let $E$ be finite-dimensional
with a locally finite measure, let $F$ be complete, let $p \ge 1$, and let
$\Omega' \subseteq \Omega$ be open. Let $\alpha : E \to \mathbb{R}$ be of class $C^\infty$ with
compact support and $\operatorname{supp} \alpha \cap \Omega \subseteq \Omega'$. If
$v \in W^{k,p}(\Omega')$, then the function equal to $\alpha v$ on $\Omega'$ and to $0$ off
$\Omega'$ lies in $W^{k,p}(\Omega)$.

The case $\Omega' = \Omega \cap U$ with $\operatorname{supp} \alpha \subseteq U$ is "and thus,
in fact, to $H^2(\Omega)$" in the proof of Theorem 9.25 of [brezis2011functional], §9.6, and the
case $\Omega = E$ is Remark 25. The derivatives come from the induction
`HasWeakIteratedLineDerivOn.exists_indicator_smul_of_forall_tuple`, applied to the tensor weak
derivatives of $v$ (`MemSobolevMultiIndex.memSobolev`), which exist along every tuple. -/
theorem MemSobolevMultiIndex.indicator_smul_of_tsupport_subset {k : ℕ} (hp : 1 ≤ p)
    (hΩ' : Ω' ≤ Ω) (hα : ContDiff ℝ ∞ α) (hαc : HasCompactSupport α)
    (hαΩ' : tsupport α ∩ Ω ⊆ Ω') {v : E → F} (hv : MemSobolevMultiIndex b v k p Ω' μ) :
    MemSobolevMultiIndex b ((Ω' : Set E).indicator fun x ↦ α x • v x) k p Ω μ := by
  have hten := hv.memSobolev
  have hall : ∀ (m' : ℕ) (y' : Fin m' → E), m' ≤ k → ∃ w : E → F,
      HasWeakIteratedLineDerivOn y' v w Ω' μ ∧ MemLp w p (μ.restrict (Ω' : Set E)) := by
    intro m' y' hm'
    obtain ⟨w, hw, hwp⟩ := hten.exists_hasWeakIteratedFDerivOn (n := m') (by exact_mod_cast hm')
    exact ⟨_, hw.lineDeriv y',
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m' ↦ E) F y').comp_memLp' hwp⟩
  obtain ⟨M, hM⟩ := hαc.exists_bound_of_continuous hα.continuous
  refine ⟨hv.memLp.indicator_smul_of_le hα.continuous
    (fun x ↦ (Real.norm_eq_abs _).symm.trans_le (hM x)), fun β hβ ↦ ?_⟩
  exact HasWeakIteratedLineDerivOn.exists_indicator_smul_of_forall_tuple hp hΩ' (∑ i, β i)
    (multiIndexTuple (b : ι → E) β) α hα hαc hαΩ' v fun m' y' hm' ↦ hall m' y' (hm'.trans hβ)

/-- **The cut-off of a locally Sobolev function is globally Sobolev, at every order.** Let $E$ be
finite-dimensional with a locally finite measure, let $F$ be complete, and let $p \ge 1$. If
$u \in W^{k,p}_{\mathrm{loc}}(\Omega)$ and $\theta$ is a test function on $\Omega$, then the
function equal to $\theta u$ on $\Omega$ and to $0$ off $\Omega$ lies in $W^{k,p}(E)$.

This is the reading of $H^{m+2}_{\mathrm{loc}}(\Omega)$ through test functions $\theta$ in
Remark 25 in Chapter 9 of [brezis2011functional]. The support of $\theta$ lies in an open set
$V \Subset \Omega$, on which $u \in W^{k,p}(V)$, and
`MemSobolevMultiIndex.indicator_smul_of_tsupport_subset` extends $\theta u$ from $V$ to the
whole space. -/
theorem MemSobolevMultiIndexLoc.smul_testFunction {k : ℕ} {f : E → F} (hp : 1 ≤ p)
    (h : MemSobolevMultiIndexLoc b f k p Ω μ) (θ : 𝓓(Ω, ℝ)) :
    MemSobolevMultiIndex b ((Ω : Set E).indicator fun x ↦ θ x • f x) k p ⊤ μ := by
  obtain ⟨V, -, hVo, hθV, -, hVc, hVΩ, -⟩ :=
    θ.hasCompactSupport.exists_pos_forall_closedBall_subset Ω.isOpen θ.tsupport_subset
  have hVΩ' : V ⊆ Ω := subset_closure.trans hVΩ
  have hmem := MemSobolevMultiIndex.indicator_smul_of_tsupport_subset (Ω := ⊤) (Ω' := ⟨V, hVo⟩) hp
    le_top θ.contDiff θ.hasCompactSupport (fun x hx ↦ hθV hx.1) (h ⟨V, hVo⟩ hVc hVΩ)
  have heq : ((⟨V, hVo⟩ : Opens E) : Set E).indicator (fun x ↦ θ x • f x)
      = (Ω : Set E).indicator fun x ↦ θ x • f x := by
    change V.indicator (fun x ↦ θ x • f x) = (Ω : Set E).indicator fun x ↦ θ x • f x
    funext x
    by_cases hxV : x ∈ V
    · rw [Set.indicator_of_mem hxV, Set.indicator_of_mem (hVΩ' hxV)]
    · rw [Set.indicator_of_notMem hxV]
      by_cases hxΩ : x ∈ (Ω : Set E)
      · rw [Set.indicator_of_mem hxΩ, image_eq_zero_of_notMem_tsupport fun h ↦ hxV (hθV h),
          zero_smul]
      · rw [Set.indicator_of_notMem hxΩ]
  rwa [heq] at hmem

end IndicatorSmul
