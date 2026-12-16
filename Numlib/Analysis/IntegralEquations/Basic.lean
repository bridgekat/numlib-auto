/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.HeineCantor
import Numlib.Analysis.Normed.Operator.Nemytskii
import Numlib.Topology.ContinuousMap.ArzelaAscoli

/-!
# Integral operators on spaces of continuous functions

This module defines the Fredholm, Urysohn and Volterra integral operators on the Banach space
$C[a, b]$ of continuous real functions on a compact interval, and proves the estimates on which the
classical existence theorems for integral equations of the second kind rest. For a continuous kernel
$k$, the Fredholm operator $(Ku)(x) = \int_a^b k(x, y) u(y) \, dy$ is bounded with norm
$\max_x \int_a^b |k(x, y)| \, dy$, and it is compact. The Urysohn operator $u \mapsto \left( x
\mapsto \int_a^b k(x, y, u(y)) \, dy \right)$ is Lipschitz and Fréchet differentiable under
conditions on $k$. The iterates of a Volterra operator $u \mapsto \left( t \mapsto \int_a^t k(t, s,
u(s)) \, ds \right)$ satisfy the factorial estimate $(M(b - a))^m / m!$, and in the Bielecki norm
the Volterra operator itself is a contraction. The presentation follows [han2009theoretical], §2.2,
§2.3 and §5.2; [kress1989linear] is a standard monograph on the same material.

The linear operator is first defined on $C(X)$ for a compact space $X$ with a finite Borel measure
$\mu$, as $(Ku)(x) = \int k(x, y) u(y) \, d\mu(y)$. The norm formula and the compactness are proved
at this generality, because a compact interval and a circle are both instances and the proofs use
nothing of either. The Fredholm operator is the case of $X = [a, b]$ with Lebesgue measure.

## Main definitions

* `IntegralOperator.kernelCLM`: the operator $(Ku)(x) = \int k(x, y) u(y) \, d\mu(y)$ on $C(X)$ of a
  continuous kernel.
* `IntegralOperator.degenerateKernel`: the degenerate kernel $\sum_i \beta_i(x) \gamma_i(y)$.
* `IntegralOperator.regionMeasure`: the volume measure on a subset $D$ of a measure space, as a
  measure on the subtype $D$.
* `IntegralOperator.iccMeasure`: Lebesgue measure on $[a, b]$, as a measure on the subtype
  `Set.Icc a b`.
* `IntegralOperator.iccToLp`: the inclusion of $C[a, b]$ into $L^2(a, b)$.
* `IntegralOperator.urysohn`: the Urysohn operator $u \mapsto \left( x \mapsto \int_a^b k(x, y,
  u(y)) \, dy \right)$.
* `IntegralOperator.fredholm`: the Fredholm operator $u \mapsto \left( x \mapsto \int_a^b k(x, y)
  u(y) \, dy \right)$.
* `IntegralOperator.volterra` and `IntegralOperator.volterraCLM`: the nonlinear and the linear
  Volterra operators.
* `IntegralOperator.Bielecki`: $C[a, b]$ with the Bielecki norm $\sup_t e^{-\beta(t - a)} |u(t)|$.

## Main results

* `IntegralOperator.norm_kernelCLM`: $\|K\| = \sup_x \int |k(x, y)| \, d\mu(y)$.
* `IntegralOperator.isCompactOperator_kernelCLM`: the operator of a continuous kernel is compact.
* `IntegralOperator.kernelCLM_degenerateKernel`: the operator of a degenerate kernel is $u \mapsto
  \sum_i \left( \int \gamma_i u \, d\mu \right) \beta_i$, so it has finite rank.
* `IntegralOperator.norm_iccToLp_le`: $\|f\|_{L^2(a, b)} \le \sqrt{b - a} \, \|f\|_\infty$.
* `IntegralOperator.fredholm_eq_kernelCLM`: the Fredholm operator is the operator of Lebesgue
  measure on $[a, b]$.
* `IntegralOperator.norm_fredholm` and `IntegralOperator.isCompactOperator_fredholm`: the norm
  formula and the compactness of the Fredholm operator.
* `IntegralOperator.lipschitzWith_urysohn`: the Urysohn operator is Lipschitz with constant
  $L(b - a)$ if $k$ is $L$-Lipschitz in its last argument.
* `IntegralOperator.hasFDerivAt_urysohn`: the Fréchet derivative of the Urysohn operator at $u$ is
  the Fredholm operator of the kernel $\partial_z k(x, y, u(y))$.
* `IntegralOperator.norm_iterate_volterra_sub_le`: the $m$-th iterate of a Volterra operator is
  Lipschitz with constant $(M(b - a))^m / m!$.
* `IntegralOperator.exists_contractingWith_iterate_volterra`: some iterate of a Volterra operator is
  a contraction.
* `IntegralOperator.norm_volterraCLM_pow_le`: $\|V^m\| \le (\|k\| (b - a))^m / m!$ for a linear
  Volterra operator $V$.
* `IntegralOperator.contractingWith_volterra_bielecki`: in the Bielecki norm with $\beta > M$, a
  Volterra operator is a contraction with constant $M / \beta$.

## Proof outline

The compactness of $K$ follows from the Arzelà–Ascoli theorem. The image of the unit ball is
uniformly bounded, and it is equicontinuous because $|(Ku)(x) - (Ku)(x_0)| \le \|u\| \int |k(x, y) -
k(x_0, y)| \, d\mu(y)$, where the right side is continuous in $x$ and vanishes at $x_0$. The
factorial estimate follows by induction on $m$ from its pointwise form
`IntegralOperator.abs_iterate_volterra_sub_apply_le`, which bounds the error at $t$ by
$(M(t - a))^m / m!$.

## Implementation notes

* Every operator on $C[a, b]$ takes a proof `hab : a ≤ b`. With it, the real integration variable is
  mapped back into `Set.Icc a b` by the clamping map `Set.projIcc a b hab`, which is the identity on
  $[a, b]$. So the integrand $k(x, y)$ for real $y$ is `k (x, projIcc a b hab y)`.
* The compactness of `IntegralOperator.fredholm` is the hypothesis that a projection or Nyström
  method for an equation of the second kind needs for a concrete operator.
* The Bielecki space is a type synonym for `C(Set.Icc a b, ℝ)` with another norm. The identity map
  between the two is `IntegralOperator.Bielecki.equiv`.
-/

open MeasureTheory Metric Set

open scoped Interval Nat NNReal Topology

namespace IntegralOperator

variable {a b : ℝ}

/-! ### Clamping the integration variable -/

section Clamp

variable (hab : a ≤ b)

/-- Let $a \le b$. For $u \in C[a, b]$, the function $y \mapsto u(\pi(y))$ on $\mathbb{R}$ is
continuous, where $\pi = $ `Set.projIcc a b hab` is the clamping map from $\mathbb{R}$ onto
$[a, b]$. -/
@[fun_prop]
theorem continuous_apply_projIcc (u : C(Icc a b, ℝ)) :
    Continuous fun y : ℝ => u (projIcc a b hab y) :=
  u.continuous.comp continuous_projIcc

/-- Let $a \le b$. For $u \in C[a, b]$ and $y \in [a, b]$, clamping does not change the value:
$u(\pi(y)) = u(y)$, where $\pi$ is the clamping map `Set.projIcc a b hab`. -/
theorem apply_projIcc_of_mem (u : C(Icc a b, ℝ)) {y : ℝ} (hy : y ∈ Icc a b) :
    u (projIcc a b hab y) = u ⟨y, hy⟩ := by
  rw [projIcc_of_mem]

/-- Let $a \le b$. For $y \in [a, b]$, the clamping map `Set.projIcc a b hab` maps $y$ to $y$. -/
@[simp]
theorem coe_projIcc_of_mem {y : ℝ} (hy : y ∈ Icc a b) :
    ((projIcc a b hab y : Icc a b) : ℝ) = y := by
  rw [projIcc_of_mem hab hy]

end Clamp

/-! ### Kernel operators on a compact space -/

section Kernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

/-- Let $X$ be a compact space with a finite Borel measure $\mu$. Every $u \in C(X)$ is
$\mu$-integrable. -/
theorem integrable_of_continuousMap (u : C(X, ℝ)) : Integrable u μ :=
  (integrable_const ‖u‖).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x => u.norm_coe_le_norm x)

/-- Let $X$ be a compact space with a finite Borel measure $\mu$, and let $k$ be a continuous kernel
on $X \times X$. For every $x \in X$, the row $y \mapsto k(x, y)$ is $\mu$-integrable. -/
theorem integrable_kernel_row (k : C(X × X, ℝ)) (x : X) : Integrable (fun y => k (x, y)) μ := by
  have hc : Continuous fun y : X => k (x, y) := k.continuous.comp (by fun_prop)
  exact (integrable_const ‖k‖).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => k.norm_coe_le_norm _)

/-- Let $X$ be a compact space with a finite Borel measure $\mu$, let $k$ be a continuous kernel on
$X \times X$, and let $u \in C(X)$. For every $x \in X$, the function $y \mapsto k(x, y) u(y)$
is $\mu$-integrable. -/
theorem integrable_kernel_mul (k : C(X × X, ℝ)) (u : C(X, ℝ)) (x : X) :
    Integrable (fun y => k (x, y) * u y) μ := by
  have hc : Continuous fun y : X => k (x, y) * u y :=
    (k.continuous.comp (by fun_prop)).mul u.continuous
  refine (integrable_const (‖k‖ * ‖u‖)).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul (k.norm_coe_le_norm _) (u.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)

/-- Let $X$ be a compact space with a finite Borel measure $\mu$, let $k$ be a continuous kernel on
$X \times X$, and let $u \in C(X)$. Then $x \mapsto \int k(x, y) u(y) \, d\mu(y)$ is continuous.

A compact space has no uniform structure, so the uniformity in $y$ that the estimate needs comes
from the tube lemma, in the form `IsCompact.eventually_forall_of_forall_eventually`. -/
theorem continuous_integral_kernel (k : C(X × X, ℝ)) (u : C(X, ℝ)) :
    Continuous fun x => ∫ y, k (x, y) * u y ∂μ := by
  refine continuous_iff_continuousAt.2 fun x₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  have hmnn : (0 : ℝ) ≤ μ.real univ := measureReal_nonneg
  set c : ℝ := ‖u‖ * μ.real univ with hc
  have hc0 : (0 : ℝ) ≤ c := mul_nonneg (norm_nonneg u) hmnn
  have hc1 : (0 : ℝ) < c + 1 := by linarith
  have hη : (0 : ℝ) < ε / (c + 1) := by positivity
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ (univ : Set X), |k (x, y) - k (x₀, y)| < ε / (c + 1) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have hcont : Continuous fun z : X × X => |k (z.1, z.2) - k (x₀, z.2)| := by fun_prop
    have hlim : Filter.Tendsto (fun z : X × X => |k (z.1, z.2) - k (x₀, z.2)|)
        (𝓝 (x₀, y)) (𝓝 0) := by simpa using hcont.tendsto (x₀, y)
    exact hlim.eventually_lt_const hη
  filter_upwards [hev] with x hx
  have hsub : (∫ y, k (x, y) * u y ∂μ) - ∫ y, k (x₀, y) * u y ∂μ
      = ∫ y, (k (x, y) - k (x₀, y)) * u y ∂μ := by
    rw [← integral_sub (integrable_kernel_mul μ k u x) (integrable_kernel_mul μ k u x₀)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  have hbound : ∀ y : X, ‖(k (x, y) - k (x₀, y)) * u y‖ ≤ ε / (c + 1) * ‖u‖ := by
    intro y
    rw [norm_mul]
    refine mul_le_mul ?_ (u.norm_coe_le_norm y) (norm_nonneg _) hη.le
    rw [Real.norm_eq_abs]
    exact (hx y (mem_univ y)).le
  rw [Real.dist_eq, hsub, ← Real.norm_eq_abs]
  calc ‖∫ y, (k (x, y) - k (x₀, y)) * u y ∂μ‖
      ≤ ε / (c + 1) * ‖u‖ * μ.real univ :=
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hbound)
    _ = ε * c / (c + 1) := by rw [hc]; field_simp
    _ < ε := by rw [div_lt_iff₀ hc1]; nlinarith

/-- Let $X$ be a compact space with a finite Borel measure $\mu$, and let $k$ be a continuous kernel
on $X \times X$. Then $x \mapsto \int k(x, y) \, d\mu(y)$ is continuous. -/
theorem continuous_integral_row (k : C(X × X, ℝ)) : Continuous fun x => ∫ y, k (x, y) ∂μ := by
  simpa using continuous_integral_kernel μ k 1

/-- Let $X$ be a compact space with a finite Borel measure $\mu$, and let $k$ be a continuous real
kernel on $X \times X$. The **kernel integral operator** of $k$ is the bounded linear operator
$K$ on $C(X)$ given by
$$(Ku)(x) = \int k(x, y) \, u(y) \, d\mu(y).$$

This is the Fredholm integral operator at the generality of the norm formula
`IntegralOperator.norm_kernelCLM`. The operator `IntegralOperator.fredholm` is the case of a
compact interval with Lebesgue measure (`IntegralOperator.fredholm_eq_kernelCLM`), and a
convolution operator on a circle is another case. The operator is built with the bound
$\|k\|_\infty \, \mu(X)$. -/
noncomputable def kernelCLM (k : C(X × X, ℝ)) : C(X, ℝ) →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun x => ∫ y, k (x, y) * u y ∂μ, continuous_integral_kernel μ k u⟩
      map_add' := fun u v => by
        ext x
        simp only [ContinuousMap.coe_mk, add_apply]
        rw [← integral_add (integrable_kernel_mul μ k u x) (integrable_kernel_mul μ k v x)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
      map_smul' := fun r u => by
        ext x
        simp only [ContinuousMap.coe_mk, smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring) }
    (‖k‖ * μ.real univ) fun u => by
      have hmnn : (0 : ℝ) ≤ μ.real univ := measureReal_nonneg
      rw [ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg (norm_nonneg k) hmnn) (norm_nonneg u))]
      intro x
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      have hle : ∀ y : X, ‖k (x, y) * u y‖ ≤ ‖k‖ * ‖u‖ := fun y => by
        rw [norm_mul]
        exact mul_le_mul (k.norm_coe_le_norm _) (u.norm_coe_le_norm _) (norm_nonneg _)
          (norm_nonneg _)
      calc ‖∫ y, k (x, y) * u y ∂μ‖
          ≤ ‖k‖ * ‖u‖ * μ.real univ :=
            norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hle)
        _ = ‖k‖ * μ.real univ * ‖u‖ := by ring

/-- The kernel integral operator maps $u$ to $x \mapsto \int k(x, y) u(y) \, d\mu(y)$. -/
@[simp]
theorem kernelCLM_apply (k : C(X × X, ℝ)) (u : C(X, ℝ)) (x : X) :
    kernelCLM μ k u x = ∫ y, k (x, y) * u y ∂μ :=
  rfl

/-- Let $C \ge 0$. If $\int |k(x, y)| \, d\mu(y) \le C$ for every $x \in X$, then the kernel
integral operator has norm at most $C$. This is the easy half of
`IntegralOperator.norm_kernelCLM`. -/
theorem norm_kernelCLM_le {k : C(X × X, ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, (∫ y, |k (x, y)| ∂μ) ≤ C) : ‖kernelCLM μ k‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u => ?_
  rw [ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg u))]
  intro x
  have hint : (∫ y, |k (x, y) * u y| ∂μ) ≤ ∫ y, |k (x, y)| * ‖u‖ ∂μ := by
    refine integral_mono (integrable_kernel_mul μ k u x).abs
      ((integrable_kernel_row μ k x).abs.mul_const ‖u‖) fun y => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (abs_nonneg _)
  rw [kernelCLM_apply, Real.norm_eq_abs]
  calc |∫ y, k (x, y) * u y ∂μ|
      ≤ ∫ y, |k (x, y) * u y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, |k (x, y)| * ‖u‖ ∂μ := hint
    _ = (∫ y, |k (x, y)| ∂μ) * ‖u‖ := integral_mul_const _ _
    _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_right (h x) (norm_nonneg u)

/-- Let $X$ be a nonempty compact space with a finite Borel measure $\mu$, and let $k$ be a
continuous kernel on $X \times X$. Then the kernel integral operator $K$ has the norm
$$\|K\| = \sup_{x \in X} \int |k(x, y)| \, d\mu(y).$$
This is (2.2.8) of [han2009theoretical], where it is stated for a compact interval.

The supremum is attained, because the row integral is continuous in $x$. For the lower bound,
$K$ is applied to $y \mapsto k(x_0, y) / (|k(x_0, y)| + \delta)$, a continuous function of norm
at most $1$ that approximates the sign of $k(x_0, \cdot)$. The elementary inequality
$t^2 / (|t| + \delta) \ge |t| - \delta$ then suffices, and no convergence theorem is needed. -/
theorem norm_kernelCLM [Nonempty X] (k : C(X × X, ℝ)) :
    ‖kernelCLM μ k‖ = ⨆ x, ∫ y, |k (x, y)| ∂μ := by
  have hmnn : (0 : ℝ) ≤ μ.real univ := measureReal_nonneg
  -- the row integral, as a continuous function of the row index
  set g : C(X, ℝ) :=
    ⟨fun x => ∫ y, |k (x, y)| ∂μ, continuous_integral_row μ ⟨fun p => |k p|, k.continuous.abs⟩⟩
    with hg
  have hgapp : ∀ x, g x = ∫ y, |k (x, y)| ∂μ := fun _ => rfl
  have hgnonneg : ∀ x, 0 ≤ g x := fun _ => integral_nonneg fun _ => abs_nonneg _
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty g.continuous.continuousOn
  have hmax : ∀ x, g x ≤ g x₀ := fun x => isMaxOn_iff.1 hx₀ x (mem_univ x)
  have hsup : ⨆ x, ∫ y, |k (x, y)| ∂μ = g x₀ :=
    le_antisymm (ciSup_le hmax) (le_ciSup ⟨g x₀, by rintro _ ⟨x, rfl⟩; exact hmax x⟩ x₀)
  rw [hsup]
  refine le_antisymm (norm_kernelCLM_le μ (hgnonneg x₀) hmax) ?_
  -- the lower bound: test against a continuous approximation of the sign of `k (x₀, ·)`
  have hlow : ∀ δ : ℝ, 0 < δ → g x₀ - δ * μ.real univ ≤ ‖kernelCLM μ k‖ := by
    intro δ hδ
    have hpos : ∀ y : X, (0 : ℝ) < |k (x₀, y)| + δ := fun y =>
      add_pos_of_nonneg_of_pos (abs_nonneg _) hδ
    have hk : Continuous fun y : X => k (x₀, y) :=
      k.continuous.comp (continuous_const.prodMk continuous_id)
    set w : C(X, ℝ) :=
      { toFun := fun y => k (x₀, y) / (|k (x₀, y)| + δ)
        continuous_toFun := hk.div (hk.abs.add continuous_const) fun y => (hpos y).ne' }
      with hw
    have hwapp : ∀ y : X, w y = k (x₀, y) / (|k (x₀, y)| + δ) := fun _ => rfl
    have hwnorm : ‖w‖ ≤ 1 := by
      rw [ContinuousMap.norm_le _ zero_le_one]
      intro y
      rw [Real.norm_eq_abs, hwapp, abs_div, abs_of_pos (hpos y), div_le_one (hpos y)]
      linarith [abs_nonneg (k (x₀, y))]
    have hpt : ∀ y : X, |k (x₀, y)| - δ ≤ k (x₀, y) * w y := by
      intro y
      rw [hwapp, ← mul_div_assoc, le_div_iff₀ (hpos y)]
      nlinarith [abs_mul_abs_self (k (x₀, y)), mul_pos hδ hδ]
    have hkey : g x₀ - δ * μ.real univ ≤ kernelCLM μ k w x₀ := by
      have h1 : (∫ y, (|k (x₀, y)| - δ) ∂μ) ≤ ∫ y, k (x₀, y) * w y ∂μ :=
        integral_mono ((integrable_kernel_row μ k x₀).abs.sub (integrable_const δ))
          (integrable_kernel_mul μ k w x₀) hpt
      rw [integral_sub (integrable_kernel_row μ k x₀).abs (integrable_const δ), integral_const,
        smul_eq_mul, mul_comm (μ.real univ) δ] at h1
      rwa [hgapp, kernelCLM_apply]
    calc g x₀ - δ * μ.real univ ≤ kernelCLM μ k w x₀ := hkey
      _ ≤ ‖kernelCLM μ k w‖ := (kernelCLM μ k w).apply_le_norm x₀
      _ ≤ ‖kernelCLM μ k‖ * ‖w‖ := (kernelCLM μ k).le_opNorm w
      _ ≤ ‖kernelCLM μ k‖ := by nlinarith [norm_nonneg (kernelCLM μ k), norm_nonneg w]
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hb1 : (0 : ℝ) < μ.real univ + 1 := by linarith
  have hd : (0 : ℝ) < η / (μ.real univ + 1) := by positivity
  have hsmall : η / (μ.real univ + 1) * μ.real univ ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hb1]
    nlinarith
  linarith [hlow _ hd]

/-! ### Compactness of a kernel operator -/

/-- Let $X$ be a compact space with a finite Borel measure $\mu$, let $k$ be a continuous kernel on
$X \times X$, and let $x_0 \in X$. Then the $L^1$ distance $x \mapsto \int |k(x, y) - k(x_0, y)|
\, d\mu(y)$ between two rows is continuous. Since it vanishes at $x = x_0$, this gives the
equicontinuity in `IntegralOperator.isCompactOperator_kernelCLM`. -/
theorem continuous_integral_abs_sub_row (k : C(X × X, ℝ)) (x₀ : X) :
    Continuous fun x => ∫ y, |k (x, y) - k (x₀, y)| ∂μ :=
  continuous_integral_row μ ⟨fun p => |k p - k (x₀, p.2)|, by fun_prop⟩

/-- Let $X$ be a compact space with a finite Borel measure $\mu$, let $k$ be a continuous kernel on
$X \times X$, and let $K$ be its kernel integral operator. For every $u \in C(X)$ and
$x, x_0 \in X$,
$$|(Ku)(x) - (Ku)(x_0)| \le \left( \int |k(x, y) - k(x_0, y)| \, d\mu(y) \right) \|u\|.$$
-/
theorem abs_kernelCLM_sub_kernelCLM_le (k : C(X × X, ℝ)) (u : C(X, ℝ)) (x x₀ : X) :
    |kernelCLM μ k u x - kernelCLM μ k u x₀| ≤ (∫ y, |k (x, y) - k (x₀, y)| ∂μ) * ‖u‖ := by
  have hsub : Integrable (fun y => k (x, y) * u y - k (x₀, y) * u y) μ :=
    (integrable_kernel_mul μ k u x).sub (integrable_kernel_mul μ k u x₀)
  have hrow : Integrable (fun y => |k (x, y) - k (x₀, y)|) μ :=
    ((integrable_kernel_row μ k x).sub (integrable_kernel_row μ k x₀)).abs
  have hpt : ∀ y : X, |k (x, y) * u y - k (x₀, y) * u y| ≤ |k (x, y) - k (x₀, y)| * ‖u‖ := by
    intro y
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm y) (abs_nonneg _)
  rw [kernelCLM_apply, kernelCLM_apply,
    ← integral_sub (integrable_kernel_mul μ k u x) (integrable_kernel_mul μ k u x₀)]
  calc |∫ y, (k (x, y) * u y - k (x₀, y) * u y) ∂μ|
      ≤ ∫ y, |k (x, y) * u y - k (x₀, y) * u y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, |k (x, y) - k (x₀, y)| * ‖u‖ ∂μ :=
        integral_mono hsub.abs (hrow.mul_const ‖u‖) hpt
    _ = (∫ y, |k (x, y) - k (x₀, y)| ∂μ) * ‖u‖ := integral_mul_const _ _

/-- Let $X$ be a compact space with a finite Borel measure $\mu$, and let $k$ be a continuous kernel
on $X \times X$. Then the kernel integral operator of $k$ is a compact operator on $C(X)$. This
is Example 2.8.8 of [han2009theoretical] and Theorem 2.20 of [kress1989linear].

The image of the closed unit ball is uniformly bounded by $\|K\|$. It is equicontinuous, because
`IntegralOperator.abs_kernelCLM_sub_kernelCLM_le` bounds the variation of $Ku$ by the $L^1$
distance between two rows of $k$, which is continuous in the row index and vanishes on the
diagonal. Then the Arzelà–Ascoli theorem applies. No uniform structure on $X$ is used:
`ContinuousMap.isCompact_closure_of_forall_norm_le` needs only equicontinuity at each point. -/
theorem isCompactOperator_kernelCLM (k : C(X × X, ℝ)) : IsCompactOperator (kernelCLM μ k) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (kernelCLM μ k : C(X, ℝ) →ₗ[ℝ] C(X, ℝ)) one_pos).2 ?_
  refine ContinuousMap.isCompact_closure_of_forall_norm_le (M := ‖kernelCLM μ k‖) ?_ ?_
  · rintro f ⟨u, hu, rfl⟩ x
    calc ‖kernelCLM μ k u x‖ ≤ ‖kernelCLM μ k u‖ := (kernelCLM μ k u).norm_coe_le_norm x
      _ ≤ ‖kernelCLM μ k‖ * ‖u‖ := (kernelCLM μ k).le_opNorm u
      _ ≤ ‖kernelCLM μ k‖ * 1 :=
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hu) (by positivity)
      _ = ‖kernelCLM μ k‖ := mul_one _
  · intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have hlim : Filter.Tendsto (fun x => ∫ y, |k (x, y) - k (x₀, y)| ∂μ) (𝓝 x₀) (𝓝 0) := by
      have h := (continuous_integral_abs_sub_row μ k x₀).tendsto x₀
      simpa using h
    filter_upwards [hlim.eventually_lt_const hε] with x hx
    rintro ⟨f, u, hu, rfl⟩
    have hbdd : |kernelCLM μ k u x₀ - kernelCLM μ k u x|
        ≤ (∫ y, |k (x₀, y) - k (x, y)| ∂μ) * ‖u‖ :=
      abs_kernelCLM_sub_kernelCLM_le μ k u x₀ x
    have hsymm : (∫ y, |k (x₀, y) - k (x, y)| ∂μ) = ∫ y, |k (x, y) - k (x₀, y)| ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => abs_sub_comm _ _)
    have hnn : (0 : ℝ) ≤ ∫ y, |k (x, y) - k (x₀, y)| ∂μ := integral_nonneg fun _ => abs_nonneg _
    rw [hsymm] at hbdd
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
    rw [Real.dist_eq]
    calc |kernelCLM μ k u x₀ - kernelCLM μ k u x|
        ≤ (∫ y, |k (x, y) - k (x₀, y)| ∂μ) * ‖u‖ := hbdd
      _ ≤ (∫ y, |k (x, y) - k (x₀, y)| ∂μ) * 1 := mul_le_mul_of_nonneg_left hu1 hnn
      _ < ε := by rwa [mul_one]

end Kernel

/-! ### Degenerate kernels -/

section Degenerate

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- Let $X$ be a topological space, and let $\beta_1, \dots, \beta_n$ and
$\gamma_1, \dots, \gamma_n$ be continuous real functions on $X$. The **degenerate kernel** of
these functions is
$$k(x, y) = \sum_{i=1}^n \beta_i(x) \, \gamma_i(y).$$
This is the kernel of Example 2.8.5 of [han2009theoretical].

Both families are continuous here. The source allows the $\gamma_i$ to be only integrable. The
continuous-kernel operator `IntegralOperator.kernelCLM` does not admit such kernels, and no
result that uses the example needs them. -/
noncomputable def degenerateKernel (β γ : Fin n → C(X, ℝ)) : C(X × X, ℝ) :=
  ⟨fun p => ∑ i, β i p.1 * γ i p.2, by fun_prop⟩

/-- The degenerate kernel of $\beta$ and $\gamma$ maps $(x, y)$ to $\sum_i \beta_i(x) \gamma_i(y)$.
-/
@[simp]
theorem degenerateKernel_apply (β γ : Fin n → C(X, ℝ)) (p : X × X) :
    degenerateKernel β γ p = ∑ i, β i p.1 * γ i p.2 :=
  rfl

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Let $X$ be a compact space with a finite Borel measure $\mu$, and let $\beta_1, \dots, \beta_n$
and $\gamma_1, \dots, \gamma_n$ be in $C(X)$. Then the kernel integral operator of the
degenerate kernel $\sum_i \beta_i(x) \gamma_i(y)$ is
$$u \mapsto \sum_{i=1}^n \left( \int \gamma_i(y) \, u(y) \, d\mu(y) \right) \beta_i.$$
So the operator uses $u$ only through the $n$ numbers $\int \gamma_i u \, d\mu$. -/
theorem kernelCLM_degenerateKernel (β γ : Fin n → C(X, ℝ)) (u : C(X, ℝ)) :
    kernelCLM μ (degenerateKernel β γ) u = ∑ i, (∫ y, γ i y * u y ∂μ) • β i := by
  ext x
  have hint : ∀ i : Fin n, Integrable (fun y => β i x * (γ i y * u y)) μ := fun i =>
    (integrable_of_continuousMap μ (γ i * u)).const_mul (β i x)
  rw [kernelCLM_apply]
  have hpt : ∀ y : X, degenerateKernel β γ (x, y) * u y = ∑ i, β i x * (γ i y * u y) := by
    intro y
    rw [degenerateKernel_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum _ fun i _ => hint i]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]; ring

/-- Let $X$ be a compact space with a finite Borel measure $\mu$, and let $\beta_1, \dots, \beta_n$
and $\gamma_1, \dots, \gamma_n$ be in $C(X)$. Then the range of the kernel integral operator of
the degenerate kernel $\sum_i \beta_i(x) \gamma_i(y)$ is contained in the span of
$\beta_1, \dots, \beta_n$. -/
theorem range_kernelCLM_degenerateKernel_le (β γ : Fin n → C(X, ℝ)) :
    LinearMap.range (kernelCLM μ (degenerateKernel β γ) : C(X, ℝ) →ₗ[ℝ] C(X, ℝ)) ≤
      Submodule.span ℝ (Set.range β) := by
  rintro v ⟨u, rfl⟩
  have h : (kernelCLM μ (degenerateKernel β γ) : C(X, ℝ) →ₗ[ℝ] C(X, ℝ)) u
      = ∑ i, (∫ y, γ i y * u y ∂μ) • β i := kernelCLM_degenerateKernel μ β γ u
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Let $X$ be a compact space with a finite Borel measure $\mu$, and let $\beta_1, \dots, \beta_n$
and $\gamma_1, \dots, \gamma_n$ be in $C(X)$. Then the kernel integral operator of the
degenerate kernel $\sum_i \beta_i(x) \gamma_i(y)$ has a finite-dimensional range.

By the finite-rank criterion `IsCompactOperator.of_finiteDimensional_range`, the operator is
compact. -/
theorem finiteDimensional_range_kernelCLM_degenerateKernel (β γ : Fin n → C(X, ℝ)) :
    FiniteDimensional ℝ
      (LinearMap.range (kernelCLM μ (degenerateKernel β γ) : C(X, ℝ) →ₗ[ℝ] C(X, ℝ))) :=
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range β)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range β)
  Submodule.finiteDimensional_of_le (range_kernelCLM_degenerateKernel_le μ β γ)

/-- Let $X$ be a compact space with a finite Borel measure $\mu$, and let $\beta_1, \dots, \beta_n$
and $\gamma_1, \dots, \gamma_n$ be in $C(X)$. Then the kernel integral operator $K$ of the
degenerate kernel $\sum_i \beta_i(x) \gamma_i(y)$ satisfies
$$\|K\| \le \sum_{i=1}^n \|\beta_i\|_\infty \int |\gamma_i(y)| \, d\mu(y).$$
This is the bound of Example 2.8.5 of [han2009theoretical]. -/
theorem norm_kernelCLM_degenerateKernel_le (β γ : Fin n → C(X, ℝ)) :
    ‖kernelCLM μ (degenerateKernel β γ)‖ ≤ ∑ i, ‖β i‖ * ∫ y, |γ i y| ∂μ := by
  have hint : ∀ i : Fin n, Integrable (fun y => ‖β i‖ * |γ i y|) μ := fun i =>
    ((integrable_of_continuousMap μ (γ i)).abs).const_mul _
  refine norm_kernelCLM_le μ ?_ fun x => ?_
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => abs_nonneg _)
  · have hpt : ∀ y : X, |degenerateKernel β γ (x, y)| ≤ ∑ i, ‖β i‖ * |γ i y| := by
      intro y
      rw [degenerateKernel_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((β i).norm_coe_le_norm x) (abs_nonneg _)
    calc ∫ y, |degenerateKernel β γ (x, y)| ∂μ
        ≤ ∫ y, ∑ i, ‖β i‖ * |γ i y| ∂μ :=
          integral_mono (integrable_kernel_row μ (degenerateKernel β γ) x).abs
            (integrable_finsetSum _ fun i _ => hint i) hpt
      _ = ∑ i, ‖β i‖ * ∫ y, |γ i y| ∂μ := by
          rw [integral_finsetSum _ fun i _ => hint i]
          exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

end Degenerate

/-! ### Lebesgue measure on a compact region -/

section Region

/-- Let $E$ be a measure space with the measure `volume`, and let $D \subseteq E$. The **region
measure** of $D$ is the measure on the subtype $D$ obtained by restricting `volume` to $D$, that
is, the pullback of `volume` along the inclusion of $D$ into $E$. For $D \subseteq \mathbb{R}^d$
it is the measure against which an integral operator over the region $D$ integrates.

Mathlib's `MeasureTheory.Measure.Subtype.measureSpace` is this measure, but it is not an
instance, because a subtype has other natural measures. For this reason the measure has a name
here. `IntegralOperator.iccMeasure` is the case $E = \mathbb{R}$, $D = [a, b]$. -/
noncomputable def regionMeasure {E : Type*} [MeasureSpace E] (D : Set E) : Measure D :=
  Measure.comap Subtype.val volume

/-- Let $E$ be a Hausdorff topological measure space in which the measure `volume` is finite on
compact sets, and let $D \subseteq E$ be compact. Then `IntegralOperator.regionMeasure D` is a
finite measure. So the theory of kernel operators on a compact space applies to it. -/
instance isFiniteMeasure_regionMeasure {E : Type*} [MeasureSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] [T2Space E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    (D : Set E) [CompactSpace D] : IsFiniteMeasure (regionMeasure D) where
  measure_univ_lt_top := by
    have hD : IsCompact D := isCompact_iff_compactSpace.2 ‹_›
    have hmeas : MeasurableSet D := hD.isClosed.measurableSet
    have h : regionMeasure D univ = (volume.restrict D) univ := by
      rw [regionMeasure, ← map_comap_subtypeVal hmeas (volume : Measure E),
        Measure.map_apply measurable_subtypeVal MeasurableSet.univ, Set.preimage_univ]
    rw [h, Measure.restrict_apply_univ]
    exact hD.measure_lt_top

end Region

/-! ### The Urysohn and Fredholm operators -/

section Fredholm

variable (hab : a ≤ b)

/-- Let $a \le b$, and let $k$ be a continuous real function on
$[a, b] \times [a, b] \times \mathbb{R}$. The **Urysohn integral operator** of $k$ is the
nonlinear map on $C[a, b]$ given by
$$u \mapsto \left( x \mapsto \int_a^b k(x, y, u(y)) \, dy \right).$$
This is (5.2.9) of [han2009theoretical].

The integration variable $y$ is real and is clamped into $[a, b]$ by `Set.projIcc a b hab`,
which changes nothing on $[a, b]$. -/
noncomputable def urysohn (k : C(Icc a b × Icc a b × ℝ, ℝ)) (u : C(Icc a b, ℝ)) :
    C(Icc a b, ℝ) where
  toFun x := ∫ y in a..b, k (x, projIcc a b hab y, u (projIcc a b hab y))
  continuous_toFun := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : Icc a b) (y : ℝ) => k (x, projIcc a b hab y, u (projIcc a b hab y)))
    exact k.continuous.comp (by fun_prop)

/-- The Urysohn operator maps $u$ to $x \mapsto \int_a^b k(x, \pi(y), u(\pi(y))) \, dy$, where $\pi$
is the clamping map `Set.projIcc a b hab`. -/
@[simp]
theorem urysohn_apply (k : C(Icc a b × Icc a b × ℝ, ℝ)) (u : C(Icc a b, ℝ)) (x : Icc a b) :
    urysohn hab k u x = ∫ y in a..b, k (x, projIcc a b hab y, u (projIcc a b hab y)) :=
  rfl

/-- Let $a \le b$, and let $k$ be a continuous real kernel on $[a, b] \times [a, b]$. The **Fredholm
integral operator** of $k$ is the bounded linear operator on $C[a, b]$ given by
$$u \mapsto \left( x \mapsto \int_a^b k(x, y) \, u(y) \, dy \right).$$
This is (5.2.7) of [han2009theoretical].

The integration variable $y$ is real and is clamped into $[a, b]$ by `Set.projIcc a b hab`. The
operator is built with the bound $\|k\|_\infty (b - a)$. -/
noncomputable def fredholm (k : C(Icc a b × Icc a b, ℝ)) :
    C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        { toFun := fun x => ∫ y in a..b, k (x, projIcc a b hab y) * u (projIcc a b hab y)
          continuous_toFun := by
            apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun (x : Icc a b) (y : ℝ) =>
                k (x, projIcc a b hab y) * u (projIcc a b hab y))
            exact (k.continuous.comp (by fun_prop)).mul (by fun_prop) }
      map_add' := fun u v => by
        ext x
        simp only [ContinuousMap.coe_mk, add_apply]
        rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        exact intervalIntegral.integral_congr fun y _ => by ring
      map_smul' := fun c u => by
        ext x
        simp only [ContinuousMap.coe_mk, smul_apply, RingHom.id_apply,
          smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun y _ => by ring }
    (‖k‖ * (b - a)) fun u => by
      have hba : (0 : ℝ) ≤ b - a := sub_nonneg.2 hab
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      have hle : ∀ y ∈ Ι a b, ‖k (x, projIcc a b hab y) * u (projIcc a b hab y)‖ ≤ ‖k‖ * ‖u‖ := by
        intro y _
        rw [norm_mul]
        exact mul_le_mul (k.norm_coe_le_norm _) (u.norm_coe_le_norm _) (norm_nonneg _)
          (norm_nonneg _)
      calc ‖∫ y in a..b, k (x, projIcc a b hab y) * u (projIcc a b hab y)‖
          ≤ ‖k‖ * ‖u‖ * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const hle
        _ = ‖k‖ * (b - a) * ‖u‖ := by rw [abs_of_nonneg hba]; ring

/-- The Fredholm operator maps $u$ to $x \mapsto \int_a^b k(x, \pi(y)) \, u(\pi(y)) \, dy$, where
$\pi$ is the clamping map `Set.projIcc a b hab`. -/
@[simp]
theorem fredholm_apply (k : C(Icc a b × Icc a b, ℝ)) (u : C(Icc a b, ℝ)) (x : Icc a b) :
    fredholm hab k u x = ∫ y in a..b, k (x, projIcc a b hab y) * u (projIcc a b hab y) :=
  rfl

/-- The Fredholm operator of a kernel $k$ is the Urysohn operator of the kernel
$(x, y, z) \mapsto k(x, y) z$. -/
theorem fredholm_eq_urysohn (k : C(Icc a b × Icc a b, ℝ)) (u : C(Icc a b, ℝ)) :
    fredholm hab k u = urysohn hab ⟨fun p => k (p.1, p.2.1) * p.2.2, by fun_prop⟩ u :=
  rfl

/-- **Lebesgue measure** on the compact interval $[a, b]$, as a measure on the subtype
`Set.Icc a b`: the pullback of Lebesgue measure along the inclusion. The operator
`IntegralOperator.fredholm` integrates against this measure. -/
noncomputable def iccMeasure (a b : ℝ) : Measure (Icc a b) :=
  Measure.comap Subtype.val volume

/-- Lebesgue measure on $[a, b]$, `IntegralOperator.iccMeasure a b`, is a finite measure. -/
instance : IsFiniteMeasure (iccMeasure a b) where
  measure_univ_lt_top := by
    have h : (iccMeasure a b) univ = (volume.restrict (Icc a b)) univ := by
      rw [← map_comap_subtypeVal (measurableSet_Icc (a := a) (b := b)) (volume : Measure ℝ),
        Measure.map_apply measurable_subtypeVal MeasurableSet.univ, Set.preimage_univ]
      rfl
    rw [h, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top

/-- Let $a \le b$ and $f \colon \mathbb{R} \to \mathbb{R}$. The integral of $f$ over the subtype
`Set.Icc a b` against `IntegralOperator.iccMeasure a b` is the interval integral
$\int_a^b f(y) \, dy$. -/
theorem integral_iccMeasure (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ y : Icc a b, f y ∂iccMeasure a b = ∫ y in a..b, f y := by
  rw [iccMeasure, integral_subtype_comap measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- Let $a \le b$, and let $f \colon \mathbb{R} \to \mathbb{R}$ be interval integrable on $[a, b]$.
Then the restriction of $f$ to the subtype `Set.Icc a b` is integrable for
`IntegralOperator.iccMeasure a b`. This carries an estimate for a singular integrand from the
real line to the subtype. -/
theorem integrable_iccMeasure (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    Integrable (fun y : Icc a b => f y) (iccMeasure a b) := by
  have hmeas : MeasurableSet (Icc a b) := measurableSet_Icc
  have hemb : MeasurableEmbedding ((↑) : Icc a b → ℝ) := MeasurableEmbedding.subtypeVal hmeas
  refine (hemb.integrable_map_iff (g := f)).mp ?_
  rw [iccMeasure, map_comap_subtypeVal hmeas volume]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf

/-- Lebesgue measure on $[a, b]$ has no atoms: every point has measure zero. So the diagonal is
negligible for a kernel that is singular only on the diagonal. -/
instance : NullSingletonClass (iccMeasure a b) where
  measure_singleton x := by
    have hemb : MeasurableEmbedding ((↑) : Icc a b → ℝ) :=
      MeasurableEmbedding.subtypeVal measurableSet_Icc
    rw [iccMeasure, hemb.comap_apply]
    simp

/-- For every $x \in [a, b]$, almost every $y \in [a, b]$ for Lebesgue measure satisfies $y \neq x$.
-/
theorem ae_ne_iccMeasure (x : Icc a b) :
    ∀ᵐ (y : Icc a b) ∂iccMeasure a b, (y : ℝ) ≠ (x : ℝ) := by
  have h : ({x} : Set (Icc a b))ᶜ ∈ ae (iccMeasure a b) :=
    compl_mem_ae_iff.2 (measure_singleton x)
  filter_upwards [h] with y hy
  simp only [mem_compl_iff, mem_singleton_iff] at hy
  exact fun hc => hy (Subtype.ext hc)

/-- For every $x \in [a, b]$, the restriction of Lebesgue measure on $[a, b]$ to the set
$\{y : y \neq x\}$ is equal to Lebesgue measure on $[a, b]$. This shows that a function that is
continuous off the point $x$ is measurable. -/
theorem restrict_ne_iccMeasure (x : Icc a b) :
    (iccMeasure a b).restrict {y : Icc a b | (y : ℝ) ≠ (x : ℝ)} = iccMeasure a b :=
  Measure.restrict_eq_self_of_ae_mem (ae_ne_iccMeasure x)

include hab in
/-- Let $a \le b$. Then Lebesgue measure on $[a, b]$, `IntegralOperator.iccMeasure a b`, has total
mass $b - a$. -/
theorem measureReal_iccMeasure_univ : (iccMeasure a b).real univ = b - a := by
  have h := integral_iccMeasure hab fun _ => (1 : ℝ)
  rw [integral_const, smul_eq_mul, mul_one] at h
  rw [h]
  simp

variable (a b) in
/-- The **inclusion of $C[a, b]$ into $L^2(a, b)$**, as a bounded linear map, where $L^2(a, b)$ is
taken for Lebesgue measure on $[a, b]$ (`IntegralOperator.iccMeasure a b`). Along this map, a
uniform approximation theorem gives an $L^2$ approximation theorem, by
`IntegralOperator.norm_iccToLp_le`. -/
noncomputable abbrev iccToLp : C(Icc a b, ℝ) →L[ℝ] Lp ℝ 2 (iccMeasure a b) :=
  ContinuousMap.toLp (E := ℝ) 2 (iccMeasure a b) ℝ

include hab in
/-- Let $a \le b$. For every $f \in C[a, b]$,
$$\|f\|_{L^2(a, b)} \le \sqrt{b - a} \, \|f\|_\infty.$$
So the inclusion `IntegralOperator.iccToLp` has norm at most the square root of the total mass
$b - a$. -/
theorem norm_iccToLp_le (f : C(Icc a b, ℝ)) : ‖iccToLp a b f‖ ≤ √(b - a) * ‖f‖ := by
  have hb : ∀ᵐ y ∂(iccMeasure a b), ‖(iccToLp a b f) y‖ ≤ ‖f‖ := by
    filter_upwards [ContinuousMap.coeFn_toLp (E := ℝ) (p := 2)
      (μ := iccMeasure a b) (𝕜 := ℝ) f] with y hy
    rw [hy]
    exact f.norm_coe_le_norm y
  refine (Lp.norm_le_of_ae_bound (norm_nonneg f) hb).trans (le_of_eq ?_)
  have hmu : ((measureUnivNNReal (iccMeasure a b) : NNReal) : ℝ) = b - a := by
    rw [show ((measureUnivNNReal (iccMeasure a b) : NNReal) : ℝ)
      = (iccMeasure a b).real univ from rfl]
    exact measureReal_iccMeasure_univ hab
  rw [hmu, Real.sqrt_eq_rpow]
  norm_num

/-- Let $a \le b$, and let $k$ be a continuous kernel on $[a, b] \times [a, b]$. Then the Fredholm
operator of $k$ is the kernel integral operator `IntegralOperator.kernelCLM` of $k$ for Lebesgue
measure on $[a, b]$. With this, the results for a compact space apply to the interval. -/
theorem fredholm_eq_kernelCLM (k : C(Icc a b × Icc a b, ℝ)) :
    fredholm hab k = kernelCLM (iccMeasure a b) k := by
  ext u x
  rw [fredholm_apply, kernelCLM_apply,
    ← integral_iccMeasure hab fun y => k (x, projIcc a b hab y) * u (projIcc a b hab y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [projIcc_val]

/-- Let $a \le b$, let $k$ be a continuous kernel on $[a, b] \times [a, b]$, and let $x \in [a, b]$.
Then the row integral of $|k|$ for Lebesgue measure on $[a, b]$ is the interval integral
$\int_a^b |k(x, \pi(y))| \, dy$ of the clamped row, where $\pi$ is `Set.projIcc a b hab`. -/
theorem integral_iccMeasure_abs (k : C(Icc a b × Icc a b, ℝ)) (x : Icc a b) :
    ∫ y, |k (x, y)| ∂iccMeasure a b = ∫ y in a..b, |k (x, projIcc a b hab y)| := by
  rw [← integral_iccMeasure hab fun y => |k (x, projIcc a b hab y)|]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [projIcc_val]

/-- Let $a \le b$ and $C \ge 0$. If $\int_a^b |k(x, y)| \, dy \le C$ for every $x \in [a, b]$, then
the Fredholm operator of $k$ has norm at most $C$. This is the easy half of
`IntegralOperator.norm_fredholm`. -/
theorem norm_fredholm_le {k : C(Icc a b × Icc a b, ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, (∫ y in a..b, |k (x, projIcc a b hab y)|) ≤ C) : ‖fredholm hab k‖ ≤ C := by
  rw [fredholm_eq_kernelCLM hab k]
  refine norm_kernelCLM_le _ hC fun x => ?_
  rw [integral_iccMeasure_abs hab k x]
  exact h x

/-- Let $a \le b$, and let $k$ be a continuous kernel on $[a, b] \times [a, b]$. Then the Fredholm
operator $K$ of $k$ has the norm
$$\|K\| = \max_{x \in [a, b]} \int_a^b |k(x, y)| \, dy.$$
This is (2.2.8) of [han2009theoretical].

The maximum is the supremum `⨆ x`, and the integrand is the clamped row $|k(x, \pi(y))|$. The
result is `IntegralOperator.norm_kernelCLM` for a compact interval with Lebesgue measure. -/
theorem norm_fredholm (k : C(Icc a b × Icc a b, ℝ)) :
    ‖fredholm hab k‖ = ⨆ x, ∫ y in a..b, |k (x, projIcc a b hab y)| := by
  have hne : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab⟩⟩
  rw [fredholm_eq_kernelCLM hab k, norm_kernelCLM]
  exact iSup_congr fun x => integral_iccMeasure_abs hab k x

/-- Let $a \le b$, and let $k$ be a continuous kernel on $[a, b] \times [a, b]$. Then the Fredholm
operator of $k$ is a compact operator on $C[a, b]$. This is Example 2.8.8 of
[han2009theoretical] and Theorem 2.20 of [kress1989linear].

The result is `IntegralOperator.isCompactOperator_kernelCLM` for a compact interval with
Lebesgue measure. It gives the compactness hypothesis of the projection and Nyström methods for
an integral equation of the second kind with a concrete operator. -/
theorem isCompactOperator_fredholm (k : C(Icc a b × Icc a b, ℝ)) :
    IsCompactOperator (fredholm hab k) := by
  rw [fredholm_eq_kernelCLM hab k]
  exact isCompactOperator_kernelCLM _ k

/-- Let $a \le b$, let $L \ge 0$, and let $k$ be a continuous real function on
$[a, b] \times [a, b] \times \mathbb{R}$ such that $z \mapsto k(x, y, z)$ is $L$-Lipschitz for
all $x, y \in [a, b]$. Then the Urysohn operator of $k$ is Lipschitz on $C[a, b]$ with constant
$L(b - a)$. This is Theorem 5.2.2 of [han2009theoretical]. -/
theorem lipschitzWith_urysohn {k : C(Icc a b × Icc a b × ℝ, ℝ)} {L : ℝ≥0}
    (hk : ∀ x y : Icc a b, LipschitzWith L fun z => k (x, y, z)) :
    LipschitzWith (L * (b - a).toNNReal) (urysohn hab k) := by
  have hba : (0 : ℝ) ≤ b - a := sub_nonneg.2 hab
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  have hcoe : ((L * (b - a).toNNReal : ℝ≥0) : ℝ) = L * (b - a) := by
    simp [Real.coe_toNNReal _ hba]
  rw [ContinuousMap.dist_le (by positivity), hcoe]
  intro x
  have hpt : ∀ y ∈ Icc a b,
      |k (x, projIcc a b hab y, u (projIcc a b hab y))
        - k (x, projIcc a b hab y, v (projIcc a b hab y))| ≤ L * dist u v := by
    intro y _
    have := (hk x (projIcc a b hab y)).dist_le_mul (u (projIcc a b hab y)) (v (projIcc a b hab y))
    rw [Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_left (u.dist_apply_le_dist _) L.coe_nonneg)
  rw [Real.dist_eq]
  calc |urysohn hab k u x - urysohn hab k v x|
      = |∫ y in a..b, (k (x, projIcc a b hab y, u (projIcc a b hab y))
          - k (x, projIcc a b hab y, v (projIcc a b hab y)))| := by
        rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)]; rfl
    _ ≤ ∫ y in a..b, |k (x, projIcc a b hab y, u (projIcc a b hab y))
          - k (x, projIcc a b hab y, v (projIcc a b hab y))| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ _y in a..b, (L : ℝ) * dist u v :=
        intervalIntegral.integral_mono_on hab (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
    _ = L * (b - a) * dist u v := by
        rw [intervalIntegral.integral_const]; simp [smul_eq_mul]; ring

/-- Let $a \le b$, let $k_z$ be a continuous real function on
$[a, b] \times [a, b] \times \mathbb{R}$, and let $u \in C[a, b]$. This is the kernel
$$(x, y) \mapsto k_z(x, y, u(y))$$
on $[a, b] \times [a, b]$. When $k_z$ is the partial derivative $\partial_z k$ of $k$ in its
last argument, it is the kernel of the Fréchet derivative of the Urysohn operator of $k$ at $u$. -/
noncomputable def urysohnDerivKernel (kz : C(Icc a b × Icc a b × ℝ, ℝ)) (u : C(Icc a b, ℝ)) :
    C(Icc a b × Icc a b, ℝ) :=
  ⟨fun p => kz (p.1, p.2, u p.2), by fun_prop⟩

/-- The kernel `IntegralOperator.urysohnDerivKernel kz u` maps $(x, y)$ to $k_z(x, y, u(y))$. -/
@[simp]
theorem urysohnDerivKernel_apply (kz : C(Icc a b × Icc a b × ℝ, ℝ)) (u : C(Icc a b, ℝ))
    (x y : Icc a b) : urysohnDerivKernel kz u (x, y) = kz (x, y, u y) :=
  rfl

/-- Let $a \le b$, and let $k$ and $k_z$ be continuous real functions on
$[a, b] \times [a, b] \times \mathbb{R}$ such that for all $x, y \in [a, b]$ and
$z \in \mathbb{R}$, the function $t \mapsto k(x, y, t)$ has the derivative $k_z(x, y, z)$ at
$z$. Then for every $u \in C[a, b]$, the Urysohn operator of $k$ is Fréchet differentiable at
$u$, and its derivative is the Fredholm operator of the kernel
$$(x, y) \mapsto k_z(x, y, u(y)) = \partial_z k(x, y, u(y)).$$
This is Example 5.3.10 of [han2009theoretical], with the hypothesis of the source: $k$ has a
partial derivative $k_z$ in its last argument, and $k_z$ is continuous on all of
$[a, b] \times [a, b] \times \mathbb{R}$.

Mathlib has no lemma for differentiation under the integral sign in the supremum norm, so the
estimate is proved directly. Its only analytic step is the uniform continuity of $k_z$ on the
compact set $[a, b] \times [a, b] \times [-(\|u\| + 1), \|u\| + 1]$ around the graph of $u$. For
$\varepsilon > 0$, this gives $\delta > 0$ such that $\|v - u\| < \delta$ implies $|k(x, y,
v(y)) - k(x, y, u(y)) - k_z(x, y, u(y)) (v(y) - u(y))| \le \varepsilon |v(y) - u(y)|$, by the
mean value inequality for $z \mapsto k(x, y, z) - k_z(x, y, u(y)) z$ on the segment from $u(y)$
to $v(y)$. Integration in $y$ and the supremum in $x$ then give the bound $o(\|v - u\|)$. -/
theorem hasFDerivAt_urysohn {k kz : C(Icc a b × Icc a b × ℝ, ℝ)}
    (hk : ∀ (x y : Icc a b) (z : ℝ), HasDerivAt (fun t => k (x, y, t)) (kz (x, y, z)) z)
    (u : C(Icc a b, ℝ)) :
    HasFDerivAt (urysohn hab k) (fredholm hab (urysohnDerivKernel kz u)) u := by
  have hba : (0 : ℝ) ≤ b - a := sub_nonneg.2 hab
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨ε', hε'pos, hε'le⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' * (b - a) ≤ ε := by
    refine ⟨ε / (b - a + 1), div_pos hε (by linarith), ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  -- the uniform linearization estimate of the kernel in its last argument
  obtain ⟨δ, hδ, hlin⟩ := Nemytskii.exists_abs_sub_sub_mul_le
    (f := k.comp ⟨fun p : (Icc a b × Icc a b) × ℝ => (p.1.1, p.1.2, p.2), by fun_prop⟩)
    (fz := kz.comp ⟨fun p : (Icc a b × Icc a b) × ℝ => (p.1.1, p.1.2, p.2), by fun_prop⟩)
    (fun p z => hk p.1 p.2 z) ‖u‖ hε'pos
  filter_upwards [Metric.ball_mem_nhds u hδ] with v hv
  have hvun : ‖v - u‖ < δ := by
    rw [← dist_eq_norm]; exact Metric.mem_ball.mp hv
  have hd : ∀ y : Icc a b, |v y - u y| ≤ ‖v - u‖ := fun y => by
    have h := (v - u).norm_coe_le_norm y
    rwa [sub_apply, Real.norm_eq_abs] at h
  -- the pointwise estimate, uniform in the two space variables
  have hkey : ∀ x y : Icc a b,
      |k (x, y, v y) - k (x, y, u y) - kz (x, y, u y) * (v y - u y)| ≤ ε' * ‖v - u‖ := by
    intro x y
    have huy : |u y| ≤ ‖u‖ := by
      have h := u.norm_coe_le_norm y; rwa [Real.norm_eq_abs] at h
    exact (hlin (x, y) (u y) (v y) huy ((hd y).trans_lt hvun)).trans
      (mul_le_mul_of_nonneg_left (hd y) hε'pos.le)
  -- the error of the linearisation, as one integral
  have hvalue : ∀ x : Icc a b,
      (urysohn hab k v - urysohn hab k u - fredholm hab (urysohnDerivKernel kz u) (v - u)) x
        = ∫ y in a..b, (k (x, projIcc a b hab y, v (projIcc a b hab y))
            - k (x, projIcc a b hab y, u (projIcc a b hab y))
            - kz (x, projIcc a b hab y, u (projIcc a b hab y))
              * (v (projIcc a b hab y) - u (projIcc a b hab y))) := by
    intro x
    have hA : IntervalIntegrable (fun y => k (x, projIcc a b hab y, v (projIcc a b hab y)))
        volume a b := Continuous.intervalIntegrable (by fun_prop) _ _
    have hB : IntervalIntegrable (fun y => k (x, projIcc a b hab y, u (projIcc a b hab y)))
        volume a b := Continuous.intervalIntegrable (by fun_prop) _ _
    have hC : IntervalIntegrable (fun y => kz (x, projIcc a b hab y, u (projIcc a b hab y))
        * (v (projIcc a b hab y) - u (projIcc a b hab y))) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hAB : IntervalIntegrable (fun y => k (x, projIcc a b hab y, v (projIcc a b hab y))
        - k (x, projIcc a b hab y, u (projIcc a b hab y))) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_sub hAB hC, intervalIntegral.integral_sub hA hB]
    simp only [sub_apply, urysohn_apply, fredholm_apply,
      urysohnDerivKernel_apply]
  have hnorm : ‖urysohn hab k v - urysohn hab k u
      - fredholm hab (urysohnDerivKernel kz u) (v - u)‖ ≤ ε' * ‖v - u‖ * (b - a) := by
    rw [ContinuousMap.norm_le _
      (mul_nonneg (mul_nonneg hε'pos.le (norm_nonneg _)) hba)]
    intro x
    rw [Real.norm_eq_abs, hvalue x]
    calc |∫ y in a..b, (k (x, projIcc a b hab y, v (projIcc a b hab y))
            - k (x, projIcc a b hab y, u (projIcc a b hab y))
            - kz (x, projIcc a b hab y, u (projIcc a b hab y))
              * (v (projIcc a b hab y) - u (projIcc a b hab y)))|
        ≤ ∫ y in a..b, |k (x, projIcc a b hab y, v (projIcc a b hab y))
            - k (x, projIcc a b hab y, u (projIcc a b hab y))
            - kz (x, projIcc a b hab y, u (projIcc a b hab y))
              * (v (projIcc a b hab y) - u (projIcc a b hab y))| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ _y in a..b, ε' * ‖v - u‖ :=
          intervalIntegral.integral_mono_on hab
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (fun y _ => hkey x (projIcc a b hab y))
      _ = ε' * ‖v - u‖ * (b - a) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc ‖urysohn hab k v - urysohn hab k u
        - fredholm hab (urysohnDerivKernel kz u) (v - u)‖
      ≤ ε' * ‖v - u‖ * (b - a) := hnorm
    _ = ε' * (b - a) * ‖v - u‖ := by ring
    _ ≤ ε * ‖v - u‖ := mul_le_mul_of_nonneg_right hε'le (norm_nonneg _)

end Fredholm

/-! ### The Volterra operator and the factorial estimate -/

section Volterra

variable (hab : a ≤ b)

/-- For a continuous kernel $k$ on $[a, b] \times [a, b]$, the function
$(x, y, z) \mapsto k(x, y) z$ on $[a, b] \times [a, b] \times \mathbb{R}$. With this kernel, the
linear integral operators are special cases of the nonlinear ones. -/
def mulKernel (k : C(Icc a b × Icc a b, ℝ)) : C(Icc a b × Icc a b × ℝ, ℝ) :=
  ⟨fun p => k (p.1, p.2.1) * p.2.2, by fun_prop⟩

/-- The kernel `IntegralOperator.mulKernel k` maps $(x, y, z)$ to $k(x, y) z$. -/
@[simp]
theorem mulKernel_apply (k : C(Icc a b × Icc a b, ℝ)) (x y : Icc a b) (z : ℝ) :
    mulKernel k (x, y, z) = k (x, y) * z :=
  rfl

/-- Let $a \le b$, and let $k$ be a continuous real function on
$[a, b] \times [a, b] \times \mathbb{R}$. The **Volterra integral operator** of $k$ is the
nonlinear map on $C[a, b]$ given by
$$u \mapsto \left( t \mapsto \int_a^t k(t, s, u(s)) \, ds \right).$$
This is the operator of [han2009theoretical], Section 5.2.3.

The integration variable $s$ is real and is clamped into $[a, b]$ by `Set.projIcc a b hab`,
which changes nothing on $[a, t]$. -/
noncomputable def volterra (k : C(Icc a b × Icc a b × ℝ, ℝ)) (u : C(Icc a b, ℝ)) :
    C(Icc a b, ℝ) where
  toFun t := ∫ s in a..(t : ℝ), k (t, projIcc a b hab s, u (projIcc a b hab s))
  continuous_toFun := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (t : Icc a b) (s : ℝ) => k (t, projIcc a b hab s, u (projIcc a b hab s)))
      (s := fun t : Icc a b => (t : ℝ)) (k.continuous.comp (by fun_prop))
    fun_prop

/-- The Volterra operator maps $u$ to $t \mapsto \int_a^t k(t, \pi(s), u(\pi(s))) \, ds$, where
$\pi$ is the clamping map `Set.projIcc a b hab`. The upper limit of integration is the
evaluation point $t$; this is the difference between a Volterra operator and a Fredholm
operator. -/
@[simp]
theorem volterra_apply (k : C(Icc a b × Icc a b × ℝ, ℝ)) (u : C(Icc a b, ℝ)) (t : Icc a b) :
    volterra hab k u t = ∫ s in a..(t : ℝ), k (t, projIcc a b hab s, u (projIcc a b hab s)) :=
  rfl

/-- Let $a \le b$, and let $k$ be a continuous real kernel on $[a, b] \times [a, b]$. The **linear
Volterra integral operator** of $k$ is the bounded linear operator on $C[a, b]$ given by
$$u \mapsto \left( t \mapsto \int_a^t k(t, s) \, u(s) \, ds \right).$$

It is the Volterra operator of the kernel `IntegralOperator.mulKernel k`, and it is built with
the bound $\|k\|_\infty (b - a)$. -/
noncomputable def volterraCLM (k : C(Icc a b × Icc a b, ℝ)) :
    C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u => volterra hab (mulKernel k) u
      map_add' := fun u v => by
        ext t
        simp only [volterra_apply, mulKernel_apply, add_apply]
        rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        exact intervalIntegral.integral_congr fun y _ => by ring
      map_smul' := fun c u => by
        ext t
        simp only [volterra_apply, mulKernel_apply, smul_apply,
          RingHom.id_apply, smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun y _ => by ring }
    (‖k‖ * (b - a)) fun u => by
      have hba : (0 : ℝ) ≤ b - a := sub_nonneg.2 hab
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro t
      simp only [LinearMap.coe_mk, AddHom.coe_mk, volterra_apply, mulKernel_apply]
      have hle : ∀ s ∈ Ι a (t : ℝ),
          ‖k (t, projIcc a b hab s) * u (projIcc a b hab s)‖ ≤ ‖k‖ * ‖u‖ := fun s _ => by
        rw [norm_mul]
        exact mul_le_mul (k.norm_coe_le_norm _) (u.norm_coe_le_norm _) (norm_nonneg _)
          (norm_nonneg _)
      have habs : |(t : ℝ) - a| ≤ b - a := by
        rw [abs_of_nonneg (by linarith [t.property.1])]
        linarith [t.property.2]
      calc ‖∫ s in a..(t : ℝ), k (t, projIcc a b hab s) * u (projIcc a b hab s)‖
          ≤ ‖k‖ * ‖u‖ * |(t : ℝ) - a| := intervalIntegral.norm_integral_le_of_norm_le_const hle
        _ ≤ ‖k‖ * ‖u‖ * (b - a) := mul_le_mul_of_nonneg_left habs (by positivity)
        _ = ‖k‖ * (b - a) * ‖u‖ := by ring

/-- The linear Volterra operator maps $u$ to $t \mapsto \int_a^t k(t, \pi(s)) \, u(\pi(s)) \, ds$,
where $\pi$ is the clamping map `Set.projIcc a b hab`. -/
@[simp]
theorem volterraCLM_apply (k : C(Icc a b × Icc a b, ℝ)) (u : C(Icc a b, ℝ)) (t : Icc a b) :
    volterraCLM hab k u t = ∫ s in a..(t : ℝ), k (t, projIcc a b hab s) * u (projIcc a b hab s) :=
  rfl

/-- As a function, the linear Volterra operator of $k$ is the Volterra operator of the kernel
$(t, s, z) \mapsto k(t, s) z$. -/
theorem coe_volterraCLM (k : C(Icc a b × Icc a b, ℝ)) :
    ⇑(volterraCLM hab k) = volterra hab (mulKernel k) :=
  rfl

/-- Let $a \le b$, let $M \ge 0$, and let $k$ be a continuous real function on
$[a, b] \times [a, b] \times \mathbb{R}$ such that $z \mapsto k(t, s, z)$ is $M$-Lipschitz for
all $t, s \in [a, b]$. Let $V$ be the Volterra operator of $k$. Then for all $u, v \in C[a, b]$,
$m \in \mathbb{N}$ and $t \in [a, b]$,
$$|(V^m u)(t) - (V^m v)(t)| \le \frac{(M(t - a))^m}{m!} \, \|u - v\|.$$
This is the pointwise form of `IntegralOperator.norm_iterate_volterra_sub_le`. -/
theorem abs_iterate_volterra_sub_apply_le {k : C(Icc a b × Icc a b × ℝ, ℝ)} {M : ℝ≥0}
    (hk : ∀ t s : Icc a b, LipschitzWith M fun z => k (t, s, z)) (u v : C(Icc a b, ℝ)) (m : ℕ)
    (t : Icc a b) :
    |(volterra hab k)^[m] u t - (volterra hab k)^[m] v t|
      ≤ ((M : ℝ) * ((t : ℝ) - a)) ^ m / m ! * ‖u - v‖ := by
  induction m generalizing t with
  | zero =>
    have h := (u - v).norm_coe_le_norm t
    rw [sub_apply, Real.norm_eq_abs] at h
    simpa using h
  | succ m ih =>
    have ht : a ≤ (t : ℝ) := t.property.1
    set U := (volterra hab k)^[m] u with hU
    set V := (volterra hab k)^[m] v with hV
    have hstep : ∀ s ∈ Icc a (t : ℝ),
        |k (t, projIcc a b hab s, U (projIcc a b hab s))
            - k (t, projIcc a b hab s, V (projIcc a b hab s))|
          ≤ (M : ℝ) ^ (m + 1) * ‖u - v‖ / m ! * (s - a) ^ m := by
      intro s hs
      have hsb : s ∈ Icc a b := ⟨hs.1, hs.2.trans t.property.2⟩
      have hlip := (hk t (projIcc a b hab s)).dist_le_mul
        (U (projIcc a b hab s)) (V (projIcc a b hab s))
      rw [Real.dist_eq] at hlip
      have hih := ih (projIcc a b hab s)
      rw [coe_projIcc_of_mem hab hsb] at hih
      calc |k (t, projIcc a b hab s, U (projIcc a b hab s))
              - k (t, projIcc a b hab s, V (projIcc a b hab s))|
          ≤ (M : ℝ) * |U (projIcc a b hab s) - V (projIcc a b hab s)| := hlip
        _ ≤ (M : ℝ) * (((M : ℝ) * (s - a)) ^ m / m ! * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left hih M.coe_nonneg
        _ = (M : ℝ) ^ (m + 1) * ‖u - v‖ / m ! * (s - a) ^ m := by
            rw [mul_pow]; ring
    have hdiff : volterra hab k U t - volterra hab k V t
        = ∫ s in a..(t : ℝ), (k (t, projIcc a b hab s, U (projIcc a b hab s))
            - k (t, projIcc a b hab s, V (projIcc a b hab s))) := by
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      rfl
    have hpow : (∫ s in a..(t : ℝ), (s - a) ^ m) = ((t : ℝ) - a) ^ (m + 1) / (m + 1) := by
      rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ m) a, integral_pow]
      simp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hU, ← hV, hdiff]
    calc |∫ s in a..(t : ℝ), (k (t, projIcc a b hab s, U (projIcc a b hab s))
              - k (t, projIcc a b hab s, V (projIcc a b hab s)))|
        ≤ ∫ s in a..(t : ℝ), |k (t, projIcc a b hab s, U (projIcc a b hab s))
              - k (t, projIcc a b hab s, V (projIcc a b hab s))| :=
          intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ s in a..(t : ℝ), (M : ℝ) ^ (m + 1) * ‖u - v‖ / m ! * (s - a) ^ m :=
          intervalIntegral.integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) hstep
      _ = (M : ℝ) ^ (m + 1) * ‖u - v‖ / m ! * (((t : ℝ) - a) ^ (m + 1) / (m + 1)) := by
          rw [intervalIntegral.integral_const_mul, hpow]
      _ = ((M : ℝ) * ((t : ℝ) - a)) ^ (m + 1) / (m + 1)! * ‖u - v‖ := by
          rw [Nat.factorial_succ, mul_pow]
          have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
          push_cast
          field_simp

/-- **The factorial estimate for the iterates of a Volterra operator.** Let $a \le b$, let
$M \ge 0$, and let $k$ be a continuous real function on $[a, b] \times [a, b] \times \mathbb{R}$
such that $z \mapsto k(t, s, z)$ is $M$-Lipschitz for all $t, s \in [a, b]$. Let $V$ be the
Volterra operator of $k$. Then for all $u, v \in C[a, b]$ and $m \in \mathbb{N}$,
$$\|V^m u - V^m v\| \le \frac{(M(b - a))^m}{m!} \, \|u - v\|.$$
This is the estimate in the proof of Theorem 5.2.3 of [han2009theoretical].

The constant $(M(b - a))^m / m!$ tends to $0$ as $m \to \infty$. So some iterate of a Volterra
operator is a contraction, for every $M$. -/
theorem norm_iterate_volterra_sub_le {k : C(Icc a b × Icc a b × ℝ, ℝ)} {M : ℝ≥0}
    (hk : ∀ t s : Icc a b, LipschitzWith M fun z => k (t, s, z)) (u v : C(Icc a b, ℝ)) (m : ℕ) :
    ‖(volterra hab k)^[m] u - (volterra hab k)^[m] v‖
      ≤ ((M : ℝ) * (b - a)) ^ m / m ! * ‖u - v‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  have hnn : (0 : ℝ) ≤ (M : ℝ) * ((t : ℝ) - a) := by
    have := t.property.1
    have := M.coe_nonneg
    nlinarith
  have hmono : (M : ℝ) * ((t : ℝ) - a) ≤ (M : ℝ) * (b - a) :=
    mul_le_mul_of_nonneg_left (by linarith [t.property.2]) M.coe_nonneg
  have hstep := abs_iterate_volterra_sub_apply_le hab hk u v m t
  rw [sub_apply, Real.norm_eq_abs]
  refine hstep.trans ?_
  gcongr

/-- Let $a \le b$, let $M \ge 0$, and let $k$ be a continuous real function on
$[a, b] \times [a, b] \times \mathbb{R}$ such that $z \mapsto k(t, s, z)$ is $M$-Lipschitz for
all $t, s \in [a, b]$. Then the Volterra operator of $k$ is Lipschitz with constant $M(b - a)$. -/
theorem lipschitzWith_volterra {k : C(Icc a b × Icc a b × ℝ, ℝ)} {M : ℝ≥0}
    (hk : ∀ t s : Icc a b, LipschitzWith M fun z => k (t, s, z)) :
    LipschitzWith (M * (b - a).toNNReal) (volterra hab k) := by
  have hba : (0 : ℝ) ≤ b - a := sub_nonneg.2 hab
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  have h := norm_iterate_volterra_sub_le hab hk u v 1
  simp only [Function.iterate_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal _ hba]
  exact h

/-- Let $a \le b$, let $M \ge 0$, and let $k$ be a continuous real function on
$[a, b] \times [a, b] \times \mathbb{R}$ such that $z \mapsto k(t, s, z)$ is $M$-Lipschitz for
all $t, s \in [a, b]$. Then there is $m \ge 1$ such that the $m$-th iterate of the Volterra
operator of $k$ is a contraction in the supremum norm, with constant $(M(b - a))^m / m! < 1$.
This is Theorem 5.2.3 of [han2009theoretical]. -/
theorem exists_contractingWith_iterate_volterra {k : C(Icc a b × Icc a b × ℝ, ℝ)} {M : ℝ≥0}
    (hk : ∀ t s : Icc a b, LipschitzWith M fun z => k (t, s, z)) :
    ∃ m : ℕ, 0 < m ∧
      ContractingWith (((M : ℝ) * (b - a)) ^ m / m !).toNNReal ((volterra hab k)^[m]) := by
  have htend := FloorSemiring.tendsto_pow_div_factorial_atTop ((M : ℝ) * (b - a))
  obtain ⟨m, hm⟩ := ((htend.eventually_lt_const one_pos).and (Filter.eventually_gt_atTop 0)).exists
  have hnn : (0 : ℝ) ≤ ((M : ℝ) * (b - a)) ^ m / m ! := by positivity
  refine ⟨m, hm.2, ?_, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  · rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ hnn]
    exact hm.1
  · rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hnn]
    exact norm_iterate_volterra_sub_le hab hk u v m

/-- For a continuous kernel $k$ on $[a, b] \times [a, b]$ and $x, y \in [a, b]$, the function
$z \mapsto k(x, y) z$ is Lipschitz with constant $\|k\|_\infty$. -/
theorem lipschitzWith_mulKernel (k : C(Icc a b × Icc a b, ℝ)) (x y : Icc a b) :
    LipschitzWith ‖k‖₊ fun z => mulKernel k (x, y, z) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, mulKernel_apply, mulKernel_apply,
    ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (k.norm_coe_le_norm _) (abs_nonneg _)

/-- **The factorial estimate for the powers of a linear Volterra operator.** Let $a \le b$, let $k$
be a continuous kernel on $[a, b] \times [a, b]$, and let $V$ be its linear Volterra operator.
Then for every $m \in \mathbb{N}$,
$$\|V^m\| \le \frac{(\|k\|_\infty (b - a))^m}{m!}.$$
This is Exercise 2.3.4 of [han2009theoretical].

As a consequence, $\|V^m\| \to 0$, and $\lambda - V$ is invertible for every $\lambda \neq 0$. -/
theorem norm_volterraCLM_pow_le (k : C(Icc a b × Icc a b, ℝ)) (m : ℕ) :
    ‖volterraCLM hab k ^ m‖ ≤ (‖k‖ * (b - a)) ^ m / m ! := by
  have hzero : (volterra hab (mulKernel k))^[m] 0 = 0 := by
    induction m with
    | zero => rfl
    | succ n ihn =>
      rw [Function.iterate_succ_apply', ihn]
      ext t
      simp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have h := norm_iterate_volterra_sub_le hab (lipschitzWith_mulKernel k) u 0 m
  rw [hzero, sub_zero, sub_zero, coe_nnNorm] at h
  have hiter : (volterraCLM hab k ^ m) u = (volterra hab (mulKernel k))^[m] u := by
    rw [FunLike.coe_pow_eq_iterate, coe_volterraCLM]
  rw [hiter]
  exact h

end Volterra

/-! ### The Bielecki norm -/

set_option linter.unusedVariables false in
/-- The **Bielecki space**: the continuous real functions on $[a, b]$ with the weighted supremum
norm
$$\|u\|_\beta = \sup_{t \in [a, b]} e^{-\beta(t - a)} \, |u(t)|.$$

For $\beta \ge 0$ this norm is equivalent to the supremum norm
(`IntegralOperator.Bielecki.norm_le_norm_equiv` and
`IntegralOperator.Bielecki.exp_mul_norm_equiv_le_norm`), so the space is a Banach space and
convergence in it is uniform convergence. With the weight, a Volterra operator is a contraction,
with constant $M / \beta$ ([han2009theoretical], proof of Theorem 5.2.4). The type is a type
synonym for `C(Set.Icc a b, ℝ)`, and only the norm differs. -/
def Bielecki (a b β : ℝ) : Type := C(Icc a b, ℝ)

namespace Bielecki

variable {a b β : ℝ}

/-- The Bielecki space has the additive group structure of `C(Set.Icc a b, ℝ)`. -/
instance : AddCommGroup (Bielecki a b β) := inferInstanceAs (AddCommGroup C(Icc a b, ℝ))

/-- The Bielecki space has the real vector space structure of `C(Set.Icc a b, ℝ)`. -/
instance : Module ℝ (Bielecki a b β) := inferInstanceAs (Module ℝ C(Icc a b, ℝ))

/-- The identity map from the Bielecki space to `C(Set.Icc a b, ℝ)`, as a linear equivalence. It is
not an isometry. The two norms are equivalent by `IntegralOperator.Bielecki.norm_le_norm_equiv`
and `IntegralOperator.Bielecki.exp_mul_norm_equiv_le_norm`. -/
def equiv : Bielecki a b β ≃ₗ[ℝ] C(Icc a b, ℝ) := LinearEquiv.refl ℝ _

/-- The **weighting map** $u \mapsto \left( t \mapsto e^{-\beta(t - a)} u(t) \right)$ from the
Bielecki space to $C[a, b]$, as a linear map. The Bielecki norm of $u$ is the supremum norm of
its image. -/
noncomputable def weight : Bielecki a b β →ₗ[ℝ] C(Icc a b, ℝ) where
  toFun u := ⟨fun t => Real.exp (-(β * ((t : ℝ) - a))) * equiv u t, by fun_prop⟩
  map_add' u v := by ext t; simp [mul_add]
  map_smul' c u := by ext t; simp; ring

/-- The weighting map maps $u$ to $t \mapsto e^{-\beta(t - a)} u(t)$. -/
@[simp]
theorem weight_apply (u : Bielecki a b β) (t : Icc a b) :
    weight u t = Real.exp (-(β * ((t : ℝ) - a))) * equiv u t :=
  rfl

/-- The weighting map is injective, because the weight $e^{-\beta(t - a)}$ is never zero. So the
Bielecki norm can be induced along it. -/
theorem weight_injective : Function.Injective (weight : Bielecki a b β → C(Icc a b, ℝ)) := by
  intro u v huv
  refine equiv.injective (ContinuousMap.ext fun t => ?_)
  have h := congrArg (fun f : C(Icc a b, ℝ) => f t) huv
  simp only [weight_apply] at h
  exact mul_left_cancel₀ (Real.exp_ne_zero _) h

/-- The **Bielecki norm** $\|u\|_\beta = \sup_t e^{-\beta(t - a)} |u(t)|$, induced from the supremum
norm of $C[a, b]$ along the injective weighting map. -/
noncomputable instance : NormedAddCommGroup (Bielecki a b β) :=
  NormedAddCommGroup.induced (Bielecki a b β) C(Icc a b, ℝ)
    (weight : Bielecki a b β →ₗ[ℝ] C(Icc a b, ℝ)).toAddMonoidHom weight_injective

/-- The Bielecki norm of $u$ is the supremum norm of $t \mapsto e^{-\beta(t - a)} u(t)$. -/
theorem norm_eq (u : Bielecki a b β) : ‖u‖ = ‖weight u‖ := rfl

/-- The Bielecki space is a real normed space: the Bielecki norm is homogeneous, because the
weighting map is linear. -/
instance : NormedSpace ℝ (Bielecki a b β) where
  norm_smul_le c u := le_of_eq (by rw [norm_eq, norm_eq, map_smul, norm_smul])

/-- The weighting map is an isometry from the Bielecki space to $C[a, b]$. -/
theorem isometry_weight : Isometry (weight : Bielecki a b β → C(Icc a b, ℝ)) :=
  AddMonoidHomClass.isometry_of_norm _ fun u => (norm_eq u).symm

/-- The weighting map is surjective: a function $v \in C[a, b]$ is the image of
$t \mapsto e^{\beta(t - a)} v(t)$. -/
theorem weight_surjective : Function.Surjective (weight : Bielecki a b β → C(Icc a b, ℝ)) := by
  intro v
  refine ⟨equiv.symm ⟨fun t => Real.exp (β * ((t : ℝ) - a)) * v t, by fun_prop⟩, ?_⟩
  ext t
  simp only [weight_apply, LinearEquiv.apply_symm_apply, ContinuousMap.coe_mk, ← mul_assoc,
    ← Real.exp_add]
  simp

/-- The Bielecki space is complete, because the weighting map is an isometry onto the complete space
$C[a, b]$. So the Banach fixed-point theorem applies in it. -/
instance : CompleteSpace (Bielecki a b β) :=
  (isometry_weight.isUniformInducing.completeSpace_congr weight_surjective).2 inferInstance

/-- The identity map `IntegralOperator.Bielecki.equiv` commutes with subtraction. -/
@[simp]
theorem equiv_sub (u v : Bielecki a b β) : equiv (u - v) = equiv u - equiv v :=
  map_sub equiv u v

/-- For every $u$ in the Bielecki space and $t \in [a, b]$,
$e^{-\beta(t - a)} |u(t)| \le \|u\|_\beta$. -/
theorem exp_mul_abs_le_norm (u : Bielecki a b β) (t : Icc a b) :
    Real.exp (-(β * ((t : ℝ) - a))) * |equiv u t| ≤ ‖u‖ := by
  have h := (weight u).norm_coe_le_norm t
  rwa [weight_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← norm_eq] at h

/-- Let $C \ge 0$. Then $\|u\|_\beta \le C$ if and only if $e^{-\beta(t - a)} |u(t)| \le C$ for
every $t \in [a, b]$. -/
theorem norm_le {u : Bielecki a b β} {C : ℝ} (hC : 0 ≤ C) :
    ‖u‖ ≤ C ↔ ∀ t : Icc a b, Real.exp (-(β * ((t : ℝ) - a))) * |equiv u t| ≤ C := by
  rw [norm_eq, ContinuousMap.norm_le _ hC]
  exact forall_congr' fun t => by
    rw [weight_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Let $\beta \ge 0$. For every $u$ in the Bielecki space, $\|u\|_\beta \le \|u\|_\infty$. -/
theorem norm_le_norm_equiv (hβ : 0 ≤ β) (u : Bielecki a b β) : ‖u‖ ≤ ‖equiv u‖ := by
  refine (norm_le (norm_nonneg _)).2 fun t => ?_
  have hexp : Real.exp (-(β * ((t : ℝ) - a))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (by linarith [t.property.1])))
  have habs := (equiv u).norm_coe_le_norm t
  rw [Real.norm_eq_abs] at habs
  calc Real.exp (-(β * ((t : ℝ) - a))) * |equiv u t| ≤ 1 * |equiv u t| :=
        mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
    _ = |equiv u t| := one_mul _
    _ ≤ ‖equiv u‖ := habs

/-- Let $\beta \ge 0$. For every $u$ in the Bielecki space,
$\|u\|_\infty \le e^{\beta(b - a)} \|u\|_\beta$. -/
theorem norm_equiv_le (hβ : 0 ≤ β) (u : Bielecki a b β) :
    ‖equiv u‖ ≤ Real.exp (β * (b - a)) * ‖u‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [Real.norm_eq_abs]
  have h2 : Real.exp (β * ((t : ℝ) - a)) ≤ Real.exp (β * (b - a)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [t.property.2]) hβ)
  calc |equiv u t|
      = Real.exp (β * ((t : ℝ) - a)) * (Real.exp (-(β * ((t : ℝ) - a))) * |equiv u t|) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (β * ((t : ℝ) - a)) * ‖u‖ :=
        mul_le_mul_of_nonneg_left (exp_mul_abs_le_norm u t) (Real.exp_pos _).le
    _ ≤ Real.exp (β * (b - a)) * ‖u‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg u)

/-- Let $\beta \ge 0$. For every $u$ in the Bielecki space,
$$e^{-\beta(b - a)} \, \|u\|_\infty \le \|u\|_\beta.$$
With `IntegralOperator.Bielecki.norm_le_norm_equiv`, the two norms are equivalent, so
convergence in the Bielecki norm is uniform convergence. -/
theorem exp_mul_norm_equiv_le_norm (hβ : 0 ≤ β) (u : Bielecki a b β) :
    Real.exp (-(β * (b - a))) * ‖equiv u‖ ≤ ‖u‖ := by
  calc Real.exp (-(β * (b - a))) * ‖equiv u‖
      ≤ Real.exp (-(β * (b - a))) * (Real.exp (β * (b - a)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_equiv_le hβ u) (Real.exp_pos _).le
    _ = ‖u‖ := by rw [← mul_assoc, ← Real.exp_add]; simp

end Bielecki

/-- Let $a \le b$, let $k$ be a continuous real function on
$[a, b] \times [a, b] \times \mathbb{R}$, and let $\beta \in \mathbb{R}$. This is the Volterra
operator of $k$ as a map on the Bielecki space with weight $\beta$. If $k$ is $M$-Lipschitz in
its last argument and $\beta > M$, it is a contraction with constant $M / \beta$
(`IntegralOperator.contractingWith_volterra_bielecki`). -/
noncomputable def volterraBielecki (hab : a ≤ b) (k : C(Icc a b × Icc a b × ℝ, ℝ)) (β : ℝ) :
    Bielecki a b β → Bielecki a b β :=
  fun u => Bielecki.equiv.symm (volterra hab k (Bielecki.equiv u))

/-- Through the identity map `IntegralOperator.Bielecki.equiv`, the Volterra operator on the
Bielecki space is the Volterra operator on $C[a, b]$. Only the norm is different. -/
@[simp]
theorem equiv_volterraBielecki (hab : a ≤ b) (k : C(Icc a b × Icc a b × ℝ, ℝ)) (β : ℝ)
    (u : Bielecki a b β) :
    Bielecki.equiv (volterraBielecki hab k β u) = volterra hab k (Bielecki.equiv u) :=
  rfl

/-- Through the identity map `IntegralOperator.Bielecki.equiv`, the $n$-th iterate of the Volterra
operator on the Bielecki space is the $n$-th iterate of the Volterra operator on $C[a, b]$. -/
theorem equiv_iterate_volterraBielecki (hab : a ≤ b) (k : C(Icc a b × Icc a b × ℝ, ℝ)) (β : ℝ)
    (u : Bielecki a b β) (n : ℕ) :
    Bielecki.equiv ((volterraBielecki hab k β)^[n] u)
      = (volterra hab k)^[n] (Bielecki.equiv u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

/-- Let $\beta \neq 0$. For all real $a$ and $t$,
$$\int_a^t e^{\beta(s - a)} \, ds = \frac{e^{\beta(t - a)} - 1}{\beta}.$$
This is the elementary integral in the proof that a Volterra operator is a contraction in the
Bielecki norm. -/
theorem integral_exp_mul_sub {β : ℝ} (hβ : β ≠ 0) (a t : ℝ) :
    (∫ s in a..t, Real.exp (β * (s - a))) = (Real.exp (β * (t - a)) - 1) / β := by
  have hderiv : ∀ x ∈ uIcc a t,
      HasDerivAt (fun s : ℝ => Real.exp (β * (s - a)) / β) (Real.exp (β * (x - a))) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ => β * (s - a)) β x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul β
    exact ((h1.exp).div_const β).congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [sub_div]

/-- Let $a \le b$, let $M \ge 0$, and let $k$ be a continuous real function on
$[a, b] \times [a, b] \times \mathbb{R}$ such that $z \mapsto k(t, s, z)$ is $M$-Lipschitz for
all $t, s \in [a, b]$. If $\beta > M$, then the Volterra operator of $k$ on the Bielecki space
with weight $\beta$ is a contraction with constant $M / \beta$. This is the argument in the
proof of Theorem 5.2.4 of [han2009theoretical].

This is Bielecki's proof of the Picard–Lindelöf theorem. The weight $e^{-\beta(t - a)}$ absorbs
the Lipschitz constant of the kernel, in place of the factorial estimate
`IntegralOperator.norm_iterate_volterra_sub_le`. -/
theorem contractingWith_volterra_bielecki (hab : a ≤ b) {k : C(Icc a b × Icc a b × ℝ, ℝ)} {M : ℝ≥0}
    (hk : ∀ t s : Icc a b, LipschitzWith M fun z => k (t, s, z)) {β : ℝ} (hβ : (M : ℝ) < β) :
    ContractingWith ((M : ℝ) / β).toNNReal (volterraBielecki hab k β) := by
  have hβ0 : (0 : ℝ) < β := lt_of_le_of_lt M.coe_nonneg hβ
  have hdiv : (0 : ℝ) ≤ (M : ℝ) / β := by positivity
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  · rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ hdiv, div_lt_one hβ0]
    exact hβ
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hdiv]
  set U := Bielecki.equiv u with hU
  set V := Bielecki.equiv v with hV
  refine (Bielecki.norm_le (by positivity)).2 fun t => ?_
  have ht : a ≤ (t : ℝ) := t.property.1
  -- the pointwise bound on the difference of the two integrands
  have hstep : ∀ s ∈ Icc a (t : ℝ),
      |k (t, projIcc a b hab s, U (projIcc a b hab s))
          - k (t, projIcc a b hab s, V (projIcc a b hab s))|
        ≤ (M : ℝ) * ‖u - v‖ * Real.exp (β * (s - a)) := by
    intro s hs
    have hsb : s ∈ Icc a b := ⟨hs.1, hs.2.trans t.property.2⟩
    have hlip := (hk t (projIcc a b hab s)).dist_le_mul
      (U (projIcc a b hab s)) (V (projIcc a b hab s))
    rw [Real.dist_eq] at hlip
    have hw := Bielecki.exp_mul_abs_le_norm (u - v) (projIcc a b hab s)
    rw [Bielecki.equiv_sub, coe_projIcc_of_mem hab hsb] at hw
    have hval : (Bielecki.equiv u - Bielecki.equiv v) (projIcc a b hab s)
        = U (projIcc a b hab s) - V (projIcc a b hab s) := rfl
    rw [hval] at hw
    have hexp : |U (projIcc a b hab s) - V (projIcc a b hab s)|
        ≤ Real.exp (β * (s - a)) * ‖u - v‖ := by
      have hpos : (0 : ℝ) < Real.exp (β * (s - a)) := Real.exp_pos _
      have hone : Real.exp (β * (s - a)) * Real.exp (-(β * (s - a))) = 1 := by
        rw [← Real.exp_add]; simp
      have h := mul_le_mul_of_nonneg_left hw hpos.le
      rwa [← mul_assoc, hone, one_mul] at h
    calc |k (t, projIcc a b hab s, U (projIcc a b hab s))
            - k (t, projIcc a b hab s, V (projIcc a b hab s))|
        ≤ (M : ℝ) * |U (projIcc a b hab s) - V (projIcc a b hab s)| := hlip
      _ ≤ (M : ℝ) * (Real.exp (β * (s - a)) * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left hexp M.coe_nonneg
      _ = (M : ℝ) * ‖u - v‖ * Real.exp (β * (s - a)) := by ring
  have hdiff : Bielecki.equiv (volterraBielecki hab k β u - volterraBielecki hab k β v) t
      = ∫ s in a..(t : ℝ), (k (t, projIcc a b hab s, U (projIcc a b hab s))
          - k (t, projIcc a b hab s, V (projIcc a b hab s))) := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rfl
  rw [hdiff]
  have hint : |∫ s in a..(t : ℝ), (k (t, projIcc a b hab s, U (projIcc a b hab s))
          - k (t, projIcc a b hab s, V (projIcc a b hab s)))|
      ≤ (M : ℝ) * ‖u - v‖ * ((Real.exp (β * ((t : ℝ) - a)) - 1) / β) := by
    calc |∫ s in a..(t : ℝ), (k (t, projIcc a b hab s, U (projIcc a b hab s))
              - k (t, projIcc a b hab s, V (projIcc a b hab s)))|
        ≤ ∫ s in a..(t : ℝ), |k (t, projIcc a b hab s, U (projIcc a b hab s))
              - k (t, projIcc a b hab s, V (projIcc a b hab s))| :=
          intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ s in a..(t : ℝ), (M : ℝ) * ‖u - v‖ * Real.exp (β * (s - a)) :=
          intervalIntegral.integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) hstep
      _ = (M : ℝ) * ‖u - v‖ * ((Real.exp (β * ((t : ℝ) - a)) - 1) / β) := by
          rw [intervalIntegral.integral_const_mul, integral_exp_mul_sub hβ0.ne']
  have hexpt : (0 : ℝ) < Real.exp (-(β * ((t : ℝ) - a))) := Real.exp_pos _
  have hcancel : Real.exp (-(β * ((t : ℝ) - a))) * Real.exp (β * ((t : ℝ) - a)) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (-(β * ((t : ℝ) - a)))
        * |∫ s in a..(t : ℝ), (k (t, projIcc a b hab s, U (projIcc a b hab s))
            - k (t, projIcc a b hab s, V (projIcc a b hab s)))|
      ≤ Real.exp (-(β * ((t : ℝ) - a)))
          * ((M : ℝ) * ‖u - v‖ * ((Real.exp (β * ((t : ℝ) - a)) - 1) / β)) :=
        mul_le_mul_of_nonneg_left hint hexpt.le
    _ ≤ (M : ℝ) / β * ‖u - v‖ := by
        have hkey : Real.exp (-(β * ((t : ℝ) - a)))
              * ((M : ℝ) * ‖u - v‖ * ((Real.exp (β * ((t : ℝ) - a)) - 1) / β))
            = (M : ℝ) * ‖u - v‖ / β * (1 - Real.exp (-(β * ((t : ℝ) - a)))) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          linear_combination ((M : ℝ) * ‖u - v‖ * β⁻¹) * hcancel
        rw [hkey]
        have hX : (0 : ℝ) ≤ (M : ℝ) * ‖u - v‖ / β := by positivity
        have h1 : (M : ℝ) * ‖u - v‖ / β * (1 - Real.exp (-(β * ((t : ℝ) - a))))
            ≤ (M : ℝ) * ‖u - v‖ / β * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hX
        refine h1.trans (le_of_eq ?_)
        ring

end IntegralOperator
