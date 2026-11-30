/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section01
import Numlib.Analysis.PDE.DirichletLaplacian
import Numlib.Analysis.Sobolev.Boundary.Trace.Data
import Numlib.Analysis.Sobolev.Boundary.Trace.Basic

/-!
# Elman, Silvester and Wathen, Section 1.2: Weak formulation

The Poisson equation in [elman2014finite] is tested against functions with zero Dirichlet
trace. Green's identity produces the gradient pairing and the Neumann contribution to the
load. The trial functions form the affine fibre of the Dirichlet trace, and the tests form its
kernel.

## Main definitions

* Equations (1.10)–(1.12), `isWeakNeumannPoissonSolution`, `poissonL2` and `norm_poissonL2`:
  the pure Neumann equation, the Lebesgue space and its norm.
* Equations (1.15)–(1.16), `poissonEssentialTraceSpaces` and `poissonHomogeneousTraceSpace`:
  the trial fibre and test kernel.
* Equation (1.17), `isWeakPoissonSolution`: the mixed weak formulation.
* Equation (1.17), `ElmanSilvesterWathen.Chapter01.poissonWeakLoad`: the volume and Neumann loads.

## Main results

* Discontinuous source example, `discontinuousLoadNoClassicalSolution`:
  a jump source on the square precludes a classical solution.
* Equation (1.8), `poissonResidualIntegral_eq_zero`: a classical solution has zero tested
  residual.
* Equation (1.9), `greenPoisson_h2`: Green's identity for $H^2$ trials and $H^1$ tests.
* Section 1.2, `norm_poissonWeakLoad_le`: the mixed load is bounded on the full Sobolev space.
* Equation (1.17), `weakPoissonOfClassicalOnClosure`: a classical solution of class $C^2$
  on the closure gives a weak solution.
* `classicalPoissonData_of_weak`: recovery of the classical interior equation and boundary
  data for a sufficiently regular weak solution.

## Proof outline

The trace family's Green identity holds for all $H^1$ tests. Restricting to the Dirichlet
trace kernel leaves the Neumann boundary integral. For the converse, zero-boundary tests
determine the interior source, and admissible boundary traces determine the Neumann data.

## Deviations from the source

* **Discontinuous source example** (correction). The jump forces the Laplacian to be
  discontinuous. The obstruction follows from continuity of the sum of second derivatives.
* **Classical and weak formulations** (reading). The direct implication uses a trace
  family on the bounded domain. The converse identifies the data of an $H^2$ weak
  solution. A $C^2$ representative and continuous forcing give the pointwise interior
  equation, and the boundary conditions hold almost everywhere for surface measure.
-/

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Laplacian

namespace ElmanSilvesterWathen.Chapter01

variable {n : ℕ}

/-- A classical Poisson solution in [§1.2][elman2014finite] is twice continuously
differentiable in the interior, continuous up to the boundary, and satisfies (1.1)–(1.2).
It has a derivative along the closure wherever a nonzero Neumann weight is prescribed.
The outward derivative is taken from the closure of the physical domain. -/
def isClassicalPoissonSolution (Ω : Set (FlowSpace n)) (normal : FlowSpace n → FlowSpace n)
    (α β g f u : FlowSpace n → ℝ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ContinuousOn u (closure Ω) ∧
    poissonBoundaryProblem Ω normal α β g f u ∧
    ∀ x ∈ frontier Ω, β x ≠ 0 → DifferentiableWithinAt ℝ u (closure Ω) x

/-- **Section 1.2** of [elman2014finite], discontinuous source example. On the reference
square, a source equal to $1$ for $x>0$ and $0$ for $x<0$ cannot be the negative
Laplacian of a $C^2$ function, regardless of its values on $x=0$.

**Correction.** The equation forces a jump in the sum of the pure second derivatives. -/
theorem discontinuousLoadNoClassicalSolution {f u : FlowSpace 2 → ℝ}
    (hpos : ∀ x ∈ squareDomain, 0 < x 0 → f x = 1)
    (hneg : ∀ x ∈ squareDomain, x 0 < 0 → f x = 0)
    (hu : ContDiffOn ℝ 2 u squareDomain) :
    ¬ PoissonEquation squareDomain u f := by
  intro h
  let Ω : Opens (FlowSpace 2) := ⟨squareDomain, isOpen_squareDomain⟩
  have hf : ContinuousOn f squareDomain :=
    (Elliptic.continuousOn_laplacian Ω hu).neg.congr fun x hx => (h x hx).symm
  let axis : ℝ → FlowSpace 2 := fun t => t • EuclideanSpace.single 0 1
  have haxis : Continuous axis := continuous_id.smul continuous_const
  have hmem : MapsTo axis (Ioo (-1 : ℝ) 1) squareDomain := by
    intro t ht
    simpa [axis, squareDomain] using ht
  have hc := hf.comp haxis.continuousOn hmem
  have hright : EqOn (f ∘ axis) (fun _ => 1) (Ioo (0 : ℝ) (1 / 2)) := by
    intro t ht
    have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hpos _ (hmem ht') (by simpa [axis] using ht.1)
  have hleft : EqOn (f ∘ axis) (fun _ => 0) (Ioo (-1 / 2 : ℝ) 0) := by
    intro t ht
    have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hneg _ (hmem ht') (by simpa [axis] using ht.2)
  have hrightSub : closure (Ioo (0 : ℝ) (1 / 2)) ⊆ Ioo (-1 : ℝ) 1 := by
    rw [closure_Ioo (by norm_num)]
    exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hleftSub : closure (Ioo (-1 / 2 : ℝ) 0) ⊆ Ioo (-1 : ℝ) 1 := by
    rw [closure_Ioo (by norm_num)]
    exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h₁ : f (axis 0) = 1 := hright.of_subset_closure (hc.mono hrightSub) continuousOn_const
    subset_closure Subset.rfl (by rw [closure_Ioo (by norm_num)]; norm_num)
  have h₀ : f (axis 0) = 0 := hleft.of_subset_closure (hc.mono hleftSub) continuousOn_const
    subset_closure Subset.rfl (by rw [closure_Ioo (by norm_num)]; norm_num)
  exact one_ne_zero (h₁.symm.trans h₀)

/-- **Equation (1.8)** of [elman2014finite]. The pointwise Poisson equation gives the
vanishing interior residual against any test function. -/
theorem poissonResidualIntegral_eq_zero {Ω : Opens (FlowSpace n)} {u f : FlowSpace n → ℝ}
    (h : PoissonEquation (Ω : Set (FlowSpace n)) u f) (v : FlowSpace n → ℝ) :
    (∫ x in (Ω : Set (FlowSpace n)), (Δ u x + f x) * v x) = 0 := by
  rw [← integral_zero (μ := volume.restrict (Ω : Set (FlowSpace n))) (G := ℝ)]
  refine integral_congr_ae ((ae_restrict_mem Ω.isOpen.measurableSet).mono ?_)
  intro x hx
  simp [← h x hx]

/-- The integration by parts leading to **Equation (1.9)** of [elman2014finite].
For sufficiently smooth $u,v$,
the integral of $-v\Delta u$ equals the integral of $\nabla u\cdot\nabla v$
minus the boundary integral of $v\partial_nu$. The normal derivative is supplied by
the continuous extension $D_u$ of the derivative of $u$ to the closure of $\Omega$. -/
theorem greenPoisson {Ω : Opens (FlowSpace n)} (B : BoundaryData Ω)
    {u v : FlowSpace n → ℝ} (hu : ContDiffOnClosure ℝ 2 u (Ω : Set (FlowSpace n)))
    {D_u : FlowSpace n → FlowSpace n →L[ℝ] ℝ}
    (hDu : ContinuousOn D_u (closure (Ω : Set (FlowSpace n))))
    (he : EqOn D_u (fderiv ℝ u) (Ω : Set (FlowSpace n)))
    (hvc : ContinuousOn v (closure (Ω : Set (FlowSpace n))))
    (hv : ContDiffOnClosure ℝ 1 v (Ω : Set (FlowSpace n))) :
    (∫ x in (Ω : Set (FlowSpace n)), v x * (-Δ u x)) =
      (∫ x in (Ω : Set (FlowSpace n)), ⟪gradient u x, gradient v x⟫_ℝ) -
        ∫ x, v x * D_u x (B.ν x) ∂B.σ := by
  have h := B.integral_laplacian_mul_add_eq hu hDu he hvc hv
  have hvol : (fun x => v x * (-Δ u x)) = fun x => -(Δ u x * v x) := by
    funext x
    rw [mul_neg, mul_comm]
  rw [hvol, integral_neg]
  have h' : -(∫ x in (Ω : Set (FlowSpace n)), Δ u x * v x) =
      (∫ x in (Ω : Set (FlowSpace n)), ⟪gradient u x, gradient v x⟫_ℝ) -
        ∫ x, D_u x (B.ν x) * v x ∂B.σ := by linarith
  simpa only [mul_comm (v _)] using h'

variable (Ω : Opens (FlowSpace n))

/-- **Equation (1.11)** of [elman2014finite]. Square-integrable functions on $\Omega$
are represented by their almost-everywhere equivalence classes for restricted volume. -/
noncomputable abbrev poissonL2 := Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))

/-- **Equation (1.12)** of [elman2014finite]. The $L^2$ norm is the square root of the
integral of the square. -/
theorem norm_poissonL2 (u : poissonL2 Ω) :
    ‖u‖ = Real.sqrt (∫ x in (Ω : Set (FlowSpace n)), u x ^ 2) := by
  have h := real_inner_self_eq_norm_sq u
  rw [L2.inner_eq_integral_mul] at h
  rw [← Real.sqrt_sq (norm_nonneg u), ← h]
  simp only [pow_two]

/-- The square-integrable partial derivatives used in §1.2 of [elman2014finite] are
interpreted as weak derivatives. The derivative in coordinate direction $i$ is also
square-integrable, and its defining identity tests against smooth compactly supported functions. -/
def weakDerivativeL2 (i : Fin n) (u g : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))) :
    Prop :=
  HasWeakIteratedLineDerivOn ![EuclideanSpace.single i 1] u g Ω volume

/-- The essential trace fibre $H_E^1$ in (1.15) of [elman2014finite] consists of
the $H^1$ functions with prescribed trace $g_D$ on the Dirichlet boundary. -/
def poissonEssentialTraceSpaces {σD : Measure (FlowSpace n)}
    (traceD : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σD) (gD : Lp ℝ 2 σD) :
    Set (SobolevEuclidean n 1 2 Ω) :=
  {u | traceD u = gD}

/-- A trial function belongs to the trace fibre exactly when its trace equals the data. -/
@[simp] theorem mem_poissonEssentialTraceSpaces {σD : Measure (FlowSpace n)}
    {traceD : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σD} {gD : Lp ℝ 2 σD}
    {u : SobolevEuclidean n 1 2 Ω} :
    u ∈ poissonEssentialTraceSpaces Ω traceD gD ↔ traceD u = gD := Iff.rfl

/-- The test space $H_{E_0}^1$ in (1.16) of [elman2014finite] is the kernel
of the Dirichlet trace. -/
noncomputable abbrev poissonHomogeneousTraceSpace {σD : Measure (FlowSpace n)}
    (traceD : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σD) :
    Submodule ℝ (SobolevEuclidean n 1 2 Ω) :=
  traceD.ker

/-- Subtracting a lift with the prescribed trace takes the affine trace fibre
to the homogeneous trace space. -/
theorem mem_poissonEssentialTraceSpaces_iff_sub_mem {σD : Measure (FlowSpace n)}
    {traceD : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σD} {gD : Lp ℝ 2 σD}
    {u lift : SobolevEuclidean n 1 2 Ω} (hlift : traceD lift = gD) :
    u ∈ poissonEssentialTraceSpaces Ω traceD gD ↔
      u - lift ∈ poissonHomogeneousTraceSpace Ω traceD := by
  rw [mem_poissonEssentialTraceSpaces]
  change traceD u = gD ↔ traceD (u - lift) = 0
  rw [map_sub, hlift, sub_eq_zero]

/-- **Section 1.2** of [elman2014finite], right-hand side of (1.17). The mixed
Poisson load on $H^1(\Omega)$ is the continuous linear functional
$v \mapsto \langle f,v\rangle_{L^2(\Omega)} + \langle g_N,T_Nv\rangle_{L^2(\Gamma_N)}$. -/
noncomputable def poissonWeakLoad {σN : Measure (FlowSpace n)}
    (traceN : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σN)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))) (gN : Lp ℝ 2 σN) :
    SobolevEuclidean n 1 2 Ω →L[ℝ] ℝ :=
  Elliptic.load Ω f + (innerSL ℝ gN).comp traceN

/-- The mixed load is the sum of the interior and Neumann pairings. -/
@[simp] theorem poissonWeakLoad_apply {σN : Measure (FlowSpace n)}
    (traceN : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σN)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))) (gN : Lp ℝ 2 σN)
    (v : SobolevEuclidean n 1 2 Ω) :
    poissonWeakLoad Ω traceN f gN v = Elliptic.load Ω f v + ⟪gN, traceN v⟫_ℝ := rfl

/-- Cauchy–Schwarz and boundedness of the Neumann trace give
$\|\ell\| \le \|f\|_{L^2(\Omega)} + \|g_N\|_{L^2(\Gamma_N)}\|T_N\|$. -/
theorem norm_poissonWeakLoad_le {σN : Measure (FlowSpace n)}
    (traceN : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σN)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))) (gN : Lp ℝ 2 σN) :
    ‖poissonWeakLoad Ω traceN f gN‖ ≤ ‖f‖ + ‖gN‖ * ‖traceN‖ := by
  calc
    ‖poissonWeakLoad Ω traceN f gN‖ ≤
        ‖Elliptic.load Ω f‖ + ‖(innerSL ℝ gN).comp traceN‖ :=
      norm_add_le (Elliptic.load Ω f) ((innerSL ℝ gN).comp traceN)
    _ ≤ ‖f‖ + ‖gN‖ * ‖traceN‖ := by
      apply add_le_add (Elliptic.norm_load_le Ω f)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg traceN))

/-- **Equation (1.17)** of [elman2014finite]. A weak Poisson solution $u$ has the
prescribed Dirichlet trace. For every $v$ with zero Dirichlet trace, the gradient
pairing equals the sum of the $L^2(\Omega)$ pairing with the source and the
$L^2(\Gamma_N)$ pairing of the Neumann data with the trace of $v$. -/
def isWeakPoissonSolution {σD σN : Measure (FlowSpace n)}
    (traceD : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σD)
    (traceN : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σN)
    (gD : Lp ℝ 2 σD) (gN : Lp ℝ 2 σN)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))) (u : SobolevEuclidean n 1 2 Ω) :
    Prop :=
  u ∈ poissonEssentialTraceSpaces Ω traceD gD ∧
    ∀ v : poissonHomogeneousTraceSpace Ω traceD,
      Elliptic.dirichletForm Ω u v = poissonWeakLoad Ω traceN f gN v

/-- **Equation (1.10)** of [elman2014finite]. For pure Neumann data both the trial
and test functions range over all of $H^1(\Omega)$. -/
def isWeakNeumannPoissonSolution {σ : Measure (FlowSpace n)}
    (trace : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σ)
    (g : Lp ℝ 2 σ) (f : poissonL2 Ω) (u : SobolevEuclidean n 1 2 Ω) : Prop :=
  ∀ v : SobolevEuclidean n 1 2 Ω,
    Elliptic.dirichletForm Ω u v = poissonWeakLoad Ω trace f g v

/-- The pure Neumann equation is the mixed weak formulation with zero Dirichlet trace map
and zero Dirichlet data. -/
theorem isWeakNeumannPoissonSolution_iff {σD σ : Measure (FlowSpace n)}
    (trace : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σ)
    (g : Lp ℝ 2 σ) (f : poissonL2 Ω) (u : SobolevEuclidean n 1 2 Ω) :
    isWeakNeumannPoissonSolution Ω trace g f u ↔
      isWeakPoissonSolution Ω (0 : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σD) trace 0 g f u := by
  constructor
  · intro h
    exact ⟨by simp, fun v => h v⟩
  · intro h v
    exact h.2 ⟨v, by change (0 : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σD) v = 0; simp⟩

/-- Restrict the full boundary trace to a measurable portion of the boundary, with the measure
inherited from the full boundary. -/
noncomputable def poissonBoundaryTrace {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
    (T : B.TraceFamily) (Γ : Set (FlowSpace n)) :
    SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 (B.σ.restrict Γ) :=
  (Lp.monoMeasureL Measure.restrict_le_self).comp (T.traceL 2 ENNReal.ofNat_ne_top)

/-- The restricted trace agrees almost everywhere with the full trace for the restricted
boundary measure. -/
theorem poissonBoundaryTrace_ae_eq {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
    (T : B.TraceFamily) (Γ : Set (FlowSpace n)) (v : SobolevEuclidean n 1 2 Ω) :
    (poissonBoundaryTrace T Γ v : FlowSpace n → ℝ) =ᵐ[B.σ.restrict Γ]
      (T.traceL 2 ENNReal.ofNat_ne_top v : FlowSpace n → ℝ) :=
  Lp.coeFn_monoMeasureL Measure.restrict_le_self _

/-- For an empty Dirichlet part the mixed equation is the pure Neumann equation, with
the Neumann trace taken on the whole boundary. -/
theorem isWeakNeumannPoissonSolution_iff_emptyDirichlet {Ω : Opens (FlowSpace n)}
    {B : BoundaryData Ω} (T : B.TraceFamily)
    (g : Lp ℝ 2 (B.σ.restrict (∅ : Set (FlowSpace n))ᶜ))
    (f : poissonL2 Ω) (u : SobolevEuclidean n 1 2 Ω) :
    isWeakNeumannPoissonSolution Ω (poissonBoundaryTrace T (∅ : Set (FlowSpace n))ᶜ) g f u ↔
      isWeakPoissonSolution Ω (poissonBoundaryTrace T ∅)
        (poissonBoundaryTrace T (∅ : Set (FlowSpace n))ᶜ) 0 g f u := by
  have hz : poissonBoundaryTrace T (∅ : Set (FlowSpace n)) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    simp [Measure.restrict_empty, Filter.EventuallyEq]
  rw [hz]
  exact isWeakNeumannPoissonSolution_iff Ω _ g f u

local notation "H₁[" Ω "]" =>
  SobolevMultiIndex.toLowerOrderL ℝ (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin _) ℝ))
    2 Ω volume (by decide : (1 : ℕ) ≤ 2)
local notation "∂ₛ[" Ω "]" =>
  SobolevMultiIndex.partialDerivL ℝ (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin _) ℝ))
    2 Ω volume

set_option maxHeartbeats 800000 in
-- Converting the weak Laplacian sum to its L² pairing takes additional elaboration.
/-- Green's identity for an $H^2$ trial function and every $H^1$ test, with the weak
Laplacian and the outward normal trace from the same trace family. -/
theorem greenPoisson_h2 {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω} (T : B.TraceFamily)
    (w : SobolevEuclidean n 2 2 Ω) (v : SobolevEuclidean n 1 2 Ω) :
    Elliptic.dirichletForm Ω (H₁[Ω] w) v =
      poissonWeakLoad Ω (T.traceL 2 ENNReal.ofNat_ne_top) (-sobolevLaplacianL Ω w)
        ((T.memLp_normalTrace w).toLp (T.normalTrace w)) v := by
  have hG := T.green_laplacian w v
  rw [poissonWeakLoad_apply, Elliptic.dirichletForm_apply, Elliptic.load_apply,
    L2.inner_eq_integral_mul]
  have hvol : (∫ x in (Ω : Set (FlowSpace n)),
      (-sobolevLaplacianL Ω w) x * SobolevMultiIndex.fn v x) =
      -(∫ x in (Ω : Set (FlowSpace n)), (∑ i,
        SobolevMultiIndex.weakDeriv (∂ₛ[Ω] i w) (MultiIndexLE.single i) x) *
        SobolevMultiIndex.fn v x) := by
    rw [← integral_neg]
    have hw : sobolevLaplacianL Ω w =
        ∑ i, SobolevMultiIndex.weakDeriv (∂ₛ[Ω] i w) (MultiIndexLE.single i) := by
      rw [sobolevLaplacianL_apply]
      simp only [SobolevMultiIndex.partialDerivL_apply, SobolevMultiIndex.weakDeriv_partialDeriv]
    rw [hw]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (∑ i, SobolevMultiIndex.weakDeriv (∂ₛ[Ω] i w)
        (MultiIndexLE.single i)), Lp.coeFn_finsetSum Finset.univ fun i =>
          SobolevMultiIndex.weakDeriv (∂ₛ[Ω] i w) (MultiIndexLE.single i)] with x hx hsum
    rw [hx, Pi.neg_apply, hsum, Finset.sum_apply, neg_mul]
  have hbd : (∫ x, (T.memLp_normalTrace w).toLp (T.normalTrace w) x *
        T.traceL 2 ENNReal.ofNat_ne_top v x ∂B.σ) =
      ∫ x, T.normalTrace w x * T.traceL 2 ENNReal.ofNat_ne_top v x ∂B.σ :=
    integral_congr_ae ((T.memLp_normalTrace w).coeFn_toLp.mono fun x hx => congrArg (· * _) hx)
  rw [hvol, hbd]
  change _ + (∫ x in (Ω : Set (FlowSpace n)), ∑ i,
    SobolevMultiIndex.weakDeriv (H₁[Ω] w) (MultiIndexLE.single i) x *
      SobolevMultiIndex.weakDeriv v (MultiIndexLE.single i) x) = _ at hG
  linarith only [hG]

private theorem poissonPartial_ae_eq {Ω : Opens (FlowSpace n)} {u : FlowSpace n → ℝ}
    (hu : ContDiffOn ℝ 1 u (Ω : Set (FlowSpace n))) {w : SobolevEuclidean n 2 2 Ω}
    (hw : SobolevMultiIndex.fn w =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] u) (i : Fin n) :
    SobolevMultiIndex.fn (∂ₛ[Ω] i w) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
      fun x => fderiv ℝ u x (EuclideanSpace.single i 1) := by
  have h := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω hu
    (U := H₁[Ω] w) hw i
  rw [SobolevMultiIndex.partialDerivL_apply, SobolevMultiIndex.fn_partialDeriv]
  exact h

/-- For a twice continuously differentiable representative, the Sobolev Laplacian agrees
with the classical Laplacian almost everywhere in the interior. -/
theorem poissonLaplacian_ae_eq {Ω : Opens (FlowSpace n)} {u : FlowSpace n → ℝ}
    (hu : ContDiffOn ℝ 2 u (Ω : Set (FlowSpace n))) {w : SobolevEuclidean n 2 2 Ω}
    (hw : SobolevMultiIndex.fn w =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] u) :
    (sobolevLaplacianL Ω w : FlowSpace n → ℝ) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
      Δ u := by
  have hd (i : Fin n) : (SobolevMultiIndex.weakDeriv (∂ₛ[Ω] i w) (MultiIndexLE.single i) :
      FlowSpace n → ℝ) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
      fun x => fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) :=
    Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω
      ((hu.fderiv_of_isOpen Ω.isOpen (m := 1) le_rfl).clm_apply contDiffOn_const)
      (poissonPartial_ae_eq (hu.of_le (by norm_num)) hw i) i
  rw [sobolevLaplacianL_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i =>
    SobolevMultiIndex.weakDeriv w (MultiIndexLE.addSingle i (MultiIndexLE.single i)),
    ae_all_iff.2 hd, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hdx hΩ
  rw [hx, Finset.sum_apply, Elliptic.laplacian_eq_sum_fderiv_fderiv Ω hu hΩ]
  exact Finset.sum_congr rfl fun i _ => by
    simpa only [SobolevMultiIndex.partialDerivL_apply, SobolevMultiIndex.weakDeriv_partialDeriv]
      using hdx i

/-- The normal trace of a Sobolev function with a classical representative agrees with
a continuous extension of its interior differential applied to the outward normal. -/
theorem poissonNormalTrace_ae_eq {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
    (T : B.TraceFamily) {u : FlowSpace n → ℝ}
    (hu : ContDiffOn ℝ 1 u (Ω : Set (FlowSpace n))) {w : SobolevEuclidean n 2 2 Ω}
    (hw : SobolevMultiIndex.fn w =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] u)
    {D : FlowSpace n → FlowSpace n →L[ℝ] ℝ}
    (hD : ContinuousOn D (closure (Ω : Set (FlowSpace n))))
    (hDu : EqOn D (fderiv ℝ u) (Ω : Set (FlowSpace n))) :
    T.normalTrace w =ᵐ[B.σ] fun x => D x (B.ν x) := by
  have ht (i : Fin n) :
      (T.traceL 2 ENNReal.ofNat_ne_top (∂ₛ[Ω] i w) : FlowSpace n → ℝ) =ᵐ[B.σ]
        fun x => D x (EuclideanSpace.single i 1) := by
    refine T.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _
      ((poissonPartial_ae_eq hu hw i).trans ?_) (hD.clm_apply continuousOn_const)
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [hDu hx]
  filter_upwards [ae_all_iff.2 ht] with x hx
  simp only [BoundaryData.TraceFamily.normalTrace, hx]
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (B.ν x)]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    smul_eq_mul]

/-- The full-boundary weak identity for a classical solution with a continuous extension of
its interior differential. The trace family supplies Green's identity for all $H^1$ tests. -/
theorem greenPoisson_of_classical {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
    (T : B.TraceFamily) {u : FlowSpace n → ℝ}
    (hu : ContDiffOnClosure ℝ 2 u (Ω : Set (FlowSpace n)))
    {D : FlowSpace n → FlowSpace n →L[ℝ] ℝ}
    (hD : ContinuousOn D (closure (Ω : Set (FlowSpace n))))
    (hDu : EqOn D (fderiv ℝ u) (Ω : Set (FlowSpace n)))
    {U : SobolevEuclidean n 1 2 Ω}
    (hU : SobolevMultiIndex.fn U =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] u)
    {f : poissonL2 Ω}
    (hf : (f : FlowSpace n → ℝ) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] fun x => -Δ u x)
    {q : Lp ℝ 2 B.σ} (hq : (q : FlowSpace n → ℝ) =ᵐ[B.σ] fun x => D x (B.ν x))
    (v : SobolevEuclidean n 1 2 Ω) :
    Elliptic.dirichletForm Ω U v = poissonWeakLoad Ω (T.traceL 2 ENNReal.ofNat_ne_top) f q v := by
  obtain ⟨w, hw⟩ := (hu.memSobolevMultiIndex_of_isBounded_of_le Ω B.isBounded 2
    (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 2)).exists_sobolevMultiIndex
  have hUw : U = H₁[Ω] w := SobolevMultiIndex.ext_of_fn_ae_eq (hU.trans hw.symm)
  have hfw : -sobolevLaplacianL Ω w = f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_neg (sobolevLaplacianL Ω w),
      poissonLaplacian_ae_eq hu.contDiffOn hw, hf] with x hx hΔ hfx
    rw [hx, Pi.neg_apply, hΔ, hfx]
  have hqw : (T.memLp_normalTrace w).toLp (T.normalTrace w) = q :=
    Lp.ext ((T.memLp_normalTrace w).coeFn_toLp.trans
      ((poissonNormalTrace_ae_eq T (hu.contDiffOn.of_le (by norm_num)) hw hD hDu).trans hq.symm))
  simpa only [hUw, hfw, hqw] using greenPoisson_h2 T w v

set_option linter.unusedVariables false in
/-- Compatibility wrapper for `greenPoisson_of_classical` with the earlier
smooth-density parameter. The trace family's Green identity suffices. -/
theorem greenPoisson_sobolev {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
    (T : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
    {u : FlowSpace n → ℝ} (hu : ContDiffOnClosure ℝ 2 u (Ω : Set (FlowSpace n)))
    {D : FlowSpace n → FlowSpace n →L[ℝ] ℝ}
    (hD : ContinuousOn D (closure (Ω : Set (FlowSpace n))))
    (hDu : EqOn D (fderiv ℝ u) (Ω : Set (FlowSpace n)))
    {U : SobolevEuclidean n 1 2 Ω}
    (hU : SobolevMultiIndex.fn U =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] u)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))}
    (hf : (f : FlowSpace n → ℝ) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] fun x => -Δ u x)
    {q : Lp ℝ 2 B.σ} (hq : (q : FlowSpace n → ℝ) =ᵐ[B.σ] fun x => D x (B.ν x))
    (v : SobolevEuclidean n 1 2 Ω) :
    Elliptic.dirichletForm Ω U v = poissonWeakLoad Ω (T.traceL 2 ENNReal.ofNat_ne_top) f q v :=
  greenPoisson_of_classical T hu hD hDu hU hf hq v

/-- For a test function with zero Dirichlet trace, the full-boundary pairing reduces
to the prescribed pairing on the complementary Neumann part. -/
theorem poissonBoundaryPairing_eq_neumann {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
    (T : B.TraceFamily) {ΓD : Set (FlowSpace n)} (hΓD : MeasurableSet ΓD)
    {q : Lp ℝ 2 B.σ} {gN : Lp ℝ 2 (B.σ.restrict ΓDᶜ)}
    (hq : (q : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓDᶜ] gN)
    (v : poissonHomogeneousTraceSpace Ω (poissonBoundaryTrace T ΓD)) :
    ⟪q, T.traceL 2 ENNReal.ofNat_ne_top v⟫_ℝ = ⟪gN, poissonBoundaryTrace T ΓDᶜ v⟫_ℝ := by
  let t := T.traceL 2 ENNReal.ofNat_ne_top v
  have hint : Integrable (fun x => q x * t x) B.σ := by
    simpa [RCLike.inner_apply] using L2.integrable_inner (𝕜 := ℝ) t q
  have hzero : poissonBoundaryTrace T ΓD v = 0 := v.property
  have hae0 : (t : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓD] 0 :=
    (poissonBoundaryTrace_ae_eq T ΓD v).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hzero)
  have hD : ∫ x in ΓD, q x * t x ∂B.σ = 0 := by
    rw [← integral_zero (μ := B.σ.restrict ΓD) (α := FlowSpace n) (G := ℝ)]
    exact integral_congr_ae (hae0.mono fun x hx => by simp [hx])
  have hN : (∫ x in ΓDᶜ, q x * t x ∂B.σ) = ⟪gN, poissonBoundaryTrace T ΓDᶜ v⟫_ℝ := by
    rw [L2.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [hq, poissonBoundaryTrace_ae_eq T ΓDᶜ v] with x hqx htx
    rw [hqx, htx]
  rw [L2.inner_eq_integral_mul]
  change (∫ x, q x * t x ∂B.σ) = _
  calc
    (∫ x, q x * t x ∂B.σ) =
        (∫ x in ΓD, q x * t x ∂B.σ) + ∫ x in ΓDᶜ, q x * t x ∂B.σ := by
      rw [← integral_add_measure hint.restrict hint.restrict,
        Measure.restrict_add_restrict_compl hΓD]
    _ = _ := by rw [hD, zero_add, hN]

/-- The mixed weak equation for an $H^2$ trial function whose weak Laplacian and
traces agree with the data. -/
theorem weakPoissonOfH2 {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
    (T : B.TraceFamily) {ΓD : Set (FlowSpace n)} (hΓD : MeasurableSet ΓD)
    (w : SobolevEuclidean n 2 2 Ω)
    {gD : Lp ℝ 2 (B.σ.restrict ΓD)} {gN : Lp ℝ 2 (B.σ.restrict ΓDᶜ)}
    (hgD : poissonBoundaryTrace T ΓD (H₁[Ω] w) = gD)
    (hgN : T.normalTrace w =ᵐ[B.σ.restrict ΓDᶜ] gN) :
    isWeakPoissonSolution Ω (poissonBoundaryTrace T ΓD) (poissonBoundaryTrace T ΓDᶜ)
      gD gN (-sobolevLaplacianL Ω w) (H₁[Ω] w) := by
  refine ⟨hgD, fun v => ?_⟩
  have hq₀ : ((T.memLp_normalTrace w).toLp (T.normalTrace w) : FlowSpace n → ℝ)
      =ᵐ[B.σ.restrict ΓDᶜ] T.normalTrace w :=
    ae_mono Measure.restrict_le_self (T.memLp_normalTrace w).coeFn_toLp
  have hq := hq₀.trans hgN
  rw [poissonWeakLoad_apply, ← poissonBoundaryPairing_eq_neumann T hΓD hq v]
  exact greenPoisson_h2 T w v

/-- An $H^2$ solution of the mixed weak problem satisfies the interior Poisson equation
in $L^2$. Zero-boundary tests determine the volume source. -/
theorem poissonLaplacian_eq_of_weak {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
    (T : B.TraceFamily) {ΓD : Set (FlowSpace n)} {w : SobolevEuclidean n 2 2 Ω}
    {f : poissonL2 Ω} {gD : Lp ℝ 2 (B.σ.restrict ΓD)} {gN : Lp ℝ 2 (B.σ.restrict ΓDᶜ)}
    (h : isWeakPoissonSolution Ω (poissonBoundaryTrace T ΓD) (poissonBoundaryTrace T ΓDᶜ)
      gD gN f (H₁[Ω] w)) :
    -sobolevLaplacianL Ω w = f := by
  refine (SobolevEuclideanZero.denseRange_fnL (N := n) (Ω := Ω)).eq_of_inner_left ℝ ?_
  intro v
  have ht := T.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top v.property
  have hz (Γ : Set (FlowSpace n)) : poissonBoundaryTrace T Γ v = 0 := by
    simp [poissonBoundaryTrace, ht]
  have h₀ := Elliptic.dirichletForm_eq_load_neg_sobolevLaplacianL w
    (v := H₁[Ω] w) Filter.EventuallyEq.rfl v v.property
  have h₁ := h.2 ⟨v, hz ΓD⟩
  change Elliptic.dirichletForm Ω (H₁[Ω] w) v =
    poissonWeakLoad Ω (poissonBoundaryTrace T ΓDᶜ) f gN v at h₁
  rw [poissonWeakLoad_apply, hz ΓDᶜ, inner_zero_right, add_zero] at h₁
  exact h₀.symm.trans h₁

/-- For a classical representative of an $H^2$ weak solution with continuous source data,
the Poisson equation holds at every interior point. -/
theorem poissonEquation_of_weak {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
    (T : B.TraceFamily) {ΓD : Set (FlowSpace n)} {w : SobolevEuclidean n 2 2 Ω}
    {u f₀ : FlowSpace n → ℝ} (hu : ContDiffOn ℝ 2 u (Ω : Set (FlowSpace n)))
    (hw : SobolevMultiIndex.fn w =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] u)
    {f : poissonL2 Ω} (hf : ContinuousOn f₀ (Ω : Set (FlowSpace n)))
    (hff : (f : FlowSpace n → ℝ) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] f₀)
    {gD : Lp ℝ 2 (B.σ.restrict ΓD)} {gN : Lp ℝ 2 (B.σ.restrict ΓDᶜ)}
    (h : isWeakPoissonSolution Ω (poissonBoundaryTrace T ΓD) (poissonBoundaryTrace T ΓDᶜ)
      gD gN f (H₁[Ω] w)) :
    PoissonEquation (Ω : Set (FlowSpace n)) u f₀ := by
  have hL := poissonLaplacian_eq_of_weak T h
  have hAE : (fun x => -Δ u x) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] f₀ := by
    filter_upwards [Lp.coeFn_neg (sobolevLaplacianL Ω w),
      poissonLaplacian_ae_eq hu hw, hff] with x hx hΔ hfx
    rw [← hΔ, ← Pi.neg_apply, ← hx, hL, hfx]
  exact Measure.eqOn_open_of_ae_eq hAE Ω.isOpen (Elliptic.continuousOn_laplacian Ω hu).neg hf

/-- If the Dirichlet set is closed, traces of tests vanishing there are dense in the
Neumann boundary $L^2$ space. Smooth ambient functions supported in its open complement
give a dense family of such traces. -/
theorem denseRange_poissonNeumannTrace {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
    (T : B.TraceFamily) {ΓD : Set (FlowSpace n)} (hΓD : IsClosed ΓD) :
    DenseRange (fun v : poissonHomogeneousTraceSpace Ω (poissonBoundaryTrace T ΓD) =>
      poissonBoundaryTrace T ΓDᶜ v) := by
  let : IsFiniteMeasure B.σ := B.isFiniteMeasure
  refine (Lp.dense_contDiff_tsupport_subset (F := ℝ) (μ := B.σ) (p := 2)
    hΓD.isOpen_compl ENNReal.ofNat_ne_top).mono ?_
  rintro g ⟨ψ, hψg, hψc, hψs, hψN⟩
  have hψ1 : ContDiff ℝ 1 ψ := hψs.of_le (by norm_num)
  obtain ⟨v, hv⟩ := hψ1.exists_sobolevMultiIndex_of_hasCompactSupport'
    (b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) (p := 2) (Ω := Ω) (μ := volume) hψc
  have ht (Γ : Set (FlowSpace n)) :
      (T.traceL 2 ENNReal.ofNat_ne_top v : FlowSpace n → ℝ) =ᵐ[B.σ.restrict Γ] ψ :=
    ae_mono Measure.restrict_le_self
      (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top v ψ hv hψs.continuous.continuousOn)
  have hD : poissonBoundaryTrace T ΓD v = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.2
    refine (poissonBoundaryTrace_ae_eq T ΓD v).trans ((ht ΓD).trans ?_)
    filter_upwards [ae_restrict_mem hΓD.measurableSet] with x hx
    exact image_eq_zero_of_notMem_tsupport fun hs => (hψN hs) hx
  refine ⟨⟨v, hD⟩, Lp.ext ?_⟩
  exact (poissonBoundaryTrace_ae_eq T ΓDᶜ v).trans
    ((ht ΓDᶜ).trans hψg.symm)

/-- **Equation (1.9)** and the mixed formulation (1.17) of [elman2014finite].
An $H^2$ trial function solves the mixed weak problem exactly when its weak Laplacian and
traces match the data, provided traces of admissible tests are dense on the Neumann part.
The boundary equalities are in the surface-measure sense. -/
theorem isWeakPoissonSolution_iff_of_H2 {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
    (T : B.TraceFamily) {ΓD : Set (FlowSpace n)} (hΓD : MeasurableSet ΓD)
    (hd : DenseRange (fun v : poissonHomogeneousTraceSpace Ω (poissonBoundaryTrace T ΓD) =>
      poissonBoundaryTrace T ΓDᶜ v))
    (w : SobolevEuclidean n 2 2 Ω) (f : poissonL2 Ω)
    (gD : Lp ℝ 2 (B.σ.restrict ΓD)) (gN : Lp ℝ 2 (B.σ.restrict ΓDᶜ)) :
    isWeakPoissonSolution Ω (poissonBoundaryTrace T ΓD) (poissonBoundaryTrace T ΓDᶜ)
      gD gN f (H₁[Ω] w) ↔
    -sobolevLaplacianL Ω w = f ∧ poissonBoundaryTrace T ΓD (H₁[Ω] w) = gD ∧
      T.normalTrace w =ᵐ[B.σ.restrict ΓDᶜ] gN := by
  let q := (T.memLp_normalTrace w).toLp (T.normalTrace w)
  let qN := Lp.monoMeasureL (Measure.restrict_le_self (s := ΓDᶜ)) q
  have hco : (qN : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓDᶜ] T.normalTrace w := by
    refine (Lp.coeFn_monoMeasureL Measure.restrict_le_self q).trans ?_
    exact ae_mono Measure.restrict_le_self (T.memLp_normalTrace w).coeFn_toLp
  constructor
  · intro h
    have hf := poissonLaplacian_eq_of_weak T h
    refine ⟨hf, h.1, hco.symm.trans ?_⟩
    have he : qN = gN := hd.eq_of_inner_left ℝ fun v => by
      have hG := greenPoisson_h2 T w (v : SobolevEuclidean n 1 2 Ω)
      have hq : (q : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓDᶜ] qN :=
        (Lp.coeFn_monoMeasureL Measure.restrict_le_self q).symm
      rw [hf, poissonWeakLoad_apply, poissonBoundaryPairing_eq_neumann T hΓD hq v] at hG
      have hv := h.2 v
      change Elliptic.dirichletForm Ω (H₁[Ω] w) v =
        poissonWeakLoad Ω (poissonBoundaryTrace T ΓDᶜ) f gN v at hv
      rw [poissonWeakLoad_apply] at hv
      exact add_left_cancel (hG.symm.trans hv)
    rw [he]
  · rintro ⟨rfl, hD, hN⟩
    exact weakPoissonOfH2 T hΓD w hD hN

/-- The weak formulation recovers the classical interior equation and both boundary data
for a $C^2$ representative on a closure admitting unique derivatives, continuous forcing,
and a closed Dirichlet set. The boundary equalities hold almost everywhere for the restricted
surface measures. -/
theorem classicalPoissonData_of_weak {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
    (T : B.TraceFamily) {ΓD : Set (FlowSpace n)} (hΓD : IsClosed ΓD)
    {w : SobolevEuclidean n 2 2 Ω} {u f₀ : FlowSpace n → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure (Ω : Set (FlowSpace n))))
    (hΩ : UniqueDiffOn ℝ (closure (Ω : Set (FlowSpace n))))
    (hw : SobolevMultiIndex.fn w =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] u)
    {f : poissonL2 Ω} (hf : ContinuousOn f₀ (Ω : Set (FlowSpace n)))
    (hff : (f : FlowSpace n → ℝ) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] f₀)
    {gD : Lp ℝ 2 (B.σ.restrict ΓD)} {gN : Lp ℝ 2 (B.σ.restrict ΓDᶜ)}
    (h : isWeakPoissonSolution Ω (poissonBoundaryTrace T ΓD) (poissonBoundaryTrace T ΓDᶜ)
      gD gN f (H₁[Ω] w)) :
    PoissonEquation (Ω : Set (FlowSpace n)) u f₀ ∧
      u =ᵐ[B.σ.restrict ΓD] (gD : FlowSpace n → ℝ) ∧
      (fun x => fderivWithin ℝ u (closure (Ω : Set (FlowSpace n))) x (B.ν x))
        =ᵐ[B.σ.restrict ΓDᶜ] (gN : FlowSpace n → ℝ) := by
  have huΩ := hu.mono subset_closure
  obtain ⟨-, hD, hN⟩ :=
    (isWeakPoissonSolution_iff_of_H2 T hΓD.measurableSet (denseRange_poissonNeumannTrace T hΓD)
      w f gD gN).mp h
  refine ⟨poissonEquation_of_weak T huΩ hw hf hff h, ?_, ?_⟩
  · have ht : (T.traceL 2 ENNReal.ofNat_ne_top (H₁[Ω] w) : FlowSpace n → ℝ)
        =ᵐ[B.σ.restrict ΓD] u :=
      ae_mono Measure.restrict_le_self
        (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ u hw hu.continuousOn)
    rw [← hD]
    exact ht.symm.trans (poissonBoundaryTrace_ae_eq T ΓD _).symm
  · have hN₀ : T.normalTrace w =ᵐ[B.σ.restrict ΓDᶜ]
        fun x => fderivWithin ℝ u (closure (Ω : Set (FlowSpace n))) x (B.ν x) := by
      apply ae_mono Measure.restrict_le_self
      refine poissonNormalTrace_ae_eq T (huΩ.of_le (by norm_num)) hw
        (hu.continuousOn_fderivWithin hΩ (by norm_num)) ?_
      intro x hx
      exact fderivWithin_of_mem_nhds (Filter.mem_of_superset (Ω.isOpen.mem_nhds hx) subset_closure)
    exact hN₀.symm.trans hN

/-- **Section 1.2** of [elman2014finite], classical-to-weak implication in (1.17).
Let $u$ be continuous on the closure, $C^2$ up to the boundary in the sense of continuous
interior derivative extensions, and solve the Poisson equation with $L^2$ source $f$.
If its boundary values and outward derivative agree almost everywhere with the prescribed
Dirichlet and Neumann data on the respective boundary parts, its $H^1$ class solves the mixed
weak formulation. -/
theorem weakPoissonOfClassicalExtension {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
    (T : B.TraceFamily)
    {ΓD : Set (FlowSpace n)} (hΓD : MeasurableSet ΓD)
    {u f : FlowSpace n → ℝ}
    (hu : ContDiffOnClosure ℝ 2 u (Ω : Set (FlowSpace n)))
    (huc : ContinuousOn u (closure (Ω : Set (FlowSpace n))))
    (hf : MemLp f 2 (volume.restrict (Ω : Set (FlowSpace n))))
    (hP : PoissonEquation (Ω : Set (FlowSpace n)) u f)
    {D : FlowSpace n → FlowSpace n →L[ℝ] ℝ}
    (hD : ContinuousOn D (closure (Ω : Set (FlowSpace n))))
    (hDu : EqOn D (fderiv ℝ u) (Ω : Set (FlowSpace n)))
    {gD : Lp ℝ 2 (B.σ.restrict ΓD)} {gN : Lp ℝ 2 (B.σ.restrict ΓDᶜ)}
    (hgD : (gD : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓD] u)
    (hgN : (gN : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓDᶜ] fun x => D x (B.ν x)) :
    ∃ U : SobolevEuclidean n 1 2 Ω,
      SobolevMultiIndex.fn U =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] u ∧
      isWeakPoissonSolution Ω (poissonBoundaryTrace T ΓD) (poissonBoundaryTrace T ΓDᶜ)
        gD gN (hf.toLp f) U := by
  obtain ⟨w, hw⟩ := (hu.memSobolevMultiIndex_of_isBounded_of_le Ω B.isBounded 2
    (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 2)).exists_sobolevMultiIndex
  have hfw : -sobolevLaplacianL Ω w = hf.toLp f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_neg (sobolevLaplacianL Ω w), poissonLaplacian_ae_eq hu.contDiffOn hw,
      hf.coeFn_toLp, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hΔ hfx hΩ
    rw [hx, Pi.neg_apply, hΔ, hfx, hP x hΩ]
  have hD₀ : poissonBoundaryTrace T ΓD (H₁[Ω] w) = gD := by
    have hTu : (T.traceL 2 ENNReal.ofNat_ne_top (H₁[Ω] w) : FlowSpace n → ℝ)
        =ᵐ[B.σ.restrict ΓD] u :=
      ae_mono Measure.restrict_le_self (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ u hw huc)
    exact Lp.ext ((poissonBoundaryTrace_ae_eq T ΓD _).trans (hTu.trans hgD.symm))
  have hN₀ : T.normalTrace w =ᵐ[B.σ.restrict ΓDᶜ] fun x => D x (B.ν x) :=
    ae_mono Measure.restrict_le_self
      (poissonNormalTrace_ae_eq T (hu.contDiffOn.of_le (by norm_num)) hw hD hDu)
  exact ⟨H₁[Ω] w, hw, hfw ▸ weakPoissonOfH2 T hΓD w hD₀ (hN₀.trans hgN.symm)⟩

set_option linter.unusedVariables false in
/-- Compatibility wrapper for `weakPoissonOfClassicalExtension` with the earlier
smooth-density parameter. -/
theorem weakPoissonOfClassical {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
    (T : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
    {ΓD : Set (FlowSpace n)} (hΓD : MeasurableSet ΓD)
    {u f : FlowSpace n → ℝ}
    (hu : ContDiffOnClosure ℝ 2 u (Ω : Set (FlowSpace n)))
    (huc : ContinuousOn u (closure (Ω : Set (FlowSpace n))))
    (hf : MemLp f 2 (volume.restrict (Ω : Set (FlowSpace n))))
    (hP : PoissonEquation (Ω : Set (FlowSpace n)) u f)
    {D : FlowSpace n → FlowSpace n →L[ℝ] ℝ}
    (hD : ContinuousOn D (closure (Ω : Set (FlowSpace n))))
    (hDu : EqOn D (fderiv ℝ u) (Ω : Set (FlowSpace n)))
    {gD : Lp ℝ 2 (B.σ.restrict ΓD)} {gN : Lp ℝ 2 (B.σ.restrict ΓDᶜ)}
    (hgD : (gD : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓD] u)
    (hgN : (gN : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓDᶜ] fun x => D x (B.ν x)) :
    ∃ U : SobolevEuclidean n 1 2 Ω,
      SobolevMultiIndex.fn U =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] u ∧
      isWeakPoissonSolution Ω (poissonBoundaryTrace T ΓD) (poissonBoundaryTrace T ΓDᶜ)
        gD gN (hf.toLp f) U :=
  weakPoissonOfClassicalExtension T hΓD hu huc hf hP hD hDu hgD hgN

private theorem poissonSource_memLp {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
    {u f : FlowSpace n → ℝ} (hu : ContDiffOnClosure ℝ 2 u (Ω : Set (FlowSpace n)))
    (hP : PoissonEquation (Ω : Set (FlowSpace n)) u f) :
    MemLp f 2 (volume.restrict (Ω : Set (FlowSpace n))) := by
  obtain ⟨w, hw⟩ := (hu.memSobolevMultiIndex_of_isBounded_of_le Ω B.isBounded 2
    (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 2)).exists_sobolevMultiIndex
  apply (Lp.memLp (-sobolevLaplacianL Ω w)).ae_eq
  filter_upwards [Lp.coeFn_neg (sobolevLaplacianL Ω w),
    poissonLaplacian_ae_eq hu.contDiffOn hw, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hΔ hΩ
  rw [hx, Pi.neg_apply, hΔ, hP x hΩ]

/-- A classical mixed solution of class $C^2$ on the closure gives a weak solution.
Its normal derivative is computed within the closure, and its interior source belongs to
$L^2(\Omega)$. -/
theorem weakPoissonOfClassicalOnClosure {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
    (T : B.TraceFamily) {ΓD : Set (FlowSpace n)} (hΓD : MeasurableSet ΓD)
    {u f : FlowSpace n → ℝ} (hu : ContDiffOn ℝ 2 u (closure (Ω : Set (FlowSpace n))))
    (hΩ : UniqueDiffOn ℝ (closure (Ω : Set (FlowSpace n))))
    (hP : PoissonEquation (Ω : Set (FlowSpace n)) u f)
    {gD : Lp ℝ 2 (B.σ.restrict ΓD)} {gN : Lp ℝ 2 (B.σ.restrict ΓDᶜ)}
    (hgD : (gD : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓD] u)
    (hgN : (gN : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓDᶜ]
      fun x => fderivWithin ℝ u (closure (Ω : Set (FlowSpace n))) x (B.ν x)) :
    ∃ (hf : MemLp f 2 (volume.restrict (Ω : Set (FlowSpace n)))) (U : SobolevEuclidean n 1 2 Ω),
      SobolevMultiIndex.fn U =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] u ∧
      isWeakPoissonSolution Ω (poissonBoundaryTrace T ΓD) (poissonBoundaryTrace T ΓDᶜ)
        gD gN (hf.toLp f) U := by
  have hu' := hu.contDiffOnClosure Ω.isOpen
  have hf := poissonSource_memLp (B := B) hu' hP
  refine ⟨hf, weakPoissonOfClassicalExtension T hΓD hu' hu.continuousOn hf hP
    (hu.continuousOn_fderivWithin hΩ (by norm_num)) ?_ hgD hgN⟩
  intro x hx
  exact fderivWithin_of_mem_nhds (Filter.mem_of_superset (Ω.isOpen.mem_nhds hx) subset_closure)

set_option linter.unusedVariables false in
/-- For a mixed problem encoded by the Dirichlet and Neumann weights of (1.2), a classical
solution of class $C^2$ on the closure gives a weak solution with the same data. When the
closure admits unique derivatives, the extension of the differential used in Green's formula
is the derivative within the closure used by the classical boundary condition. -/
theorem weakPoissonOfClassicalBoundaryProblem {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
    (T : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
    {ΓD : Set (FlowSpace n)} (hΓD : MeasurableSet ΓD)
    {u f g : FlowSpace n → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure (Ω : Set (FlowSpace n))))
    (hΩ : UniqueDiffOn ℝ (closure (Ω : Set (FlowSpace n))))
    (hf : MemLp f 2 (volume.restrict (Ω : Set (FlowSpace n))))
    (hgD : MemLp g 2 (B.σ.restrict ΓD)) (hgN : MemLp g 2 (B.σ.restrict ΓDᶜ))
    (h : isClassicalPoissonSolution (Ω : Set (FlowSpace n)) B.ν
      (ΓD.indicator fun _ => 1) (ΓDᶜ.indicator fun _ => 1) g f u) :
    ∃ U : SobolevEuclidean n 1 2 Ω,
      SobolevMultiIndex.fn U =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] u ∧
      isWeakPoissonSolution Ω (poissonBoundaryTrace T ΓD) (poissonBoundaryTrace T ΓDᶜ)
        (hgD.toLp g) (hgN.toLp g) (hf.toLp f) U := by
  obtain ⟨_, huc, ⟨hP, hbc⟩, _⟩ := h
  let D := fderivWithin ℝ u (closure (Ω : Set (FlowSpace n)))
  have hD : ContinuousOn D (closure (Ω : Set (FlowSpace n))) :=
    hu.continuousOn_fderivWithin hΩ (by norm_num)
  have hDu : EqOn D (fderiv ℝ u) (Ω : Set (FlowSpace n)) := fun x hx =>
    fderivWithin_of_mem_nhds (Filter.mem_of_superset (Ω.isOpen.mem_nhds hx) subset_closure)
  refine weakPoissonOfClassicalExtension T hΓD (hu.contDiffOnClosure Ω.isOpen) huc hf
    hP hD hDu ?_ ?_
  · filter_upwards [hgD.coeFn_toLp, ae_restrict_mem hΓD,
      ae_mono Measure.restrict_le_self B.ae_mem_frontier] with x hgx hxD hx
    exact hgx.trans (by simpa [Set.indicator, hxD] using (hbc x hx).symm)
  · filter_upwards [hgN.coeFn_toLp, ae_restrict_mem hΓD.compl,
      ae_mono Measure.restrict_le_self B.ae_mem_frontier] with x hgx hxN hx
    have hxD : x ∉ ΓD := hxN
    exact hgx.trans (by simpa [D, Set.indicator, hxD] using (hbc x hx).symm)

end ElmanSilvesterWathen.Chapter01
