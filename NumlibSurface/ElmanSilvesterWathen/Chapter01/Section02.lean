/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section01
import Numlib.Analysis.Sobolev.Boundary.Data
import Numlib.Analysis.Sobolev.Boundary.Trace

/-!
# Elman, Silvester and Wathen, Section 1.2: Weak formulation

The Poisson equation in [elman2014finite] is tested against functions with zero Dirichlet
trace. Green's identity produces the gradient pairing and the Neumann contribution to the
load. The trial functions form the affine fibre of the Dirichlet trace, and the tests form its
kernel.

## Main definitions

* Equations (1.15)–(1.16), `poissonEssentialTraceSpaces` and `poissonHomogeneousTraceSpace`:
  the trial fibre and test kernel.
* Equation (1.17), `isWeakPoissonSolution`: the mixed weak formulation.
* Equation (1.17), `ElmanSilvesterWathen.Chapter01.poissonWeakLoad`: the volume and Neumann loads.

## Main results

* Discontinuous source example, `discontinuousLoadNoClassicalSolution`:
  a jump source on the square precludes a classical solution.
* Equations (1.8)–(1.9), `ElmanSilvesterWathen.Chapter01.greenPoisson`: Green's formula for
  sufficiently smooth functions.
* Section 1.2, `norm_poissonWeakLoad_le`: the mixed load is bounded on the full Sobolev space.
* Equation (1.17), `ElmanSilvesterWathen.Chapter01.weakPoissonOfClassical`: a classical solution
  with derivatives extending continuously to the boundary gives a weak solution.

## Proof outline

The full-boundary identity holds first for smooth tests. Density and continuity extend it to
all Sobolev tests. Restricting to the Dirichlet trace kernel then leaves only the Neumann
boundary integral.

## Deviations from the source

* **Discontinuous source example** (correction). The jump forces the Laplacian to be
  discontinuous. The obstruction follows from continuity of the sum of second derivatives.
* **Classical-to-weak implication** (reading). Regularity for Green's formula, the trace
  family, and smooth density are explicit hypotheses.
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

/-- **Equation (1.8)** of [elman2014finite]. For sufficiently smooth $u,v$,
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
      Elliptic.dirichletForm Ω u v = Elliptic.load Ω f v + ⟪gN, traceN v⟫_ℝ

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

private theorem memLp_poissonNormalDerivative {Ω : Opens (FlowSpace n)} (B : BoundaryData Ω)
    {D : FlowSpace n → FlowSpace n →L[ℝ] ℝ}
    (hD : ContinuousOn D (closure (Ω : Set (FlowSpace n)))) :
    MemLp (fun x => D x (B.ν x)) 2 B.σ := by
  have hLp := B.memLp_of_continuousOn hD 2
  have hEval : Continuous (fun p : (FlowSpace n →L[ℝ] ℝ) × FlowSpace n => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  apply hLp.of_le (hEval.comp_aestronglyMeasurable
    (hLp.aestronglyMeasurable.prodMk B.aestronglyMeasurable_ν))
  filter_upwards [B.ae_norm_ν] with x hx
  simpa only [hx, mul_one] using (D x).le_opNorm (B.ν x)

/-- Green's identity for a classical Poisson solution and any $H^1$ test function when the
smooth restrictions are dense. The boundary functional uses the full trace and the outward
derivative determined by the extension of the interior differential. -/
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
    Elliptic.dirichletForm Ω U v = poissonWeakLoad Ω (T.traceL 2 ENNReal.ofNat_ne_top) f q v := by
  refine hd.dense_smoothRestrictions.induction
    (P := fun w : SobolevEuclidean n 1 2 Ω =>
      Elliptic.dirichletForm Ω U w = poissonWeakLoad Ω (T.traceL 2 ENNReal.ofNat_ne_top) f q w)
    ?_ (isClosed_eq (Elliptic.dirichletForm Ω U).continuous
      (poissonWeakLoad Ω (T.traceL 2 ENNReal.ofNat_ne_top) f q).continuous) v
  rintro V ⟨φ, hφ, -, hV⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hφc := hφ1.continuous.continuousOn (s := closure (Ω : Set (FlowSpace n)))
  have hgrad : Elliptic.dirichletForm Ω U V =
      ∫ x in (Ω : Set (FlowSpace n)), ⟪gradient u x, gradient φ x⟫_ℝ := by
    rw [Elliptic.dirichletForm_apply]
    have h₁ := ae_all_iff.2 (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω
      (hu.contDiffOn.of_le (by norm_num)) hU)
    have h₂ := ae_all_iff.2 (SobolevEuclidean.weakDeriv_single_ae_eq_fderiv V hφ1 hV)
    refine integral_congr_ae ?_
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    rw [EuclideanSpace.inner_gradient_eq_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hx₁ i, hx₂ i]
  have hload : Elliptic.load Ω f V = ∫ x in (Ω : Set (FlowSpace n)), φ x * (-Δ u x) := by
    rw [Elliptic.load_apply]
    refine integral_congr_ae ?_
    filter_upwards [hf, hV] with x hfx hVx
    rw [hfx, hVx, mul_comm]
  have hboundary : ⟪q, T.traceL 2 ENNReal.ofNat_ne_top V⟫_ℝ =
      ∫ x, φ x * D x (B.ν x) ∂B.σ := by
    rw [L2.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [hq, T.traceL_ae_eq 2 ENNReal.ofNat_ne_top V φ hV hφc] with x hqx hTx
    rw [hqx, hTx, mul_comm]
  rw [poissonWeakLoad_apply, hgrad, hload, hboundary]
  linarith [greenPoisson B hu hD hDu hφc (hφ1.contDiffOn.contDiffOnClosure Ω.isOpen)]

private theorem poissonBoundaryPairing_eq_neumann {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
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

/-- **Section 1.2** of [elman2014finite], classical-to-weak implication in (1.17).
Let $u$ be continuous on the closure, $C^2$ up to the boundary in the sense of continuous
interior derivative extensions, and solve the Poisson equation with $L^2$ source $f$.
If its boundary values and outward derivative agree almost everywhere with the prescribed
Dirichlet and Neumann data on the respective boundary parts, its $H^1$ class solves the mixed
weak formulation.

**Reading.** The source invokes Green's formula for suitable test functions. The statement
uses continuous extensions of the interior derivatives, a full boundary trace, and smooth
density in $H^1$ to pass to all tests in the Dirichlet trace kernel. -/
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
        gD gN (hf.toLp f) U := by
  have hu1 : ContDiffOnClosure ℝ 1 u (Ω : Set (FlowSpace n)) := hu.of_le (by norm_num)
  obtain ⟨U, hU⟩ := (hu1.memSobolevMultiIndex_of_isBounded Ω B.isBounded 2).exists_sobolevMultiIndex
  refine ⟨U, hU, ?_, ?_⟩
  · have hTu : (T.traceL 2 ENNReal.ofNat_ne_top U : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓD] u :=
      ae_mono Measure.restrict_le_self (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top U u hU huc)
    exact Lp.ext ((poissonBoundaryTrace_ae_eq T ΓD U).trans (hTu.trans hgD.symm))
  · intro v
    have heq : (hf.toLp f : FlowSpace n → ℝ) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
        fun x => -Δ u x := by
      filter_upwards [hf.coeFn_toLp, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      exact hx.trans (hP x hxΩ).symm
    have hm := memLp_poissonNormalDerivative B hD
    have hG := greenPoisson_sobolev T hd hu hD hDu hU heq hm.coeFn_toLp v
    have hq : (hm.toLp (fun x => D x (B.ν x)) : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓDᶜ]
        fun x => D x (B.ν x) :=
      ae_mono Measure.restrict_le_self hm.coeFn_toLp
    rw [poissonWeakLoad_apply, poissonBoundaryPairing_eq_neumann T hΓD (hq.trans hgN.symm)] at hG
    exact hG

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
  refine weakPoissonOfClassical T hd hΓD (hu.contDiffOnClosure Ω.isOpen) huc hf hP hD hDu ?_ ?_
  · filter_upwards [hgD.coeFn_toLp, ae_restrict_mem hΓD,
      ae_mono Measure.restrict_le_self B.ae_mem_frontier] with x hgx hxD hx
    exact hgx.trans (by simpa [Set.indicator, hxD] using (hbc x hx).symm)
  · filter_upwards [hgN.coeFn_toLp, ae_restrict_mem hΓD.compl,
      ae_mono Measure.restrict_le_self B.ae_mem_frontier] with x hgx hxN hx
    have hxD : x ∉ ΓD := hxN
    exact hgx.trans (by simpa [D, Set.indicator, hxD] using (hbc x hx).symm)

end ElmanSilvesterWathen.Chapter01
