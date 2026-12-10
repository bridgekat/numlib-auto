/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Order.SaddlePoint
import Numlib.Analysis.PDE.Elliptic.Spectral
import Numlib.Analysis.Sobolev.Boundary.Trace.Kernel
import Numlib.Analysis.Sobolev.Boundary.Polygon.Trace
import Numlib.Optimization.AffineQuadraticKKT
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section01

/-!
# Elman, Silvester and Wathen, Section 3.2: The weak Stokes problem

The weak momentum equation pairs the component gradients of the velocity and subtracts
the pairing of pressure with the test divergence. The pressure equation tests the velocity
divergence. In an enclosed flow the pressure space can be restricted to mean-zero functions
[elman2014finite].

## Main results

* `stokesStrongImpliesWeak` derives (3.22)–(3.23) from the $L^2$ momentum and
  divergence equations for an $H^2$ velocity and an $H^1$ pressure.
* `stokesClassicalSolutionImpliesWeak` transfers the trace-linked classical solution
  of (3.1)–(3.2) to the weak formulation with Sobolev representatives.
* `stokesDivergence_integral_eq_flux` identifies the volume integral of the weak
  divergence with the outward flux of the physical trace.
* `weakStokesFullDirichlet_meanZero_iff` identifies the pressure gauge on an
  enclosure with compatible flux.

## Deviations from the source

* **Equation (3.20)** (correction). The essential trace fibre is closed for a continuous
  trace. For nonzero trace data it is affine.
* **Equation (3.24)** (correction). The energy has a factor of one half so its first
  variation gives the viscous term of (3.22).
* **Classical-to-weak implication** (reading). A trace family supplies Green's identities on
  the bounded domain. The trace-linked formulation assumes $H^2$ velocity and $H^1$ pressure
  representatives. The separate closure-regular corollary constructs these representatives
  for $C^2$ velocity and $C^1$ pressure on the closure with unique derivatives there.

* **Equation (3.27)** (qualification). On bounded connected Lipschitz domains,
  `Chapter03.StokesLipschitzDivergence` gives the enclosed pressure gauge.
  `Chapter03.StokesMixedLipschitzDivergence` gives the mixed pressure gauge when
  the natural boundary contains a nonempty relatively open patch.
-/

namespace ElmanSilvesterWathen.Chapter03

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace Laplacian

variable {n : ℕ}
variable (Ω : Opens (EuclideanSpace ℝ (Fin n)))

/-- **Equations (3.17)–(3.19)** of [elman2014finite], in componentwise integral form.
The component gradient and pressure–divergence terms result from transferring the
derivatives. The boundary term uses the traction $\partial_n u-pn$. -/
theorem stokesGreenIdentities (B : BoundaryData Ω)
    {u v : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ i, ContDiffOnClosure ℝ 2 (u i) (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hv : ∀ i, ContDiffOnClosure ℝ 1 (v i) (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hvc : ∀ i, ContinuousOn (v i) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hp : ContDiffOnClosure ℝ 1 p (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hpc : ContinuousOn p (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {D : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hc : ∀ i, ContinuousOn (D i) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hD : ∀ i, Set.EqOn (D i) (fderiv ℝ (u i)) (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    (∑ i, ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), v i x * (-Δ (u i) x)) +
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), v i x * gradient p x i)) =
      (∑ i, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪gradient (u i) x, gradient (v i) x⟫_ℝ) -
        (∑ i, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          p x * fderiv ℝ (v i) x (EuclideanSpace.single i 1)) -
        ∑ i, ((∫ x, v i x * D i x (B.ν x) ∂B.σ) -
          ∫ x, p x * v i x * B.ν x i ∂B.σ) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu' := Chapter01.greenPoisson B (hu i) (hc i) (hD i) (hvc i) (hv i)
  have hp' := B.integral_fderiv_mul_add_eq hpc hp (hvc i) (hv i) i
  simp_rw [EuclideanSpace.gradient_apply, mul_comm (v i _)]
  simp_rw [mul_comm (v i _)] at hu'
  linarith only [hu', hp']

/-- The product $H^1(\Omega)^n$ with the square-sum Sobolev norm. -/
noncomputable abbrev StokesVelocity :=
  WithLp 2 (Fin n → SobolevEuclidean n 1 2 Ω)

/-- Square-integrable pressure on the physical domain. -/
noncomputable abbrev StokesPressure :=
  Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))

/-- The componentwise $L^2$ space for velocity traces and tractions. -/
abbrev StokesBoundaryValues (σ : Measure (EuclideanSpace ℝ (Fin n))) :=
  WithLp 2 (Fin n → Lp ℝ 2 σ)

/-- The constant-one pressure on a domain of finite volume. -/
noncomputable def stokesConstantPressure
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))] : StokesPressure Ω :=
  (memLp_const (1 : ℝ)).toLp (fun _ : FlowSpace n => 1)

/-- Pairing with the constant-one pressure integrates a square-integrable scalar. -/
theorem stokesConstantPressure_inner
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))] (p : StokesPressure Ω) :
    ⟪stokesConstantPressure Ω, p⟫_ℝ = ∫ x in (Ω : Set (FlowSpace n)), p x := by
  rw [L2.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [(memLp_const (μ := volume.restrict (Ω : Set (FlowSpace n))) (p := 2)
    (1 : ℝ)).coeFn_toLp] with x hx
  change stokesConstantPressure Ω x = 1 at hx
  rw [hx, one_mul]

/-- The mean-zero pressure subspace for enclosed flow. -/
noncomputable def stokesMeanZeroPressure
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] :
    Submodule ℝ (StokesPressure Ω) :=
  (innerSL ℝ (stokesConstantPressure Ω)).ker

/-- The cross term with the constant-one pressure vanishes on the zero-mean subspace. -/
theorem mem_stokesMeanZeroPressure_iff_inner
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))] (p : StokesPressure Ω) :
    p ∈ stokesMeanZeroPressure Ω ↔ ⟪stokesConstantPressure Ω, p⟫_ℝ = 0 :=
  Iff.rfl

/-- The pressure lies in the closed mean-zero subspace exactly when its volume integral is zero. -/
theorem mem_stokesMeanZeroPressure
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    (p : StokesPressure Ω) :
    p ∈ stokesMeanZeroPressure Ω ↔ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), p x = 0 :=
  (mem_stokesMeanZeroPressure_iff_inner Ω p).trans
    (stokesConstantPressure_inner Ω p ▸ Iff.rfl)

/-- **Equations (3.20)–(3.21)** of [elman2014finite]. The velocity trial space is the
fibre of the essential trace, and the test space is its kernel. -/
noncomputable def stokesWeakSpaces {σD : Measure (EuclideanSpace ℝ (Fin n))}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD) (w : StokesBoundaryValues σD) :
    Set (StokesVelocity Ω) × Submodule ℝ (StokesVelocity Ω) :=
  ({u | traceD u = w}, traceD.ker)

/-- The affine velocity space (3.20) is closed. -/
theorem isClosed_stokesWeakSpaces {σD : Measure (EuclideanSpace ℝ (Fin n))}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD) (w : StokesBoundaryValues σD) :
    IsClosed (stokesWeakSpaces Ω traceD w).1 :=
  isClosed_eq traceD.continuous continuous_const

/-- The viscous bilinear form in (3.22), the sum of component Dirichlet forms. -/
noncomputable def stokesVelocityForm :
    StokesVelocity Ω →L[ℝ] StokesVelocity Ω →L[ℝ] ℝ :=
  ∑ i : Fin n, (Elliptic.dirichletForm Ω).bilinearComp
    (PiLp.proj 2 (fun _ : Fin n => SobolevEuclidean n 1 2 Ω) i)
    (PiLp.proj 2 (fun _ : Fin n => SobolevEuclidean n 1 2 Ω) i)

/-- The velocity energy is the sum of the componentwise Dirichlet pairings. -/
theorem stokesVelocityForm_apply (u v : StokesVelocity Ω) :
    stokesVelocityForm Ω u v = ∑ i : Fin n, Elliptic.dirichletForm Ω (u i) (v i) := by
  simp [stokesVelocityForm]

/-- The Stokes velocity energy form is symmetric in its two velocity arguments. -/
theorem stokesVelocityForm_symmetric (u v : StokesVelocity Ω) :
    stokesVelocityForm Ω u v = stokesVelocityForm Ω v u := by
  simp only [stokesVelocityForm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa using Elliptic.dirichletForm_isHermitian Ω (u i) (v i)

/-- The Stokes velocity energy is nonnegative on every velocity. -/
theorem stokesVelocityForm_self_nonneg (u : StokesVelocity Ω) : 0 ≤ stokesVelocityForm Ω u u := by
  rw [stokesVelocityForm_apply]
  exact Finset.sum_nonneg fun i _ => Elliptic.dirichletForm_self_nonneg Ω (u i)

/-- On a bounded domain, the scalar Dirichlet Poincaré bound gives coercivity on a
velocity subspace whose components belong to $H^1_0$. -/
theorem stokesVelocityForm_coercive_of_zeroTraceComponents {d : ℕ}
    {G : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (V : Submodule ℝ (StokesVelocity G))
    (hV : ∀ v : V, ∀ i, (v : StokesVelocity G) i ∈ SobolevEuclideanZero (d + 1) 1 2 G) :
    ∃ c > 0, ∀ v : V, c * ‖v‖ ^ 2 ≤ stokesVelocityForm G v v := by
  obtain ⟨c, hc, hcoer⟩ := Elliptic.dirichletForm_restrict_isCoercive G hG
  refine ⟨c, hc, fun v => ?_⟩
  rw [stokesVelocityForm_apply, ← Submodule.norm_coe, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hcoer ⟨(v : StokesVelocity G) i, hV v i⟩

/-- The weak divergence used in (3.22) and (3.23), as a bounded linear map to $L^2$. -/
noncomputable def stokesDivergence : StokesVelocity Ω →L[ℝ] StokesPressure Ω :=
  ∑ i : Fin n,
    (SobolevMultiIndex.weakDerivL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      1 2 Ω volume (MultiIndexLE.single i)).comp
        (PiLp.proj 2 (fun _ : Fin n => SobolevEuclidean n 1 2 Ω) i)

/-- The pressure and divergence pairing in (3.22)–(3.23). -/
noncomputable def stokesPressureForm :
    StokesPressure Ω →L[ℝ] StokesVelocity Ω →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ _) (stokesDivergence Ω)

/-- The traction load in (3.22). -/
noncomputable def stokesWeakLoad {σN : Measure (EuclideanSpace ℝ (Fin n))}
    (traceN : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σN) (s : StokesBoundaryValues σN) :
    StokesVelocity Ω →L[ℝ] ℝ :=
  (innerSL ℝ s).comp traceN

/-- Zero boundary data induce the zero weak traction load. -/
@[simp] theorem stokesWeakLoad_zero {σN : Measure (EuclideanSpace ℝ (Fin n))}
    (traceN : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σN) :
    stokesWeakLoad Ω traceN 0 = 0 := by
  ext1 v
  change inner ℝ (0 : StokesBoundaryValues σN) (traceN v) = 0
  exact inner_zero_left _

/-- **Equations (3.22)–(3.23)** of [elman2014finite]. Use all pressures for natural
outflow, or the mean-zero subspace for enclosed flow. -/
def isWeakStokesSolution {σD σN : Measure (EuclideanSpace ℝ (Fin n))}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
    (traceN : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σN)
    (w : StokesBoundaryValues σD) (s : StokesBoundaryValues σN)
    (Q : Submodule ℝ (StokesPressure Ω)) (u : StokesVelocity Ω) (p : Q) : Prop :=
  u ∈ (stokesWeakSpaces Ω traceD w).1 ∧
    (∀ v : traceD.ker, stokesVelocityForm Ω u v - stokesPressureForm Ω p v =
      stokesWeakLoad Ω traceN s v) ∧
    ∀ q : Q, stokesPressureForm Ω q u = 0

/-- Inclusion of a componentwise $H^2$ velocity into the $H^1$ trial space. -/
noncomputable def stokesVelocityOfH2 (u : Fin n → SobolevEuclidean n 2 2 Ω) : StokesVelocity Ω :=
  WithLp.toLp 2 fun i =>
    SobolevMultiIndex.toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      2 Ω volume (by decide : (1 : ℕ) ≤ 2) (u i)

/-- The $H^2$ to $H^1$ inclusion preserves each component's volume representative. -/
@[simp] theorem stokesVelocityOfH2_fn (u : Fin n → SobolevEuclidean n 2 2 Ω) (i : Fin n) :
    SobolevMultiIndex.fn (stokesVelocityOfH2 Ω u i) = SobolevMultiIndex.fn (u i) := rfl

/-- The vector velocity trace on a boundary portion, obtained by tracing each component. -/
noncomputable def stokesBoundaryTrace {B : BoundaryData Ω} (T : B.TraceFamily)
    (Γ : Set (EuclideanSpace ℝ (Fin n))) :
    StokesVelocity Ω →L[ℝ] StokesBoundaryValues (B.σ.restrict Γ) :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin n => Lp ℝ 2 (B.σ.restrict Γ))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i =>
        (Chapter01.poissonBoundaryTrace T Γ).comp
          (PiLp.proj 2 (fun _ : Fin n => SobolevEuclidean n 1 2 Ω) i))

/-- Each component of the vector trace is the scalar trace on the same boundary portion. -/
@[simp] theorem stokesBoundaryTrace_apply {B : BoundaryData Ω} (T : B.TraceFamily)
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (v : StokesVelocity Ω) (i : Fin n) :
    stokesBoundaryTrace Ω T Γ v i = Chapter01.poissonBoundaryTrace T Γ (v i) := rfl

/-- The $L^2$ traction $\partial_\nu u-p\nu$ on the full boundary. -/
noncomputable def stokesTractionOfH2 {B : BoundaryData Ω} (T : B.TraceFamily)
    (u : Fin n → SobolevEuclidean n 2 2 Ω) (p : SobolevEuclidean n 1 2 Ω) :
    StokesBoundaryValues B.σ :=
  WithLp.toLp 2 fun i =>
    (T.memLp_normalTrace (u i)).toLp (T.normalTrace (u i)) -
      B.mulNormalL 2 i (T.traceL 2 ENNReal.ofNat_ne_top p)

/-- Each traction component is the normal velocity derivative minus the pressure trace
times the corresponding component of the outward normal. -/
theorem stokesTractionOfH2_ae_eq {B : BoundaryData Ω} (T : B.TraceFamily)
    (u : Fin n → SobolevEuclidean n 2 2 Ω) (p : SobolevEuclidean n 1 2 Ω) (i : Fin n) :
    (stokesTractionOfH2 Ω T u p i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[B.σ]
      fun x => T.normalTrace (u i) x - B.ν x i * T.traceL 2 ENNReal.ofNat_ne_top p x := by
  filter_upwards [Lp.coeFn_sub ((T.memLp_normalTrace (u i)).toLp (T.normalTrace (u i)))
    (B.mulNormalL 2 i (T.traceL 2 ENNReal.ofNat_ne_top p)),
    (T.memLp_normalTrace (u i)).coeFn_toLp,
    B.coeFn_mulNormalL 2 i (T.traceL 2 ENNReal.ofNat_ne_top p)] with x hx hnormal hpressure
  change (stokesTractionOfH2 Ω T u p i) x = _
  exact hx.trans (by rw [Pi.sub_apply, hnormal, hpressure])

/-- The weak divergence is the sum of the diagonal component derivatives. -/
theorem stokesDivergence_apply (v : StokesVelocity Ω) :
    stokesDivergence Ω v = ∑ i, SobolevMultiIndex.weakDeriv (v i) (MultiIndexLE.single i) := by
  simp [stokesDivergence, SobolevMultiIndex.weakDerivL_apply]

private theorem stokesPressureForm_apply (p : SobolevEuclidean n 1 2 Ω)
    (v : StokesVelocity Ω) :
    stokesPressureForm Ω (SobolevMultiIndex.weakDeriv p 0) v =
      ∑ i, ⟪SobolevMultiIndex.weakDeriv p 0,
        SobolevMultiIndex.weakDeriv (v i) (MultiIndexLE.single i)⟫_ℝ := by
  change ⟪SobolevMultiIndex.weakDeriv p 0, stokesDivergence Ω v⟫_ℝ = _
  rw [stokesDivergence_apply, inner_sum]

private theorem stokesPressureGreen {B : BoundaryData Ω} (T : B.TraceFamily)
    (p v : SobolevEuclidean n 1 2 Ω) (i : Fin n) :
    Elliptic.load Ω (SobolevMultiIndex.weakDeriv p (MultiIndexLE.single i)) v +
      ⟪SobolevMultiIndex.weakDeriv p 0, SobolevMultiIndex.weakDeriv v (MultiIndexLE.single i)⟫_ℝ =
    ⟪B.mulNormalL 2 i (T.traceL 2 ENNReal.ofNat_ne_top p),
      T.traceL 2 ENNReal.ofNat_ne_top v⟫_ℝ := by
  rw [Elliptic.load_apply, L2.inner_eq_integral_mul, L2.inner_eq_integral_mul]
  refine (T.green 2 2 ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top p v i).trans
    (integral_congr_ae ?_)
  filter_upwards [B.coeFn_mulNormalL 2 i (T.traceL 2 ENNReal.ofNat_ne_top p)] with x hx
  rw [hx]
  ring

/-- The full vector trace vanishes precisely when all the full scalar traces vanish. -/
theorem stokesFullTrace_eq_zero_iff {B : BoundaryData Ω} (T : B.TraceFamily)
    (v : StokesVelocity Ω) :
    stokesBoundaryTrace Ω T Set.univ v = 0 ↔
      ∀ i, T.traceL 2 ENNReal.ofNat_ne_top (v i) = 0 := by
  constructor
  · intro h i
    have hi : Chapter01.poissonBoundaryTrace T Set.univ (v i) = 0 :=
      congrArg (fun z : StokesBoundaryValues (B.σ.restrict Set.univ) => z i) h
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    simpa only [Measure.restrict_univ] using
      (Chapter01.poissonBoundaryTrace_ae_eq T Set.univ (v i)).symm.trans
        (Lp.eq_zero_iff_ae_eq_zero.mp hi)
  · intro h
    apply WithLp.ofLp_injective 2
    funext i
    change Chapter01.poissonBoundaryTrace T Set.univ (v i) = 0
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    refine (Chapter01.poissonBoundaryTrace_ae_eq T Set.univ (v i)).trans ?_
    simpa only [Measure.restrict_univ] using Lp.eq_zero_iff_ae_eq_zero.mp (h i)

/-- Gauss–Green for the weak divergence of an $H^1$ velocity. The flux is computed
on the physical surface from the component traces and the outward normal. -/
theorem stokesDivergence_integral_eq_flux {B : BoundaryData Ω} (T : B.TraceFamily)
    (v : StokesVelocity Ω) :
    (∫ x in (Ω : Set (FlowSpace n)), stokesDivergence Ω v x) =
      ∑ i : Fin n, ∫ x, B.ν x i * T.traceL 2 ENNReal.ofNat_ne_top (v i) x ∂B.σ := by
  let := B.isFiniteMeasure_volume_restrict
  have h1 : ContDiffOn ℝ 1 (fun _ : FlowSpace n => (1 : ℝ)) (closure (Ω : Set (FlowSpace n))) :=
    contDiffOn_const
  obtain ⟨P, hP⟩ := ((h1.contDiffOnClosure Ω.isOpen).memSobolevMultiIndex_of_isBounded
    Ω B.isBounded 2).exists_sobolevMultiIndex
  have hp₀ : SobolevMultiIndex.weakDeriv P 0 = stokesConstantPressure Ω :=
    Lp.ext (hP.trans (memLp_const (1 : ℝ)).coeFn_toLp.symm)
  rw [← stokesConstantPressure_inner Ω, ← hp₀]
  change stokesPressureForm Ω (SobolevMultiIndex.weakDeriv P 0) v = _
  rw [stokesPressureForm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpᵢ : SobolevMultiIndex.weakDeriv P (MultiIndexLE.single i) = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    change _ =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] fun _ => (0 : ℝ)
    simpa only [fderiv_const_apply, zero_apply] using
      Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω contDiffOn_const hP i
  have ht := T.traceL_ae_eq 2 ENNReal.ofNat_ne_top P _ hP continuousOn_const
  have hg := stokesPressureGreen Ω T P (v i) i
  rw [hpᵢ, Elliptic.load_apply_inner, inner_zero_left, zero_add,
    L2.inner_eq_integral_mul, L2.inner_eq_integral_mul] at hg
  rw [L2.inner_eq_integral_mul]
  refine hg.trans (integral_congr_ae ?_)
  filter_upwards [B.coeFn_mulNormalL 2 i (T.traceL 2 ENNReal.ofNat_ne_top P), ht] with x hx hxt
  rw [hx, hxt, mul_one]

/-- The integral of a weak divergence vanishes for homogeneous full Dirichlet data. -/
theorem stokesDivergence_integral_eq_zero_of_fullTrace {B : BoundaryData Ω} (T : B.TraceFamily)
    {v : StokesVelocity Ω} (hv : stokesBoundaryTrace Ω T Set.univ v = 0) :
    (∫ x in (Ω : Set (FlowSpace n)), stokesDivergence Ω v x) = 0 := by
  rw [stokesDivergence_integral_eq_flux Ω T]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := (stokesFullTrace_eq_zero_iff Ω T v).mp hv i
  rw [hi]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 2 B.σ] with x hx
  change B.ν x i * ((0 : Lp ℝ 2 B.σ) : FlowSpace n → ℝ) x = 0
  rw [hx, Pi.zero_apply, mul_zero]

/-- For a velocity of zero net flux, the mean-zero tests in (3.23) are equivalent to
testing against its entire $L^2$ pressure space. -/
theorem stokesMeanZero_divergenceTesting_iff
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))] {u : StokesVelocity Ω}
    (hflux : (∫ x in (Ω : Set (FlowSpace n)), stokesDivergence Ω u x) = 0) :
    (∀ q : stokesMeanZeroPressure Ω, stokesPressureForm Ω q u = 0) ↔
      ∀ q : StokesPressure Ω, stokesPressureForm Ω q u = 0 := by
  refine ⟨fun h q => ?_, fun h q => h q⟩
  have hself : ⟪stokesDivergence Ω u, stokesDivergence Ω u⟫_ℝ = 0 :=
    h ⟨stokesDivergence Ω u, (mem_stokesMeanZeroPressure Ω _).mpr hflux⟩
  change ⟪q, stokesDivergence Ω u⟫_ℝ = 0
  rw [inner_self_eq_zero.mp hself, inner_zero_right]

/-- The equivalence of pressure test spaces for every full-zero-trace velocity on a
bounded domain equipped with its trace family. -/
theorem stokesFullDirichlet_divergenceTesting_iff
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))] {B : BoundaryData Ω}
    (T : B.TraceFamily) {u : StokesVelocity Ω}
    (hu : stokesBoundaryTrace Ω T Set.univ u = 0) :
    (∀ q : stokesMeanZeroPressure Ω, stokesPressureForm Ω q u = 0) ↔
      ∀ q : StokesPressure Ω, stokesPressureForm Ω q u = 0 :=
  stokesMeanZero_divergenceTesting_iff Ω (stokesDivergence_integral_eq_zero_of_fullTrace Ω T hu)

/-- On a bounded $C^1$ domain the kernel of the physical full vector trace is
exactly the space of velocities with all components in $H^1_0(\Omega)$. -/
theorem stokesC1FullTrace_eq_zero_iff {d : ℕ} {G : Opens (FlowSpace (d + 1))}
    (hG : IsContDiffDomain 1 (G : Set (FlowSpace (d + 1))))
    (hb : Bornology.IsBounded (G : Set (FlowSpace (d + 1)))) (v : StokesVelocity G) :
    stokesBoundaryTrace G (hG.traceFamily hb) Set.univ v = 0 ↔
      ∀ i, v i ∈ SobolevEuclideanZero (d + 1) 1 2 G :=
  (stokesFullTrace_eq_zero_iff G (hG.traceFamily hb) v).trans
    (forall_congr' fun i => hG.traceL_eq_zero_iff_mem_zero hb 2 ENNReal.ofNat_ne_top (v i))

/-- The viscous energy is coercive in the full $H^1$ norm on the homogeneous
Dirichlet velocity test space of a bounded $C^1$ domain. -/
theorem stokesC1FullTrace_coercive {d : ℕ} {G : Opens (FlowSpace (d + 1))}
    (hG : IsContDiffDomain 1 (G : Set (FlowSpace (d + 1))))
    (hb : Bornology.IsBounded (G : Set (FlowSpace (d + 1)))) :
    ∃ c > 0, ∀ v : (stokesBoundaryTrace G (hG.traceFamily hb) Set.univ).ker,
      c * ‖v‖ ^ 2 ≤ stokesVelocityForm G v v :=
  stokesVelocityForm_coercive_of_zeroTraceComponents hb _
    (fun v => (stokesC1FullTrace_eq_zero_iff hG hb v).mp v.property)

/-- For a convex triangulated plane domain the pressure tests are equivalent for a
full-zero-trace velocity. The trace uses arclength and outward normals on the
boundary edges, as on a rectangular enclosure. -/
theorem stokesPolygonFullDirichlet_divergenceTesting_iff
    {G : Opens (FlowSpace 2)} (𝒯 : Triangulation G)
    (hc : Convex ℝ (G : Set (FlowSpace 2))) (hne : (G : Set (FlowSpace 2)).Nonempty)
    [IsFiniteMeasure (volume.restrict (G : Set (FlowSpace 2)))]
    {u : StokesVelocity G}
    (hu : stokesBoundaryTrace G (𝒯.traceFamily_of_convex hc hne) Set.univ u = 0) :
    (∀ q : stokesMeanZeroPressure G, stokesPressureForm G q u = 0) ↔
      ∀ q : StokesPressure G, stokesPressureForm G q u = 0 :=
  stokesFullDirichlet_divergenceTesting_iff G (𝒯.traceFamily_of_convex hc hne) hu

/-- Subtract the volume mean of the pressure. In the zero-volume case the pressure
space is trivial and real division by zero makes the formula valid there as well. -/
noncomputable def stokesPressureMeanZeroProjection
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))] (p : StokesPressure Ω) :
    StokesPressure Ω :=
  let c := stokesConstantPressure Ω
  p - (⟪c, p⟫_ℝ / ⟪c, c⟫_ℝ) • c

/-- The pressure obtained by subtracting its volume mean is in the mean-zero subspace. -/
theorem stokesPressureMeanZeroProjection_mem
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))] (p : StokesPressure Ω) :
    stokesPressureMeanZeroProjection Ω p ∈ stokesMeanZeroPressure Ω := by
  let c := stokesConstantPressure Ω
  change ⟪c, p - (⟪c, p⟫_ℝ / ⟪c, c⟫_ℝ) • c⟫_ℝ = 0
  rw [inner_sub_right, real_inner_smul_right]
  by_cases h : ⟪c, c⟫_ℝ = 0
  · have hc : c = 0 := inner_self_eq_zero.mp h
    simp [hc]
  · rw [div_mul_cancel₀ _ h, sub_self]

/-- The coefficient of the constant removed by the gauge is the volume average. -/
theorem stokesPressureMeanZeroProjection_eq_sub_average
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))] (p : StokesPressure Ω) :
    stokesPressureMeanZeroProjection Ω p =
      p - ((∫ x in (Ω : Set (FlowSpace n)), p x) /
        (volume (Ω : Set (FlowSpace n))).toReal) • stokesConstantPressure Ω := by
  dsimp only [stokesPressureMeanZeroProjection]
  rw [stokesConstantPressure_inner Ω p, stokesConstantPressure_inner]
  have hc : (∫ x in (Ω : Set (FlowSpace n)), stokesConstantPressure Ω x) =
      ∫ _ in (Ω : Set (FlowSpace n)), (1 : ℝ) :=
    integral_congr_ae (memLp_const (1 : ℝ)).coeFn_toLp
  simp [hc, Measure.real]

/-- The norm of the zero-mean representative attains the infimum of the norms of
all representatives of the pressure modulo constants. This is the quotient norm in (3.28). -/
theorem stokesPressureMeanZeroProjection_isLeast
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))] (p : StokesPressure Ω) :
    IsLeast (Set.range fun t : ℝ => ‖p - t • stokesConstantPressure Ω‖)
      ‖stokesPressureMeanZeroProjection Ω p‖ := by
  let c := stokesConstantPressure Ω
  let a := ⟪c, p⟫_ℝ / ⟪c, c⟫_ℝ
  refine ⟨⟨a, rfl⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  let r := stokesPressureMeanZeroProjection Ω p
  have hsplit : p - t • c = r + (a - t) • c := by
    change p - t • c = (p - a • c) + (a - t) • c
    rw [sub_smul]
    abel
  have horth : ⟪r, (a - t) • c⟫_ℝ = 0 := by
    have hr : ⟪c, r⟫_ℝ = 0 := stokesPressureMeanZeroProjection_mem Ω p
    rw [real_inner_comm, real_inner_smul_left, hr, mul_zero]
  change ‖r‖ ≤ ‖p - t • c‖
  rw [hsplit]
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero r ((a - t) • c) horth
  nlinarith [norm_nonneg r, norm_nonneg (r + (a - t) • c), sq_nonneg ‖(a - t) • c‖]

/-- The difference of pressure fields with the same mean-zero representative is constant. -/
theorem stokesPressureMeanZeroProjection_eq_iff
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))] (p q : StokesPressure Ω) :
    stokesPressureMeanZeroProjection Ω p = stokesPressureMeanZeroProjection Ω q ↔
      ∃ t : ℝ, p - q = t • stokesConstantPressure Ω := by
  let c := stokesConstantPressure Ω
  let a (r : StokesPressure Ω) := ⟪c, r⟫_ℝ / ⟪c, c⟫_ℝ
  change p - a p • c = q - a q • c ↔ _
  constructor
  · intro h
    refine ⟨a p - a q, ?_⟩
    rw [sub_smul]
    linear_combination (norm := abel) h
  · rintro ⟨t, ht⟩
    have hp : p = q + t • c := sub_eq_iff_eq_add'.mp ht
    by_cases hc : ⟪c, c⟫_ℝ = 0
    · have hzero : c = 0 := inner_self_eq_zero.mp hc
      simpa [hzero] using hp
    have ha : a p = a q + t := by
      rw [show a p = ⟪c, p⟫_ℝ / ⟪c, c⟫_ℝ from rfl, hp, inner_add_right,
        real_inner_smul_right, add_div, mul_div_cancel_right₀ _ hc]
    rw [ha, hp, add_smul]
    abel

/-- Subtracting the mean preserves the pressure term against a zero-flux test. -/
theorem stokesPressureForm_meanZeroProjection_eq
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))] (p : StokesPressure Ω)
    {v : StokesVelocity Ω} (hflux : (∫ x in (Ω : Set (FlowSpace n)), stokesDivergence Ω v x) = 0) :
    stokesPressureForm Ω (stokesPressureMeanZeroProjection Ω p) v = stokesPressureForm Ω p v := by
  have hc : stokesPressureForm Ω (stokesConstantPressure Ω) v = 0 :=
    (stokesConstantPressure_inner Ω (stokesDivergence Ω v)).trans hflux
  simp only [stokesPressureMeanZeroProjection, map_sub, map_smul, sub_apply, smul_apply, hc,
    smul_zero, sub_zero]

/-- In a full Dirichlet problem with compatible prescribed flux, solving with all
pressures is equivalent to solving with the mean-zero representative. This includes
the case of a moving wall with zero normal velocity. -/
theorem weakStokesFullDirichlet_meanZero_iff
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))] {B : BoundaryData Ω}
    (T : B.TraceFamily) (w : StokesBoundaryValues (B.σ.restrict Set.univ))
    (u : StokesVelocity Ω) (p : StokesPressure Ω)
    (hflux : (∫ x in (Ω : Set (FlowSpace n)), stokesDivergence Ω u x) = 0) :
    isWeakStokesSolution Ω (stokesBoundaryTrace Ω T Set.univ)
      (stokesBoundaryTrace Ω T ∅) w 0 ⊤ u ⟨p, Submodule.mem_top⟩ ↔
    isWeakStokesSolution Ω (stokesBoundaryTrace Ω T Set.univ)
      (stokesBoundaryTrace Ω T ∅) w 0 (stokesMeanZeroPressure Ω) u
      ⟨stokesPressureMeanZeroProjection Ω p, stokesPressureMeanZeroProjection_mem Ω p⟩ := by
  have hg (v : (stokesBoundaryTrace Ω T Set.univ).ker) :
      stokesPressureForm Ω (stokesPressureMeanZeroProjection Ω p) v = stokesPressureForm Ω p v :=
    stokesPressureForm_meanZeroProjection_eq Ω p
      (stokesDivergence_integral_eq_zero_of_fullTrace Ω T v.property)
  constructor
  · rintro ⟨hw, hm, hd⟩
    refine ⟨hw, fun v => ?_, fun q => hd ⟨q, Submodule.mem_top⟩⟩
    simpa only [Subtype.coe_mk, hg] using hm v
  · rintro ⟨hw, hm, hd⟩
    refine ⟨hw, fun v => ?_, fun q => (stokesMeanZero_divergenceTesting_iff Ω hflux).mp hd q⟩
    simpa only [Subtype.coe_mk, hg] using hm v

private theorem stokesViscousPressureGreen {B : BoundaryData Ω} (T : B.TraceFamily)
    (u : Fin n → SobolevEuclidean n 2 2 Ω) (p v : SobolevEuclidean n 1 2 Ω) (i : Fin n)
    (hm : SobolevMultiIndex.weakDeriv p (MultiIndexLE.single i) = sobolevLaplacianL Ω (u i)) :
    Elliptic.dirichletForm Ω (stokesVelocityOfH2 Ω u i) v -
      ⟪SobolevMultiIndex.weakDeriv p 0, SobolevMultiIndex.weakDeriv v (MultiIndexLE.single i)⟫_ℝ =
    ⟪stokesTractionOfH2 Ω T u p i, T.traceL 2 ENNReal.ofNat_ne_top v⟫_ℝ := by
  have hu := Chapter01.greenPoisson_h2 T (u i) v
  rw [Chapter01.poissonWeakLoad_apply, ← hm,
    show -SobolevMultiIndex.weakDeriv p (MultiIndexLE.single i) =
      (-1 : ℝ) • SobolevMultiIndex.weakDeriv p (MultiIndexLE.single i) by simp,
    Elliptic.load_smul] at hu
  change Elliptic.dirichletForm Ω (stokesVelocityOfH2 Ω u i) v = _ at hu
  change _ = ⟪(T.memLp_normalTrace (u i)).toLp (T.normalTrace (u i)) -
    B.mulNormalL 2 i (T.traceL 2 ENNReal.ofNat_ne_top p), T.traceL 2 ENNReal.ofNat_ne_top v⟫_ℝ
  rw [inner_sub_left]
  linarith only [hu, stokesPressureGreen Ω T p v i]

private theorem stokesRestrictBoundaryPairing {B : BoundaryData Ω} (T : B.TraceFamily)
    {ΓD : Set (EuclideanSpace ℝ (Fin n))} (hΓD : MeasurableSet ΓD)
    {r : Lp ℝ 2 B.σ} {s : Lp ℝ 2 (B.σ.restrict ΓDᶜ)}
    (hs : (r : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[B.σ.restrict ΓDᶜ] s)
    (v : SobolevEuclidean n 1 2 Ω) (hv : Chapter01.poissonBoundaryTrace T ΓD v = 0) :
    ⟪r, T.traceL 2 ENNReal.ofNat_ne_top v⟫_ℝ = ⟪s, Chapter01.poissonBoundaryTrace T ΓDᶜ v⟫_ℝ := by
  exact Chapter01.poissonBoundaryPairing_eq_neumann T hΓD hs ⟨v, hv⟩

/-- The physical traction with kinematic viscosity: the normal velocity
derivative is scaled by viscosity and the pressure term is unscaled. -/
noncomputable def stokesViscousTractionOfH2 {B : BoundaryData Ω} (T : B.TraceFamily)
    (ν : ℝ) (u : Fin n → SobolevEuclidean n 2 2 Ω) (p : SobolevEuclidean n 1 2 Ω) :
    StokesBoundaryValues B.σ :=
  WithLp.toLp 2 fun i =>
    ν • (T.memLp_normalTrace (u i)).toLp (T.normalTrace (u i)) -
      B.mulNormalL 2 i (T.traceL 2 ENNReal.ofNat_ne_top p)

/-- Each component is represented by the corresponding physical normal traction. -/
theorem stokesViscousTractionOfH2_ae_eq {B : BoundaryData Ω} (T : B.TraceFamily)
    (ν : ℝ) (u : Fin n → SobolevEuclidean n 2 2 Ω) (p : SobolevEuclidean n 1 2 Ω) (i : Fin n) :
    (stokesViscousTractionOfH2 Ω T ν u p i : FlowSpace n → ℝ) =ᵐ[B.σ]
      fun x => ν * T.normalTrace (u i) x - B.ν x i * T.traceL 2 ENNReal.ofNat_ne_top p x := by
  let q := (T.memLp_normalTrace (u i)).toLp (T.normalTrace (u i))
  let r := B.mulNormalL 2 i (T.traceL 2 ENNReal.ofNat_ne_top p)
  change (↑(ν • q - r) : FlowSpace n → ℝ) =ᵐ[B.σ] _
  filter_upwards [Lp.coeFn_sub (ν • q) r, Lp.coeFn_smul ν q,
    (T.memLp_normalTrace (u i)).coeFn_toLp,
    B.coeFn_mulNormalL 2 i (T.traceL 2 ENNReal.ofNat_ne_top p)] with x hx hν hq hr
  rw [hx, Pi.sub_apply, hν, Pi.smul_apply, smul_eq_mul, hq, hr]

set_option maxHeartbeats 1100000 in
-- The componentwise Green identities use both Sobolev orders and the vector trace.
/-- Summing the two Green identities yields the viscosity-weighted momentum
pairing on homogeneous Dirichlet tests, with natural traction retained.
The volume loads are the weak Laplacians and pressure derivatives. -/
theorem stokesViscousMomentumGreen {B : BoundaryData Ω} (T : B.TraceFamily)
    {ΓD : Set (FlowSpace n)} (hΓD : MeasurableSet ΓD)
    (ν : ℝ) (u : Fin n → SobolevEuclidean n 2 2 Ω) (p : SobolevEuclidean n 1 2 Ω)
    {s : StokesBoundaryValues (B.σ.restrict ΓDᶜ)}
    (hs : ∀ i, (stokesViscousTractionOfH2 Ω T ν u p i : FlowSpace n → ℝ)
      =ᵐ[B.σ.restrict ΓDᶜ] s i)
    (v : (stokesBoundaryTrace Ω T ΓD).ker) :
    ν * stokesVelocityForm Ω (stokesVelocityOfH2 Ω u) v -
      stokesPressureForm Ω (SobolevMultiIndex.weakDeriv p 0) v =
    (∑ i, Elliptic.load Ω
      (ν • (-sobolevLaplacianL Ω (u i)) + SobolevMultiIndex.weakDeriv p (MultiIndexLE.single i))
      ((v : StokesVelocity Ω) i)) + stokesWeakLoad Ω (stokesBoundaryTrace Ω T ΓDᶜ) s v := by
  let V : StokesVelocity Ω := v
  have htrace : stokesBoundaryTrace Ω T ΓD V = 0 := v.property
  change ν * stokesVelocityForm Ω (stokesVelocityOfH2 Ω u) V -
      stokesPressureForm Ω (SobolevMultiIndex.weakDeriv p 0) V =
    _ + ⟪s, stokesBoundaryTrace Ω T ΓDᶜ V⟫_ℝ
  rw [stokesVelocityForm_apply, stokesPressureForm_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, PiLp.inner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let vi := V i
  have hi : Chapter01.poissonBoundaryTrace T ΓD vi = 0 :=
    congrArg (fun z : StokesBoundaryValues (B.σ.restrict ΓD) => z i) htrace
  have hvisc := Chapter01.greenPoisson_h2 T (u i) vi
  rw [Chapter01.poissonWeakLoad_apply] at hvisc
  change Elliptic.dirichletForm Ω (stokesVelocityOfH2 Ω u i) vi = _ at hvisc
  have hp := stokesPressureGreen Ω T p vi i
  have hn := stokesRestrictBoundaryPairing Ω T hΓD (hs i) vi hi
  change ⟪(ν • (T.memLp_normalTrace (u i)).toLp (T.normalTrace (u i)) -
    B.mulNormalL 2 i (T.traceL 2 ENNReal.ofNat_ne_top p)), T.traceL 2 ENNReal.ofNat_ne_top vi⟫_ℝ =
    _ at hn
  rw [inner_sub_left, real_inner_smul_left] at hn
  rw [stokesBoundaryTrace_apply, Elliptic.load_add, Elliptic.load_smul]
  have hweighted := congrArg (ν * ·) hvisc
  linarith only [hweighted, hp, hn]

/-- An $H^2$ velocity and $H^1$ pressure satisfying the homogeneous Stokes momentum
and divergence equations in $L^2$, with the prescribed mixed traces, satisfy
(3.22)–(3.23). Green's identities apply componentwise to all $H^1$ tests. -/
theorem stokesStrongImpliesWeak {B : BoundaryData Ω} (T : B.TraceFamily)
    {ΓD : Set (EuclideanSpace ℝ (Fin n))} (hΓD : MeasurableSet ΓD)
    (u : Fin n → SobolevEuclidean n 2 2 Ω) (p : SobolevEuclidean n 1 2 Ω)
    {Q : Submodule ℝ (StokesPressure Ω)} (hp : SobolevMultiIndex.weakDeriv p 0 ∈ Q)
    {w : StokesBoundaryValues (B.σ.restrict ΓD)} {s : StokesBoundaryValues (B.σ.restrict ΓDᶜ)}
    (hm : ∀ i, SobolevMultiIndex.weakDeriv p (MultiIndexLE.single i) = sobolevLaplacianL Ω (u i))
    (hdiv : stokesDivergence Ω (stokesVelocityOfH2 Ω u) = 0)
    (hw : stokesBoundaryTrace Ω T ΓD (stokesVelocityOfH2 Ω u) = w)
    (hs : ∀ i, (stokesTractionOfH2 Ω T u p i : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[B.σ.restrict ΓDᶜ] s i) :
    isWeakStokesSolution Ω (stokesBoundaryTrace Ω T ΓD) (stokesBoundaryTrace Ω T ΓDᶜ)
      w s Q (stokesVelocityOfH2 Ω u) ⟨SobolevMultiIndex.weakDeriv p 0, hp⟩ := by
  refine ⟨hw, ?_, ?_⟩
  · intro v
    let v₀ : StokesVelocity Ω := v
    change stokesVelocityForm Ω (stokesVelocityOfH2 Ω u) v₀ -
      stokesPressureForm Ω (SobolevMultiIndex.weakDeriv p 0) v₀ =
        ⟪s, stokesBoundaryTrace Ω T ΓDᶜ v₀⟫_ℝ
    rw [stokesVelocityForm_apply, stokesPressureForm_apply, ← Finset.sum_sub_distrib,
      PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hv : stokesBoundaryTrace Ω T ΓD v₀ = 0 := v.property
    have hi : Chapter01.poissonBoundaryTrace T ΓD (v₀ i) = 0 :=
      congrArg (fun z : StokesBoundaryValues (B.σ.restrict ΓD) => z i) hv
    rw [stokesBoundaryTrace_apply]
    exact (stokesViscousPressureGreen Ω T u p (v₀ i) i (hm i)).trans
      (stokesRestrictBoundaryPairing Ω T hΓD (hs i) _ hi)
  · intro q
    change ⟪(q : StokesPressure Ω), stokesDivergence Ω (stokesVelocityOfH2 Ω u)⟫_ℝ = 0
    rw [hdiv, inner_zero_right]

local notation "∂ₕ[" Ω "]" =>
  SobolevMultiIndex.partialDerivL ℝ (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin _) ℝ))
    2 Ω volume

private theorem stokesH2NormalTrace_ae_eq {B : BoundaryData Ω} (T : B.TraceFamily)
    {a : FlowSpace n → ℝ} (ha : ContDiffOn ℝ 2 a (closure (Ω : Set (FlowSpace n))))
    (hΩ : UniqueDiffOn ℝ (closure (Ω : Set (FlowSpace n)))) {A : SobolevEuclidean n 2 2 Ω}
    (hA : SobolevMultiIndex.fn A =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] a) :
    T.normalTrace A =ᵐ[B.σ]
      fun x => fderivWithin ℝ a (closure (Ω : Set (FlowSpace n))) x (B.ν x) := by
  refine Chapter01.poissonNormalTrace_ae_eq T ((ha.mono subset_closure).of_le (by norm_num))
    hA (ha.continuousOn_fderivWithin hΩ (by norm_num)) ?_
  intro x hx
  exact fderivWithin_of_mem_nhds (Filter.mem_of_superset (Ω.isOpen.mem_nhds hx) subset_closure)

private theorem stokesClassicalMomentum {u : FlowSpace n → FlowSpace n} {p : FlowSpace n → ℝ}
    (hu : ContDiffOn ℝ 2 u (Ω : Set (FlowSpace n)))
    (hp : ContDiffOn ℝ 1 p (Ω : Set (FlowSpace n)))
    (h : StokesEquations (Ω : Set (FlowSpace n)) u p 0)
    {U : Fin n → SobolevEuclidean n 2 2 Ω} {P : SobolevEuclidean n 1 2 Ω}
    (hU : ∀ i, SobolevMultiIndex.fn (U i) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
      fun x => u x i)
    (hP : SobolevMultiIndex.fn P =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] p) (i : Fin n) :
    SobolevMultiIndex.weakDeriv P (MultiIndexLE.single i) = sobolevLaplacianL Ω (U i) := by
  let proj : FlowSpace n →L[ℝ] ℝ := EuclideanSpace.proj i
  have huᵢ : ContDiffOn ℝ 2 (fun x => u x i) (Ω : Set (FlowSpace n)) :=
    proj.contDiff.comp_contDiffOn hu
  apply Lp.ext
  filter_upwards [Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω hp hP i,
    Chapter01.poissonLaplacian_ae_eq huᵢ (hU i), ae_restrict_mem Ω.isOpen.measurableSet]
    with x hx₁ hx₂ hx
  rw [hx₁, hx₂, ← EuclideanSpace.gradient_apply]
  change gradient p x i = Δ (proj ∘ u) x
  rw [(hu.contDiffAt (Ω.isOpen.mem_nhds hx)).laplacian_CLM_comp_left (l := proj)]
  have hxi := congrArg (fun z : FlowSpace n => z i) (h x hx).1
  change -(Δ u x) i + gradient p x i = 0 at hxi
  change gradient p x i = (Δ u x) i
  linarith only [hxi]

/-- A classical divergence-free representative has zero weak divergence. -/
theorem stokesClassicalDivergence {u : FlowSpace n → FlowSpace n}
    (hu : ContDiffOn ℝ 1 u (Ω : Set (FlowSpace n)))
    (hd : ∀ x ∈ (Ω : Set (FlowSpace n)), EuclideanSpace.div u x = 0)
    {U : StokesVelocity Ω}
    (hU : ∀ i, SobolevMultiIndex.fn (U i) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
      fun x => u x i) :
    stokesDivergence Ω U = 0 := by
  have hderiv (i : Fin n) :=
    Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hu) (hU i) i
  rw [stokesDivergence_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i =>
    SobolevMultiIndex.weakDeriv (U i) (MultiIndexLE.single i), ae_all_iff.2 hderiv,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (FlowSpace n))),
    ae_restrict_mem Ω.isOpen.measurableSet] with x hsum hdx hx₀ hx
  rw [hsum, Finset.sum_apply, hx₀]
  change _ = 0
  rw [← hd x hx, EuclideanSpace.div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hdx i]
  let proj : FlowSpace n →L[ℝ] ℝ := EuclideanSpace.proj i
  change fderiv ℝ (proj ∘ u) x (EuclideanSpace.single i 1) = _
  have hu' := (hu.differentiableOn (by decide)).differentiableAt (Ω.isOpen.mem_nhds hx)
  rw [(proj.hasFDerivAt.comp x hu'.hasFDerivAt).fderiv]
  rfl

/-- A classical solution of (3.1)–(3.2) with velocity $C^2$ and pressure $C^1$ on the
closure yields its weak representatives for (3.22)–(3.23). The closure admits unique
derivatives, and the boundary data are matched almost everywhere on each boundary part. -/
theorem stokesClassicalImpliesWeak {B : BoundaryData Ω} (T : B.TraceFamily)
    {ΓD : Set (FlowSpace n)} (hΓD : MeasurableSet ΓD)
    {u : FlowSpace n → FlowSpace n} {p : FlowSpace n → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure (Ω : Set (FlowSpace n))))
    (hp : ContDiffOn ℝ 1 p (closure (Ω : Set (FlowSpace n))))
    (hΩ : UniqueDiffOn ℝ (closure (Ω : Set (FlowSpace n))))
    (h : StokesEquations (Ω : Set (FlowSpace n)) u p 0)
    {w : StokesBoundaryValues (B.σ.restrict ΓD)} {s : StokesBoundaryValues (B.σ.restrict ΓDᶜ)}
    (hw : ∀ i, (w i : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓD] fun x => u x i)
    (hs : ∀ i, (s i : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓDᶜ] fun x =>
      fderivWithin ℝ u (closure (Ω : Set (FlowSpace n))) x (B.ν x) i -
        B.ν x i * p x) :
    ∃ (U : StokesVelocity Ω) (P : StokesPressure Ω),
      (∀ i, SobolevMultiIndex.fn (U i) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
        fun x => u x i) ∧
      (P : FlowSpace n → ℝ) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] p ∧
      isWeakStokesSolution Ω (stokesBoundaryTrace Ω T ΓD) (stokesBoundaryTrace Ω T ΓDᶜ)
        w s ⊤ U ⟨P, Submodule.mem_top⟩ := by
  have huᵢ (i : Fin n) : ContDiffOn ℝ 2 (fun x => u x i) (closure (Ω : Set (FlowSpace n))) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hu
  have hU (i : Fin n) : ∃ Ui : SobolevEuclidean n 2 2 Ω,
      SobolevMultiIndex.fn Ui =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] fun x => u x i :=
    ((huᵢ i).contDiffOnClosure Ω.isOpen |>.memSobolevMultiIndex_of_isBounded_of_le Ω B.isBounded 2
      (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 2)).exists_sobolevMultiIndex
  choose U hU using hU
  obtain ⟨P, hP⟩ := ((hp.contDiffOnClosure Ω.isOpen).memSobolevMultiIndex_of_isBounded
    Ω B.isBounded 2).exists_sobolevMultiIndex
  let U₁ := stokesVelocityOfH2 Ω U
  have hU₁ (i : Fin n) : SobolevMultiIndex.fn (U₁ i) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
      fun x => u x i := hU i
  refine ⟨U₁, SobolevMultiIndex.weakDeriv P 0, hU₁, hP,
    stokesStrongImpliesWeak Ω T hΓD U P Submodule.mem_top
      (stokesClassicalMomentum Ω (hu.mono subset_closure) (hp.mono subset_closure) h hU hP)
      (stokesClassicalDivergence Ω ((hu.mono subset_closure).of_le (by norm_num))
        (fun x hx => (h x hx).2) hU₁)
      ?_ ?_⟩
  · apply WithLp.ofLp_injective 2
    funext i
    change stokesBoundaryTrace Ω T ΓD U₁ i = w i
    rw [stokesBoundaryTrace_apply]
    have ht : (T.traceL 2 ENNReal.ofNat_ne_top (U₁ i) : FlowSpace n → ℝ)
        =ᵐ[B.σ.restrict ΓD] fun x => u x i :=
      ae_mono Measure.restrict_le_self
        (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ (hU₁ i) (huᵢ i).continuousOn)
    exact Lp.ext ((Chapter01.poissonBoundaryTrace_ae_eq T ΓD _).trans (ht.trans (hw i).symm))
  · intro i
    have htn := stokesH2NormalTrace_ae_eq Ω T (huᵢ i) hΩ (hU i)
    have htp := T.traceL_ae_eq 2 ENNReal.ofNat_ne_top P p hP hp.continuousOn
    have ht : (stokesTractionOfH2 Ω T U P i : FlowSpace n → ℝ) =ᵐ[B.σ] fun x =>
        fderivWithin ℝ u (closure (Ω : Set (FlowSpace n))) x (B.ν x) i -
          B.ν x i * p x := by
      filter_upwards [stokesTractionOfH2_ae_eq Ω T U P i, htn, htp, B.ae_mem_frontier]
        with x hx hn hp' hxfront
      have hxcl := frontier_subset_closure hxfront
      let proj : FlowSpace n →L[ℝ] ℝ := EuclideanSpace.proj i
      have hcoord :
          fderivWithin ℝ (fun y => u y i) (closure (Ω : Set (FlowSpace n))) x (B.ν x) =
            fderivWithin ℝ u (closure (Ω : Set (FlowSpace n))) x (B.ν x) i := by
        change fderivWithin ℝ (proj ∘ u) (closure (Ω : Set (FlowSpace n))) x (B.ν x) = _
        rw [fderiv_comp_fderivWithin x proj.differentiableAt
          (hu.differentiableOn (by norm_num) x hxcl) (hΩ x hxcl), proj.fderiv]
        rfl
      rwa [hn, hp', hcoord] at hx
    exact (show (stokesTractionOfH2 Ω T U P i : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓDᶜ]
      _ from ae_mono Measure.restrict_le_self ht).trans (hs i).symm

/-- **Section 3.2** of [elman2014finite], after (3.23). A trace-linked classical
solution of (3.1)–(3.2) with $H^2$ velocity and $H^1$ pressure representatives
solves the mixed weak problem. The natural trace uses the continuous extension of
the interior velocity derivative in the classical predicate. -/
theorem stokesClassicalSolutionImpliesWeak {B : BoundaryData Ω} (T : B.TraceFamily)
    {ΓN : Set (FlowSpace n)} {w s u : FlowSpace n → FlowSpace n} {p : FlowSpace n → ℝ}
    (h : IsClassicalStokesSolution (StokesSurface.ofBoundaryData B) ΓN w s u p)
    {U : Fin n → SobolevEuclidean n 2 2 Ω} {P : SobolevEuclidean n 1 2 Ω}
    (hU : ∀ i, SobolevMultiIndex.fn (U i) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
      fun x => u x i)
    (hP : SobolevMultiIndex.fn P =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] p)
    {wD : StokesBoundaryValues (B.σ.restrict ΓNᶜ)}
    {sN : StokesBoundaryValues (B.σ.restrict (ΓNᶜ)ᶜ)}
    (hw : ∀ i, (wD i : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓNᶜ] fun x => w x i)
    (hs : ∀ i, (sN i : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓN] fun x => s x i) :
    isWeakStokesSolution Ω (stokesBoundaryTrace Ω T ΓNᶜ) (stokesBoundaryTrace Ω T (ΓNᶜ)ᶜ)
      wD sN ⊤ (stokesVelocityOfH2 Ω U) ⟨SobolevMultiIndex.weakDeriv P 0, Submodule.mem_top⟩ := by
  refine stokesStrongImpliesWeak Ω T h.natural_measurable.compl U P Submodule.mem_top
    (stokesClassicalMomentum Ω h.velocity_regular h.pressure_regular h.equations hU hP)
    (stokesClassicalDivergence Ω (h.velocity_regular.of_le (by norm_num))
      (fun x hx => (h.equations x hx).2) hU)
    ?_ ?_
  · apply WithLp.ofLp_injective 2
    funext i
    change Chapter01.poissonBoundaryTrace T ΓNᶜ (stokesVelocityOfH2 Ω U i) = wD i
    let proj : FlowSpace n →L[ℝ] ℝ := EuclideanSpace.proj i
    have ht : (T.traceL 2 ENNReal.ofNat_ne_top (stokesVelocityOfH2 Ω U i) : FlowSpace n → ℝ)
        =ᵐ[B.σ.restrict ΓNᶜ] fun x => u x i :=
      ae_mono Measure.restrict_le_self
        (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ (hU i)
          (proj.continuous.comp_continuousOn h.velocity_continuous))
    have he : (fun x => u x i) =ᵐ[B.σ.restrict ΓNᶜ] fun x => w x i :=
      h.essential.mono fun _ hx => congrArg proj hx
    exact Lp.ext ((Chapter01.poissonBoundaryTrace_ae_eq T ΓNᶜ _).trans
      (ht.trans (he.trans (hw i).symm)))
  · intro i
    apply ae_mono (show B.σ.restrict (ΓNᶜ)ᶜ ≤ B.σ.restrict ΓN by rw [compl_compl])
    obtain ⟨D, hD, hDu, hN⟩ := h.natural
    let proj : FlowSpace n →L[ℝ] ℝ := EuclideanSpace.proj i
    let Di (x : FlowSpace n) : FlowSpace n →L[ℝ] ℝ := proj.comp (D x)
    have hDi : ContinuousOn Di (closure (Ω : Set (FlowSpace n))) :=
      (ContinuousLinearMap.compL ℝ (FlowSpace n)
        (FlowSpace n) ℝ proj).continuous.comp_continuousOn hD
    have hDui : Set.EqOn Di (fderiv ℝ (fun x => u x i)) (Ω : Set (FlowSpace n)) := by
      intro x hx
      change proj.comp (D x) = fderiv ℝ (proj ∘ u) x
      rw [hDu hx, fderiv_comp x proj.differentiableAt
        (h.velocity_regular.differentiableOn (by norm_num) x hx |>.differentiableAt
          (Ω.isOpen.mem_nhds hx)), proj.fderiv]
    have hn := Chapter01.poissonNormalTrace_ae_eq T
      ((proj.contDiff.comp_contDiffOn h.velocity_regular).of_le (by norm_num))
      (hU i) hDi hDui
    have hp := T.traceL_ae_eq 2 ENNReal.ofNat_ne_top P p hP h.pressure_continuous
    have hN' : ∀ᵐ x ∂B.σ.restrict ΓN, D x (B.ν x) - p x • B.ν x = s x := hN
    filter_upwards [ae_mono Measure.restrict_le_self (stokesTractionOfH2_ae_eq Ω T U P i),
      ae_mono Measure.restrict_le_self hn, ae_mono Measure.restrict_le_self hp, hN', hs i]
      with x ht hd hp' hx hs'
    rw [ht, hd, hp', hs']
    have hi := congrArg proj hx
    change D x (B.ν x) i - p x * B.ν x i = s x i at hi
    change D x (B.ν x) i - B.ν x i * p x = s x i
    rwa [mul_comm]

/-- If the divergence lies in the pressure test space, (3.23) gives incompressibility
as an identity in $L^2$. For the mean-zero gauge the membership is the flux condition. -/
theorem weakStokes_divergence_eq_zero {σD σN : Measure (EuclideanSpace ℝ (Fin n))}
    {traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD}
    {traceN : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σN}
    {w : StokesBoundaryValues σD} {s : StokesBoundaryValues σN}
    {Q : Submodule ℝ (StokesPressure Ω)} {u : StokesVelocity Ω} {p : Q}
    (hu : isWeakStokesSolution Ω traceD traceN w s Q u p) (hdiv : stokesDivergence Ω u ∈ Q) :
    stokesDivergence Ω u = 0 := by
  have h := hu.2.2 ⟨stokesDivergence Ω u, hdiv⟩
  change ⟪stokesDivergence Ω u, stokesDivergence Ω u⟫_ℝ = 0 at h
  rwa [inner_self_eq_zero] at h

set_option maxHeartbeats 600000 in
-- Elaborating the bilinear maps on the two Sobolev subspaces exceeds the default limit.
/-- **Equation (3.24)** of [elman2014finite]. With homogeneous essential data, the
weak equations are equivalent to the saddle-point conditions. The velocity minimizes the viscous
energy minus the traction work on the space with vanishing pressure pairing. -/
theorem stokesSaddleCharacterization {σD σN : Measure (EuclideanSpace ℝ (Fin n))}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
    (traceN : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σN)
    (s : StokesBoundaryValues σN) (Q : Submodule ℝ (StokesPressure Ω))
    (u : traceD.ker) (p : Q) :
    let J := fun v : traceD.ker => stokesVelocityForm Ω v v / 2 - stokesWeakLoad Ω traceN s v
    let L := fun (v : traceD.ker) (q : Q) => J v - stokesPressureForm Ω q v
    isWeakStokesSolution Ω traceD traceN 0 s Q u p ↔
      IsSaddlePointOn Set.univ Set.univ L u p ∧
      IsMinOn J {v | ∀ q : Q, stokesPressureForm Ω q v = 0} u := by
  intro J L
  let A : traceD.ker →ₗ[ℝ] traceD.ker →ₗ[ℝ] ℝ := ContinuousLinearMap.coeLM ℝ ∘ₗ
    ((stokesVelocityForm Ω).bilinearComp traceD.ker.subtypeL traceD.ker.subtypeL).toLinearMap
  let B : Q →ₗ[ℝ] traceD.ker →ₗ[ℝ] ℝ := ContinuousLinearMap.coeLM ℝ ∘ₗ
    ((stokesPressureForm Ω).bilinearComp Q.subtypeL traceD.ker.subtypeL).toLinearMap
  let ℓ := ((stokesWeakLoad Ω traceN s).comp traceD.ker.subtypeL).toLinearMap
  have hsymm (v w : traceD.ker) : A v w = A w v := stokesVelocityForm_symmetric Ω v w
  have hn (v : traceD.ker) : 0 ≤ A v v := stokesVelocityForm_self_nonneg Ω v
  have hL : L = fun v q => LinearMap.quadraticEnergy A (ℓ + B q) v := by
    funext v q
    change stokesVelocityForm Ω v v / 2 - stokesWeakLoad Ω traceN s v - stokesPressureForm Ω q v =
      stokesVelocityForm Ω v v / 2 - (stokesWeakLoad Ω traceN s v + stokesPressureForm Ω q v)
    ring
  have hS : IsSaddlePointOn Set.univ Set.univ L u p ↔
      isWeakStokesSolution Ω traceD traceN 0 s Q u p :=
    calc
      _ ↔ (∀ v, A u v - B p v = ℓ v) ∧ (∀ q, B q u = 0) := by
        rw [hL]
        exact LinearMap.isSaddlePointOn_quadraticEnergy_iff A B ℓ u p hsymm hn
      _ ↔ _ := ⟨fun h => ⟨u.property, h⟩, fun h => h.2⟩
  refine ⟨fun h => ⟨hS.mpr h, ?_⟩, fun h => hS.mp h.1⟩
  intro v hv
  have he := hS.mpr h v (Set.mem_univ v) 0 (Set.mem_univ _)
  change J u - stokesPressureForm Ω (↑(0 : Q)) u ≤ J v - stokesPressureForm Ω p v at he
  simpa [show stokesPressureForm Ω p v = 0 from hv p] using he

/-- **Equation (3.28)** of [elman2014finite]. On a specified pressure subspace, $gamma$
is a positive lower bound for the supremum of the normalized divergence pairing for
each nonzero pressure. The zero test has value zero by total division. -/
def continuousStokesInfSup {σD : Measure (EuclideanSpace ℝ (Fin n))}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
    (Q : Submodule ℝ (StokesPressure Ω)) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ q : Q, q ≠ 0 → γ ≤
    ⨆ v : traceD.ker, |stokesPressureForm Ω q v| / (‖v‖ * ‖q‖)

/-- A bounded lifting of pressure through the divergence gives the continuous
inf–sup estimate (3.28), with the full Sobolev norm on velocity. -/
theorem continuousStokesInfSup_of_divergenceLift {σD : Measure (FlowSpace n)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
    (Q : Submodule ℝ (StokesPressure Ω)) {C : ℝ} (hC : 0 < C)
    (hlift : ∀ q : Q, ∃ v : traceD.ker, stokesDivergence Ω v = q ∧ ‖v‖ ≤ C * ‖q‖) :
    continuousStokesInfSup Ω traceD Q (1 / C) := by
  refine ⟨one_div_pos.mpr hC, fun q hq => ?_⟩
  obtain ⟨v, hv, hnorm⟩ := hlift q
  have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr fun hz => by
    apply hq
    apply Subtype.ext
    simpa [hz] using hv.symm
  have hbounded : BddAbove (Set.range fun z : traceD.ker =>
      |stokesPressureForm Ω q z| / (‖z‖ * ‖q‖)) := by
    refine ⟨‖stokesDivergence Ω‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : z = 0
    · simp [hz]
    change |⟪(q : StokesPressure Ω), stokesDivergence Ω z⟫_ℝ| /
      (‖z‖ * ‖q‖) ≤ ‖stokesDivergence Ω‖
    apply (div_le_iff₀ (mul_pos (norm_pos_iff.mpr hz) hqnorm)).mpr
    calc
      _ ≤ ‖(q : StokesPressure Ω)‖ * ‖stokesDivergence Ω z‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖q‖ * (‖stokesDivergence Ω‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left ((stokesDivergence Ω).le_opNorm z) (norm_nonneg _)
      _ = _ := by ring
  apply le_trans ?_ (le_ciSup hbounded v)
  change 1 / C ≤ |⟪(q : StokesPressure Ω), stokesDivergence Ω v⟫_ℝ| / (‖v‖ * ‖q‖)
  rw [hv, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _),
    le_div_iff₀ (mul_pos hvnorm hqnorm), div_mul_eq_mul_div, div_le_iff₀ hC, one_mul]
  change ‖v‖ * ‖q‖ ≤ ‖q‖ ^ 2 * C
  calc
    _ ≤ (C * ‖q‖) * ‖q‖ := mul_le_mul_of_nonneg_right hnorm hqnorm.le
    _ = _ := by ring

/-- The enclosed-flow clause of (3.27). Under the mean-zero inf–sup bound, the
annihilator of the physical full Dirichlet test space consists exactly of the constants. -/
theorem stokesFullDirichlet_pressureAnnihilator_iff
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))] {B : BoundaryData Ω}
    (T : B.TraceFamily) {γ : ℝ}
    (hγ : continuousStokesInfSup Ω (stokesBoundaryTrace Ω T Set.univ)
      (stokesMeanZeroPressure Ω) γ) (p : StokesPressure Ω) :
    (∀ v : (stokesBoundaryTrace Ω T Set.univ).ker, stokesPressureForm Ω p v = 0) ↔
      ∃ t : ℝ, p = t • stokesConstantPressure Ω := by
  refine ⟨?_, ?_⟩
  · intro h
    let q : stokesMeanZeroPressure Ω :=
      ⟨stokesPressureMeanZeroProjection Ω p, stokesPressureMeanZeroProjection_mem Ω p⟩
    have hq (v : (stokesBoundaryTrace Ω T Set.univ).ker) :
        stokesPressureForm Ω q v = 0 := by
      change stokesPressureForm Ω (stokesPressureMeanZeroProjection Ω p) v = 0
      rw [stokesPressureForm_meanZeroProjection_eq Ω p
        (stokesDivergence_integral_eq_zero_of_fullTrace Ω T v.property), h v]
    have hz : q = 0 := by
      by_contra hn
      have hh := hγ.2 q hn
      simp only [hq, abs_zero, zero_div, ciSup_const] at hh
      exact (not_le_of_gt hγ.1) hh
    have hz' : stokesPressureMeanZeroProjection Ω p = 0 := congrArg Subtype.val hz
    let c := stokesConstantPressure Ω
    exact ⟨⟪c, p⟫_ℝ / ⟪c, c⟫_ℝ, sub_eq_zero.mp hz'⟩
  · rintro ⟨t, rfl⟩ v
    have hv : stokesPressureForm Ω (stokesConstantPressure Ω) v = 0 :=
      (stokesConstantPressure_inner Ω (stokesDivergence Ω v)).trans
        (stokesDivergence_integral_eq_zero_of_fullTrace Ω T v.property)
    rw [map_smul, smul_apply, hv, smul_zero]

/-- If tests with homogeneous essential traces include one test with nonzero
net flux, then a constant pressure annihilating all those tests vanishes. -/
theorem stokesMixed_constant_pressure_eq_zero
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))] {B : BoundaryData Ω}
    (T : B.TraceFamily) (ΓD : Set (FlowSpace n)) {t : ℝ}
    (v : (stokesBoundaryTrace Ω T ΓD).ker)
    (hflux :
      (∑ i : Fin n, ∫ x, B.ν x i * T.traceL 2 ENNReal.ofNat_ne_top ((v : StokesVelocity Ω) i) x
      ∂B.σ) ≠ 0)
    (h : ∀ z : (stokesBoundaryTrace Ω T ΓD).ker,
      stokesPressureForm Ω (t • stokesConstantPressure Ω) z = 0) : t = 0 := by
  have hv := h v
  rw [map_smul, smul_apply, smul_eq_mul] at hv
  change t * ⟪stokesConstantPressure Ω, stokesDivergence Ω v⟫_ℝ = 0 at hv
  rw [stokesConstantPressure_inner, stokesDivergence_integral_eq_flux Ω T] at hv
  exact (mul_eq_zero.mp hv).resolve_right hflux

/-- **Equations (3.25)–(3.28)** of [elman2014finite]. With positive viscous energy on
nonzero homogeneous velocities and an inf–sup bound on the chosen pressure space,
the homogeneous problem has only the zero solution. -/
theorem weakStokesUniqueness {σD σN : Measure (EuclideanSpace ℝ (Fin n))}
    {traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD}
    {traceN : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σN}
    {Q : Submodule ℝ (StokesPressure Ω)} {γ : ℝ}
    (hvisc : ∀ v : traceD.ker, v ≠ 0 → 0 < stokesVelocityForm Ω v v)
    (hγ : continuousStokesInfSup Ω traceD Q γ)
    {u : StokesVelocity Ω} {p : Q} (h : isWeakStokesSolution Ω traceD traceN 0 0 Q u p) :
    u = 0 ∧ p = 0 := by
  let u₀ : traceD.ker := ⟨u, h.1⟩
  have htest := h.2.1 u₀
  change stokesVelocityForm Ω u u - stokesPressureForm Ω p u =
    stokesWeakLoad Ω traceN 0 u at htest
  have hd := h.2.2 p
  rw [hd, sub_zero, stokesWeakLoad_zero, zero_apply] at htest
  have hu : u₀ = 0 := by
    by_contra hn
    exact (ne_of_gt (hvisc u₀ hn)) htest
  have hu' : u = 0 := congrArg Subtype.val hu
  refine ⟨hu', ?_⟩
  by_contra hp
  have hzero (v : traceD.ker) : stokesPressureForm Ω p v = 0 := by
    have hv := h.2.1 v
    simpa only [hu', stokesWeakLoad_zero, zero_apply, map_zero,
      zero_sub, neg_eq_zero] using hv
  have hcontr := hγ.2 p hp
  simp only [hzero, abs_zero, zero_div, ciSup_const] at hcontr
  exact (not_le_of_gt hγ.1) hcontr

/-- The difference of two weak Stokes solutions with common data has homogeneous data,
so the uniqueness estimate also applies to inhomogeneous essential and natural traces. -/
theorem weakStokes_eq_of_same_data {σD σN : Measure (EuclideanSpace ℝ (Fin n))}
    {traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD}
    {traceN : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σN}
    {w : StokesBoundaryValues σD} {s : StokesBoundaryValues σN}
    {Q : Submodule ℝ (StokesPressure Ω)} {γ : ℝ}
    (hvisc : ∀ v : traceD.ker, v ≠ 0 → 0 < stokesVelocityForm Ω v v)
    (hγ : continuousStokesInfSup Ω traceD Q γ)
    {u v : StokesVelocity Ω} {p q : Q}
    (hu : isWeakStokesSolution Ω traceD traceN w s Q u p)
    (hv : isWeakStokesSolution Ω traceD traceN w s Q v q) : u = v ∧ p = q := by
  have h : isWeakStokesSolution Ω traceD traceN 0 0 Q (u - v) (p - q) := by
    refine ⟨?_, ?_, ?_⟩
    · change traceD (u - v) = 0
      rw [map_sub, show traceD u = w from hu.1, show traceD v = w from hv.1, sub_self]
    · intro z
      have hu' := hu.2.1 z
      have hv' := hv.2.1 z
      simp only [map_sub, sub_apply, Submodule.coe_sub, stokesWeakLoad_zero, zero_apply]
      linarith only [hu', hv']
    · intro r
      rw [map_sub, hu.2.2 r, hv.2.2 r, sub_zero]
  obtain ⟨huv, hpq⟩ := weakStokesUniqueness Ω hvisc hγ h
  exact ⟨sub_eq_zero.mp huv, sub_eq_zero.mp hpq⟩

end ElmanSilvesterWathen.Chapter03
