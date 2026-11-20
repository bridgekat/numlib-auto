/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Order.SaddlePoint
import Numlib.Analysis.PDE.Elliptic.Spectral
import Numlib.Optimization.AffineQuadraticKKT
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section02

/-!
# Elman, Silvester and Wathen, Section 3.2: The weak Stokes problem

The weak momentum equation pairs the component gradients of the velocity and subtracts
the pairing of pressure with the test divergence. The pressure equation tests the velocity
divergence. In an enclosed flow the pressure space can be restricted to mean-zero functions
[elman2014finite].

## Main results

* `stokesStrongImpliesWeak` derives (3.22)–(3.23) from the $L^2$ momentum and
  divergence equations for an $H^2$ velocity and an $H^1$ pressure.
* `stokesClassicalImpliesWeak` converts a classical solution of (3.1)–(3.2) to
  its weak velocity and pressure representatives.

## Deviations from the source

* **Equation (3.20)** (correction). The essential trace fibre is closed for a continuous
  trace. For nonzero trace data it is affine.
* **Equation (3.24)** (correction). The energy has a factor of one half so its first
  variation gives the viscous term of (3.22).
* **Classical-to-weak implication** (reading). A trace family supplies Green's identities on
  the bounded domain. The classical corollary uses $C^2$ velocity and $C^1$ pressure on the
  closure, with unique derivatives there. The boundary equations hold almost everywhere
  for the restricted surface measures.

## Not formalized

* The geometric hypotheses that give the continuous inf–sup condition are pending.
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

/-- The mean-zero pressure subspace for enclosed flow. -/
noncomputable def stokesMeanZeroPressure
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] :
    Submodule ℝ (StokesPressure Ω) :=
  (innerSL ℝ ((memLp_const (1 : ℝ)).toLp (fun _ : EuclideanSpace ℝ (Fin n) => 1))).ker

/-- The pressure lies in the closed mean-zero subspace exactly when its volume integral is zero. -/
theorem mem_stokesMeanZeroPressure
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    (p : StokesPressure Ω) :
    p ∈ stokesMeanZeroPressure Ω ↔ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), p x = 0 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let c : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun (_ : EuclideanSpace ℝ (Fin n)) => 1)
  change ⟪c, p⟫_ℝ = 0 ↔ (∫ x, p x ∂μ) = 0
  rw [L2.inner_eq_integral_mul]
  have h : (∫ x, c x * p x ∂μ) = ∫ x, p x ∂μ := by
    apply integral_congr_ae
    filter_upwards [(memLp_const (μ := μ) (p := 2) (1 : ℝ)).coeFn_toLp] with x hx
    change c x = 1 at hx
    rw [hx, one_mul]
  rw [h]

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

theorem stokesVelocityForm_apply (u v : StokesVelocity Ω) :
    stokesVelocityForm Ω u v = ∑ i : Fin n, Elliptic.dirichletForm Ω (u i) (v i) := by
  simp [stokesVelocityForm]

theorem stokesVelocityForm_symmetric (u v : StokesVelocity Ω) :
    stokesVelocityForm Ω u v = stokesVelocityForm Ω v u := by
  simp only [stokesVelocityForm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa using Elliptic.dirichletForm_isHermitian Ω (u i) (v i)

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

private theorem stokesClassicalDivergence {u : FlowSpace n → FlowSpace n}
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
