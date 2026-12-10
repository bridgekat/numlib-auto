/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.Section02

/-!
# Elman, Silvester and Wathen, Chapter 9: Mixed boundary conditions for the conforming PCD operators

The velocity natural boundary is the pressure essential boundary for the auxiliary pressure
Laplacian and Oseen operators. On the complementary velocity essential boundary the pressure
Laplacian has zero normal derivative and the pressure Oseen operator has zero conservative normal
flux. This is the outflow Dirichlet choice for both operators discussed at the end of §9.2.2. This
material accompanies Chapter 9 of [elman2014finite].

## Deviations from the source

* In (9.34) the normal is outward, so the surface pairing in the stiffness Green identity has a plus
  sign.
* For a wind with nonzero divergence, the conservative operator in (9.36) includes
  $(\nabla\cdot w)p$. In the advective weak representation of the Robin operator this volume term is
  retained and the normal-wind pairing is subtracted.

## Not formalized

The original saddle-point pressure retains its own weak formulation and boundary convention.
Discontinuous cell stencils, piecewise-smooth wind traces, identification of the auxiliary pressure
basis with a chosen mesh, invertibility of the mixed Oseen block, and preconditioned convergence
remain open.
-/

namespace ElmanSilvesterWathen.Chapter09

open Matrix MeasureTheory Set TopologicalSpace SobolevMultiIndex
open scoped ENNReal InnerProductSpace

section MixedBoundary

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {B : BoundaryData Ω}
local notation "H" => SobolevEuclidean d 1 2 Ω
local notation "H₂" => SobolevEuclidean d 2 2 Ω
local notation "V" => FlowSpace d
local notation "volΩ" => volume.restrict (Ω : Set V)
local notation "H₁[" D "]" =>
  SobolevMultiIndex.toLowerOrderL ℝ (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin _) ℝ))
    2 D volume (by decide : (1 : ℕ) ≤ 2)

/-- The shared conforming pressure space has zero trace on the velocity
natural boundary $\Gamma_N$. -/
noncomputable def pcdPressureTestSpace (T : B.TraceFamily) (ΓN : Set V) : Submodule ℝ H :=
  (Chapter01.poissonBoundaryTrace T ΓN).ker

/-- Membership is the zero pressure trace on the velocity natural boundary. -/
@[simp] theorem mem_pcdPressureTestSpace (T : B.TraceFamily) (ΓN : Set V) (u : H) :
    u ∈ pcdPressureTestSpace T ΓN ↔ Chapter01.poissonBoundaryTrace T ΓN u = 0 := Iff.rfl

/-- The outward normal component of the conservative pressure flux, (9.36)–(9.37). -/
noncomputable def pcdPressureRobinFlux (T : B.TraceFamily) (ν : ℝ) (W : V → V)
    (u : H₂) (x : V) : ℝ :=
  -ν * T.normalTrace u x + ⟪W x, B.ν x⟫_ℝ * T.traceL 2 ENNReal.ofNat_ne_top (H₁[Ω] u) x

/-- The two $H^2$ domains of the conforming pressure operators, with a common
essential space at order one. -/
structure PCDPressureBoundary (Ω : Opens (FlowSpace d)) where
  testSpace : Submodule ℝ (SobolevEuclidean d 1 2 Ω)
  laplaceDomain : Set (SobolevEuclidean d 2 2 Ω)
  oseenDomain : Set (SobolevEuclidean d 2 2 Ω)

/-- **Section 9.2.2** of [elman2014finite]. Both auxiliary pressure operators
use homogeneous Dirichlet data on the velocity natural boundary $\Gamma_N$.
On $\Gamma_D=\partial\Omega\setminus\Gamma_N$, the Laplacian uses homogeneous
Neumann data and the Oseen operator uses homogeneous conservative Robin data. -/
noncomputable def pcdPressureBoundaryConditions (T : B.TraceFamily) (ΓN : Set V)
    (ν : ℝ) (W : V → V) : PCDPressureBoundary Ω where
  testSpace := pcdPressureTestSpace T ΓN
  laplaceDomain := {u | H₁[Ω] u ∈ pcdPressureTestSpace T ΓN ∧
    T.normalTrace u =ᵐ[B.σ.restrict (frontier (Ω : Set V) \ ΓN)] 0}
  oseenDomain := {u | H₁[Ω] u ∈ pcdPressureTestSpace T ΓN ∧
    pcdPressureRobinFlux T ν W u =ᵐ[B.σ.restrict (frontier (Ω : Set V) \ ΓN)] 0}

/-- The Laplace domain consists of the essential pressure condition and
zero outward normal derivative on the complementary boundary. -/
theorem mem_pcdPressureLaplacianDomain (T : B.TraceFamily) (ΓN : Set V)
    (ν : ℝ) (W : V → V) (u : H₂) :
    u ∈ (pcdPressureBoundaryConditions T ΓN ν W).laplaceDomain ↔
      Chapter01.poissonBoundaryTrace T ΓN (H₁[Ω] u) = 0 ∧
        T.normalTrace u =ᵐ[B.σ.restrict (frontier (Ω : Set V) \ ΓN)] 0 := Iff.rfl

/-- The Oseen domain consists of the essential pressure condition and zero
outward conservative pressure flux on the complementary boundary. -/
theorem mem_pcdPressureOseenDomain (T : B.TraceFamily) (ΓN : Set V)
    (ν : ℝ) (W : V → V) (u : H₂) :
    u ∈ (pcdPressureBoundaryConditions T ΓN ν W).oseenDomain ↔
      Chapter01.poissonBoundaryTrace T ΓN (H₁[Ω] u) = 0 ∧
        pcdPressureRobinFlux T ν W u =ᵐ[B.σ.restrict (frontier (Ω : Set V) \ ΓN)] 0 := Iff.rfl

/-- On any characteristic part of the boundary, the Robin condition
is equivalent to the homogeneous normal derivative for positive viscosity. -/
theorem pcdPressureRobinFlux_eq_zero_iff_of_tangent (T : B.TraceFamily)
    (Γ : Set V) {W : V → V} {ν : ℝ} (hν : 0 < ν)
    (htan : (fun x => ⟪W x, B.ν x⟫_ℝ) =ᵐ[B.σ.restrict Γ] 0) (u : H₂) :
    pcdPressureRobinFlux T ν W u =ᵐ[B.σ.restrict Γ] 0 ↔
      T.normalTrace u =ᵐ[B.σ.restrict Γ] 0 := by
  constructor <;> intro h <;> filter_upwards [htan, h] with x hx hu
  · simpa [pcdPressureRobinFlux, hx, hν.ne'] using hu
  · simp [pcdPressureRobinFlux, hx, hu]

/-- The pressure Oseen weak form in conservative coordinates. The homogeneous
normal flux on the velocity essential boundary enters naturally. -/
noncomputable def pcdPressureConservativeForm (Ω : Opens (FlowSpace d)) (ν : ℝ)
    (w : Lp (FlowSpace d) ⊤ (volume.restrict (Ω : Set (FlowSpace d)))) :
    SesqForm ℝ (SobolevEuclidean d 1 2 Ω) :=
  let a : SobolevEuclidean d 1 2 Ω →L[ℝ] SobolevEuclidean d 1 2 Ω →L[ℝ] ℝ :=
    Elliptic.dirichletForm Ω
  let c : SobolevEuclidean d 1 2 Ω →L[ℝ] SobolevEuclidean d 1 2 Ω →L[ℝ] ℝ :=
    Chapter06.convectionForm Ω w
  (ν • a - c.flip : SobolevEuclidean d 1 2 Ω →L[ℝ] SobolevEuclidean d 1 2 Ω →L[ℝ] ℝ)

/-- The derivative in the conservative transport term falls on the test function. -/
theorem pcdPressureConservativeForm_apply (ν : ℝ) (w : Lp V ⊤ volΩ) (u v : H) :
    pcdPressureConservativeForm Ω ν w u v =
      ν * Elliptic.dirichletForm Ω u v - Chapter06.convectionForm Ω w v u := rfl

/-- **Equation (9.34)** of [elman2014finite] with the outward Green sign. -/
theorem pressureLaplacian_green (T : B.TraceFamily) (u : H₂) (v : H) :
    Elliptic.dirichletForm Ω (H₁[Ω] u) v =
      Elliptic.load Ω (-sobolevLaplacianL Ω u) v +
        ∫ x, T.normalTrace u x * T.traceL 2 ENNReal.ofNat_ne_top v x ∂B.σ := by
  rw [Chapter01.greenPoisson_h2 T u v, Chapter01.poissonWeakLoad_apply, L2.inner_eq_integral_mul]
  congr 1
  exact integral_congr_ae ((T.memLp_normalTrace u).coeFn_toLp.mono
    fun x hx => congrArg (· * T.traceL 2 ENNReal.ofNat_ne_top v x) hx)

private theorem restrict_compl_eq_velocityDirichlet (ΓN : Set V) (hΓN : MeasurableSet ΓN) :
    B.σ.restrict ΓNᶜ = B.σ.restrict (frontier (Ω : Set V) \ ΓN) := by
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem B.ae_mem_frontier]
  rw [Measure.restrict_restrict hΓN.compl, Set.inter_comm, Set.sdiff_eq]

private theorem boundaryIntegral_eq_velocityDirichlet (T : B.TraceFamily) {ΓN : Set V}
    (hΓN : MeasurableSet ΓN) {q : V → ℝ} (hq : MemLp q 2 B.σ) {v : H}
    (hv : v ∈ pcdPressureTestSpace T ΓN) :
    (∫ x, q x * T.traceL 2 ENNReal.ofNat_ne_top v x ∂B.σ) =
      ∫ x in frontier (Ω : Set V) \ ΓN, q x * T.traceL 2 ENNReal.ofNat_ne_top v x ∂B.σ := by
  let tv := T.traceL 2 ENNReal.ofNat_ne_top v
  have hi : Integrable (fun x => q x * tv x) B.σ := hq.integrable_mul (Lp.memLp tv)
  have hz : (∫ x in ΓN, q x * tv x ∂B.σ) = 0 := by
    rw [← integral_zero (μ := B.σ.restrict ΓN) (α := V) (G := ℝ)]
    have hv' := (Chapter01.poissonBoundaryTrace_ae_eq T ΓN v).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp ((mem_pcdPressureTestSpace T ΓN v).mp hv))
    exact integral_congr_ae (hv'.mono fun x hx => by simp [tv, hx])
  change (∫ x, q x * tv x ∂B.σ) = _
  rw [← restrict_compl_eq_velocityDirichlet (B := B) ΓN hΓN,
    ← integral_add_compl hΓN hi, hz, zero_add]

private theorem memLp_pcdPressureWindTrace (T : B.TraceFamily)
    {W : V → V} (hW₀ : ContinuousOn W (closure (Ω : Set V))) (u : H) :
    MemLp (fun x => ⟪W x, B.ν x⟫_ℝ * T.traceL 2 ENNReal.ofNat_ne_top u x) 2 B.σ := by
  exact (Chapter06.memLp_normalWind B hW₀).mul (Lp.memLp (T.traceL 2 ENNReal.ofNat_ne_top u))

/-- The auxiliary Oseen flux is square-integrable on the boundary because
the normal wind is bounded and the pressure and normal derivative have traces. -/
theorem memLp_pcdPressureRobinFlux (T : B.TraceFamily) (ν : ℝ)
    {W : V → V} (hW₀ : ContinuousOn W (closure (Ω : Set V))) (u : H₂) :
    MemLp (pcdPressureRobinFlux T ν W u) 2 B.σ :=
  ((T.memLp_normalTrace u).const_mul (-ν)).add (memLp_pcdPressureWindTrace T hW₀ (H₁[Ω] u))

/-- The advective representation of the conservative pressure Oseen form.
The boundary pairing has a minus sign, and the volume term contains the
wind divergence. The test trace vanishes on the velocity natural boundary. -/
theorem pcdPressureConservativeForm_eq_advective (T : B.TraceFamily)
    {ΓN : Set V} (hΓN : MeasurableSet ΓN) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    {W : V → V} (hW₀ : ContinuousOn W (closure (Ω : Set V)))
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set V)) (ν : ℝ) (u v : H)
    (hv : v ∈ pcdPressureTestSpace T ΓN) :
    pcdPressureConservativeForm Ω ν (Chapter06.closureWindLp B hW₀) u v =
      Chapter06.convectionDiffusionForm Ω ν (Chapter06.closureWindLp B hW₀) u v +
        (∫ x, EuclideanSpace.div W x * fn u x * fn v x ∂volΩ) -
        ∫ x in frontier (Ω : Set V) \ ΓN,
          ⟪W x, B.ν x⟫_ℝ * T.traceL 2 ENNReal.ofNat_ne_top u x *
            T.traceL 2 ENNReal.ofNat_ne_top v x ∂B.σ := by
  have h := Chapter06.convectionForm_green B T hd hW₀ hW u v
  have hs := boundaryIntegral_eq_velocityDirichlet T hΓN (memLp_pcdPressureWindTrace T hW₀ u) hv
  have he : (∫ x, T.traceL 2 ENNReal.ofNat_ne_top u x *
      T.traceL 2 ENNReal.ofNat_ne_top v x * ⟪W x, B.ν x⟫_ℝ ∂B.σ) =
      ∫ x, ⟪W x, B.ν x⟫_ℝ * T.traceL 2 ENNReal.ofNat_ne_top u x *
        T.traceL 2 ENNReal.ofNat_ne_top v x ∂B.σ :=
    integral_congr_ae (.of_forall fun x => by ring)
  rw [he, hs] at h
  rw [pcdPressureConservativeForm_apply, Chapter06.convectionDiffusionForm_apply]
  linarith only [h]

/-- With solenoidal wind the Robin correction to the advective Oseen form
is exactly minus the normal-wind pairing on the velocity essential boundary. -/
theorem pcdPressureConservativeForm_eq_advective_of_div_zero (T : B.TraceFamily)
    {ΓN : Set V} (hΓN : MeasurableSet ΓN) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    {W : V → V} (hW₀ : ContinuousOn W (closure (Ω : Set V)))
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set V))
    (hdiv : EuclideanSpace.div W =ᵐ[volΩ] 0) (ν : ℝ) (u v : H)
    (hv : v ∈ pcdPressureTestSpace T ΓN) :
    pcdPressureConservativeForm Ω ν (Chapter06.closureWindLp B hW₀) u v =
      Chapter06.convectionDiffusionForm Ω ν (Chapter06.closureWindLp B hW₀) u v -
        ∫ x in frontier (Ω : Set V) \ ΓN,
          ⟪W x, B.ν x⟫_ℝ * T.traceL 2 ENNReal.ofNat_ne_top u x *
            T.traceL 2 ENNReal.ofNat_ne_top v x ∂B.σ := by
  have hz : (∫ x, EuclideanSpace.div W x * fn u x * fn v x ∂volΩ) = 0 := by
    rw [← integral_zero (μ := volΩ) (α := V) (G := ℝ)]
    exact integral_congr_ae (hdiv.mono fun x hx => by simp [hx])
  rw [pcdPressureConservativeForm_eq_advective T hΓN hd hW₀ hW ν u v hv, hz, add_zero]

/-- The mixed pressure Laplacian is the weak negative Laplacian on the
stated $H^2$ domain. The zero normal trace on $\Gamma_D$ removes the only
boundary pairing seen by the tests. -/
theorem pcdMixedLaplacian_weak (T : B.TraceFamily) {ΓN : Set V}
    (hΓN : MeasurableSet ΓN) (ν : ℝ) (W : V → V) {u : H₂}
    (hu : u ∈ (pcdPressureBoundaryConditions T ΓN ν W).laplaceDomain)
    (v : (pcdPressureBoundaryConditions T ΓN ν W).testSpace) :
    Elliptic.dirichletForm Ω (H₁[Ω] u) (v : H) =
      Elliptic.load Ω (-sobolevLaplacianL Ω u) (v : H) := by
  rw [pressureLaplacian_green T,
    boundaryIntegral_eq_velocityDirichlet T hΓN (T.memLp_normalTrace u) v.property]
  have hf : T.normalTrace u =ᵐ[B.σ.restrict (frontier (Ω : Set V) \ ΓN)] 0 := hu.2
  have hz : (∫ x in frontier (Ω : Set V) \ ΓN,
      T.normalTrace u x * T.traceL 2 ENNReal.ofNat_ne_top v x ∂B.σ) = 0 := by
    rw [← integral_zero (μ := B.σ.restrict (frontier (Ω : Set V) \ ΓN)) (α := V) (G := ℝ)]
    exact integral_congr_ae (hf.mono fun x hx => by simp [hx])
  rw [hz, add_zero]

private theorem pcdPressureRobinFlux_integral (T : B.TraceFamily) (ν : ℝ)
    {W : V → V} (hW₀ : ContinuousOn W (closure (Ω : Set V))) (u : H₂) (v : H) :
    (∫ x, pcdPressureRobinFlux T ν W u x * T.traceL 2 ENNReal.ofNat_ne_top v x ∂B.σ) =
      -ν * (∫ x, T.normalTrace u x * T.traceL 2 ENNReal.ofNat_ne_top v x ∂B.σ) +
        ∫ x, T.traceL 2 ENNReal.ofNat_ne_top (H₁[Ω] u) x *
          T.traceL 2 ENNReal.ofNat_ne_top v x * ⟪W x, B.ν x⟫_ℝ ∂B.σ := by
  let tv := T.traceL 2 ENNReal.ofNat_ne_top v
  let tu := T.traceL 2 ENNReal.ofNat_ne_top (H₁[Ω] u)
  let normal (x : V) := T.normalTrace u x * tv x
  let wind (x : V) := ⟪W x, B.ν x⟫_ℝ * tu x * tv x
  have hn : Integrable normal B.σ := (T.memLp_normalTrace u).integrable_mul (Lp.memLp tv)
  have hw : Integrable wind B.σ :=
    (memLp_pcdPressureWindTrace T hW₀ (H₁[Ω] u)).integrable_mul (Lp.memLp tv)
  calc
    _ = ∫ x, (-ν * normal x) + wind x ∂B.σ :=
      integral_congr_ae (.of_forall fun x => by
        simp only [pcdPressureRobinFlux, normal, wind]
        ring)
    _ = _ := by
      rw [integral_add (hn.const_mul _) hw, integral_const_mul]
      congr 1
      exact integral_congr_ae (.of_forall fun x => by dsimp [wind, tu, tv]; ring)

/-- The full Green formula for the conservative Oseen differential expression.
The left-hand side has the outward flux $-\nu\partial_n u+(W\cdot n)Tu$.
The right-hand side pairs $-\nu\Delta u+W\cdot\nabla u+(\nabla\cdot W)u$
with the test function. -/
theorem pcdPressureOseen_green (T : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω) {W : V → V}
    (hW₀ : ContinuousOn W (closure (Ω : Set V)))
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set V)) (ν : ℝ) (u : H₂) (v : H) :
    pcdPressureConservativeForm Ω ν (Chapter06.closureWindLp B hW₀) (H₁[Ω] u) v +
      (∫ x, pcdPressureRobinFlux T ν W u x * T.traceL 2 ENNReal.ofNat_ne_top v x ∂B.σ) =
      ν * Elliptic.load Ω (-sobolevLaplacianL Ω u) v +
        Chapter06.convectionForm Ω (Chapter06.closureWindLp B hW₀) (H₁[Ω] u) v +
        ∫ x, EuclideanSpace.div W x * fn (H₁[Ω] u) x * fn v x ∂volΩ := by
  have hw := Chapter06.convectionForm_green B T hd hW₀ hW (H₁[Ω] u) v
  rw [pcdPressureConservativeForm_apply, pressureLaplacian_green T,
    pcdPressureRobinFlux_integral T ν hW₀]
  linear_combination -hw

/-- The mixed Oseen domain transfers to the conservative weak equation
on the shared pressure test space. The Robin term vanishes on $\Gamma_D$
and test traces vanish on $\Gamma_N$. -/
theorem pcdMixedOseen_weak (T : B.TraceFamily) {ΓN : Set V}
    (hΓN : MeasurableSet ΓN) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω) {W : V → V}
    (hW₀ : ContinuousOn W (closure (Ω : Set V)))
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set V)) (ν : ℝ) {u : H₂}
    (hu : u ∈ (pcdPressureBoundaryConditions T ΓN ν W).oseenDomain)
    (v : (pcdPressureBoundaryConditions T ΓN ν W).testSpace) :
    pcdPressureConservativeForm Ω ν (Chapter06.closureWindLp B hW₀) (H₁[Ω] u) v =
      ν * Elliptic.load Ω (-sobolevLaplacianL Ω u) v +
        Chapter06.convectionForm Ω (Chapter06.closureWindLp B hW₀) (H₁[Ω] u) v +
        ∫ x, EuclideanSpace.div W x * fn (H₁[Ω] u) x * fn (v : H) x ∂volΩ := by
  have h := pcdPressureOseen_green T hd hW₀ hW ν u (v : H)
  rw [boundaryIntegral_eq_velocityDirichlet T hΓN
    (memLp_pcdPressureRobinFlux T ν hW₀ u) v.property] at h
  have hf : pcdPressureRobinFlux T ν W u =ᵐ[B.σ.restrict (frontier (Ω : Set V) \ ΓN)] 0 :=
    hu.2
  have hz : (∫ x in frontier (Ω : Set V) \ ΓN,
      pcdPressureRobinFlux T ν W u x * T.traceL 2 ENNReal.ofNat_ne_top v x ∂B.σ) = 0 := by
    rw [← integral_zero (μ := B.σ.restrict (frontier (Ω : Set V) \ ΓN)) (α := V) (G := ℝ)]
    exact integral_congr_ae (hf.mono fun x hx => by simp [hx])
  rwa [hz, add_zero] at h

private theorem boundaryFlux_eq_zero_of_tests (T : B.TraceFamily)
    {ΓN : Set V} (hΓN : IsClosed ΓN) {q : V → ℝ} (hq : MemLp q 2 B.σ)
    (h : ∀ v : pcdPressureTestSpace T ΓN,
      (∫ x in frontier (Ω : Set V) \ ΓN, q x * T.traceL 2 ENNReal.ofNat_ne_top v x ∂B.σ) = 0) :
    q =ᵐ[B.σ.restrict (frontier (Ω : Set V) \ ΓN)] 0 := by
  have hqN : MemLp q 2 (B.σ.restrict ΓNᶜ) := hq.restrict ΓNᶜ
  let qN := hqN.toLp q
  have hqNae : (qN : V → ℝ) =ᵐ[B.σ.restrict ΓNᶜ] q := hqN.coeFn_toLp
  have hd := Chapter01.denseRange_poissonNeumannTrace T hΓN
  have hzero : qN = 0 := hd.eq_of_inner_left ℝ fun v => by
    rw [inner_zero_left, L2.inner_eq_integral_mul]
    calc
      _ = ∫ x in ΓNᶜ, q x * T.traceL 2 ENNReal.ofNat_ne_top v x ∂B.σ := by
        refine integral_congr_ae ?_
        filter_upwards [hqNae, Chapter01.poissonBoundaryTrace_ae_eq T ΓNᶜ v] with x hqv htv
        rw [hqv, htv]
      _ = 0 := by
        rw [restrict_compl_eq_velocityDirichlet (B := B) ΓN hΓN.measurableSet]
        exact h v
  rw [← restrict_compl_eq_velocityDirichlet (B := B) ΓN hΓN.measurableSet]
  exact hqNae.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hzero)

/-- For a closed velocity natural part, testing an $H^2$ pressure against
its weak Laplacian detects the natural Neumann condition. -/
theorem pcdMixedLaplacian_weak_iff (T : B.TraceFamily) {ΓN : Set V}
    (hΓN : IsClosed ΓN) (ν : ℝ) (W : V → V) (u : H₂)
    (hu : H₁[Ω] u ∈ pcdPressureTestSpace T ΓN) :
    u ∈ (pcdPressureBoundaryConditions T ΓN ν W).laplaceDomain ↔
      ∀ v : pcdPressureTestSpace T ΓN,
        Elliptic.dirichletForm Ω (H₁[Ω] u) v = Elliptic.load Ω (-sobolevLaplacianL Ω u) v := by
  constructor
  · intro h v
    exact pcdMixedLaplacian_weak T hΓN.measurableSet ν W h v
  · intro h
    refine ⟨hu, boundaryFlux_eq_zero_of_tests T hΓN (T.memLp_normalTrace u) ?_⟩
    intro v
    have he := pressureLaplacian_green T u (v : H)
    rw [boundaryIntegral_eq_velocityDirichlet T hΓN.measurableSet
      (T.memLp_normalTrace u) v.property, h v] at he
    linarith only [he]

/-- For a closed velocity natural part, the exact conservative volume
expression gives the weak equation precisely when the outward Robin flux
vanishes on the complementary velocity essential part. The pressure
already has homogeneous essential trace. -/
theorem pcdMixedOseen_weak_iff (T : B.TraceFamily) {ΓN : Set V}
    (hΓN : IsClosed ΓN) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω) {W : V → V}
    (hW₀ : ContinuousOn W (closure (Ω : Set V)))
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set V)) (ν : ℝ) (u : H₂)
    (hu : H₁[Ω] u ∈ pcdPressureTestSpace T ΓN) :
    u ∈ (pcdPressureBoundaryConditions T ΓN ν W).oseenDomain ↔
      ∀ v : pcdPressureTestSpace T ΓN,
        pcdPressureConservativeForm Ω ν (Chapter06.closureWindLp B hW₀) (H₁[Ω] u) v =
          ν * Elliptic.load Ω (-sobolevLaplacianL Ω u) v +
            Chapter06.convectionForm Ω (Chapter06.closureWindLp B hW₀) (H₁[Ω] u) v +
            ∫ x, EuclideanSpace.div W x * fn (H₁[Ω] u) x * fn (v : H) x ∂volΩ := by
  constructor
  · intro h v
    exact pcdMixedOseen_weak T hΓN.measurableSet hd hW₀ hW ν h v
  · intro h
    refine ⟨hu, boundaryFlux_eq_zero_of_tests T hΓN (memLp_pcdPressureRobinFlux T ν hW₀ u) ?_⟩
    intro v
    have he := pcdPressureOseen_green T hd hW₀ hW ν u (v : H)
    rw [boundaryIntegral_eq_velocityDirichlet T hΓN.measurableSet
      (memLp_pcdPressureRobinFlux T ν hW₀ u) v.property, h v] at he
    linarith only [he]

/-- For the all-characteristic solenoidal wind of an enclosed flow the
conservative form is the enclosed advective Oseen form. -/
theorem pcdPressureConservativeForm_eq_enclosed (T : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω) (W : EnclosedPCDWind B) (ν : ℝ) :
    pcdPressureConservativeForm Ω ν W.toLp = Chapter06.convectionDiffusionForm Ω ν W.toLp := by
  ext u v
  rw [pcdPressureConservativeForm_apply, Chapter06.convectionDiffusionForm_apply,
    enclosedPCD_convection_skew T hd W v u, sub_neg_eq_add]

/-- If there is no velocity natural boundary, the pressure trial and test
space is the full $H^1$ space, as in the enclosed realization. -/
@[simp] theorem pcdPressureTestSpace_empty (T : B.TraceFamily) :
    pcdPressureTestSpace T ∅ = ⊤ := by
  apply top_unique
  intro v _
  rw [mem_pcdPressureTestSpace]
  apply Lp.ext
  simp [Measure.restrict_empty, Filter.EventuallyEq]

/-- A positive-measure pressure essential boundary rules out every nonzero
constant. The essential trace fixes the constant mode. -/
theorem pcdPressureTestSpace_constant_eq_zero (T : B.TraceFamily)
    {ΓN : Set V} (hΓN : B.σ ΓN ≠ 0) (u : pcdPressureTestSpace T ΓN)
    {c : ℝ} (hc : fn (u : H) =ᵐ[volΩ] fun _ => c) : c = 0 := by
  have htrace : (Chapter01.poissonBoundaryTrace T ΓN (u : H) : V → ℝ) =ᵐ[B.σ.restrict ΓN]
      fun _ => c :=
    (Chapter01.poissonBoundaryTrace_ae_eq T ΓN (u : H)).trans
      (ae_mono Measure.restrict_le_self
        (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top (u : H) _ hc continuousOn_const))
  have hzero : Chapter01.poissonBoundaryTrace T ΓN (u : H) = 0 := u.property
  have he : ∀ᵐ _ : V ∂B.σ.restrict ΓN, c = 0 :=
    htrace.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hzero)
  have : Filter.NeBot (ae (B.σ.restrict ΓN)) := ae_restrict_neBot.mpr hΓN
  exact he.exists.choose_spec

variable {m : Type*}

/-- The auxiliary pressure Laplacian matrix uses a conforming family in the
zero pressure-trace space on the velocity natural boundary. -/
noncomputable def pcdMixedLaplacianMatrix (T : B.TraceFamily) (ΓN : Set V)
    (ψ : m → pcdPressureTestSpace T ΓN) : Matrix m m ℝ :=
  pressureLaplacianMatrix Ω (fun i => (ψ i : H))

/-- The auxiliary pressure Oseen matrix is the conservative Galerkin matrix
in the same pressure space. -/
noncomputable def pcdMixedOseenMatrix (T : B.TraceFamily) (ΓN : Set V)
    (ν : ℝ) (w : Lp V ⊤ volΩ) (ψ : m → pcdPressureTestSpace T ΓN) : Matrix m m ℝ :=
  (pcdPressureConservativeForm Ω ν w).gramMatrix (fun i => (ψ i : H))

/-- Each entry tests the conservative operator on the column shape against
the row shape. -/
theorem pcdMixedOseenMatrix_apply (T : B.TraceFamily) (ΓN : Set V)
    (ν : ℝ) (w : Lp V ⊤ volΩ) (ψ : m → pcdPressureTestSpace T ΓN) (i j : m) :
    pcdMixedOseenMatrix T ΓN ν w ψ i j =
      ν * pcdMixedLaplacianMatrix T ΓN ψ i j -
        ∫ x, ⟪w x, gradFn (ψ i : H) x⟫_ℝ * fn (ψ j : H) x ∂volΩ := by
  rw [pcdMixedOseenMatrix, SesqForm.gramMatrix_apply, pcdPressureConservativeForm_apply,
    Chapter06.convectionForm_apply]
  rfl

/-- The usual row-test, column-trial convention yields the conservative
pairing on linear combinations of the pressure shapes. -/
theorem pcdMixedOseenMatrix_bilinear [Fintype m] (T : B.TraceFamily) (ΓN : Set V)
    (ν : ℝ) (w : Lp V ⊤ volΩ) (ψ : m → pcdPressureTestSpace T ΓN) (p q : m → ℝ) :
    q ⬝ᵥ (pcdMixedOseenMatrix T ΓN ν w ψ *ᵥ p) =
      pcdPressureConservativeForm Ω ν w
        (∑ j, p j • (ψ j : H)) (∑ i, q i • (ψ i : H)) :=
  SesqForm.dotProduct_gramMatrix_mulVec_real _ _ p q

/-- In the enclosed solenoidal tangent case the entries agree with the
enclosed pressure convection–diffusion matrix. -/
theorem pcdMixedOseenMatrix_eq_enclosed (T : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω) (W : EnclosedPCDWind B) (ν : ℝ)
    (ψ : m → pcdPressureTestSpace T ∅) :
    pcdMixedOseenMatrix T ∅ ν W.toLp ψ =
      pressureConvectionDiffusionMatrix Ω ν W.toLp (fun i => (ψ i : H)) := by
  unfold pcdMixedOseenMatrix
  rw [pcdPressureConservativeForm_eq_enclosed T hd W]
  rfl

/-- On a connected domain with compact Sobolev inclusion and a
positive-measure pressure essential boundary, the conforming pressure
Laplacian is positive definite in a basis of a finite-dimensional subspace. -/
theorem pcdMixedLaplacianMatrix_posDef [Finite m] (T : B.TraceFamily)
    {ΓN : Set V} (hΓN : B.σ ΓN ≠ 0) (hΩ : IsPreconnected (Ω : Set V))
    (hcompact : IsCompactEmbedding
      (fnL ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis 1 2 Ω volume).toLinearMap)
    {P : Submodule ℝ (SobolevEuclidean d 1 2 Ω)} (hP : P ≤ pcdPressureTestSpace T ΓN)
    (φ : Module.Basis m ℝ P) :
    (pcdMixedLaplacianMatrix T ΓN (fun i => ⟨(φ i : H), hP (φ i).property⟩)).PosDef := by
  let := Fintype.ofFinite m
  change (Chapter01.poissonStiffness φ).PosDef
  obtain ⟨C, hC, hnorm⟩ := Chapter01.proposition_1_6 T hΓN hΩ hcompact
  apply Chapter01.poissonStiffness_posDef φ
  intro v hv
  have hp : 0 < ‖(v : H)‖ := norm_pos_iff.mpr fun hz => hv (Subtype.ext hz)
  have hle := (hnorm (v : H) (hP v.property)).2
  by_contra! hn
  exact (not_lt_of_ge (hle.trans (mul_nonpos_of_nonneg_of_nonpos hC.le hn))) hp

end MixedBoundary

end ElmanSilvesterWathen.Chapter09
