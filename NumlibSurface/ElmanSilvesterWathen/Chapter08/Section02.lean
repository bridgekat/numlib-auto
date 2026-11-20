/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section01
import Mathlib.MeasureTheory.Function.Holder
import Numlib.Analysis.Sobolev.EmbeddingDomain

/-!
# Weak steady Navier–Stokes equations

The scalar Sobolev embedding supplies the two (L^4) factors of the convection
form, leaving the differentiated factor in (L^2). The boundary flux identity
is established for (C^1) fields using the surface measure and normal in
`BoundaryData`.

## Scope

* The mixed weak equations use essential velocity traces and zero prescribed natural
  traction. The divergence equation tests the entire scalar (L^2) space.
* The classical flux identity uses full-boundary surface measure. The extension to
  general Sobolev traces and the resulting full Dirichlet frozen coercivity are pending.
* The strong-to-weak implication with a viscosity-scaled traction, existence, and
  small-data uniqueness are pending.
-/

noncomputable section

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 EuclideanSpace MeasureTheory Set TopologicalSpace VectorField
open scoped NNReal ENNReal Gradient InnerProductSpace

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ ((2 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (((2 : ℕ) : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

variable {n : ℕ} (Ω : Opens (FlowSpace n))

-- Pin the existing normed instances for nested continuous linear maps.
-- Open the Chapter08 scope to use the trilinear operator norm in a downstream module.
scoped instance : NormedSpace ℝ (StokesVelocity Ω) := inferInstance
scoped instance : SeminormedAddCommGroup (StokesVelocity Ω →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
scoped instance : NormedSpace ℝ (StokesVelocity Ω →L[ℝ] ℝ) :=
  inferInstance
scoped instance : SeminormedAddCommGroup (StokesVelocity Ω →L[ℝ] StokesVelocity Ω →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
scoped instance : NormedSpace ℝ (StokesVelocity Ω →L[ℝ] StokesVelocity Ω →L[ℝ] ℝ) :=
  inferInstance

/-- A continuous scalar Sobolev embedding, with its action specified on representatives. -/
structure NavierStokesL4Embedding where
  /-- The map from scalar (H^1) to (L^4). -/
  toL4 : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 4 (volume.restrict (Ω : Set (FlowSpace n)))
  /-- The embedding preserves the underlying function almost everywhere. -/
  ae_eq (u : SobolevEuclidean n 1 2 Ω) :
    (toL4 u : FlowSpace n → ℝ) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
      SobolevMultiIndex.fn u

/-- The (L^4) embedding on a two-dimensional Sobolev extension domain. -/
noncomputable def NavierStokesL4Embedding.ofExtensionTwo
    {G : Opens (FlowSpace 2)} (hG : IsSobolevExtensionDomain 2 2 G) :
    NavierStokesL4Embedding G := by
  let hmem := SobolevEuclidean.memLp_fn_of_isSobolevExtensionDomain_of_eq_finrank hG
    (by decide : 2 ≤ (2 : ℕ)) (by norm_num : (2 : ℝ≥0) ≤ 4)
  let L := SobolevMultiIndex.toLpₗ ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    1 2 G volume hmem
  exact ⟨⟨L, (SobolevEuclidean.isContinuousEmbedding_toLp_of_hasSobolevExtension_of_eq hG
    (by decide) (by norm_num : (2 : ℝ≥0) ≤ 4)).continuous⟩, fun u => (hmem u).coeFn_toLp⟩

/-- The (L^4) embedding on a three-dimensional Sobolev extension domain. -/
noncomputable def NavierStokesL4Embedding.ofExtensionThree
    {G : Opens (FlowSpace 3)} (hG : IsSobolevExtensionDomain 3 2 G) :
    NavierStokesL4Embedding G := by
  have hp : (2 : ℝ≥0) < 3 := by norm_num
  have hconj : (6 : ℝ)⁻¹ = (2 : ℝ)⁻¹ - (3 : ℝ)⁻¹ := by norm_num
  have hlo : (2 : ℝ≥0) ≤ 4 := by norm_num
  have hhi : (4 : ℝ≥0) ≤ 6 := by norm_num
  let hmem := SobolevEuclidean.memLp_fn_of_isSobolevExtensionDomain_of_le_of_le hG
    hp (p' := 6) hconj hlo hhi
  let L := SobolevMultiIndex.toLpₗ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    1 2 G volume hmem
  exact ⟨⟨L, (SobolevEuclidean.isContinuousEmbedding_toLp_of_hasSobolevExtension_of_lt
    hG hp (p' := 6) hconj hlo hhi).continuous⟩, fun u => (hmem u).coeFn_toLp⟩

private noncomputable abbrev velocityComponent (i : Fin n) :
    StokesVelocity Ω →L[ℝ] SobolevEuclidean n 1 2 Ω :=
  PiLp.proj 2 (fun _ : Fin n => SobolevEuclidean n 1 2 Ω) i

private noncomputable abbrev velocityPartial (i j : Fin n) :
    StokesVelocity Ω →L[ℝ] StokesPressure Ω :=
  (SobolevMultiIndex.weakDerivL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    1 2 Ω volume (MultiIndexLE.single j)).comp (velocityComponent Ω i)

private instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
    (show (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ by norm_num)
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using h⟩

private noncomputable def convectionComponent (E : NavierStokesL4Embedding Ω) (i j : Fin n) :
    StokesVelocity Ω →L[ℝ] StokesVelocity Ω →L[ℝ] StokesVelocity Ω →L[ℝ] ℝ :=
  let product := ((ContinuousLinearMap.mul ℝ ℝ).holderL
    (volume.restrict (Ω : Set (FlowSpace n))) 4 4 2).bilinearComp
      (E.toL4.comp (velocityComponent Ω j)) (E.toL4.comp (velocityComponent Ω i))
  let pair := (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ (StokesPressure Ω))
    (velocityPartial Ω i j)
  let form := (ContinuousLinearMap.compL ℝ _ _ _ pair).comp product
  (ContinuousLinearMap.flipₗᵢ ℝ (StokesVelocity Ω) (StokesVelocity Ω) ℝ
    ).toContinuousLinearEquiv.toContinuousLinearMap.comp form

/-- **Equation (8.12)** of [elman2014finite]. The convection form on three ambient
(H^1) velocities, continuous and linear separately in each slot. -/
noncomputable def navierStokesConvection (E : NavierStokesL4Embedding Ω) :
    StokesVelocity Ω →L[ℝ] StokesVelocity Ω →L[ℝ] StokesVelocity Ω →L[ℝ] ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, convectionComponent Ω E i j

/-- The component integrals for `navierStokesConvection`. -/
theorem navierStokesConvection_apply (E : NavierStokesL4Embedding Ω)
    (z u v : StokesVelocity Ω) :
    navierStokesConvection Ω E z u v =
      ∑ i : Fin n, ∑ j : Fin n, ∫ x in (Ω : Set (FlowSpace n)),
        SobolevMultiIndex.fn (z j) x * SobolevMultiIndex.weakDeriv (u i) (MultiIndexLE.single j) x *
          SobolevMultiIndex.fn (v i) x := by
  simp only [navierStokesConvection, sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let μ := volume.restrict (Ω : Set (FlowSpace n))
  let product := (ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2 (E.toL4 (z j)) (E.toL4 (v i))
  change ⟪product, velocityPartial Ω i j u⟫_ℝ = _
  rw [L2.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    (E.toL4 (z j)) (E.toL4 (v i)), E.ae_eq (z j), E.ae_eq (v i)] with x hp hz hv
  change product x = E.toL4 (z j) x * E.toL4 (v i) x at hp
  rw [hp, hz, hv, mul_right_comm]
  rfl

/-- **Equation (8.8)** of [elman2014finite]. The fibre of the essential trace. -/
noncomputable def essentialVelocitySpace {σD : Measure (FlowSpace n)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD) (w : StokesBoundaryValues σD) :
    Set (StokesVelocity Ω) := (stokesWeakSpaces Ω traceD w).1

/-- **Equation (8.9)** of [elman2014finite]. The kernel of the essential trace. -/
noncomputable def homogeneousVelocitySpace {σD : Measure (FlowSpace n)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD) :
    Submodule ℝ (StokesVelocity Ω) := traceD.ker

/-- The volume body-force load for zero prescribed natural traction. -/
noncomputable def navierStokesLoad (f : Fin n → StokesPressure Ω) :
    StokesVelocity Ω →L[ℝ] ℝ :=
  ∑ i : Fin n, (Elliptic.load Ω (f i)).comp (velocityComponent Ω i)

/-- The mixed weak system for a continuous momentum load. The pressure is in
$L^2$, and the divergence equation tests every pressure in that space. -/
def IsWeakNavierStokesForLoad (E : NavierStokesL4Embedding Ω) {σD : Measure (FlowSpace n)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD) (w : StokesBoundaryValues σD)
    (ν : ℝ) (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (u : StokesVelocity Ω) (p : StokesPressure Ω) : Prop :=
  u ∈ essentialVelocitySpace Ω traceD w ∧
    (∀ v : homogeneousVelocitySpace Ω traceD,
      ν * stokesVelocityForm Ω u v + navierStokesConvection Ω E u u v -
        stokesPressureForm Ω p v = ℓ v) ∧
    ∀ q : StokesPressure Ω, stokesPressureForm Ω q u = 0

/-- **Equations (8.10)–(8.11)** of [elman2014finite]. For a volume body force
and zero prescribed natural traction, the load is the volume pairing. -/
def IsWeakNavierStokes (E : NavierStokesL4Embedding Ω) {σD : Measure (FlowSpace n)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD) (w : StokesBoundaryValues σD)
    (ν : ℝ) (f : Fin n → StokesPressure Ω) (u : StokesVelocity Ω) (p : StokesPressure Ω) : Prop :=
  IsWeakNavierStokesForLoad Ω E traceD w ν (navierStokesLoad Ω f) u p

/-- The continuity equation is equivalent to vanishing weak divergence in (L^2). -/
theorem navierStokes_continuity_iff (u : StokesVelocity Ω) :
    (∀ q : StokesPressure Ω, stokesPressureForm Ω q u = 0) ↔
      stokesDivergence Ω u = 0 := by
  constructor
  · intro h
    have hself := h (stokesDivergence Ω u)
    change ⟪stokesDivergence Ω u, stokesDivergence Ω u⟫_ℝ = 0 at hself
    rwa [inner_self_eq_zero] at hself
  · intro h q
    change ⟪q, stokesDivergence Ω u⟫_ℝ = 0
    rw [h, inner_zero_right]

/-- **Equation (8.13)** of [elman2014finite]. Homogeneous, weakly solenoidal tests. -/
noncomputable def solenoidalVelocitySpace {σD : Measure (FlowSpace n)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD) :
    Submodule ℝ (StokesVelocity Ω) :=
  homogeneousVelocitySpace Ω traceD ⊓ (stokesDivergence Ω).ker

/-- In **equation (8.13)** of [elman2014finite], solenoidal velocity tests
eliminate the pressure term from the weak momentum equation. -/
theorem IsWeakNavierStokes.momentum_on_solenoidal (E : NavierStokesL4Embedding Ω)
    {σD : Measure (FlowSpace n)}
    {traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD} {w : StokesBoundaryValues σD}
    {ν : ℝ} {f : Fin n → StokesPressure Ω} {u : StokesVelocity Ω} {p : StokesPressure Ω}
    (h : IsWeakNavierStokes Ω E traceD w ν f u p)
    (v : solenoidalVelocitySpace Ω traceD) :
    ν * stokesVelocityForm Ω u v + navierStokesConvection Ω E u u v =
      navierStokesLoad Ω f v := by
  have hv := v.property
  change (v : StokesVelocity Ω) ∈ homogeneousVelocitySpace Ω traceD ∧
    stokesDivergence Ω (v : StokesVelocity Ω) = 0 at hv
  have hp : stokesPressureForm Ω p v = 0 := by
    change ⟪p, stokesDivergence Ω (v : StokesVelocity Ω)⟫_ℝ = 0
    rw [hv.2, inner_zero_right]
  simpa only [hp, sub_zero] using h.2.1 ⟨v, hv.1⟩

/-- **Equation (8.14)** of [elman2014finite]. The frozen form on solenoidal tests. -/
noncomputable def frozenConvectionDiffusionForm (E : NavierStokesL4Embedding Ω)
    {σD : Measure (FlowSpace n)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD) (ν : ℝ)
    (z : solenoidalVelocitySpace Ω traceD) :
    solenoidalVelocitySpace Ω traceD →L[ℝ] solenoidalVelocitySpace Ω traceD →L[ℝ] ℝ :=
  (ν • stokesVelocityForm Ω + navierStokesConvection Ω E z).bilinearComp
    (solenoidalVelocitySpace Ω traceD).subtypeL (solenoidalVelocitySpace Ω traceD).subtypeL

/-- The change of the nonlinear convection term under a velocity perturbation. -/
noncomputable def convectionDifference (E : NavierStokesL4Embedding Ω)
    (u e v : StokesVelocity Ω) : ℝ :=
  navierStokesConvection Ω E (u + e) (u + e) v - navierStokesConvection Ω E u u v

/-- **Equation (8.21)** of [elman2014finite]. Expand the convection difference. -/
theorem equation_8_21 (E : NavierStokesL4Embedding Ω) (u e v : StokesVelocity Ω) :
    convectionDifference Ω E u e v = navierStokesConvection Ω E e e v +
      navierStokesConvection Ω E e u v + navierStokesConvection Ω E u e v := by
  simp only [convectionDifference, map_add, add_apply]
  ring

/-- The smooth representative of the convection integral. -/
noncomputable def classicalConvection (z u v : FlowSpace n → FlowSpace n) : ℝ :=
  ∫ x in (Ω : Set (FlowSpace n)), ⟪transportDeriv z u x, v x⟫_ℝ

/-- **Problem 8.2** of [elman2014finite]. The symmetric part of classical convection
equals the outward flux minus the volume divergence contribution. -/
theorem convection_green (B : BoundaryData Ω) {z u v : FlowSpace n → FlowSpace n}
    (hz : ContDiff ℝ 1 z) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    classicalConvection Ω z u v + classicalConvection Ω z v u =
      -(∫ x in (Ω : Set (FlowSpace n)), ⟪u x, v x⟫_ℝ * EuclideanSpace.div z x) +
        ∫ x, ⟪u x, v x⟫_ℝ * ⟪z x, B.ν x⟫_ℝ ∂B.σ := by
  let φ : FlowSpace n → ℝ := fun x => ⟪u x, v x⟫_ℝ
  have hφ : ContDiff ℝ 1 φ := hu.inner ℝ hv
  let A : FlowSpace n → ℝ := fun x => ⟪transportDeriv z u x, v x⟫_ℝ
  let C : FlowSpace n → ℝ := fun x => ⟪transportDeriv z v x, u x⟫_ℝ
  let D : FlowSpace n → ℝ := fun x => φ x * EuclideanSpace.div z x
  have hA : Continuous A := by
    exact ((hu.continuous_fderiv (by decide)).clm_apply hz.continuous).inner hv.continuous
  have hC : Continuous C := by
    exact ((hv.continuous_fderiv (by decide)).clm_apply hz.continuous).inner hu.continuous
  have hD : Continuous D := hφ.continuous.mul (by
    unfold EuclideanSpace.div
    fun_prop)
  have hpoint (x : FlowSpace n) : EuclideanSpace.div (fun y => φ y • z y) x =
      A x + C x + D x := by
    rw [EuclideanSpace.div_smul_fun (hφ.differentiable (by decide) x)
      (hz.differentiable (by decide) x), inner_gradient_eq_fderiv,
      fderiv_inner_apply ℝ (hu.differentiable (by decide) x) (hv.differentiable (by decide) x)]
    simp only [A, C, D, transportDeriv]
    rw [real_inner_comm (u x)]
    abel
  have h := B.integral_div_eq_of_contDiff (hφ.smul hz)
  rw [show EuclideanSpace.div (φ • z) = A + C + D from funext hpoint] at h
  have intA := B.integrableOn_of_continuousOn hA.continuousOn
  have intC := B.integrableOn_of_continuousOn hC.continuousOn
  have intD := B.integrableOn_of_continuousOn hD.continuousOn
  have hadd : (∫ x in (Ω : Set (FlowSpace n)), (A + C + D) x) =
      (∫ x in (Ω : Set (FlowSpace n)), A x) + (∫ x in (Ω : Set (FlowSpace n)), C x) +
        ∫ x in (Ω : Set (FlowSpace n)), D x := by
    calc
      _ = (∫ x in (Ω : Set (FlowSpace n)), (A + C) x) +
          ∫ x in (Ω : Set (FlowSpace n)), D x := integral_add (intA.add intC) intD
      _ = _ := congrArg (· + _) (integral_add intA intC)
  rw [hadd] at h
  change _ = ∫ x, ⟪φ x • z x, B.ν x⟫_ℝ ∂B.σ at h
  simp only [real_inner_smul_left] at h
  unfold classicalConvection
  change (∫ x in (Ω : Set (FlowSpace n)), A x) + (∫ x in (Ω : Set (FlowSpace n)), C x) =
    -(∫ x in (Ω : Set (FlowSpace n)), D x) + _
  linarith

/-- The classical form is skew when the wind is divergence-free and the boundary
integrand vanishes almost everywhere on the full surface. -/
theorem classicalConvection_skew (B : BoundaryData Ω) {z u v : FlowSpace n → FlowSpace n}
    (hz : ContDiff ℝ 1 z) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hdiv : ∀ x ∈ (Ω : Set (FlowSpace n)), EuclideanSpace.div z x = 0)
    (hboundary : ∀ᵐ x ∂B.σ, ⟪z x, B.ν x⟫_ℝ = 0 ∨ u x = 0 ∨ v x = 0) :
    classicalConvection Ω z u v = -classicalConvection Ω z v u := by
  have hvolume : (∫ x in (Ω : Set (FlowSpace n)), ⟪u x, v x⟫_ℝ * EuclideanSpace.div z x) =
      0 := by
    trans ∫ _ in (Ω : Set (FlowSpace n)), (0 : ℝ)
    · exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx => by rw [hdiv x hx, mul_zero]
    · simp
  have hsurface : (∫ x, ⟪u x, v x⟫_ℝ * ⟪z x, B.ν x⟫_ℝ ∂B.σ) = 0 := by
    trans ∫ _, (0 : ℝ) ∂B.σ
    · apply integral_congr_ae
      filter_upwards [hboundary] with x hx
      rcases hx with hx | hx | hx <;> simp [hx]
    · simp
  have h := convection_green Ω B hz hu hv
  rw [hvolume, hsurface] at h
  linarith

/-- The Sobolev trilinear form agrees with the classical one on smooth representatives. -/
theorem navierStokesConvection_eq_classical (B : BoundaryData Ω) (E : NavierStokesL4Embedding Ω)
    {z u v : FlowSpace n → FlowSpace n} {Z U V : StokesVelocity Ω}
    (hz : ContDiff ℝ 1 z) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hZ : ∀ j, SobolevMultiIndex.fn (Z j) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
      fun x => z x j)
    (hU : ∀ i, SobolevMultiIndex.fn (U i) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
      fun x => u x i)
    (hV : ∀ i, SobolevMultiIndex.fn (V i) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
      fun x => v x i) :
    navierStokesConvection Ω E Z U V = classicalConvection Ω z u v := by
  let F (i j : Fin n) (x : FlowSpace n) :=
    z x j * (fderiv ℝ u x (EuclideanSpace.single j 1)) i * v x i
  have hint (i j : Fin n) : IntegrableOn (F i j) (Ω : Set (FlowSpace n)) := by
    apply B.integrableOn_of_continuousOn
    have hder := (hu.continuous_fderiv (by decide)).clm_apply
      (continuous_const (y := EuclideanSpace.single j (1 : ℝ)))
    exact (((EuclideanSpace.proj j).continuous.comp hz.continuous).mul
      ((EuclideanSpace.proj i).continuous.comp hder) |>.mul
      ((EuclideanSpace.proj i).continuous.comp hv.continuous)).continuousOn
  rw [navierStokesConvection_apply]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∫ x in (Ω : Set (FlowSpace n)), F i j x := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      let proj : FlowSpace n →L[ℝ] ℝ := EuclideanSpace.proj i
      have hU' := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω
        (proj.contDiff.comp_contDiffOn hu.contDiffOn) (hU i) j
      apply integral_congr_ae
      filter_upwards [hZ j, hU', hV i] with x hzx hux hvx
      change _ = z x j * (fderiv ℝ u x (EuclideanSpace.single j 1)) i * v x i
      rw [hzx, hux, hvx]
      have hcoord := (proj.hasFDerivAt.comp x
        (hu.differentiable (by decide) x).hasFDerivAt).fderiv
      change fderiv ℝ (proj ∘ u) x = _ at hcoord
      rw [hcoord]
      rfl
    _ = classicalConvection Ω z u v := by
      simp_rw [← integral_finsetSum Finset.univ (fun j _ => hint _ j)]
      rw [← integral_finsetSum Finset.univ (fun i _ =>
        integrable_finsetSum Finset.univ fun j _ => hint i j)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp [EuclideanSpace.real_inner_eq_sum, transportDeriv_component,
          F, Finset.sum_mul]

/-- The frozen energy equals viscosity times the Dirichlet energy whenever
the diagonal convection term vanishes. -/
theorem frozenConvectionDiffusionForm_self (E : NavierStokesL4Embedding Ω)
    {σD : Measure (FlowSpace n)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD) (ν : ℝ)
    (z u : solenoidalVelocitySpace Ω traceD)
    (h : navierStokesConvection Ω E z u u = 0) :
    frozenConvectionDiffusionForm Ω E traceD ν z u u = ν * stokesVelocityForm Ω u u := by
  change ν * stokesVelocityForm Ω u u + navierStokesConvection Ω E z u u = _
  rw [h, add_zero]

set_option maxHeartbeats 1000000 in
-- The norm bound elaborates the nested Sobolev and product-space operator norms.
/-- **Equation (8.16)** of [elman2014finite]. On a bounded domain, the
Dirichlet Poincaré bound on the component spaces converts the Sobolev operator
bound into a product of gradient norms. -/
theorem equation_8_16 {d : ℕ} {G : Opens (FlowSpace (d + 1))}
    (E : NavierStokesL4Embedding G) (hG : Bornology.IsBounded (G : Set (FlowSpace (d + 1))))
    (V : Submodule ℝ (StokesVelocity G))
    (hV : ∀ v : V, ∀ i, (v : StokesVelocity G) i ∈ SobolevEuclideanZero (d + 1) 1 2 G) :
    ∃ Γ > 0, ∀ z u v : V, |navierStokesConvection G E z u v| ≤
      Γ * Real.sqrt (stokesVelocityForm G z z) * Real.sqrt (stokesVelocityForm G u u) *
        Real.sqrt (stokesVelocityForm G v v) := by
  obtain ⟨c, hc, hcV⟩ := stokesVelocityForm_coercive_of_zeroTraceComponents hG V hV
  let L := (Real.sqrt c)⁻¹
  have hL : 0 < L := inv_pos.mpr (Real.sqrt_pos.2 hc)
  let C := navierStokesConvection G E
  have hgrad (v : V) :
      ‖(v : StokesVelocity G)‖ ≤ L * Real.sqrt (stokesVelocityForm G v v) := by
    have hh := Real.sqrt_le_sqrt (hcV v)
    rw [Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg _)] at hh
    dsimp only [L]
    rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.2 hc), mul_comm]
    exact hh
  refine ⟨max 1 ‖C‖ * L ^ 3, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (pow_pos hL _), fun z u v => ?_⟩
  calc
    |C z u v| = ‖C z u v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖C z‖ * ‖(u : StokesVelocity G)‖ * ‖(v : StokesVelocity G)‖ :=
      ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ ‖C‖ * ‖(z : StokesVelocity G)‖ * ‖(u : StokesVelocity G)‖ *
        ‖(v : StokesVelocity G)‖ := by
      gcongr
      exact C.le_opNorm z
    _ ≤ max 1 ‖C‖ * (L * Real.sqrt (stokesVelocityForm G z z)) *
        (L * Real.sqrt (stokesVelocityForm G u u)) *
        (L * Real.sqrt (stokesVelocityForm G v v)) := by
      gcongr <;> first | exact le_max_right _ _ | exact hgrad _
    _ = _ := by ring

end ElmanSilvesterWathen.Chapter08
