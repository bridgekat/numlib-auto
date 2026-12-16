/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.Section01
import Mathlib.MeasureTheory.Function.Holder
import Numlib.Analysis.Sobolev.Embedding.Domain
import Numlib.Analysis.Sobolev.Compactness
import Numlib.Analysis.Normed.Operator.Compact.Banach
import Numlib.Nonlinear.Newton
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Elman, Silvester and Wathen, Section 8.2: Weak formulation and linearization

The scalar Sobolev embedding supplies the two (L^4) factors of the convection form, leaving the
differentiated factor in (L^2). The boundary flux identity is established for (C^1) fields using the
surface measure and normal in `BoundaryData`. This material accompanies Chapter 8 of
[elman2014finite].

## Implementation notes

* The mixed weak equations use essential velocity traces and zero prescribed natural traction. The
  divergence equation tests the entire scalar (L^2) space.
* The classical flux identity uses full-boundary surface measure. The extension to general Sobolev
  traces and the resulting full Dirichlet frozen coercivity are pending.
* The residual and correction equations use the same affine essential traces as the weak problem.
  Picard's correction is equivalent to a weak Oseen solve.
* Rellich compactness of the scalar embedding gives compactness of the physical convection
  derivative, with the test slot handled by the Banach adjoint.
* The mixed Newton chart identifies the Fréchet derivative on a chosen pressure gauge. Local
  convergence uses a bounded derivative inverse. Strict smallness gives a Picard velocity estimate
  for a supplied solution and Oseen trajectory.
* `Chapter08.StrongToWeak` gives the classical-to-weak implication with the viscosity-scaled
  traction. The companion modules give strict small-data existence and uniqueness through the
  non-strict threshold. Pressure convergence for Picard remains open.

## Not formalized

* **Section 8.2, arbitrary-wind Oseen initialization and additional step-flow results.** These
  require control of the solenoidal Oseen kernel and regularity at reentrant corners.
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

private theorem NavierStokesL4Embedding.isCompactOperator_of_rellich {d : ℕ}
    {Ω : Opens (FlowSpace d)} (E : NavierStokesL4Embedding Ω)
    (h : ∀ u : SobolevEuclidean d 1 2 Ω,
      MemLp (SobolevMultiIndex.fn u) (4 : ℝ≥0) (volume.restrict (Ω : Set (FlowSpace d))))
    (hK : IsCompactEmbedding
      (SobolevMultiIndex.toLpₗ ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis 1 2 Ω volume h)) :
    IsCompactOperator E.toL4 := by
  let L := SobolevMultiIndex.toLpₗ ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis 1 2 Ω volume h
  have hf := hK.isCompactOperator
  change IsCompactOperator L at hf
  have heq : (⇑E.toL4 : SobolevEuclidean d 1 2 Ω → Lp ℝ 4
      (volume.restrict (Ω : Set (FlowSpace d)))) = ⇑L := by
    funext u
    apply Lp.ext
    exact (E.ae_eq u).trans (SobolevMultiIndex.toLpₗ_coeFn h u).symm
  rwa [heq]

/-- Rellich compactness of the physical $H^1$ to $L^4$ inclusion on a
two-dimensional Sobolev extension domain of finite measure. -/
theorem NavierStokesL4Embedding.isCompactOperator_two {Ω : Opens (FlowSpace 2)}
    (E : NavierStokesL4Embedding Ω) (hΩ : IsSobolevExtensionDomainAll 2 Ω)
    (hμ : volume (Ω : Set (FlowSpace 2)) ≠ ⊤) : IsCompactOperator E.toL4 := by
  obtain ⟨hm, hK⟩ := SobolevEuclidean.isCompactEmbedding_toLp_of_le_of_isSobolevExtensionDomainAll
    (p := (2 : ℝ≥0)) (q := (4 : ℝ≥0)) hΩ hμ le_rfl (by norm_num)
  exact E.isCompactOperator_of_rellich hm hK

/-- Rellich compactness of the physical $H^1$ to $L^4$ inclusion on a
three-dimensional Sobolev extension domain of finite measure. -/
theorem NavierStokesL4Embedding.isCompactOperator_three {Ω : Opens (FlowSpace 3)}
    (E : NavierStokesL4Embedding Ω) (hΩ : IsSobolevExtensionDomain 3 2 Ω)
    (hμ : volume (Ω : Set (FlowSpace 3)) ≠ ⊤) : IsCompactOperator E.toL4 := by
  have hd : (2 : ℝ≥0) < 3 := by norm_num
  have hc : ((6 : ℝ≥0) : ℝ)⁻¹ = ((2 : ℝ≥0) : ℝ)⁻¹ - (3 : ℝ)⁻¹ := by norm_num
  have hq : (4 : ℝ≥0) < 6 := by norm_num
  let top : Submodule ℝ (SobolevEuclidean 3 1 2 Ω) := ⊤
  let hm (u : SobolevEuclidean 3 1 2 Ω) :=
    hΩ.memLp_fn_of_le_sobolevConj (p := (2 : ℝ≥0)) (q := (4 : ℝ≥0)) hμ hd hc hq.le
      (⟨u, Submodule.mem_top⟩ : top)
  exact E.isCompactOperator_of_rellich hm
    (SobolevMultiIndex.isCompactEmbedding_toLpₗ_of_top hm
      (SobolevEuclidean.isCompactEmbedding_toLp_of_hasSobolevExtensionOn
        (p := (2 : ℝ≥0)) (q := (4 : ℝ≥0)) hΩ hμ hd hc hq))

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

set_option maxHeartbeats 1800000 in
-- The Sobolev derivative and the two Hölder factors enter a Banach adjoint.
/-- For a fixed wind, the weak convection operator from velocities to velocity
functionals is compact if the scalar Sobolev embedding into $L^4$ is compact.
The compact factor is in the test slot, and Schauder's theorem passes it
to the advected slot. -/
theorem navierStokesConvection_isCompactOperator
    (E : NavierStokesL4Embedding Ω) (hE : IsCompactOperator E.toL4) (z : StokesVelocity Ω) :
    IsCompactOperator (navierStokesConvection Ω E z) := by
  let U := StokesVelocity Ω
  let P := StokesPressure Ω
  let L := Lp ℝ 4 (volume.restrict (Ω : Set (FlowSpace n)))
  let H : L →L[ℝ] L →L[ℝ] P := (ContinuousLinearMap.mul ℝ ℝ).holderL
    (volume.restrict (Ω : Set (FlowSpace n))) 4 4 2
  let A (i : Fin n) : U →L[ℝ] L := E.toL4.comp (velocityComponent Ω i)
  have hA (i : Fin n) : IsCompactOperator (A i) := hE.comp_clm (velocityComponent Ω i)
  let K := compactOperator (RingHom.id ℝ) U (U →L[ℝ] ℝ)
  have hadv (i j : Fin n) : convectionComponent Ω E i j z ∈ K := by
    let T : L →L[ℝ] (U →L[ℝ] ℝ) :=
      (innerSL ℝ (E := P)).bilinearComp (H (A j z)) (velocityPartial Ω i j)
    let B := T.comp (A i)
    have hB : IsCompactOperator B := (hA i).clm_comp T
    have hfac : convectionComponent Ω E i j z =
        B.strongDualMap.comp (NormedSpace.inclusionInDoubleDual ℝ U) := by
      ext u v
      rfl
    rw [hfac]
    exact hB.strongDualMap.comp_clm (NormedSpace.inclusionInDoubleDual ℝ U)
  change navierStokesConvection Ω E z ∈ K
  simp only [navierStokesConvection, sum_apply]
  exact K.sum_mem fun i _ => K.sum_mem fun j _ => hadv i j

set_option maxHeartbeats 1800000 in
-- The component factorization elaborates several nested Sobolev operator spaces.
/-- On a domain with compact scalar $H^1$ to $L^4$ inclusion, convection as a map from
the wind to the bounded bilinear transport form is compact in operator norm. Each wind
component enters the form through its $L^4$ representative. -/
theorem navierStokesConvection_wind_isCompactOperator
    (E : NavierStokesL4Embedding Ω) (hE : IsCompactOperator E.toL4) :
    IsCompactOperator (navierStokesConvection Ω E) := by
  let U := StokesVelocity Ω
  let P := StokesPressure Ω
  let L := Lp ℝ 4 (volume.restrict (Ω : Set (FlowSpace n)))
  let A (i : Fin n) : U →L[ℝ] L := E.toL4.comp (velocityComponent Ω i)
  let H : L →L[ℝ] L →L[ℝ] P := (ContinuousLinearMap.mul ℝ ℝ).holderL
    (volume.restrict (Ω : Set (FlowSpace n))) 4 4 2
  have hcomp (i j : Fin n) : IsCompactOperator (convectionComponent Ω E i j) := by
    let pair := (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ P) (velocityPartial Ω i j)
    let swap := (ContinuousLinearMap.flipₗᵢ ℝ U U ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    let B : L →L[ℝ] U →L[ℝ] P := H.bilinearComp (ContinuousLinearMap.id ℝ L) (A i)
    let T : L →L[ℝ] U →L[ℝ] U →L[ℝ] ℝ :=
      swap.comp ((ContinuousLinearMap.compL ℝ U P (U →L[ℝ] ℝ) pair).comp B)
    have hfactor : convectionComponent Ω E i j = T.comp (A j) := by
      ext z u v
      rfl
    rw [hfactor]
    exact (hE.comp_clm (velocityComponent Ω j)).clm_comp T
  let K := compactOperator (RingHom.id ℝ) U (U →L[ℝ] U →L[ℝ] ℝ)
  change (∑ i : Fin n, ∑ j : Fin n, convectionComponent Ω E i j) ∈ K
  exact K.sum_mem fun i _ ↦ K.sum_mem fun j _ ↦ hcomp i j

set_option maxHeartbeats 1800000 in
-- The nested Sobolev maps in the factorizations require extra elaboration heartbeats.
/-- The linearized convection term is compact when the scalar Sobolev
embedding into $L^4$ is compact. In the wind slot this follows by direct
factorization. In the advected slot, the compact embedding is in the test
function, so Schauder's theorem applies to its Banach adjoint. -/
theorem navierStokesConvection_derivative_isCompactOperator
    (E : NavierStokesL4Embedding Ω) (hE : IsCompactOperator E.toL4) (u : StokesVelocity Ω) :
    IsCompactOperator (navierStokesConvection Ω E u + (navierStokesConvection Ω E).flip u) := by
  let U := StokesVelocity Ω
  let P := StokesPressure Ω
  let L := Lp ℝ 4 (volume.restrict (Ω : Set (FlowSpace n)))
  let H : L →L[ℝ] L →L[ℝ] P := (ContinuousLinearMap.mul ℝ ℝ).holderL
    (volume.restrict (Ω : Set (FlowSpace n))) 4 4 2
  let A (i : Fin n) : U →L[ℝ] L := E.toL4.comp (velocityComponent Ω i)
  have hA (i : Fin n) : IsCompactOperator (A i) := hE.comp_clm (velocityComponent Ω i)
  let K := compactOperator (RingHom.id ℝ) U (U →L[ℝ] ℝ)
  have hwind (i j : Fin n) : (convectionComponent Ω E i j).flip u ∈ K := by
    let m := (innerSL ℝ (E := P)).flip (velocityPartial Ω i j u)
    let T : L →L[ℝ] (U →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ U P ℝ m).comp
        (H.bilinearComp (ContinuousLinearMap.id ℝ L) (A i))
    have hfac : (convectionComponent Ω E i j).flip u = T.comp (A j) := by
      ext z v
      rfl
    rw [hfac]
    exact (hA j).clm_comp T
  have hwindSum : (navierStokesConvection Ω E).flip u ∈ K := by
    have heq : (navierStokesConvection Ω E).flip u =
        ∑ i : Fin n, ∑ j : Fin n, (convectionComponent Ω E i j).flip u := by
      ext z v
      simp only [navierStokesConvection, ContinuousLinearMap.flip_apply, sum_apply]
    rw [heq]
    exact K.sum_mem fun i _ => K.sum_mem fun j _ => hwind i j
  exact (navierStokesConvection_isCompactOperator Ω E hE u).add hwindSum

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

section WeakIteration

variable (E : NavierStokesL4Embedding Ω) {σD : Measure (FlowSpace n)}
variable (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
variable (ν : ℝ) (ℓ : StokesVelocity Ω →L[ℝ] ℝ)

local notation "V₀" => homogeneousVelocitySpace Ω traceD
local notation "a" => stokesVelocityForm Ω
local notation "b" => stokesPressureForm Ω
local notation "c" => navierStokesConvection Ω E

/-- **Section 8.2.2** of [elman2014finite]. The momentum and continuity
residuals of an iterate, as continuous functionals on the two test spaces. -/
noncomputable def navierStokesWeakResidual (u : StokesVelocity Ω) (p : StokesPressure Ω) :
    (V₀ →L[ℝ] ℝ) × (StokesPressure Ω →L[ℝ] ℝ) :=
  ((ℓ - c u u - ν • a u + b p).comp (V₀).subtypeL, -((b).flip u))

/-- Evaluate the momentum residual against a homogeneous velocity test. -/
@[simp]
theorem navierStokesWeakResidual_momentum (u : StokesVelocity Ω) (p : StokesPressure Ω)
    (v : V₀) :
    (navierStokesWeakResidual Ω E traceD ν ℓ u p).1 v =
      ℓ v - c u u v - ν * a u v + b p v := rfl

/-- The continuity residual is the negative divergence pairing of the current velocity. -/
@[simp]
theorem navierStokesWeakResidual_continuity (u : StokesVelocity Ω) (p q : StokesPressure Ω) :
    (navierStokesWeakResidual Ω E traceD ν ℓ u p).2 q = -b q u := rfl

private theorem add_homogeneous_mem_essential {w : StokesBoundaryValues σD}
    {u : StokesVelocity Ω} (hu : u ∈ essentialVelocitySpace Ω traceD w) (e : V₀) :
    u + (e : StokesVelocity Ω) ∈ essentialVelocitySpace Ω traceD w := by
  change traceD u = w at hu
  have he : traceD (e : StokesVelocity Ω) = 0 := e.property
  change traceD (u + (e : StokesVelocity Ω)) = w
  rw [map_add, hu, he, add_zero]

/-- On the affine trace fibre, a vanishing residual is the mixed weak problem. -/
theorem navierStokesWeakResidual_eq_zero_iff {w : StokesBoundaryValues σD}
    {u : StokesVelocity Ω} (hu : u ∈ essentialVelocitySpace Ω traceD w) (p : StokesPressure Ω) :
    navierStokesWeakResidual Ω E traceD ν ℓ u p = 0 ↔
      IsWeakNavierStokesForLoad Ω E traceD w ν ℓ u p := by
  constructor
  · intro h
    refine ⟨hu, fun v => ?_, fun q => ?_⟩
    · have hv := congrArg (fun r : (V₀ →L[ℝ] ℝ) × (StokesPressure Ω →L[ℝ] ℝ) => r.1 v) h
      simp only [navierStokesWeakResidual_momentum, Prod.fst_zero, zero_apply] at hv
      linarith only [hv]
    · have hq := congrArg (fun r : (V₀ →L[ℝ] ℝ) × (StokesPressure Ω →L[ℝ] ℝ) => r.2 q) h
      simpa only [navierStokesWeakResidual_continuity, Prod.snd_zero, zero_apply, neg_eq_zero]
        using hq
  · intro h
    apply Prod.ext
    · ext v
      simp only [navierStokesWeakResidual_momentum, Prod.fst_zero, zero_apply]
      linarith only [h.2.1 v]
    · ext q
      simp [h.2.2 q]

/-- **Equations (8.30)–(8.31)** of [elman2014finite]. The exact weak correction
uses the whole convection difference and recovers a solution after addition. -/
theorem equation_8_30 {w : StokesBoundaryValues σD}
    {u : StokesVelocity Ω} (hu : u ∈ essentialVelocitySpace Ω traceD w)
    (p dp : StokesPressure Ω) (e : V₀) :
    IsWeakNavierStokesForLoad Ω E traceD w ν ℓ (u + (e : StokesVelocity Ω)) (p + dp) ↔
      (∀ v : V₀, convectionDifference Ω E u e v + ν * a e v - b dp v =
        (navierStokesWeakResidual Ω E traceD ν ℓ u p).1 v) ∧
      ∀ q : StokesPressure Ω, b q e = (navierStokesWeakResidual Ω E traceD ν ℓ u p).2 q := by
  have hv (v : V₀) :
      ν * a (u + (e : StokesVelocity Ω)) v + c (u + (e : StokesVelocity Ω))
          (u + (e : StokesVelocity Ω)) v - b (p + dp) v = ℓ v ↔
        convectionDifference Ω E u e v + ν * a e v - b dp v =
          (navierStokesWeakResidual Ω E traceD ν ℓ u p).1 v := by
    simp only [map_add, add_apply, convectionDifference, navierStokesWeakResidual_momentum]
    constructor <;> intro h <;> linarith only [h]
  have hq (q : StokesPressure Ω) :
      b q (u + (e : StokesVelocity Ω)) = 0 ↔
        b q e = (navierStokesWeakResidual Ω E traceD ν ℓ u p).2 q := by
    rw [map_add, navierStokesWeakResidual_continuity, add_comm, eq_neg_iff_add_eq_zero]
  exact ⟨fun h => ⟨fun v => (hv v).mp (h.2.1 v), fun q => (hq q).mp (h.2.2 q)⟩,
    fun h => ⟨add_homogeneous_mem_essential Ω traceD hu e,
      fun v => (hv v).mpr (h.1 v), fun q => (hq q).mpr (h.2 q)⟩⟩

/-- **Equation (8.32)** of [elman2014finite]. The Newton correction keeps both
linear terms of the convection difference and leaves the continuity row exact. -/
def IsNavierStokesNewtonCorrection (u : StokesVelocity Ω) (p : StokesPressure Ω)
    (e : V₀) (dp : StokesPressure Ω) : Prop :=
  (∀ v : V₀, c e u v + c u e v + ν * a e v - b dp v =
    (navierStokesWeakResidual Ω E traceD ν ℓ u p).1 v) ∧
  ∀ q : StokesPressure Ω, b q e = (navierStokesWeakResidual Ω E traceD ν ℓ u p).2 q

/-- **Equation (8.33)** of [elman2014finite]. The Picard correction freezes
the wind at the old velocity. -/
def IsNavierStokesPicardCorrection (u : StokesVelocity Ω) (p : StokesPressure Ω)
    (e : V₀) (dp : StokesPressure Ω) : Prop :=
  (∀ v : V₀, ν * a e v + c u e v - b dp v =
    (navierStokesWeakResidual Ω E traceD ν ℓ u p).1 v) ∧
  ∀ q : StokesPressure Ω, b q e = (navierStokesWeakResidual Ω E traceD ν ℓ u p).2 q

/-- **Equations (8.34)–(8.35)** of [elman2014finite]. The weak Oseen system
with specified frozen wind and the same affine velocity trace as the nonlinear problem. -/
def IsOseenSolution (w : StokesBoundaryValues σD) (z u : StokesVelocity Ω)
    (p : StokesPressure Ω) : Prop :=
  u ∈ essentialVelocitySpace Ω traceD w ∧
    (∀ v : V₀, ν * a u v + c z u v - b p v = ℓ v) ∧
    ∀ q : StokesPressure Ω, b q u = 0

/-- **Equations (8.33)–(8.35)** of [elman2014finite]. The additive Picard
update is exactly an Oseen solve, in which the previous pressure cancels. -/
theorem picardCorrection_iff_oseen {w : StokesBoundaryValues σD}
    {u : StokesVelocity Ω} (hu : u ∈ essentialVelocitySpace Ω traceD w)
    (p dp : StokesPressure Ω) (e : V₀) :
    IsNavierStokesPicardCorrection Ω E traceD ν ℓ u p e dp ↔
      IsOseenSolution Ω E traceD ν ℓ w u (u + (e : StokesVelocity Ω)) (p + dp) := by
  have hm (v : V₀) :
      ν * a e v + c u e v - b dp v = (navierStokesWeakResidual Ω E traceD ν ℓ u p).1 v ↔
        ν * a (u + (e : StokesVelocity Ω)) v + c u (u + (e : StokesVelocity Ω)) v -
          b (p + dp) v = ℓ v := by
    simp only [map_add, add_apply, navierStokesWeakResidual_momentum]
    constructor <;> intro h <;> linarith only [h]
  have hq (q : StokesPressure Ω) : b q e = (navierStokesWeakResidual Ω E traceD ν ℓ u p).2 q ↔
      b q (u + (e : StokesVelocity Ω)) = 0 := by
    rw [map_add, navierStokesWeakResidual_continuity, add_comm, eq_neg_iff_add_eq_zero]
  exact ⟨fun h => ⟨add_homogeneous_mem_essential Ω traceD hu e, fun v => (hm v).mp (h.1 v),
    fun q => (hq q).mp (h.2 q)⟩, fun h =>
      ⟨fun v => (hm v).mpr (h.2.1 v), fun q => (hq q).mpr (h.2.2 q)⟩⟩

/-- An Oseen solution whose wind is its own velocity solves the nonlinear weak system. -/
theorem isOseenSolution_self_iff (w : StokesBoundaryValues σD) (u : StokesVelocity Ω)
    (p : StokesPressure Ω) :
    IsOseenSolution Ω E traceD ν ℓ w u u p ↔ IsWeakNavierStokesForLoad Ω E traceD w ν ℓ u p :=
  Iff.rfl

/-- Expressing the Newton equations in the updated variables eliminates the
previous pressure. The momentum right-hand side gains the old convection term. -/
theorem newtonCorrection_iff_updated_equations {w : StokesBoundaryValues σD}
    {u : StokesVelocity Ω} (hu : u ∈ essentialVelocitySpace Ω traceD w)
    (p dp : StokesPressure Ω) (e : V₀) :
    IsNavierStokesNewtonCorrection Ω E traceD ν ℓ u p e dp ↔
      let U := u + (e : StokesVelocity Ω)
      let P := p + dp
      U ∈ essentialVelocitySpace Ω traceD w ∧
      (∀ v : V₀, c U u v + c u U v + ν * a U v - b P v = ℓ v + c u u v) ∧
      ∀ q : StokesPressure Ω, b q U = 0 := by
  dsimp only
  have hm (v : V₀) :
      c e u v + c u e v + ν * a e v - b dp v =
          (navierStokesWeakResidual Ω E traceD ν ℓ u p).1 v ↔
        c (u + (e : StokesVelocity Ω)) u v + c u (u + (e : StokesVelocity Ω)) v +
          ν * a (u + (e : StokesVelocity Ω)) v - b (p + dp) v = ℓ v + c u u v := by
    simp only [map_add, add_apply, navierStokesWeakResidual_momentum]
    constructor <;> intro h <;> linarith only [h]
  have hq (q : StokesPressure Ω) : b q e = (navierStokesWeakResidual Ω E traceD ν ℓ u p).2 q ↔
      b q (u + (e : StokesVelocity Ω)) = 0 := by
    rw [map_add, navierStokesWeakResidual_continuity, add_comm, eq_neg_iff_add_eq_zero]
  exact ⟨fun h => ⟨add_homogeneous_mem_essential Ω traceD hu e, fun v => (hm v).mp (h.1 v),
    fun q => (hq q).mp (h.2 q)⟩, fun h =>
      ⟨fun v => (hm v).mpr (h.2.1 v), fun q => (hq q).mpr (h.2.2 q)⟩⟩

/-- Changing the old pressure shifts the pressure correction by the opposite
amount, leaving the corrected pair unchanged. This holds before any
invertibility or smallness assumption. -/
theorem newtonCorrection_pressure_shift (u : StokesVelocity Ω) (p dp q : StokesPressure Ω)
    (e : V₀) :
    IsNavierStokesNewtonCorrection Ω E traceD ν ℓ u (p + q) e (dp - q) ↔
      IsNavierStokesNewtonCorrection Ω E traceD ν ℓ u p e dp := by
  unfold IsNavierStokesNewtonCorrection
  simp only [navierStokesWeakResidual_momentum, navierStokesWeakResidual_continuity]
  refine and_congr ?_ Iff.rfl
  constructor <;> intro h v <;> have he := h v <;>
    simp only [map_add, map_sub, add_apply, sub_apply] at he ⊢ <;> linarith only [he]

/-- An exact Newton correction satisfies the mixed error equation whose sole
right-hand side is quadratic in the previous velocity error. -/
theorem newtonCorrection_error_equations {w : StokesBoundaryValues σD}
    {u ustar : StokesVelocity Ω} {p pstar dp : StokesPressure Ω} {e : V₀}
    (hu : u ∈ essentialVelocitySpace Ω traceD w)
    (hstar : IsWeakNavierStokesForLoad Ω E traceD w ν ℓ ustar pstar)
    (h : IsNavierStokesNewtonCorrection Ω E traceD ν ℓ u p e dp) :
    let d := u - ustar
    let δ := u + (e : StokesVelocity Ω) - ustar
    let π := p + dp - pstar
    (∀ v : V₀, c δ u v + c u δ v + ν * a δ v - b π v = c d d v) ∧
      ∀ q : StokesPressure Ω, b q δ = 0 := by
  have he := (newtonCorrection_iff_updated_equations Ω E traceD ν ℓ hu p dp e).1 h
  dsimp only at he ⊢
  constructor
  · intro v
    have h₁ := he.2.1 v
    have h₂ := hstar.2.1 v
    simp only [map_add, map_sub, add_apply, sub_apply] at h₁ ⊢
    linarith only [h₁, h₂]
  · intro q
    rw [map_sub, he.2.2 q, hstar.2.2 q, sub_zero]

end WeakIteration

section SkewConvection

variable (E : NavierStokesL4Embedding Ω)

local notation "c" => navierStokesConvection Ω E

/-- The antisymmetric convection form in the final Chapter 8 discussion of
[elman2014finite]. Its two velocity slots can be tested without imposing
pointwise zero divergence on the wind. The boundary interpretation is
given by the Green identity. -/
noncomputable def navierStokesSkewConvection :
    StokesVelocity Ω →L[ℝ] StokesVelocity Ω →L[ℝ] StokesVelocity Ω →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (c - (ContinuousLinearMap.flipₗᵢ ℝ (StokesVelocity Ω)
    (StokesVelocity Ω) ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp c)

/-- Evaluate the skew form as the antisymmetrized convection pairing. -/
theorem navierStokesSkewConvection_apply (z u v : StokesVelocity Ω) :
    navierStokesSkewConvection Ω E z u v = (c z u v - c z v u) / 2 := by
  change (1 / 2 : ℝ) * (c z u v - c z v u) = _
  ring

set_option maxHeartbeats 600000 in
-- The nested Sobolev continuous linear maps take extra time to elaborate.
/-- The skew form is antisymmetric in the transported velocity and test. -/
theorem navierStokesSkewConvection_skew (z u v : StokesVelocity Ω) :
    navierStokesSkewConvection Ω E z u v = -navierStokesSkewConvection Ω E z v u := by
  rw [navierStokesSkewConvection_apply, navierStokesSkewConvection_apply]
  ring

/-- The skew convection form vanishes with equal advected and test velocities. -/
@[simp]
theorem navierStokesSkewConvection_self (z u : StokesVelocity Ω) :
    navierStokesSkewConvection Ω E z u u = 0 := by
  simp [navierStokesSkewConvection_apply]

/-- In any conforming basis, the skew convection matrix is antisymmetric. -/
theorem navierStokesSkewConvection_matrix_transpose {ι : Type*} (z : StokesVelocity Ω)
    (φ : ι → StokesVelocity Ω) :
    Matrix.transpose ((fun i j => navierStokesSkewConvection Ω E z (φ j) (φ i)) :
      Matrix ι ι ℝ) =
      fun i j => -navierStokesSkewConvection Ω E z (φ j) (φ i) := by
  ext i j
  exact navierStokesSkewConvection_skew Ω E z (φ i) (φ j)

/-- If integration by parts gives the vanishing symmetric part of ordinary
convection, the skew form agrees with that convection value. -/
theorem navierStokesSkewConvection_eq_convection (z u v : StokesVelocity Ω)
    (h : c z u v = -c z v u) :
    navierStokesSkewConvection Ω E z u v = c z u v := by
  rw [navierStokesSkewConvection_apply]
  linarith only [h]

/-- For smooth representatives and zero flux, the antisymmetrized form is
the convective term plus half the volume pairing with the divergence of
the wind. No divergence-free hypothesis is needed. -/
theorem navierStokesSkewConvection_eq_classical_corrected (B : BoundaryData Ω)
    {z u v : FlowSpace n → FlowSpace n} {Z U V : StokesVelocity Ω}
    (hz : ContDiff ℝ 1 z) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hZ : ∀ j, SobolevMultiIndex.fn (Z j) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
      fun x => z x j)
    (hU : ∀ i, SobolevMultiIndex.fn (U i) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
      fun x => u x i)
    (hV : ∀ i, SobolevMultiIndex.fn (V i) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
      fun x => v x i)
    (hflux : ∀ᵐ x ∂B.σ, ⟪z x, B.ν x⟫_ℝ = 0 ∨ u x = 0 ∨ v x = 0) :
    navierStokesSkewConvection Ω E Z U V = classicalConvection Ω z u v +
      (1 / 2) * ∫ x in (Ω : Set (FlowSpace n)), ⟪u x, v x⟫_ℝ * EuclideanSpace.div z x := by
  have hsurface : (∫ x, ⟪u x, v x⟫_ℝ * ⟪z x, B.ν x⟫_ℝ ∂B.σ) = 0 := by
    trans ∫ _, (0 : ℝ) ∂B.σ
    · apply integral_congr_ae
      filter_upwards [hflux] with x h
      rcases h with h | h | h <;> simp [h]
    · simp
  have hg := convection_green Ω B hz hu hv
  rw [hsurface, add_zero] at hg
  rw [navierStokesSkewConvection_apply,
    navierStokesConvection_eq_classical Ω B E hz hu hv hZ hU hV,
    navierStokesConvection_eq_classical Ω B E hz hv hu hZ hV hU]
  linarith only [hg]

end SkewConvection

section QuadraticChart

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
variable [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

private theorem quadraticChart_hasFDerivAt (A : E₁ →L[ℝ] E₂)
    (B : E₁ →L[ℝ] E₁ →L[ℝ] E₂) (x : E₁) :
    HasFDerivAt (fun y => A y + B y y) (A + B x + B.flip x) x := by
  have h := A.hasFDerivAt.add (B.hasFDerivAt.clm_apply (hasFDerivAt_id x))
  have hf : ((A : E₁ → E₂) + fun y => B y (id y)) = (fun y => A y + B y y) := by
    funext y
    rfl
  have hA : A + (B x ∘L ContinuousLinearMap.id ℝ E₁ + B.flip (id x)) =
      A + B x + B.flip x := by
    rw [ContinuousLinearMap.comp_id, id_eq, add_assoc]
  rwa [hf, hA] at h

private theorem quadraticChart_linearization_lipschitz (A : E₁ →L[ℝ] E₂)
    (B : E₁ →L[ℝ] E₁ →L[ℝ] E₂) :
    ∃ L > 0, ∀ x y : E₁, ‖A + B x + B.flip x - (A + B y + B.flip y)‖ ≤ L * ‖x - y‖ := by
  let S := B + B.flip
  refine ⟨‖S‖ + 1, by positivity, fun x y => ?_⟩
  have h : A + B x + B.flip x - (A + B y + B.flip y) = S (x - y) := by
    simp only [S, add_apply, map_sub]
    abel
  rw [h]
  exact (S.le_opNorm (x - y)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

private theorem exact_newton_convergence [CompleteSpace E₁]
    {F : E₁ → E₂} {D : E₁ → E₁ →L[ℝ] E₂} (h₀ : F 0 = 0)
    (J : E₁ ≃L[ℝ] E₂) (hJ : (J : E₁ →L[ℝ] E₂) = D 0)
    (hD : ∀ x, HasFDerivAt F (D x) x) {L : ℝ} (hL : 0 < L)
    (hLip : ∀ x y, ‖D x - D y‖ ≤ L * ‖x - y‖) :
    ∃ δ > 0, ∃ C > 0, ∀ x₀, ‖x₀‖ < δ →
      let it := Newton.iterate F D x₀
      Filter.Tendsto it Filter.atTop (nhds 0) ∧
        ∀ k : ℕ, ‖it (k + 1)‖ ≤ C * ‖it k‖ ^ 2 ∧ D (it k) (it (k + 1) - it k) = -F (it k) := by
  let K := ‖(J.symm : E₂ →L[ℝ] E₁)‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨δ₁, hδ₁, hlimit⟩ := Newton.tendsto_iterate h₀ J hJ one_pos
    (fun x _ => hD x) (fun x _ y _ => hLip x y)
  let δ₂ := min 1 (1 / (2 * K * L))
  have hδ₂ : 0 < δ₂ := lt_min one_pos (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, K * L, mul_pos hK hL, fun x₀ hx₀ => ?_⟩
  have hx₁ : x₀ ∈ Metric.ball 0 δ₁ := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx₀.trans_le (min_le_left _ _)
  have hx₂ : x₀ ∈ Metric.ball 0 δ₂ := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx₀.trans_le (min_le_right _ _)
  refine ⟨hlimit x₀ hx₁, fun k => ?_⟩
  let it := Newton.iterate F D x₀
  obtain ⟨-, ⟨S, hS, -⟩, hquad, -⟩ :=
    Newton.forall_norm_iterate_succ_sub_le_of_mem_ball h₀ J hJ
      (show ‖(J.symm : E₂ →L[ℝ] E₁)‖ ≤ K from le_add_of_nonneg_right zero_le_one)
      (fun x _ => hD x) (fun x _ y _ => hLip x y) hx₂ k
  refine ⟨by simpa only [sub_zero] using hquad, ?_⟩
  change D (it k) (it (k + 1) - it k) = -F (it k)
  have hstep : it (k + 1) = it k - S.symm (F (it k)) := by
    rw [show it (k + 1) = Newton.step F D (it k) from Newton.iterate_succ _ _ _ _,
      Newton.step, ← hS, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe]
  rw [hstep, show it k - S.symm (F (it k)) - it k = -S.symm (F (it k)) by abel, ← hS,
    ContinuousLinearEquiv.coe_coe, map_neg, S.apply_symm_apply]

end QuadraticChart

section WeakNewton

variable (E : NavierStokesL4Embedding Ω) {σD : Measure (FlowSpace n)}
variable (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
variable (Q : Submodule ℝ (StokesPressure Ω)) (ν : ℝ)

local notation "V₀" => homogeneousVelocitySpace Ω traceD
local notation "X" => (V₀ × Q)
local notation "Y" => ((V₀ →L[ℝ] ℝ) × (Q →L[ℝ] ℝ))
local notation "a" => stokesVelocityForm Ω
local notation "b" => stokesPressureForm Ω
local notation "c" => navierStokesConvection Ω E

private noncomputable def velocityInclusion : X →L[ℝ] StokesVelocity Ω :=
  (V₀).subtypeL.comp (ContinuousLinearMap.fst ℝ V₀ Q)

private noncomputable def pressureInclusion : X →L[ℝ] StokesPressure Ω :=
  Q.subtypeL.comp (ContinuousLinearMap.snd ℝ V₀ Q)

private noncomputable def restrictDual {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Submodule ℝ F) : (F →L[ℝ] ℝ) →L[ℝ] S →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ S F ℝ).flip S.subtypeL

/-- The mixed Jacobian in homogeneous velocity coordinates and on the
chosen pressure gauge. The continuity equation tests that same pressure space. -/
noncomputable def navierStokesWeakJacobian (u : StokesVelocity Ω) : X →L[ℝ] Y :=
  let iu := velocityInclusion Ω traceD Q
  let ip := pressureInclusion Ω traceD Q
  let momentum := (ν • a + c u + (c).flip u).comp iu - (b).comp ip
  let continuity := (b).flip.comp iu
  ((restrictDual (V₀)).comp momentum).prod ((restrictDual Q).comp continuity)

/-- The momentum row contains both first-order convection terms. -/
@[simp]
theorem navierStokesWeakJacobian_momentum (u : StokesVelocity Ω) (x : X) (v : V₀) :
    (navierStokesWeakJacobian Ω E traceD Q ν u x).1 v =
      ν * a x.1 v + c u x.1 v + c x.1 u v - b x.2 v := rfl

/-- The continuity row applies the divergence pairing to the velocity correction. -/
@[simp]
theorem navierStokesWeakJacobian_continuity (u : StokesVelocity Ω) (x : X) (q : Q) :
    (navierStokesWeakJacobian Ω E traceD Q ν u x).2 q = b q x.1 := rfl

private noncomputable def restrictBilinear {U W Z T : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (B : U →L[ℝ] U →L[ℝ] W) (ix : Z →L[ℝ] U) (out : W →L[ℝ] T) :
    Z →L[ℝ] Z →L[ℝ] T :=
  ((ContinuousLinearMap.compL ℝ U W T out).comp B).bilinearComp ix ix

private noncomputable def chartConvection : X →L[ℝ] X →L[ℝ] Y :=
  let out : (StokesVelocity Ω →L[ℝ] ℝ) →L[ℝ] Y := (restrictDual (V₀)).prod 0
  restrictBilinear (c) (velocityInclusion Ω traceD Q) out

@[simp]
private theorem chartConvection_momentum (x y : X) (v : V₀) :
    (chartConvection Ω E traceD Q x y).1 v = c x.1 y.1 v := rfl

@[simp]
private theorem chartConvection_continuity (x y : X) (q : Q) :
    (chartConvection Ω E traceD Q x y).2 q = 0 := rfl

/-- The left-hand side minus load in error coordinates around a weak solution.
The linear part is the Jacobian at the reference velocity and the remainder
is exactly quadratic in the velocity error. -/
noncomputable def navierStokesNewtonChart (u : StokesVelocity Ω) (x : X) : Y :=
  navierStokesWeakJacobian Ω E traceD Q ν u x + chartConvection Ω E traceD Q x x

-- Stated by `rfl` so that rewriting avoids generating the equation lemma, which times out.
private theorem navierStokesNewtonChart_apply (u : StokesVelocity Ω) (x : X) :
    navierStokesNewtonChart Ω E traceD Q ν u x =
      navierStokesWeakJacobian Ω E traceD Q ν u x + chartConvection Ω E traceD Q x x := rfl

set_option synthInstance.maxHeartbeats 50000 in
-- The zero map between the mixed space and its dual product needs the operator-space instances.
/-- The Newton chart is centered at the reference solution. -/
@[simp]
theorem navierStokesNewtonChart_zero (u : StokesVelocity Ω) :
    navierStokesNewtonChart Ω E traceD Q ν u 0 = 0 := by
  simp only [navierStokesNewtonChart_apply, map_zero, add_zero]

/-- The chart represents the negative mixed residual on the pressure gauge
when the reference pair is a weak solution. -/
theorem navierStokesNewtonChart_eq_neg_residual {w : StokesBoundaryValues σD}
    {ℓ : StokesVelocity Ω →L[ℝ] ℝ} {u : StokesVelocity Ω} {p : StokesPressure Ω}
    (hs : IsWeakNavierStokesForLoad Ω E traceD w ν ℓ u p) (x : X) :
    let R := navierStokesWeakResidual Ω E traceD ν ℓ (u + x.1) (p + x.2)
    navierStokesNewtonChart Ω E traceD Q ν u x = (-R.1, -(R.2.comp Q.subtypeL)) := by
  dsimp only
  apply Prod.ext
  · ext v
    simp only [navierStokesNewtonChart_apply, Prod.fst_add, add_apply,
      navierStokesWeakJacobian_momentum, chartConvection_momentum, neg_apply,
      navierStokesWeakResidual_momentum, map_add]
    linarith only [hs.2.1 v]
  · ext q
    simp only [navierStokesNewtonChart_apply, Prod.snd_add, add_apply,
      navierStokesWeakJacobian_continuity, chartConvection_continuity, neg_apply,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      navierStokesWeakResidual_continuity, neg_neg, map_add, hs.2.2 q, zero_add, add_zero]

private theorem weakJacobian_eq_chart_linearization (u : StokesVelocity Ω) (x : X) :
    navierStokesWeakJacobian Ω E traceD Q ν (u + x.1) =
      navierStokesWeakJacobian Ω E traceD Q ν u +
        chartConvection Ω E traceD Q x + (chartConvection Ω E traceD Q).flip x := by
  apply ContinuousLinearMap.ext
  intro y
  apply Prod.ext
  · ext v
    simp only [add_apply, Prod.fst_add, ContinuousLinearMap.flip_apply, chartConvection_momentum,
      navierStokesWeakJacobian_momentum, map_add]
    ring
  · ext q
    simp only [add_apply, Prod.snd_add, ContinuousLinearMap.flip_apply, chartConvection_continuity,
      navierStokesWeakJacobian_continuity, add_zero]

/-- The mixed Jacobian is the Fréchet derivative of the weak chart residual. -/
theorem hasFDerivAt_navierStokesNewtonChart (u : StokesVelocity Ω) (x : X) :
    HasFDerivAt (navierStokesNewtonChart Ω E traceD Q ν u)
      (navierStokesWeakJacobian Ω E traceD Q ν (u + x.1)) x := by
  rw [weakJacobian_eq_chart_linearization]
  exact quadraticChart_hasFDerivAt (navierStokesWeakJacobian Ω E traceD Q ν u)
    (chartConvection Ω E traceD Q) x

/-- The chart Jacobian, written as a constant mixed operator plus an affine
variation in the velocity coordinates. -/
noncomputable def navierStokesNewtonChartDerivative (u : StokesVelocity Ω) (x : X) :
    X →L[ℝ] Y :=
  navierStokesWeakJacobian Ω E traceD Q ν u +
    chartConvection Ω E traceD Q x + (chartConvection Ω E traceD Q).flip x

/-- In the affine chart the derivative is the weak Jacobian at the actual velocity. -/
theorem navierStokesNewtonChartDerivative_eq (u : StokesVelocity Ω) (x : X) :
    navierStokesNewtonChartDerivative Ω E traceD Q ν u x =
      navierStokesWeakJacobian Ω E traceD Q ν (u + x.1) :=
  (weakJacobian_eq_chart_linearization Ω E traceD Q ν u x).symm

private theorem continuity_of_gauge {u : StokesVelocity Ω} (hu : stokesDivergence Ω u ∈ Q)
    (h : ∀ q : Q, b q u = 0) : ∀ q : StokesPressure Ω, b q u = 0 := by
  have hh := h ⟨stokesDivergence Ω u, hu⟩
  change ⟪stokesDivergence Ω u, stokesDivergence Ω u⟫_ℝ = 0 at hh
  exact (navierStokes_continuity_iff Ω u).2 (inner_self_eq_zero.mp hh)

set_option maxHeartbeats 600000 in
-- The rows are evaluated in a product of dual spaces of Sobolev subspaces.
/-- If the homogeneous velocity variations have divergence in the pressure
gauge, the gauged Newton correction is equivalent to the full weak correction.
For the mean-zero pressure space this condition expresses zero total normal flux. -/
theorem weakJacobian_apply_eq_neg_chart_iff {w : StokesBoundaryValues σD}
    {ℓ : StokesVelocity Ω →L[ℝ] ℝ} {u : StokesVelocity Ω} {p : StokesPressure Ω}
    (hs : IsWeakNavierStokesForLoad Ω E traceD w ν ℓ u p)
    (hdiv : ∀ e : V₀, stokesDivergence Ω e ∈ Q) (x e : X) :
    navierStokesWeakJacobian Ω E traceD Q ν (u + x.1) e =
        -navierStokesNewtonChart Ω E traceD Q ν u x ↔
      IsNavierStokesNewtonCorrection Ω E traceD ν ℓ (u + x.1) (p + x.2) e.1 e.2 := by
  let R := navierStokesWeakResidual Ω E traceD ν ℓ (u + x.1) (p + x.2)
  have hR : -navierStokesNewtonChart Ω E traceD Q ν u x = (R.1, R.2.comp Q.subtypeL) := by
    rw [navierStokesNewtonChart_eq_neg_residual Ω E traceD Q ν hs]
    change (-(-R.1), -(-(R.2.comp Q.subtypeL))) = _
    rw [neg_neg, neg_neg]
  rw [hR]
  constructor
  · intro h
    constructor
    · intro v
      have hh := congrArg (fun w : Y => w.1 v) h
      change (navierStokesWeakJacobian Ω E traceD Q ν (u + x.1) e).1 v = R.1 v at hh
      rw [navierStokesWeakJacobian_momentum] at hh
      linarith only [hh]
    · have hzero := (navierStokes_continuity_iff Ω u).1 hs.2.2
      have hd : stokesDivergence Ω (u + (x.1 : StokesVelocity Ω) + e.1) ∈ Q := by
        rw [map_add, map_add, hzero, zero_add]
        exact Q.add_mem (hdiv x.1) (hdiv e.1)
      have hg (q : Q) : b q (u + (x.1 : StokesVelocity Ω) + e.1) = 0 := by
        have hh := congrArg (fun w : Y => w.2 q) h
        change (navierStokesWeakJacobian Ω E traceD Q ν (u + x.1) e).2 q =
          R.2 (q : StokesPressure Ω) at hh
        rw [navierStokesWeakJacobian_continuity] at hh
        change b q e.1 = -b q (u + (x.1 : StokesVelocity Ω)) at hh
        rw [map_add, hh, add_neg_cancel]
      intro q
      have hq := continuity_of_gauge Ω Q hd hg q
      rw [map_add] at hq
      change b q e.1 = -b q (u + (x.1 : StokesVelocity Ω))
      linarith only [hq]
  · rintro ⟨hm, hc⟩
    apply Prod.ext
    · ext v
      change (navierStokesWeakJacobian Ω E traceD Q ν (u + x.1) e).1 v = R.1 v
      rw [navierStokesWeakJacobian_momentum]
      exact (by linarith only [hm v])
    · ext q
      change (navierStokesWeakJacobian Ω E traceD Q ν (u + x.1) e).2 q = R.2 q
      rw [navierStokesWeakJacobian_continuity]
      exact hc q

/-- **Equation (8.29)** of [elman2014finite]. A Reynolds-parameterized family
of weak solutions is nonsingular when the mixed derivative at each point
is a bounded isomorphism on the chosen pressure gauge. The pressure space
requires a separate identification with the physical constant-pressure quotient. -/
def IsNonsingularNavierStokesBranch (w : StokesBoundaryValues σD)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (I : Set ℝ)
    (u : ℝ → StokesVelocity Ω) (p : ℝ → StokesPressure Ω) : Prop :=
  ∀ R ∈ I, 0 < R ∧ p R ∈ Q ∧
    IsWeakNavierStokesForLoad Ω E traceD w R⁻¹ ℓ (u R) (p R) ∧
    ∃ J : X ≃L[ℝ] Y, (J : X →L[ℝ] Y) = navierStokesWeakJacobian Ω E traceD Q R⁻¹ (u R)

set_option maxHeartbeats 1600000 in
-- Equality is checked on both rows in a product of dual spaces of Sobolev subspaces.
/-- On the chosen pressure gauge, an injective mixed Jacobian already
suffices for the Newton correction at a weak solution to be zero. -/
theorem newtonCorrection_eq_zero_of_nonsingular {w : StokesBoundaryValues σD}
    {ℓ : StokesVelocity Ω →L[ℝ] ℝ} {u : StokesVelocity Ω} {p : StokesPressure Ω}
    (hs : IsWeakNavierStokesForLoad Ω E traceD w ν ℓ u p)
    (hinj : Function.Injective (navierStokesWeakJacobian Ω E traceD Q ν u))
    (e : X) (he : IsNavierStokesNewtonCorrection Ω E traceD ν ℓ u p e.1 e.2) : e = 0 := by
  have hr := (navierStokesWeakResidual_eq_zero_iff Ω E traceD ν ℓ hs.1 p).2 hs
  apply hinj
  rw [map_zero]
  apply Prod.ext
  · ext v
    rw [Prod.fst_zero, navierStokesWeakJacobian_momentum, zero_apply]
    have h := he.1 v
    rw [hr, Prod.fst_zero, zero_apply] at h
    linarith only [h]
  · ext q
    rw [Prod.snd_zero, navierStokesWeakJacobian_continuity, zero_apply]
    have h := he.2 q
    rw [hr, Prod.snd_zero, zero_apply] at h
    exact h

set_option maxHeartbeats 1600000 in
-- The Newton theorem is instantiated at a product of Sobolev subspaces and its dual.
/-- Local quadratic convergence of the mixed weak Newton iteration at a
nonsingular solution. The chart uses a homogeneous velocity correction and a
closed pressure gauge. Every computed step solves the actual mixed equations. -/
theorem navierStokes_newton_local_quadratic {w : StokesBoundaryValues σD}
    {ℓ : StokesVelocity Ω →L[ℝ] ℝ} {u : StokesVelocity Ω} {p : StokesPressure Ω}
    (hs : IsWeakNavierStokesForLoad Ω E traceD w ν ℓ u p)
    (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ e : V₀, stokesDivergence Ω e ∈ Q)
    (J : X ≃L[ℝ] Y) (hJ : (J : X →L[ℝ] Y) = navierStokesWeakJacobian Ω E traceD Q ν u) :
    ∃ δ > 0, ∃ C > 0, ∀ x₀ : X, ‖x₀‖ < δ →
      let it := Newton.iterate (navierStokesNewtonChart Ω E traceD Q ν u)
        (navierStokesNewtonChartDerivative Ω E traceD Q ν u) x₀
      Filter.Tendsto it Filter.atTop (nhds 0) ∧
        ∀ k : ℕ, ‖it (k + 1)‖ ≤ C * ‖it k‖ ^ 2 ∧
          IsNavierStokesNewtonCorrection Ω E traceD ν ℓ (u + (it k).1) (p + (it k).2)
            (it (k + 1) - it k).1 (it (k + 1) - it k).2 := by
  let : CompleteSpace V₀ := traceD.isClosed_ker.completeSpace_coe
  let : CompleteSpace Q := hQ.completeSpace_coe
  let F := navierStokesNewtonChart Ω E traceD Q ν u
  let D := navierStokesNewtonChartDerivative Ω E traceD Q ν u
  have h₀ : F 0 = 0 := navierStokesNewtonChart_zero Ω E traceD Q ν u
  have hJ₀ : (J : X →L[ℝ] Y) = D 0 := by
    change (J : X →L[ℝ] Y) = navierStokesNewtonChartDerivative Ω E traceD Q ν u 0
    rw [navierStokesNewtonChartDerivative_eq Ω E traceD Q ν u 0]
    simpa only [Prod.fst_zero, Submodule.coe_zero, add_zero] using hJ
  have hD (x : X) : HasFDerivAt F (D x) x :=
    quadraticChart_hasFDerivAt (navierStokesWeakJacobian Ω E traceD Q ν u)
      (chartConvection Ω E traceD Q) x
  obtain ⟨L, hL, hLip⟩ := quadraticChart_linearization_lipschitz
    (navierStokesWeakJacobian Ω E traceD Q ν u) (chartConvection Ω E traceD Q)
  obtain ⟨δ, hδ, C, hC, hb⟩ := exact_newton_convergence h₀ J hJ₀ hD hL hLip
  refine ⟨δ, hδ, C, hC, fun x₀ hx₀ => ?_⟩
  let it := Newton.iterate F D x₀
  obtain ⟨hlim, hstep⟩ := hb x₀ hx₀
  refine ⟨hlim, fun k => ⟨(hstep k).1, ?_⟩⟩
  apply (weakJacobian_apply_eq_neg_chart_iff Ω E traceD Q ν hs hdiv (it k)
    (it (k + 1) - it k)).1
  rw [← navierStokesNewtonChartDerivative_eq Ω E traceD Q ν u (it k)]
  exact (hstep k).2

end WeakNewton

section PicardConvergence

variable (E : NavierStokesL4Embedding Ω) {σD : Measure (FlowSpace n)}
variable (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
variable (ν : ℝ) (ℓ : StokesVelocity Ω →L[ℝ] ℝ)

local notation "V₀" => homogeneousVelocitySpace Ω traceD
local notation "Vσ" => solenoidalVelocitySpace Ω traceD
local notation "a" => stokesVelocityForm Ω
local notation "b" => stokesPressureForm Ω
local notation "c" => navierStokesConvection Ω E

/-- The gradient seminorm, which is a norm on homogeneous Dirichlet velocities. -/
noncomputable def navierStokesVelocityGradientNorm (u : StokesVelocity Ω) : ℝ :=
  Real.sqrt (a u u)

local notation "g" => navierStokesVelocityGradientNorm Ω

private theorem gradientNorm_nonneg (u : StokesVelocity Ω) : 0 ≤ g u := Real.sqrt_nonneg _

private theorem gradientNorm_sq (u : StokesVelocity Ω) : g u ^ 2 = a u u :=
  Real.sq_sqrt (stokesVelocityForm_self_nonneg Ω u)

private theorem oseen_momentum_solenoidal {w : StokesBoundaryValues σD}
    {z y : StokesVelocity Ω} {p : StokesPressure Ω}
    (h : IsOseenSolution Ω E traceD ν ℓ w z y p) (v : Vσ) :
    ν * a y v + c z y v = ℓ v := by
  have hp : b p v = 0 := by
    have hd : stokesDivergence Ω (v : StokesVelocity Ω) = 0 := v.property.2
    change ⟪p, stokesDivergence Ω (v : StokesVelocity Ω)⟫_ℝ = 0
    rw [hd, inner_zero_right]
  simpa only [hp, sub_zero] using h.2.1 ⟨v, v.property.1⟩

/-- A pressure-independent energy bound for a solenoidal Oseen solve. -/
theorem oseen_gradientNorm_le {ν : ℝ} (hν : 0 < ν) {F : ℝ} (hF₀ : 0 ≤ F)
    (hforce : ∀ v : Vσ, |ℓ v| ≤ F * g v)
    (hskew : ∀ z v : Vσ, c z v v = 0)
    {z y : Vσ} {p : StokesPressure Ω} (h : IsOseenSolution Ω E traceD ν ℓ 0 z y p) :
    g y ≤ F / ν := by
  have henergy := oseen_momentum_solenoidal Ω E traceD ν ℓ h y
  rw [hskew z y, add_zero, ← gradientNorm_sq] at henergy
  rcases (gradientNorm_nonneg Ω y).eq_or_lt with hy | hy
  · rw [← hy]
    exact div_nonneg hF₀ hν.le
  have hb : (ν * g y) * g y ≤ F * g y := by
    calc
      _ = ℓ y := by linear_combination henergy
      _ ≤ |ℓ y| := le_abs_self _
      _ ≤ _ := hforce y
  exact (le_div_iff₀ hν).2 (by
    rw [mul_comm]
    exact le_of_mul_le_mul_right hb hy)

set_option maxHeartbeats 700000 in
-- Expanding the Sobolev bilinear forms and coercions requires extra elaboration time.
/-- The gradient norm contracts toward a steady solution at the source's
small-data rate, for any solenoidal old velocity and corresponding Oseen solve. -/
theorem oseen_picard_gradient_error_le {ν : ℝ} (hν : 0 < ν)
    {Γ F : ℝ} (hΓ : 0 ≤ Γ) (hF₀ : 0 ≤ F)
    (hforce : ∀ v : Vσ, |ℓ v| ≤ F * g v)
    (hskew : ∀ z v : Vσ, c z v v = 0)
    (hconv : ∀ z u v : Vσ, |c z u v| ≤ Γ * g z * g u * g v)
    {z y u : Vσ} {p pstar : StokesPressure Ω}
    (hs : IsWeakNavierStokesForLoad Ω E traceD 0 ν ℓ u pstar)
    (hy : IsOseenSolution Ω E traceD ν ℓ 0 z y p) :
    g (y - u : Vσ) ≤ (Γ * F / ν ^ 2) * g (z - u : Vσ) := by
  let e := y - u
  let d := z - u
  have hs' : IsOseenSolution Ω E traceD ν ℓ 0 u u pstar :=
    (isOseenSolution_self_iff Ω E traceD ν ℓ 0 u pstar).2 hs
  have hgu := oseen_gradientNorm_le Ω E traceD ℓ hν hF₀ hforce hskew hs'
  have h₁ := oseen_momentum_solenoidal Ω E traceD ν ℓ hy e
  have h₂ := oseen_momentum_solenoidal Ω E traceD ν ℓ hs' e
  have ha : a e e = a y e - a u e := by
    change a ((y : StokesVelocity Ω) - (u : StokesVelocity Ω)) e = _
    rw [map_sub, sub_apply]
  have hc₁ : c z e e = c z y e - c z u e := by
    change c z ((y : StokesVelocity Ω) - (u : StokesVelocity Ω)) e = _
    rw [map_sub, sub_apply]
  have hc₂ : c d u e = c z u e - c u u e := by simp [d, map_sub]
  have hid : ν * a e e + c d u e = 0 := by
    rw [ha, hc₂]
    have hzero := hskew z e
    rw [hc₁] at hzero
    linarith only [h₁, h₂, hzero]
  change g e ≤ _ * g d
  rcases (gradientNorm_nonneg Ω e).eq_or_lt with he | he
  · rw [← he]
    exact mul_nonneg (div_nonneg (mul_nonneg hΓ hF₀) (sq_nonneg ν)) (gradientNorm_nonneg Ω d)
  have hineq : (ν * g e) * g e ≤ (Γ * g d * g u) * g e := by
    calc
      _ = ν * a e e := calc
        _ = ν * g e ^ 2 := by ring
        _ = _ := congrArg (ν * ·) (gradientNorm_sq Ω (e : StokesVelocity Ω))
      _ = -(c d u e) := eq_neg_iff_add_eq_zero.2 hid
      _ ≤ |c d u e| := neg_le_abs _
      _ ≤ _ := hconv d u e
  have hlin := le_of_mul_le_mul_right hineq he
  have hbound := hlin.trans (mul_le_mul_of_nonneg_left hgu
    (mul_nonneg hΓ (gradientNorm_nonneg Ω d)))
  rw [show (Γ * F / ν ^ 2) * g d = (Γ * g d * (F / ν)) / ν by ring]
  apply (le_div_iff₀ hν).2
  simpa only [mul_comm (g e) ν] using hbound

/-- In the strict small-data case, every exact Oseen trajectory from a
solenoidal initial velocity converges geometrically to the steady velocity.
The theorem assumes the steady weak pair and the existence of the Oseen
trajectory. Poincaré coercivity converts the gradient estimate to
convergence in the ambient Sobolev norm. -/
theorem navierStokes_picard_global_of_strictSmallData {ν : ℝ} (hν : 0 < ν)
    {Γ F α : ℝ} (hΓ : 0 ≤ Γ) (hF₀ : 0 ≤ F) (hsmall : Γ * F < ν ^ 2)
    (hα : 0 < α) (hcoercive : ∀ v : Vσ, α * ‖v‖ ^ 2 ≤ a v v)
    (hforce : ∀ v : Vσ, |ℓ v| ≤ F * g v)
    (hskew : ∀ z v : Vσ, c z v v = 0)
    (hconv : ∀ z u v : Vσ, |c z u v| ≤ Γ * g z * g u * g v)
    {u : Vσ} {pstar : StokesPressure Ω}
    (hs : IsWeakNavierStokesForLoad Ω E traceD 0 ν ℓ u pstar)
    (U : ℕ → Vσ) (P : ℕ → StokesPressure Ω)
    (hstep : ∀ k, IsOseenSolution Ω E traceD ν ℓ 0 (U k) (U (k + 1)) (P (k + 1))) :
    (∀ k, g (U k - u : Vσ) ≤ (Γ * F / ν ^ 2) ^ k * g (U 0 - u : Vσ)) ∧
      Filter.Tendsto U Filter.atTop (nhds u) := by
  let ρ := Γ * F / ν ^ 2
  have hρ₀ : 0 ≤ ρ := div_nonneg (mul_nonneg hΓ hF₀) (sq_nonneg ν)
  have hρ₁ : ρ < 1 := (div_lt_one (pow_pos hν 2)).2 hsmall
  have hg (k : ℕ) : g (U k - u : Vσ) ≤ ρ ^ k * g (U 0 - u : Vσ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ ρ * g (U k - u : Vσ) :=
          oseen_picard_gradient_error_le Ω E traceD ℓ hν hΓ hF₀ hforce hskew hconv hs (hstep k)
        _ ≤ ρ * (ρ ^ k * g (U 0 - u : Vσ)) := mul_le_mul_of_nonneg_left ih hρ₀
        _ = _ := by rw [pow_succ]; ring
  refine ⟨hg, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have hb (k : ℕ) : ‖U k - u‖ ≤ ρ ^ k * (g (U 0 - u : Vσ) / Real.sqrt α) := by
    have h := Real.sqrt_le_sqrt (hcoercive (U k - u))
    rw [Real.sqrt_mul hα.le, Real.sqrt_sq (norm_nonneg _)] at h
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (Real.sqrt_pos.2 hα)).2
    rw [mul_comm ‖U k - u‖]
    calc
      _ ≤ g (U k - u : Vσ) := h
      _ ≤ ρ ^ k * g (U 0 - u : Vσ) := hg k
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).mul_const
    (g (U 0 - u : Vσ) / Real.sqrt α)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using hlim) (fun _ => norm_nonneg _) hb

end PicardConvergence

end ElmanSilvesterWathen.Chapter08
