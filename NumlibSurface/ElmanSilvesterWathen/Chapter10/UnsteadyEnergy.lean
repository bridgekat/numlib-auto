/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section02

/-!
# Elman, Silvester and Wathen, Chapter 10: Homogeneous Dirichlet energy class and convection cancellation

The weak divergence identity tests an $L^2$ velocity against compactly supported gradients.
Compactly supported smooth approximation of the advected velocity gives energy cancellation for an
$H^1$ wind with zero weak divergence. The ordinary Sobolev convection pairing is used throughout.
This material accompanies Chapter 10 of [elman2014finite].
-/

noncomputable section

namespace ElmanSilvesterWathen.Chapter10

open Chapter03 Chapter08 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace ContDiff Distributions Topology Chapter08

variable {d : ℕ} (Ω : Opens (FlowSpace d))

local notation "μΩ" => volume.restrict (Ω : Set (FlowSpace d))
local notation "H" => SobolevEuclidean d 1 2 Ω
local notation "V" => StokesVelocity Ω
local notation "D" => stokesDivergence Ω

/-- A spatial $L^2$ velocity has zero distributional divergence when its
pairing with every compactly supported smooth gradient vanishes. -/
def DistributionallySolenoidal (v : VelocityL2 Ω) : Prop :=
  ∀ φ : 𝓓(Ω, ℝ), (∑ j : Fin d,
    ∫ x in (Ω : Set (FlowSpace d)), v j x * fderiv ℝ φ x (EuclideanSpace.single j 1)) = 0

/-- The test integrals defining distributional divergence are finite for every
spatial $L^2$ velocity. -/
theorem integrable_velocityL2_testDerivative (v : VelocityL2 Ω) (φ : 𝓓(Ω, ℝ)) (j : Fin d) :
    Integrable (fun x => v j x * fderiv ℝ φ x (EuclideanSpace.single j 1)) μΩ :=
  (Lp.memLp (v j)).integrable_mul ((φ.fderivApply (EuclideanSpace.single j 1)).memLp 2 μΩ)

/-- The velocity class motivated by (10.12) of [elman2014finite]. On $(0,\tau)$
the trajectory is square integrable in the componentwise $H^1_0$ space,
essentially bounded in spatial $L^2$, and solenoidal almost everywhere.
The separate initial datum is an $L^2$ field with zero distributional divergence. -/
def kineticEnergy_weak_solution_class (τ : ℝ) (u : ℝ → V) (initial : VelocityL2 Ω) : Prop :=
  let μ := volume.restrict (Ioo 0 τ)
  0 < τ ∧ MemLp u 2 μ ∧ MemLp (fun t => velocityToL2 Ω (u t)) ⊤ μ ∧
    (∀ᵐ t ∂μ, (∀ j : Fin d, u t j ∈ SobolevEuclideanZero d 1 2 Ω) ∧ D (u t) = 0) ∧
    DistributionallySolenoidal Ω initial

/-- Membership in the finite-energy class makes the viscous dissipation
integrable on the time interval in (10.12). -/
theorem kineticEnergy_weak_solution_class.dissipation_integrable
    {τ : ℝ} {u : ℝ → V} {initial : VelocityL2 Ω}
    (h : kineticEnergy_weak_solution_class Ω τ u initial) :
    Integrable (fun t => stokesVelocityForm Ω (u t) (u t)) (volume.restrict (Ioo 0 τ)) := by
  let A := stokesVelocityForm Ω
  let μ := volume.restrict (Ioo 0 τ)
  have hu : MemLp u 2 μ := h.2.1
  have hdom : Integrable (fun t => ‖u t‖ * ‖u t‖) μ := hu.norm.integrable_mul hu.norm
  have hA : Continuous (fun v : V => A v v) := A.continuous.clm_apply continuous_id
  refine (hdom.const_mul ‖A‖).mono'
    (hA.comp_aestronglyMeasurable hu.aestronglyMeasurable) ?_
  filter_upwards [] with t
  calc
    ‖A (u t) (u t)‖ ≤ ‖A (u t)‖ * ‖u t‖ := (A (u t)).le_opNorm _
    _ ≤ (‖A‖ * ‖u t‖) * ‖u t‖ :=
      mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
    _ = ‖A‖ * (‖u t‖ * ‖u t‖) := mul_assoc _ _ _

private theorem weakDeriv_test_identity (u : H) (φ : 𝓓(Ω, ℝ)) (j : Fin d) :
    (∫ x in (Ω : Set (FlowSpace d)), fn u x * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
      -(∫ x in (Ω : Set (FlowSpace d)), φ x * weakDeriv u (MultiIndexLE.single j) x) := by
  have h := (SobolevEuclidean.hasWeakIteratedLineDerivOn_fn_single u j).integral_smul_eq φ
  simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, pow_one, neg_one_smul,
    smul_eq_mul, neg_one_mul, mul_comm] using h

private theorem sum_test_gradient_eq_zero {z : V} (hz : D z = 0) (φ : 𝓓(Ω, ℝ)) :
    (∑ j : Fin d, ∫ x in (Ω : Set (FlowSpace d)),
      fn (z j) x * fderiv ℝ φ x (EuclideanSpace.single j 1)) = 0 := by
  simp_rw [weakDeriv_test_identity Ω, Finset.sum_neg_distrib]
  have hint (j : Fin d) : Integrable (fun x => φ x * weakDeriv (z j)
      (MultiIndexLE.single j) x) μΩ :=
    (φ.memLp 2 μΩ).integrable_mul (Lp.memLp (weakDeriv (z j) (MultiIndexLE.single j)))
  rw [neg_eq_zero, ← integral_finsetSum Finset.univ (fun j _ => hint j)]
  have hsum : (fun x => ∑ j : Fin d, weakDeriv (z j) (MultiIndexLE.single j) x) =ᵐ[μΩ] 0 := by
    rw [stokesDivergence_apply] at hz
    have he := Lp.coeFn_finsetSum Finset.univ fun j : Fin d =>
      weakDeriv (z j) (MultiIndexLE.single j)
    rw [hz] at he
    filter_upwards [he, Lp.coeFn_zero ℝ 2 μΩ] with x hx hzero
    simpa only [Finset.sum_apply] using hx.symm.trans hzero
  calc
    _ = ∫ _ in (Ω : Set (FlowSpace d)), (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [hsum] with x hx
      rw [← Finset.mul_sum, hx, Pi.zero_apply, mul_zero]
    _ = _ := integral_zero _ _

/-- Zero weak divergence in $H^1$ implies distributional divergence zero
for the corresponding $L^2$ field, including when it is used as initial data. -/
theorem distributionallySolenoidal_velocityToL2 {z : V} (hz : D z = 0) :
    DistributionallySolenoidal Ω (velocityToL2 Ω z) := by
  intro φ
  refine Eq.trans ?_ (sum_test_gradient_eq_zero Ω hz φ)
  refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
  change (fun x => (weakDeriv (z j) 0 : FlowSpace d → ℝ) x *
    fderiv ℝ φ x (EuclideanSpace.single j 1)) =ᵐ[μΩ] _
  rfl

private theorem testVelocity_convection_self (E : NavierStokesL4Embedding Ω) {z v : V}
    (hz : D z = 0) (φ : Fin d → 𝓓(Ω, ℝ)) (hφ : ∀ i, fn (v i) =ᵐ[μΩ] φ i) :
    navierStokesConvection Ω E z v v = 0 := by
  rw [navierStokesConvection_apply]
  apply Finset.sum_eq_zero
  intro i _
  let ψ := (φ i).mulContDiff (φ i).contDiff
  have htest := sum_test_gradient_eq_zero Ω hz ψ
  have hf (x : FlowSpace d) (j : Fin d) :
      fderiv ℝ ψ x (EuclideanSpace.single j 1) =
        2 * (fderiv ℝ (φ i) x (EuclideanSpace.single j 1) * (φ i) x) := by
    change fderiv ℝ ((φ i : FlowSpace d → ℝ) * (φ i : FlowSpace d → ℝ)) x
      (EuclideanSpace.single j 1) = _
    rw [fderiv_mul ((φ i).contDiff.differentiable (by simp) x)
      ((φ i).contDiff.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have he (j : Fin d) :
      (∫ x in (Ω : Set (FlowSpace d)), fn (z j) x * fderiv ℝ ψ x (EuclideanSpace.single j 1)) =
        2 * ∫ x in (Ω : Set (FlowSpace d)),
          fn (z j) x * weakDeriv (v i) (MultiIndexLE.single j) x * fn (v i) x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hφ i, SobolevMultiIndexZero.weakDeriv_single_ae_eq_testFunction (hφ i) j]
      with x hv hd
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at hd
    rw [hv, hd, hf]
    ring
  simp_rw [he, ← Finset.mul_sum] at htest
  exact (mul_eq_zero.mp htest).resolve_left two_ne_zero

set_option maxHeartbeats 650000 in
-- The finite product of Sobolev approximating sequences and nested pairing elaborate together.
/-- **Equations (10.11) and (10.29)** of [elman2014finite]. Ordinary Sobolev
convection has zero diagonal pairing for a weakly divergence-free wind
and a transported velocity with all components in $H^1_0$. -/
theorem unsteady_convection_cancellation (E : NavierStokesL4Embedding Ω) {z v : V}
    (hz : D z = 0) (hv : ∀ i, v i ∈ SobolevEuclideanZero d 1 2 Ω) :
    navierStokesConvection Ω E z v v = 0 := by
  choose w φ hφ hw using fun i => SobolevMultiIndexZero.exists_seq_testFunction_tendsto (hv i)
  let W (m : ℕ) : V := WithLp.toLp 2 fun i => w i m
  have hpi : Tendsto (fun m i => w i m) atTop (𝓝 fun i => v i) :=
    tendsto_pi_nhds.mpr hw
  have hW : Tendsto W atTop (𝓝 v) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => H)).symm.continuous.tendsto _).comp hpi
  let C := navierStokesConvection Ω E z
  have hf : Continuous (fun x => C x x) := C.continuous.clm_apply continuous_id
  have hlim := (hf.tendsto v).comp hW
  have hz' (m : ℕ) : C (W m) (W m) = 0 := testVelocity_convection_self Ω E hz _ (fun i => hφ i m)
  simp only [Function.comp_def, hz'] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- For a finite-energy trajectory the ordinary diagonal convection
pairing vanishes almost everywhere in time. -/
theorem kineticEnergy_weak_solution_class.convection_eq_zero_ae
    (E : NavierStokesL4Embedding Ω) {τ : ℝ} {u : ℝ → V} {initial : VelocityL2 Ω}
    (h : kineticEnergy_weak_solution_class Ω τ u initial) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 τ), navierStokesConvection Ω E (u t) (u t) (u t) = 0 := by
  filter_upwards [h.2.2.2.1] with t ht
  exact unsteady_convection_cancellation Ω E ht.2 ht.1

/-- The full physical trace of a velocity with components in $H^1_0$ is zero. -/
theorem fullTrace_eq_zero_of_memH1Zero {B : BoundaryData Ω} (T : B.TraceFamily) {v : V}
    (hv : ∀ i, v i ∈ SobolevEuclideanZero d 1 2 Ω) :
    stokesBoundaryTrace Ω T univ v = 0 :=
  (stokesFullTrace_eq_zero_iff Ω T v).mpr fun i =>
    T.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top (hv i)

private theorem weakDivergence_eq_zero_of_equation_10_10 {v : V} (hv : equation_10_10 Ω v) :
    D v = 0 :=
  inner_self_eq_zero.mp (hv (D v))

/-- **Equation (10.11)** of [elman2014finite]. Componentwise homogeneous
Dirichlet data and the weak continuity equation discharge the convection term. -/
theorem equation_10_11_of_noSlip (E : NavierStokesL4Embedding Ω) {B : BoundaryData Ω}
    (T : B.TraceFamily) (ν : ℝ) {u : ℝ → V} {a : Fin d → StokesPressure Ω}
    {p : StokesPressure Ω} {t : ℝ}
    (hderiv : ∀ i, HasDerivAt (fun s => velocityL2Component Ω i (u s)) (a i) t)
    (hm : equation_10_9 Ω E (stokesBoundaryTrace Ω T univ) 0 ν a (u t) p)
    (hd : equation_10_10 Ω (u t))
    (hzero : ∀ i, u t i ∈ SobolevEuclideanZero d 1 2 Ω) :
    HasDerivAt (fun s => kineticEnergy Ω (u s))
      (-(ν * stokesVelocityForm Ω (u t) (u t))) t :=
  equation_10_11 Ω E (stokesBoundaryTrace Ω T univ) ν hderiv hm hd
    (unsteady_convection_cancellation Ω E (weakDivergence_eq_zero_of_equation_10_10 Ω hd) hzero)

/-- **Equation (10.29)** of [elman2014finite]. The Simo–Armero wind has zero
weak divergence if the two earlier velocities do. The no-slip midpoint
is an admissible energy test. -/
theorem equation_10_29_simoArmero_noSlip (E : NavierStokesL4Embedding Ω) {B : BoundaryData Ω}
    (T : B.TraceFamily) {k ν : ℝ} (prev old next : V) (p : StokesPressure Ω)
    (hprev : D prev = 0) (hold : D old = 0)
    (hdiv : equation_10_10 Ω (thetaInterpolant (1 / 2) old next))
    (hzero : ∀ i, thetaInterpolant (1 / 2) old next i ∈ SobolevEuclideanZero d 1 2 Ω)
    (hm : ∀ v : homogeneousVelocitySpace Ω (stokesBoundaryTrace Ω T univ),
      k⁻¹ * velocityMassPairing Ω (next - old) v +
        navierStokesConvection Ω E ((3 / 2 : ℝ) • old - (1 / 2 : ℝ) • prev)
          (thetaInterpolant (1 / 2) old next) v +
        ν * stokesVelocityForm Ω (thetaInterpolant (1 / 2) old next) v -
        stokesPressureForm Ω p v = 0) :
    (2 * k)⁻¹ * velocityMassPairing Ω (next - old) (next + old) +
      ν * stokesVelocityForm Ω (thetaInterpolant (1 / 2) old next)
        (thetaInterpolant (1 / 2) old next) = 0 := by
  have hw : D ((3 / 2 : ℝ) • old - (1 / 2 : ℝ) • prev) = 0 := by
    simp [map_sub, map_smul, hold, hprev]
  exact equation_10_29 Ω E (stokesBoundaryTrace Ω T univ) old next _ p
    (fullTrace_eq_zero_of_memH1Zero Ω T hzero) (hdiv p)
    (unsteady_convection_cancellation Ω E hw hzero) hm

/-- For a smooth solenoidal wind, the kinetic convection term is one half of
the outward boundary transport of squared speed. This expression uses the
physical surface measure and normal in the Green identity. -/
theorem classical_kinetic_convection_boundary_flux (B : BoundaryData Ω)
    {z u : FlowSpace d → FlowSpace d} (hz : ContDiff ℝ 1 z) (hu : ContDiff ℝ 1 u)
    (hdiv : ∀ x ∈ (Ω : Set (FlowSpace d)), EuclideanSpace.div z x = 0) :
    classicalConvection Ω z u u =
      (1 / 2) * ∫ x, ⟪u x, u x⟫_ℝ * ⟪z x, B.ν x⟫_ℝ ∂B.σ := by
  have hv : (∫ x in (Ω : Set (FlowSpace d)), ⟪u x, u x⟫_ℝ * EuclideanSpace.div z x) = 0 := by
    calc
      _ = ∫ _ in (Ω : Set (FlowSpace d)), (0 : ℝ) :=
        setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx => by rw [hdiv x hx, mul_zero]
      _ = _ := integral_zero _ _
  have h := convection_green Ω B hz hu hu
  rw [hv, neg_zero, zero_add] at h
  linarith

/-- A concrete bounded enclosure for the no-slip energy equations. -/
def unsteadyUnitDisk : Opens (FlowSpace 2) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

private theorem unsteadyUnitDisk_isC1 :
    IsContDiffDomain 1 (unsteadyUnitDisk : Set (FlowSpace 2)) :=
  (isContDiffDomain_ball (0 : FlowSpace 2) (by norm_num : (0 : ℝ) < 1)).of_le (by simp)

private theorem unsteadyUnitDisk_bounded :
    Bornology.IsBounded (unsteadyUnitDisk : Set (FlowSpace 2)) :=
  Metric.isBounded_ball

/-- The Sobolev $H^1$ to $L^4$ embedding on the physical disk. -/
def unsteadyUnitDiskEmbedding : NavierStokesL4Embedding unsteadyUnitDisk :=
  NavierStokesL4Embedding.ofExtensionTwo
    ((IsSobolevExtensionDomainAll.of_isContDiffChartDomain
      unsteadyUnitDisk_isC1.isContDiffChartDomain
      (unsteadyUnitDisk_bounded.closure.subset frontier_subset_closure)).isSobolevExtensionDomain 2)

/-- The physical trace on the entire boundary circle. -/
def unsteadyUnitDiskTrace :=
  stokesBoundaryTrace unsteadyUnitDisk
    (unsteadyUnitDisk_isC1.traceFamily unsteadyUnitDisk_bounded) univ

/-- On the disk the actual full zero trace is equivalent to componentwise
$H^1_0$ membership. -/
theorem unsteadyUnitDiskTrace_eq_zero_iff (v : StokesVelocity unsteadyUnitDisk) :
    unsteadyUnitDiskTrace v = 0 ↔ ∀ i, v i ∈ SobolevEuclideanZero 2 1 2 unsteadyUnitDisk :=
  stokesC1FullTrace_eq_zero_iff unsteadyUnitDisk_isC1 unsteadyUnitDisk_bounded v

/-- The ordinary convection pairing cancels on the concrete disk for any
solenoidal Sobolev wind and any velocity with zero physical full trace. -/
theorem unsteadyUnitDisk_convection_cancellation {z v : StokesVelocity unsteadyUnitDisk}
    (hz : stokesDivergence unsteadyUnitDisk z = 0) (hv : unsteadyUnitDiskTrace v = 0) :
    navierStokesConvection unsteadyUnitDisk unsteadyUnitDiskEmbedding z v v = 0 :=
  unsteady_convection_cancellation _ unsteadyUnitDiskEmbedding hz
    ((unsteadyUnitDiskTrace_eq_zero_iff v).mp hv)

/-- The disk energy class is equivalently expressed using the actual physical
trace for almost every time. -/
theorem kineticEnergy_weak_solution_class_disk_iff (τ : ℝ)
    (u : ℝ → StokesVelocity unsteadyUnitDisk) (initial : VelocityL2 unsteadyUnitDisk) :
    kineticEnergy_weak_solution_class unsteadyUnitDisk τ u initial ↔
      let μ := volume.restrict (Ioo 0 τ)
      0 < τ ∧ MemLp u 2 μ ∧ MemLp (fun t => velocityToL2 unsteadyUnitDisk (u t)) ⊤ μ ∧
        (∀ᵐ t ∂μ, unsteadyUnitDiskTrace (u t) = 0 ∧ stokesDivergence unsteadyUnitDisk (u t) = 0) ∧
        DistributionallySolenoidal unsteadyUnitDisk initial := by
  simp_rw [kineticEnergy_weak_solution_class, unsteadyUnitDiskTrace_eq_zero_iff]

/-- The continuous energy identity on the physical disk at a time where the
spatial weak equations and the spatial $L^2$ time derivative hold. -/
theorem equation_10_11_on_unitDisk (ν : ℝ) {u : ℝ → StokesVelocity unsteadyUnitDisk}
    {a : Fin 2 → StokesPressure unsteadyUnitDisk} {p : StokesPressure unsteadyUnitDisk} {t : ℝ}
    (hderiv : ∀ i, HasDerivAt (fun s => velocityL2Component unsteadyUnitDisk i (u s)) (a i) t)
    (hm : equation_10_9 unsteadyUnitDisk unsteadyUnitDiskEmbedding unsteadyUnitDiskTrace
      0 ν a (u t) p) (hd : equation_10_10 unsteadyUnitDisk (u t)) :
    HasDerivAt (fun s => kineticEnergy unsteadyUnitDisk (u s))
      (-(ν * stokesVelocityForm unsteadyUnitDisk (u t) (u t))) t :=
  equation_10_11 unsteadyUnitDisk unsteadyUnitDiskEmbedding unsteadyUnitDiskTrace ν hderiv hm hd
    (unsteadyUnitDisk_convection_cancellation
      (weakDivergence_eq_zero_of_equation_10_10 unsteadyUnitDisk hd) hm.1)

/-- Equation (10.29) on the disk, with no slip stated by the physical full trace. -/
theorem equation_10_29_simoArmero_on_unitDisk {k ν : ℝ}
    (prev old next : StokesVelocity unsteadyUnitDisk) (p : StokesPressure unsteadyUnitDisk)
    (hprev : stokesDivergence unsteadyUnitDisk prev = 0)
    (hold : stokesDivergence unsteadyUnitDisk old = 0)
    (hdiv : equation_10_10 unsteadyUnitDisk (thetaInterpolant (1 / 2) old next))
    (htrace : unsteadyUnitDiskTrace (thetaInterpolant (1 / 2) old next) = 0)
    (hm : ∀ v : homogeneousVelocitySpace unsteadyUnitDisk unsteadyUnitDiskTrace,
      k⁻¹ * velocityMassPairing unsteadyUnitDisk (next - old) v +
        navierStokesConvection unsteadyUnitDisk unsteadyUnitDiskEmbedding
          ((3 / 2 : ℝ) • old - (1 / 2 : ℝ) • prev) (thetaInterpolant (1 / 2) old next) v +
        ν * stokesVelocityForm unsteadyUnitDisk (thetaInterpolant (1 / 2) old next) v -
        stokesPressureForm unsteadyUnitDisk p v = 0) :
    (2 * k)⁻¹ * velocityMassPairing unsteadyUnitDisk (next - old) (next + old) +
      ν * stokesVelocityForm unsteadyUnitDisk (thetaInterpolant (1 / 2) old next)
        (thetaInterpolant (1 / 2) old next) = 0 :=
  equation_10_29_simoArmero_noSlip unsteadyUnitDisk unsteadyUnitDiskEmbedding
    (unsteadyUnitDisk_isC1.traceFamily unsteadyUnitDisk_bounded) prev old next p hprev hold hdiv
    ((unsteadyUnitDiskTrace_eq_zero_iff _).mp htrace) hm

end ElmanSilvesterWathen.Chapter10
