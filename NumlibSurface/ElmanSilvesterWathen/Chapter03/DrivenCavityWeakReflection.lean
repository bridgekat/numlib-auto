/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.DenyLions
import NumlibSurface.ElmanSilvesterWathen.Chapter03.DrivenCavityReflection

/-! # Uniqueness and symmetry in the weak driven cavity -/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => squareStokesDomain
local notation "H" => SobolevEuclidean 2 1 2 squareStokesDomain
local notation "U" => StokesVelocity squareStokesDomain
local notation "P" => StokesPressure squareStokesDomain
local notation "μ" => volume.restrict (squareStokesDomain : Set V)
local notation "σ" => squareStokesBoundaryData.σ
local notation "R" => cavityReflection
local notation "T" => squareStokesTraceFamily
local notation "tr" => stokesBoundaryTrace squareStokesDomain squareStokesTraceFamily Set.univ

local instance : IsFiniteMeasure (volume.restrict (squareStokesDomain : Set V)) :=
  squareStokesBoundaryData.isFiniteMeasure_volume_restrict

local notation "Q" => stokesMeanZeroPressure squareStokesDomain

private theorem squareStokes_convex : Convex ℝ (G : Set V) :=
  ((convex_Ioo (-1) 1).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
    ((convex_Ioo (-1) 1).linear_preimage (EuclideanSpace.proj 1).toLinearMap)

private theorem squareStokes_arclength_ne_zero : σ ≠ 0 := by
  have hp : 0 < σ poiseuilleOutlet := poiseuille_outlet_pos
  intro h
  simp [h] at hp

private theorem cavityScalar_eq_zero_of_energy_zero (u : H)
    (ht : squareStokesTraceFamily.traceL 2 ENNReal.ofNat_ne_top u = 0)
    (h : Elliptic.dirichletForm G u u = 0) : u = 0 := by
  rw [Elliptic.dirichletForm_self_eq] at h
  have hderiv (i : Fin 2) : weakDeriv u (MultiIndexLE.single i) = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h
      i (Finset.mem_univ i)
    simpa using hi
  obtain ⟨c, hc⟩ := SobolevMultiIndex.exists_ae_eq_add_const_of_forall_fderiv_apply_ae_eq
    squareStokes_convex.isPreconnected u (g := fun _ => 0) contDiff_const (fun i => by
      have hi : weakDeriv u (MultiIndexLE.singleLE i) = 0 := hderiv i
      rw [hi]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      simpa using hx.symm)
  have hc' : fn u =ᵐ[μ] fun _ => c := by simpa using hc
  have htrace := squareStokesTraceFamily.traceL_ae_eq 2 ENNReal.ofNat_ne_top u _ hc'
    continuousOn_const
  rw [ht] at htrace
  have hz : ∀ᵐ _x ∂σ, (0 : ℝ) = c :=
    (Lp.coeFn_zero ℝ 2 σ).symm.trans htrace
  let : NeBot (ae σ) := ae_neBot.2 squareStokes_arclength_ne_zero
  have hc0 : 0 = c := hz.exists.choose_spec
  apply SobolevMultiIndex.ext_of_fn_ae_eq
  rw [← hc0] at hc'
  exact hc'.trans fn_zero.symm

private theorem cavityVelocity_eq_zero_of_energy_zero (u : U) (ht : tr u = 0)
    (h : stokesVelocityForm G u u = 0) : u = 0 := by
  rw [stokesVelocityForm_apply] at h
  apply PiLp.ext
  intro i
  exact cavityScalar_eq_zero_of_energy_zero (u i)
    ((stokesFullTrace_eq_zero_iff G T u).1 ht i)
    ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Elliptic.dirichletForm_self_nonneg G (u j))).1 h i (Finset.mem_univ i))

set_option maxHeartbeats 1400000 in
-- The compact test is a component of the actual Sobolev velocity space.
private theorem cavityPressure_weakGradient_zero
    (p : P)
    (hp : ∀ v : (tr).ker, stokesPressureForm G p v = 0) :
    HasWeakFDerivOn (p : V → ℝ) (fun _ => 0) G volume := by
  have hc (φ : 𝓓(G, ℝ)) (i : Fin 2) :
      ∫ x, p x * fderiv ℝ φ x (EuclideanSpace.single i 1) ∂μ = 0 := by
    have he : ∃ w ∈ testFunctions ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        1 2 G volume, fn w =ᵐ[μ] φ := φ.exists_mem_sobolevMultiIndex_testFunctions
    obtain ⟨w, hw, hrep⟩ := he
    let W : Fin 2 → H := Pi.single i w
    let v : U := WithLp.toLp 2 W
    have htr : tr v = 0 := (stokesFullTrace_eq_zero_iff G T v).2 fun j => by
      change squareStokesTraceFamily.traceL 2 ENNReal.ofNat_ne_top (W j) = 0
      by_cases hj : j = i
      · subst j
        dsimp only [W]
        rw [Pi.single_eq_same]
        exact squareStokesTraceFamily.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top
          (SobolevMultiIndexZero.testFunctions_le hw)
      · dsimp only [W]
        rw [Pi.single_eq_of_ne hj, map_zero]
    have hd : stokesDivergence G v = weakDeriv w (MultiIndexLE.single i) := by
      rw [stokesDivergence_apply, Finset.sum_eq_single i]
      · change weakDeriv (W i) (MultiIndexLE.single i) = _
        dsimp only [W]
        rw [Pi.single_eq_same]
      · intro j _ hj
        change weakDeriv (W j) (MultiIndexLE.single j) = _
        dsimp only [W]
        rw [Pi.single_eq_of_ne hj]
        rfl
      · simp
    have h := hp ⟨v, htr⟩
    change ⟪p, stokesDivergence G v⟫_ℝ = 0 at h
    rw [hd, L2.inner_eq_integral_mul] at h
    refine Eq.trans (integral_congr_ae ?_) h
    have hφ := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn G
      (φ.contDiff.contDiffOn.of_le (by simp)) hrep i
    exact hφ.symm.mono fun x hx => congrArg (p x * ·) hx
  unfold HasWeakFDerivOn
  refine ⟨(show IntegrableOn (p : V → ℝ) (G : Set V) volume from
      (Lp.memLp p).integrable (by norm_num)).locallyIntegrableOn,
    by simpa only [map_zero] using
      (locallyIntegrableOn_zero : LocallyIntegrableOn (0 : V → V [×1]→L[ℝ] ℝ) G volume), ?_⟩
  intro φ y
  have hy : y 0 = planeVector (y 0 0) (y 0 1) := by
    apply PiLp.ext
    exact Fin.forall_fin_two.mpr ⟨(planeVector_zero_coord _ _).symm,
      (planeVector_one_coord _ _).symm⟩
  change (∫ x, iteratedFDeriv ℝ 1 φ x y • p x ∂μ) =
    (-1 : ℝ) ^ 1 • ∫ x, φ x • (continuousMultilinearCurryFin1 ℝ V ℝ).symm 0 y ∂μ
  simp only [map_zero, zero_apply, iteratedFDeriv_one_apply, smul_eq_mul, mul_zero, integral_zero]
  rw [hy]
  simp only [planeVector, map_add, map_smul, smul_eq_mul, add_mul, mul_assoc]
  have hi (i : Fin 2) :
      Integrable (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) * p x) μ :=
    ((φ.fderivApply (EuclideanSpace.single i 1)).memLp 2 μ).integrable_mul (Lp.memLp p)
  have hc' (i : Fin 2) : (∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) * p x ∂μ) = 0 := by
    simpa only [mul_comm] using hc φ i
  rw [integral_add ((hi 0).const_mul _) ((hi 1).const_mul _), integral_const_mul,
    integral_const_mul, hc', hc', mul_zero, mul_zero, add_zero]

private theorem cavityPressure_eq_zero_of_test
    {p : P}
    (hp : p ∈ stokesMeanZeroPressure G)
    (ht : ∀ v : (tr).ker, stokesPressureForm G p v = 0) : p = 0 := by
  obtain ⟨c, hc⟩ := (cavityPressure_weakGradient_zero p ht).ae_eq_const_of_isPreconnected
    (EventuallyEq.rfl) squareStokes_convex.isPreconnected
  have hi : (∫ x in (G : Set V), p x) = 0 := (mem_stokesMeanZeroPressure G p).1 hp
  have hnc : μ ≠ 0 := by
    intro h
    have hpos := squareStokesDomain.isOpen.measure_pos volume
      (show (G : Set V).Nonempty from ⟨0, by
        change (0 : ℝ) ∈ Ioo (-1) 1 ∧ (0 : ℝ) ∈ Ioo (-1) 1
        norm_num [mem_Ioo]⟩)
    have hz := congrArg (fun m : Measure V => m univ) h
    simp only [Measure.restrict_apply_univ] at hz
    exact hpos.ne' hz
  have hpos : 0 < (μ univ).toReal :=
    ENNReal.toReal_pos (Measure.measure_univ_eq_zero.not.mpr hnc)
      (show μ univ ≠ ⊤ from (measure_lt_top _ _).ne)
  have he : (μ univ).toReal * c = 0 := by
    calc
      _ = ∫ _x : V, c ∂μ := by rw [integral_const]; rfl
      _ = ∫ x in (G : Set V), p x := integral_congr_ae hc.symm
      _ = 0 := hi
  have hc0 := (mul_eq_zero.mp he).resolve_left hpos.ne'
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  change (p : V → ℝ) =ᵐ[μ] fun _ => 0
  simpa only [hc0] using hc

set_option maxHeartbeats 1600000 in
-- Subtype coercions transport the homogeneous difference into the test space.
/-- Any two normalized physical weak Stokes solutions on the cavity with
the same prescribed trace have equal velocities and pressures. -/
theorem cavityWeakStokesSolution_unique
    {w : StokesBoundaryValues (Measure.restrict σ univ)} {u v : U}
    {p q : stokesMeanZeroPressure G}
    (hu : isWeakStokesSolution G tr tr w 0 (stokesMeanZeroPressure G) u p)
    (hv : isWeakStokesSolution G tr tr w 0 (stokesMeanZeroPressure G) v q) :
    u = v ∧ p = q := by
  have htu : tr u = w := hu.1
  have htv : tr v = w := hv.1
  have ht : tr (u - v) = 0 := by rw [map_sub, htu, htv, sub_self]
  have hP : ∀ z : (tr).ker, stokesVelocityForm G (u - v) z =
      stokesPressureForm G ((p : P) - (q : P)) z := by
    intro z
    have hu' := hu.2.1 z
    have hv' := hv.2.1 z
    rw [map_sub, sub_apply, map_sub, sub_apply]
    simp only [stokesWeakLoad_zero, zero_apply] at hu' hv'
    linarith only [hu', hv']
  let z : (tr).ker := ⟨u - v, ht⟩
  have henergy : stokesVelocityForm G (u - v) (u - v) = 0 := by
    rw [show stokesVelocityForm G (u - v) (u - v) = stokesPressureForm G (↑p - ↑q) (u - v)
      from hP z]
    simp only [map_sub, sub_apply, hu.2.2 p, hv.2.2 p, hu.2.2 q, hv.2.2 q, sub_self]
  have huv := sub_eq_zero.mp (cavityVelocity_eq_zero_of_energy_zero _ ht henergy)
  refine ⟨huv, Subtype.ext (sub_eq_zero.mp (cavityPressure_eq_zero_of_test
    ((stokesMeanZeroPressure G).sub_mem p.property q.property) ?_))⟩
  intro z
  rw [← hP z, huv, sub_self, map_zero, zero_apply]

private def cavityVolumePullback : P →ₗᵢ[ℝ] P :=
  Lp.compMeasurePreservingₗᵢ ℝ R cavityReflection_measurePreserving_volume

private theorem cavityReflection_involutive : Function.Involutive R :=
  hyperplaneReflection_hyperplaneReflection _

private theorem cavityVolumePullback_involutive : Function.Involutive cavityVolumePullback := by
  intro p
  apply Lp.ext
  have h := Lp.coeFn_compMeasurePreserving p cavityReflection_measurePreserving_volume
  refine (Lp.coeFn_compMeasurePreserving _ cavityReflection_measurePreserving_volume).trans ?_
  exact (cavityReflection_measurePreserving_volume.quasiMeasurePreserving.ae_eq_comp h).trans
    (Eventually.of_forall fun x => by
      simp only [Function.comp_apply, cavityReflection_involutive x])

private theorem cavitySobolevReflection_involutive :
    Function.Involutive cavitySobolevReflection := by
  intro u
  apply SobolevMultiIndex.ext_of_fn_ae_eq
  refine (cavitySobolevReflection_fn _).trans ?_
  exact (cavityReflection_measurePreserving_volume.quasiMeasurePreserving.ae_eq_comp
    (cavitySobolevReflection_fn u)).trans (Eventually.of_forall fun x => by
      change fn u (R (R x)) = fn u x
      rw [cavityReflection_involutive x])

private theorem cavitySobolevReflection_neg (u : H) :
    cavitySobolevReflection (-u) = -cavitySobolevReflection u := by
  apply SobolevMultiIndex.ext_of_fn_ae_eq
  exact (cavitySobolevReflection_fn (-u)).trans
    ((cavityReflection_measurePreserving_volume.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_neg (weakDeriv u 0))).trans
      (((Lp.coeFn_neg (weakDeriv (cavitySobolevReflection u) 0)).trans
        (cavitySobolevReflection_fn u).neg).symm))

private theorem cavitySobolevReflection_partial_zero (u : H) :
    weakDeriv (cavitySobolevReflection u) (MultiIndexLE.single 0) =
      -cavityVolumePullback (weakDeriv u (MultiIndexLE.single 0)) := by
  apply Lp.ext
  refine (Classical.choose_spec (cavityReflection_exists_sobolevPullback u)).2.1.trans ?_
  exact ((Lp.coeFn_neg _).trans
    (Lp.coeFn_compMeasurePreserving _ cavityReflection_measurePreserving_volume).neg).symm

private theorem cavitySobolevReflection_partial_one (u : H) :
    weakDeriv (cavitySobolevReflection u) (MultiIndexLE.single 1) =
      cavityVolumePullback (weakDeriv u (MultiIndexLE.single 1)) := by
  apply Lp.ext
  exact (Classical.choose_spec (cavityReflection_exists_sobolevPullback u)).2.2.trans
    (Lp.coeFn_compMeasurePreserving _ cavityReflection_measurePreserving_volume).symm

/-- Signed reflection of the two actual weak Stokes velocity components. -/
def cavityWeakVelocityReflection (u : U) : U :=
  WithLp.toLp 2 ![cavitySobolevReflection (u 0), -cavitySobolevReflection (u 1)]

private theorem cavityWeakVelocityReflection_zero (u : U) :
    cavityWeakVelocityReflection u 0 = cavitySobolevReflection (u 0) := rfl

private theorem cavityWeakVelocityReflection_one (u : U) :
    cavityWeakVelocityReflection u 1 = -cavitySobolevReflection (u 1) := rfl

private theorem cavityWeakVelocityReflection_involutive :
    Function.Involutive cavityWeakVelocityReflection := by
  intro u
  apply PiLp.ext
  exact Fin.forall_fin_two.mpr ⟨by
    rw [cavityWeakVelocityReflection_zero, cavityWeakVelocityReflection_zero,
      cavitySobolevReflection_involutive], by
    rw [cavityWeakVelocityReflection_one, cavityWeakVelocityReflection_one,
      cavitySobolevReflection_neg, neg_neg, cavitySobolevReflection_involutive]⟩

/-- Signed reflection of the physical pressure class in $L^2$. -/
def cavityWeakPressureReflection (p : P) : P := -cavityVolumePullback p

/-- The reflected pressure represents the negative of the physical pullback. -/
theorem cavityWeakPressureReflection_ae_eq (p : P) :
    (cavityWeakPressureReflection p : V → ℝ) =ᵐ[μ] cavityReflectedPressure p :=
  (Lp.coeFn_neg _).trans
    (Lp.coeFn_compMeasurePreserving _ cavityReflection_measurePreserving_volume).neg

private theorem cavityWeakPressureReflection_involutive :
    Function.Involutive cavityWeakPressureReflection := by
  intro p
  simp only [cavityWeakPressureReflection, map_neg, neg_neg]
  exact cavityVolumePullback_involutive p

/-- The viscous form is invariant under joint signed reflection of both velocities. -/
theorem cavityWeakVelocityReflection_viscous (u v : U) :
    stokesVelocityForm G (cavityWeakVelocityReflection u) (cavityWeakVelocityReflection v) =
      stokesVelocityForm G u v := by
  have h (a b : H) :
      Elliptic.dirichletForm G (cavitySobolevReflection a) (cavitySobolevReflection b) =
        Elliptic.dirichletForm G a b := by
    simp only [Elliptic.dirichletForm_apply_inner, Fin.sum_univ_two,
      cavitySobolevReflection_partial_zero, cavitySobolevReflection_partial_one,
      inner_neg_neg, LinearIsometry.inner_map_map]
  simp only [stokesVelocityForm_apply, Fin.sum_univ_two, cavityWeakVelocityReflection_zero,
    cavityWeakVelocityReflection_one, map_neg, neg_apply, neg_neg, h]

/-- The divergence changes sign under the physical reflection. -/
theorem cavityWeakVelocityReflection_div (u : U) :
    stokesDivergence G (cavityWeakVelocityReflection u) =
      cavityWeakPressureReflection (stokesDivergence G u) := by
  simp only [stokesDivergence_apply, Fin.sum_univ_two, cavityWeakVelocityReflection_zero,
    cavityWeakVelocityReflection_one, weakDeriv_neg, cavitySobolevReflection_partial_zero,
    cavitySobolevReflection_partial_one, cavityWeakPressureReflection, map_add, neg_add]

/-- The pressure-divergence pairing is invariant when both arguments are reflected. -/
theorem cavityWeakReflection_pressureForm (p : P) (u : U) :
    stokesPressureForm G (cavityWeakPressureReflection p) (cavityWeakVelocityReflection u) =
      stokesPressureForm G p u := by
  change ⟪cavityWeakPressureReflection p, stokesDivergence G (cavityWeakVelocityReflection u)⟫_ℝ =
    ⟪p, stokesDivergence G u⟫_ℝ
  rw [cavityWeakVelocityReflection_div, cavityWeakPressureReflection, cavityWeakPressureReflection,
    inner_neg_neg, LinearIsometry.inner_map_map]

private theorem cavityScalarFullTrace_reflection (u : H) :
    (Chapter01.poissonBoundaryTrace T univ (cavitySobolevReflection u) : V → ℝ)
      =ᵐ[Measure.restrict σ univ] fun x => Chapter01.poissonBoundaryTrace T univ u (R x) := by
  have hm : MeasurePreserving R (Measure.restrict σ univ) (Measure.restrict σ univ) := by
    rw [Measure.restrict_univ]
    exact cavityReflection_measurePreserving_boundary
  have he : (squareStokesTraceFamily.traceL 2 ENNReal.ofNat_ne_top (cavitySobolevReflection u)
        : V → ℝ) =ᵐ[Measure.restrict σ univ]
      fun x => squareStokesTraceFamily.traceL 2 ENNReal.ofNat_ne_top u (R x) :=
    ae_mono Measure.restrict_le_self (cavitySobolevReflection_trace u)
  exact (Chapter01.poissonBoundaryTrace_ae_eq T univ _).trans (he.trans
    (hm.quasiMeasurePreserving.ae_eq_comp (Chapter01.poissonBoundaryTrace_ae_eq T univ u)).symm)

private theorem cavityVelocityFullTrace_reflection (u : U) :
    ((tr (cavityWeakVelocityReflection u) 0 : V → ℝ)
      =ᵐ[Measure.restrict σ univ] fun x => tr u 0 (R x)) ∧
    (tr (cavityWeakVelocityReflection u) 1 : V → ℝ)
      =ᵐ[Measure.restrict σ univ] fun x => -tr u 1 (R x) := by
  simp only [stokesBoundaryTrace_apply, cavityWeakVelocityReflection_zero,
    cavityWeakVelocityReflection_one, map_neg]
  exact ⟨cavityScalarFullTrace_reflection _, (Lp.coeFn_neg _).trans
    (cavityScalarFullTrace_reflection _).neg⟩

private theorem cavityReflection_boundary_univ :
    MeasurePreserving R (Measure.restrict σ univ) (Measure.restrict σ univ) := by
  rw [Measure.restrict_univ]
  exact cavityReflection_measurePreserving_boundary

private theorem cavityWeakVelocityReflection_mem_ker (v : (tr).ker) :
    cavityWeakVelocityReflection (v : U) ∈ (tr).ker := by
  have hv : tr (v : U) = 0 := v.property
  change tr (cavityWeakVelocityReflection (v : U)) = 0
  apply PiLp.ext
  change ∀ i, tr (cavityWeakVelocityReflection (v : U)) i = 0
  refine (Fin.forall_fin_two (p := fun i : Fin 2 =>
    tr (cavityWeakVelocityReflection (v : U)) i = 0)).mpr ?_
  have hz : (0 : Lp ℝ 2 (Measure.restrict σ univ)) =ᵐ[Measure.restrict σ univ] 0 :=
    Lp.coeFn_zero _ _ _
  obtain ⟨h₀, h₁⟩ := cavityVelocityFullTrace_reflection (v : U)
  rw [hv] at h₀ h₁
  have he := cavityReflection_boundary_univ.quasiMeasurePreserving.ae_eq_comp hz
  refine ⟨Lp.ext (h₀.trans (he.trans hz.symm)), Lp.ext (h₁.trans (he.neg.trans ?_))⟩
  exact hz.symm.mono fun x hx => by
    simpa only [Pi.neg_apply, Function.comp_apply, Pi.zero_apply, neg_zero] using hx

/-- The signed pressure reflection preserves the mean-zero gauge. -/
def cavityMeanZeroPressureReflection (p : Q) : Q := by
  refine ⟨cavityWeakPressureReflection p, (mem_stokesMeanZeroPressure G _).2 ?_⟩
  calc
    _ = ∫ x in (G : Set V), cavityReflectedPressure (p : P) x :=
      integral_congr_ae (cavityWeakPressureReflection_ae_eq p)
    _ = -(∫ x in (G : Set V), (p : P) x) := cavityReflectedPressure_integral _
    _ = 0 := by rw [(mem_stokesMeanZeroPressure G _).1 p.property, neg_zero]

set_option maxHeartbeats 2200000 in
-- The weak equations use distinct velocity, trace, and pressure subtypes.
/-- **Example 3.1.3** of [elman2014finite]. The physical weak Stokes equations with the
prescribed lid data and normalized pressure are invariant under centerline reflection. -/
theorem cavityWeakReflection_isWeakStokesSolution (lid : CavityLid)
    {w : StokesBoundaryValues (Measure.restrict σ univ)} {u : U} {p : Q}
    (hw : ∀ i, (w i : V → ℝ) =ᵐ[Measure.restrict σ univ]
      fun x => (example_3_1_3 lid).wallVelocity x i)
    (hs : isWeakStokesSolution G tr tr w 0 Q u p) :
    isWeakStokesSolution G tr tr w 0 Q
      (cavityWeakVelocityReflection u) (cavityMeanZeroPressureReflection p) := by
  have hu : tr u = w := hs.1
  refine ⟨?_, ?_, ?_⟩
  · change tr (cavityWeakVelocityReflection u) = w
    apply PiLp.ext
    change ∀ i, tr (cavityWeakVelocityReflection u) i = w i
    refine (Fin.forall_fin_two (p := fun i : Fin 2 =>
      tr (cavityWeakVelocityReflection u) i = w i)).mpr ?_
    obtain ⟨h₀, h₁⟩ := cavityVelocityFullTrace_reflection u
    rw [hu] at h₀ h₁
    have hreflect (i : Fin 2) :=
      cavityReflection_boundary_univ.quasiMeasurePreserving.ae_eq_comp (hw i)
    have hl (x : V) :=
      cavityLidVelocity_reflect lid x
    have h₀' : (fun x => (example_3_1_3 lid).wallVelocity (R x) 0) =
        fun x => (example_3_1_3 lid).wallVelocity x 0 := by
      funext x
      simpa only [PiLp.neg_apply, (cavityReflection_coordinates _).1, neg_neg] using
        congrArg (fun v : V => v 0) (hl x)
    have h₁' : (fun x => -(example_3_1_3 lid).wallVelocity (R x) 1) =
        fun x => (example_3_1_3 lid).wallVelocity x 1 := by
      funext x
      simpa only [PiLp.neg_apply, (cavityReflection_coordinates _).2] using
        congrArg (fun v : V => v 1) (hl x)
    have h₀'' := h₀.trans (hreflect 0)
    have h₁'' := h₁.trans (hreflect 1).neg
    change (_ : V → ℝ) =ᵐ[Measure.restrict σ univ]
      (fun x => (example_3_1_3 lid).wallVelocity (R x) 0) at h₀''
    change (_ : V → ℝ) =ᵐ[Measure.restrict σ univ]
      (fun x => -(example_3_1_3 lid).wallVelocity (R x) 1) at h₁''
    rw [h₀'] at h₀''
    rw [h₁'] at h₁''
    exact ⟨Lp.ext (h₀''.trans (hw 0).symm), Lp.ext (h₁''.trans (hw 1).symm)⟩
  · intro v
    let v' : (tr).ker := ⟨cavityWeakVelocityReflection (v : U),
      cavityWeakVelocityReflection_mem_ker v⟩
    have h := hs.2.1 v'
    rw [stokesWeakLoad_zero, zero_apply] at h ⊢
    change stokesVelocityForm G u (cavityWeakVelocityReflection (v : U)) -
      stokesPressureForm G p (cavityWeakVelocityReflection (v : U)) = 0 at h
    change stokesVelocityForm G (cavityWeakVelocityReflection u) (v : U) -
      stokesPressureForm G (cavityWeakPressureReflection (p : P)) (v : U) = 0
    rw [← cavityWeakVelocityReflection_involutive (v : U)]
    rwa [cavityWeakVelocityReflection_viscous, cavityWeakReflection_pressureForm]
  · intro q
    have h := hs.2.2 (cavityMeanZeroPressureReflection q)
    change stokesPressureForm G (cavityWeakPressureReflection (q : P)) u = 0 at h
    rw [← cavityWeakPressureReflection_involutive (q : P)]
    rwa [cavityWeakReflection_pressureForm]

set_option maxHeartbeats 800000 in
-- Keep the pressure subtype explicit when passing to the physical representatives.
/-- **Example 3.1.3** of [elman2014finite]. A unique normalized pressure of the weak cavity problem
is antisymmetric as an $L^2$ class. -/
theorem cavity_pressure_antisymm (lid : CavityLid)
    {w : StokesBoundaryValues (Measure.restrict σ univ)} {u : U} {p : Q}
    (hw : ∀ i, (w i : V → ℝ) =ᵐ[Measure.restrict σ univ]
      fun x => (example_3_1_3 lid).wallVelocity x i)
    (hs : isWeakStokesSolution G tr tr w 0 Q u p) :
    (fun x => (p : P) (R x)) =ᵐ[μ] fun x => -(p : P) x := by
  have hsym := cavityWeakReflection_isWeakStokesSolution lid hw hs
  have he := congrArg Subtype.val (cavityWeakStokesSolution_unique hsym hs).2
  have h := cavityWeakPressureReflection_ae_eq (p : P)
  change cavityWeakPressureReflection (p : P) = (p : P) at he
  rw [he] at h
  exact h.symm.mono fun x hx => by
    change -(p : P) (R x) = (p : P) x at hx
    linarith only [hx]

/-- A continuous representative of the normalized weak pressure is
antisymmetric pointwise in the open cavity and vanishes along its centerline. -/
theorem cavity_pressure_centerline_zero (lid : CavityLid)
    {w : StokesBoundaryValues (Measure.restrict σ univ)} {u : U} {p : Q}
    {p₀ : V → ℝ}
    (hw : ∀ i, (w i : V → ℝ) =ᵐ[Measure.restrict σ univ]
      fun x => (example_3_1_3 lid).wallVelocity x i)
    (hs : isWeakStokesSolution G tr tr w 0 Q u p)
    (hrep : (p : P) =ᵐ[μ] p₀) (hc : ContinuousOn p₀ (G : Set V)) :
    (∀ x ∈ (G : Set V), p₀ (R x) = -p₀ x) ∧
      ∀ x ∈ (G : Set V), x 0 = 0 → p₀ x = 0 := by
  have hp : (fun x => (p : P) (R x)) =ᵐ[μ] fun x => p₀ (R x) :=
    cavityReflection_measurePreserving_volume.quasiMeasurePreserving.ae_eq_comp hrep
  have h := hp.symm.trans ((cavity_pressure_antisymm lid hw hs).trans hrep.neg)
  have hm : MapsTo R (G : Set V) (G : Set V) :=
    fun x hx => (cavityReflection_mem_square x).2 hx
  have he := Measure.eqOn_open_of_ae_eq h squareStokesDomain.isOpen
    (hc.comp cavityReflection.continuous.continuousOn hm) hc.neg
  refine ⟨fun x hx => he hx, fun x hx h₀ => ?_⟩
  have hfix : R x = x := by
    apply PiLp.ext
    exact Fin.forall_fin_two.mpr ⟨by simp [(cavityReflection_coordinates x).1, h₀],
      (cavityReflection_coordinates x).2⟩
  have hzero := he hx
  change p₀ (R x) = -p₀ x at hzero
  rw [hfix] at hzero
  linarith only [hzero]

end
end ElmanSilvesterWathen.Chapter03
