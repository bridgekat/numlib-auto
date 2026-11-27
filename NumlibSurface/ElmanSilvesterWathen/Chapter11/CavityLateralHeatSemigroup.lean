/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Numlib.Analysis.PDE.Heat
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavitySteadyEnergy

/-!
# The physical mixed heat semigroup of the laterally heated cavity

The homogeneous temperature space imposes zero trace on the left and right
walls. Its diffusion form leaves the top and bottom walls insulated, as in
(11.8), (11.12) and Example 11.1.2 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter08 ContinuousLinearMap Elliptic Filter MeasureTheory
  Set SobolevMultiIndex
open scoped ENNReal InnerProductSpace Topology

noncomputable section

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

local notation "G" => rectangularCavity L H
local notation "P" => StokesPressure G
local notation "S" => cavityTemperatureTests hL hH CavityHeating.lateral
local notation "T" => rectangularCavity_traceFamily hL hH

local instance : CompleteSpace S :=
  (cavityTemperatureTrace hL hH .lateral).isClosed_ker.completeSpace_coe

/-- The physical volume inclusion of the homogeneous lateral temperature space. -/
def lateralThermalToL2 : S →L[ℝ] P := (temperatureToL2 G).comp (S).subtypeL

private theorem lateralThermalToL2_injective : Function.Injective (lateralThermalToL2 hL hH) :=
  fun _ _ h => Subtype.ext (SobolevMultiIndex.fnL_injective h)

private theorem lateralThermalToL2_denseRange : DenseRange (lateralThermalToL2 hL hH) := by
  apply (SobolevEuclideanZero.denseRange_fnL (N := 2) (Ω := G)).mono
  rintro _ ⟨u, rfl⟩
  have hγ := (T).traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top u.property
  have hu : u.val ∈ S := by
    change poissonBoundaryTrace T _ u.val = 0
    simp [poissonBoundaryTrace, hγ]
  exact ⟨⟨u.val, hu⟩, rfl⟩

private def lateralHeatGraph : Submodule ℝ (P × P) where
  carrier := {x | ∃ w : S, lateralThermalToL2 hL hH w = x.1 ∧
    ∀ v : S, ⟪x.2, lateralThermalToL2 hL hH v⟫_ℝ = dirichletForm G w v}
  zero_mem' := ⟨0, map_zero _, fun v => by
    simp only [Prod.snd_zero, inner_zero_left, Submodule.coe_zero, map_zero, zero_apply]⟩
  add_mem' := by
    rintro ⟨f, g⟩ ⟨f', g'⟩ ⟨u, hu, h⟩ ⟨u', hu', h'⟩
    refine ⟨u + u', by simp [hu, hu'], fun v => ?_⟩
    simp [inner_add_left, h, h']
  smul_mem' := by
    rintro c ⟨f, g⟩ ⟨u, hu, h⟩
    refine ⟨c • u, by simp [hu], fun v => ?_⟩
    simp [real_inner_smul_left, h]

private theorem lateralHeatGraph_functional (x : P × P)
    (hx : x ∈ lateralHeatGraph hL hH) (h0 : x.1 = 0) : x.2 = 0 := by
  obtain ⟨w, hw, hdiff⟩ := hx
  have hw0 : w = 0 := (lateralThermalToL2_injective hL hH) (by simpa [h0] using hw)
  apply (lateralThermalToL2_denseRange hL hH).eq_of_inner_left ℝ
  intro v
  simpa [hw0] using hdiff v

/-- The weak mixed Laplacian on the rectangle, acting as minus diffusion
on the lateral thermal trace space. -/
def lateralHeatOperator : P →ₗ.[ℝ] P := (lateralHeatGraph hL hH).toLinearPMap

/-- The operator graph is exactly the mixed weak diffusion form on the
actual thermal trace space. -/
theorem lateralHeatOperator_mem_graph_iff (f g : P) :
    (f, g) ∈ (lateralHeatOperator hL hH).graph ↔
    ∃ w : S, lateralThermalToL2 hL hH w = f ∧
      ∀ v : S, ⟪g, lateralThermalToL2 hL hH v⟫_ℝ = dirichletForm G w v := by
  rw [lateralHeatOperator, Submodule.toLinearPMap_graph_eq _ (lateralHeatGraph_functional hL hH)]
  rfl

/-- A physical H² temperature with the homogeneous side trace and zero
normal trace on the insulated walls has the expected mixed Laplacian. -/
theorem lateralHeatOperator_mem_graph_of_h2 (u : SobolevEuclidean 2 2 2 G)
    (hN : (T).normalTrace u =ᵐ[(rectangularCavityBoundaryData hL hH).σ.restrict
      (CavityHeating.lateral.insulatedFaces L H)] 0)
    (w : S) (hW : (w : BoussinesqTemperature G) =
      SobolevMultiIndex.toLowerOrderL ℝ
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 2 G volume (by decide) u) :
    (lateralThermalToL2 hL hH w, -sobolevLaplacianL G u) ∈
      (lateralHeatOperator hL hH).graph := by
  apply (lateralHeatOperator_mem_graph_iff hL hH _ _).2
  refine ⟨w, rfl, fun v => ?_⟩
  rw [hW, cavityBoussinesqMixedGreenIdentity hL hH .lateral u hN v,
    Elliptic.load_apply_inner]
  change ⟪-sobolevLaplacianL G u, fnL ℝ _ 1 2 G volume v.val⟫_ℝ = _
  rw [fnL_eq_weakDeriv_zero]

private theorem lateralHeatOperator_lift (f : (lateralHeatOperator hL hH).domain) :
    ∃ w : S, lateralThermalToL2 hL hH w = f.val ∧
      ∀ v : S, ⟪lateralHeatOperator hL hH f, lateralThermalToL2 hL hH v⟫_ℝ =
        dirichletForm G w v :=
  (lateralHeatOperator_mem_graph_iff hL hH _ _).mp (LinearPMap.mem_graph _ f)

/-- The lateral heat operator is symmetric in physical volume L². -/
theorem lateralHeatOperator_isFormalAdjoint :
    (lateralHeatOperator hL hH).IsFormalAdjoint (lateralHeatOperator hL hH) := by
  intro f g
  obtain ⟨w, hw, h⟩ := lateralHeatOperator_lift hL hH f
  obtain ⟨z, hz, k⟩ := lateralHeatOperator_lift hL hH g
  rw [← hz, h, real_inner_comm, ← hw, k]
  exact (dirichletForm_isHermitian G z w).symm.trans (by simp)

private theorem lateralHeatOperator_exists_add (f : P) :
    ∃ x : (lateralHeatOperator hL hH).domain, x.val + lateralHeatOperator hL hH x = f := by
  let J := lateralThermalToL2 hL hH
  let w : S := (J).adjoint f
  let g := f - J w
  have hg : (J w, g) ∈ (lateralHeatOperator hL hH).graph := by
    apply (lateralHeatOperator_mem_graph_iff hL hH _ _).mpr
    refine ⟨w, rfl, fun v => ?_⟩
    have hR : ⟪w, v⟫_ℝ = ⟪f, J v⟫_ℝ := (J).adjoint_inner_left v f
    change ⟪w.val, v.val⟫_ℝ = ⟪f, J v⟫_ℝ at hR
    rw [← laplaceForm_apply_eq_inner, laplaceForm_apply_eq_dirichletForm_add] at hR
    change dirichletForm G w v + ⟪J w, J v⟫_ℝ = ⟪f, J v⟫_ℝ at hR
    change ⟪f - J w, J v⟫_ℝ = _
    rw [inner_sub_left]
    linarith only [hR]
  obtain ⟨x, hx, hAg⟩ := (LinearPMap.mem_graph_iff _).mp hg
  refine ⟨x, ?_⟩
  change x.val + lateralHeatOperator hL hH x = f
  rw [hx, hAg]
  dsimp [g]
  abel

/-- The mixed heat operator is maximal monotone on physical volume L². -/
theorem lateralHeatOperator_isMaximalMonotone : (lateralHeatOperator hL hH).IsMaximalMonotone := by
  refine ⟨?_, lateralHeatOperator_exists_add hL hH⟩
  intro f
  obtain ⟨w, hw, h⟩ := lateralHeatOperator_lift hL hH f
  rw [← hw, h]
  exact dirichletForm_self_nonneg G w

/-- The physical mixed heat semigroup with unit diffusivity. -/
def lateralHeatSemigroup (t : ℝ) : P →L[ℝ] P := (lateralHeatOperator hL hH).semigroup t

/-- The mixed heat semigroup is contractive in volume L². -/
theorem lateralHeatSemigroup_norm_le (f : P) {t : ℝ} (ht : 0 ≤ t) :
    ‖lateralHeatSemigroup hL hH t f‖ ≤ ‖f‖ :=
  (lateralHeatOperator_isMaximalMonotone hL hH).norm_semigroup_apply_le ht f

set_option maxHeartbeats 1600000 in
-- The semigroup lift and Sobolev norm use the same weak operator domain.
/-- Positive-time mixed heat smoothing with the physical H¹ norm and thermal
energy. The test-space lift represents the actual L² semigroup value. -/
theorem lateralHeatSemigroup_exists_h1 (f : P) {t : ℝ} (ht : 0 < t) :
    ∃ w : S, lateralThermalToL2 hL hH w = lateralHeatSemigroup hL hH t f ∧
      dirichletForm G w w ≤ ‖f‖ ^ 2 / t ∧
      ‖w‖ ≤ Real.sqrt (1 + t⁻¹) * ‖f‖ := by
  let A := lateralHeatOperator hL hH
  let u := lateralHeatSemigroup hL hH t f
  obtain ⟨hu, hAu⟩ := LinearPMap.semigroup_apply_mem_domain_of_isFormalAdjoint
    (lateralHeatOperator_isMaximalMonotone hL hH) (lateralHeatOperator_isFormalAdjoint hL hH) f ht
  let x : A.domain := ⟨u, hu⟩
  obtain ⟨w, hw, h⟩ := lateralHeatOperator_lift hL hH x
  change lateralThermalToL2 hL hH w = u at hw
  have hn : ‖u‖ ≤ ‖f‖ := lateralHeatSemigroup_norm_le hL hH f ht.le
  have he : dirichletForm G w w ≤ ‖f‖ ^ 2 / t := calc
    _ = ⟪A x, u⟫_ℝ := by rw [← hw, h]
    _ ≤ ‖A x‖ * ‖u‖ := real_inner_le_norm _ _
    _ ≤ (‖f‖ / t) * ‖f‖ :=
      mul_le_mul hAu hn (norm_nonneg _) (div_nonneg (norm_nonneg _) ht.le)
    _ = _ := by ring
  refine ⟨w, hw, he, ?_⟩
  have hnorm : ‖w‖ ^ 2 = dirichletForm G w w + ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪w.val, w.val⟫_ℝ = _
    rw [← laplaceForm_apply_eq_inner, laplaceForm_apply_eq_dirichletForm_add,
      ← real_inner_self_eq_norm_sq, ← hw]
    rfl
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), hnorm]
  have hsq : ‖u‖ ^ 2 ≤ ‖f‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  calc
    _ ≤ ‖f‖ ^ 2 / t + ‖f‖ ^ 2 := add_le_add he hsq
    _ = _ := by ring

open LinearPMap.PowDomain

local notation "A" => lateralHeatOperator hL hH
local notation "J" => lateralThermalToL2 hL hH

/-- The physical mixed Laplacian is self-adjoint. -/
theorem lateralHeatOperator_isSelfAdjoint : IsSelfAdjoint A :=
  (lateralHeatOperator_isMaximalMonotone hL hH).isSelfAdjoint_of_isFormalAdjoint
    (lateralHeatOperator_isFormalAdjoint hL hH)

private abbrev lateralHeatLiftL : (A).PowDomain 1 →L[ℝ] S :=
  (J).adjoint.comp (applyL A 1 0 + applyL A 1 1)

set_option maxHeartbeats 1800000 in
-- The physical Sobolev and volume types share their dependent trace parameters.
private theorem lateralHeatLiftL_spec (x : (A).PowDomain 1) :
    J (lateralHeatLiftL hL hH x) = applyL A 1 0 x ∧
      ∀ v : S, ⟪applyL A 1 1 x, J v⟫_ℝ = dirichletForm G (lateralHeatLiftL hL hH x) v := by
  have hmem : applyL A 1 0 x ∈ (A).domain := applyL_mem_domain x (0 : Fin 1)
  have hA : A ⟨applyL A 1 0 x, hmem⟩ = applyL A 1 1 x := apply_applyL x (0 : Fin 1)
  obtain ⟨w, hw, hweak⟩ := lateralHeatOperator_lift hL hH ⟨applyL A 1 0 x, hmem⟩
  change J w = applyL A 1 0 x at hw
  rw [hA] at hweak
  have hident : lateralHeatLiftL hL hH x = w := by
    apply ext_inner_right ℝ
    intro v
    change ⟪(J).adjoint (applyL A 1 0 x + applyL A 1 1 x), v⟫_ℝ = ⟪w, v⟫_ℝ
    rw [(J).adjoint_inner_left, inner_add_left, hweak, ← hw, add_comm]
    change dirichletForm G w v + ⟪J w, J v⟫_ℝ = ⟪w.val, v.val⟫_ℝ
    exact (laplaceForm_apply_eq_dirichletForm_add G w v).symm.trans
      (laplaceForm_apply_eq_inner G w v)
  exact hident.symm ▸ ⟨hw, hweak⟩

/-- The canonical positive-time Sobolev lift of the lateral heat semigroup. -/
def lateralHeatSobolevSemigroup (t : ℝ) (f : P) : S :=
  lateralHeatLiftL hL hH (LinearPMap.semigroupLift A f 1 t)

/-- For positive time the H¹ lift and the physical L² heat solution agree. -/
theorem lateralHeatSobolevSemigroup_toL2 (f : P) {t : ℝ} (ht : 0 < t) :
    J (lateralHeatSobolevSemigroup hL hH t f) = lateralHeatSemigroup hL hH t f :=
  (lateralHeatLiftL_spec hL hH _).1.trans
    (LinearPMap.applyL_zero_semigroupLift (lateralHeatOperator_isMaximalMonotone hL hH)
      (lateralHeatOperator_isFormalAdjoint hL hH) ht)

/-- The heat orbit in the mixed trace space is continuous for positive time. -/
theorem lateralHeatSobolevSemigroup_continuousOn (f : P) :
    ContinuousOn (fun t => lateralHeatSobolevSemigroup hL hH t f) (Ioi 0) :=
  (lateralHeatLiftL hL hH).continuous.comp_continuousOn
    (LinearPMap.contDiffOn_semigroupLift (lateralHeatOperator_isMaximalMonotone hL hH)
      (lateralHeatOperator_isFormalAdjoint hL hH) f 1).continuousOn

/-- The canonical mixed heat lift has the same positive-time H¹ smoothing bound. -/
theorem lateralHeatSobolevSemigroup_norm_le (f : P) {t : ℝ} (ht : 0 < t) :
    ‖lateralHeatSobolevSemigroup hL hH t f‖ ≤ Real.sqrt (1 + t⁻¹) * ‖f‖ := by
  obtain ⟨w, hw, -, hn⟩ := lateralHeatSemigroup_exists_h1 hL hH f ht
  have := lateralThermalToL2_injective hL hH
    ((lateralHeatSobolevSemigroup_toL2 hL hH f ht).trans hw.symm)
  rwa [this]

/-- With arbitrary positive diffusivity the actual mixed heat orbit solves
the homogeneous weak heat equation on the physical test space. -/
theorem lateralHeatSemigroup_weakHeat (f : P) {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    ∃ b : P, HasDerivAt (fun s => lateralHeatSemigroup hL hH (ε * s) f) b t ∧
      ∀ v : S, ⟪b, J v⟫_ℝ +
        ε * dirichletForm G (lateralHeatSobolevSemigroup hL hH (ε * t) f) v = 0 := by
  let x := LinearPMap.semigroupLift A f 1 (ε * t)
  let a := applyL A 1 1 x
  have hpos := mul_pos hε ht
  have hd := LinearPMap.hasDerivAt_applyL_semigroupLift
    (lateralHeatOperator_isMaximalMonotone hL hH)
    (lateralHeatOperator_isFormalAdjoint hL hH) (u₀ := f) hpos (0 : Fin 1)
  have hclock : HasDerivAt (fun s : ℝ => ε * s) ε t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul ε
  refine ⟨ε • (-a), ?_, fun v => ?_⟩
  · have h := hd.scomp t hclock
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (LinearPMap.applyL_zero_semigroupLift (lateralHeatOperator_isMaximalMonotone hL hH)
      (lateralHeatOperator_isFormalAdjoint hL hH) (u₀ := f) (ℓ := 1) (mul_pos hε hs)).symm
  · have h := (lateralHeatLiftL_spec hL hH x).2 v
    change ⟪ε • (-a), J v⟫_ℝ + ε * dirichletForm G (lateralHeatLiftL hL hH x) v = 0
    rw [real_inner_smul_left, inner_neg_left, h, mul_neg, neg_add_cancel]

set_option maxHeartbeats 1800000 in
-- The physical Sobolev and volume types share their dependent trace parameters.
/-- The mixed heat step as a bounded operator from volume data to the
homogeneous physical H¹ space. -/
def lateralHeatSobolevSemigroupL (t : ℝ) (ht : 0 < t) : P →L[ℝ] S :=
  LinearMap.mkContinuous
    { toFun := lateralHeatSobolevSemigroup hL hH t
      map_add' := fun f g => lateralThermalToL2_injective hL hH (by
        rw [lateralHeatSobolevSemigroup_toL2 hL hH _ ht, map_add, map_add,
          lateralHeatSobolevSemigroup_toL2 hL hH f ht, lateralHeatSobolevSemigroup_toL2 hL hH g ht])
      map_smul' := fun c f => lateralThermalToL2_injective hL hH (by
        rw [lateralHeatSobolevSemigroup_toL2 hL hH _ ht, map_smul, map_smul,
          lateralHeatSobolevSemigroup_toL2 hL hH f ht]
        rfl) }
    (Real.sqrt (1 + t⁻¹)) (fun f => lateralHeatSobolevSemigroup_norm_le hL hH f ht)

set_option maxHeartbeats 1800000 in
-- The physical Sobolev and volume types share their dependent trace parameters.
private theorem lateralHeatSobolevSemigroup_continuousWithinAt
    {τ : Set ℝ} {x : ℝ} {g : ℝ → ℝ} {f : ℝ → P}
    (hg : ContinuousWithinAt g τ x) (hf : ContinuousWithinAt f τ x) (hx : 0 < g x) :
    ContinuousWithinAt (fun y => lateralHeatSobolevSemigroup hL hH (g y) (f y)) τ x := by
  let K := lateralHeatSobolevSemigroup hL hH
  let δ := g x / 2
  let C := Real.sqrt (1 + δ⁻¹)
  have hδ : 0 < δ := half_pos hx
  have hlow : ∀ᶠ y in 𝓝[τ] x, δ < g y :=
    (tendsto_order.1 hg).1 δ (half_lt_self hx)
  have hfix : Tendsto (fun y => K (g y) (f x)) (𝓝[τ] x) (𝓝 (K (g x) (f x))) :=
    ((lateralHeatSobolevSemigroup_continuousOn hL hH (f x)).continuousAt
      (Ioi_mem_nhds hx)).tendsto.comp hg
  have hsmall : Tendsto (fun y => K (g y) (f y) - K (g y) (f x)) (𝓝[τ] x) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y => C * ‖f y - f x‖) ?_ ?_
    · filter_upwards [hlow] with y hy
      have hy' : 0 < g y := hδ.trans hy
      let k := lateralHeatSobolevSemigroupL hL hH (g y) hy'
      change ‖k (f y) - k (f x)‖ ≤ C * ‖f y - f x‖
      rw [← map_sub]
      have hn := lateralHeatSobolevSemigroup_norm_le hL hH (f y - f x) hy'
      change ‖k (f y - f x)‖ ≤ _ at hn
      refine hn.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact Real.sqrt_le_sqrt (add_le_add_right (inv_anti₀ hδ hy.le) 1)
    · have hf' : Tendsto f (𝓝[τ] x) (𝓝 (f x)) := hf
      have hconst : Tendsto (fun _ : ℝ => f x) (𝓝[τ] x) (𝓝 (f x)) := tendsto_const_nhds
      simpa only [sub_self, norm_zero, mul_zero] using (hf'.sub hconst).norm.const_mul C
  change Tendsto (fun y => K (g y) (f y)) (𝓝[τ] x) (𝓝 (K (g x) (f x)))
  simpa only [sub_add_cancel, zero_add] using hsmall.add hfix

/-- The Duhamel contribution of prescribed volume forcing as a physical
homogeneous thermal field. The integration variable is the elapsed time. -/
def lateralHeatDuhamel (ε t : ℝ) (F : ℝ → P) : S :=
  ∫ s in (0 : ℝ)..t, lateralHeatSobolevSemigroup hL hH (ε * s) (F (t - s))

private theorem lateralHeatDuhamel_kernel_le {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    Real.sqrt (1 + (ε * s)⁻¹) ≤ 1 + (Real.sqrt ε)⁻¹ * s ^ (-1 / 2 : ℝ) := by
  have hbase : 0 ≤ (ε * s)⁻¹ := inv_nonneg.mpr (mul_nonneg hε.le hs.le)
  have hsplit : Real.sqrt ((ε * s)⁻¹) = (Real.sqrt ε)⁻¹ * s ^ (-1 / 2 : ℝ) := by
    rw [Real.sqrt_inv, Real.sqrt_mul hε.le, mul_inv,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hs.le, Real.sqrt_eq_rpow s]
  rw [← hsplit]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity)]
  nlinarith only [Real.sq_sqrt hbase, Real.sqrt_nonneg ((ε * s)⁻¹)]

set_option maxHeartbeats 1800000 in
-- The physical Sobolev and volume types share their dependent trace parameters.
/-- The physical Duhamel integral exists in the mixed H¹ space, agrees with
the volume semigroup integral, and obeys the integrable smoothing bound. -/
theorem lateralHeatDuhamel_spec (F : ℝ → P) {ε t M : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (hF : ContinuousOn F (Icc 0 t)) (hM : ∀ s ∈ Icc 0 t, ‖F s‖ ≤ M) :
    IntervalIntegrable (fun s => lateralHeatSobolevSemigroup hL hH (ε * s) (F (t - s)))
      volume 0 t ∧
    J (lateralHeatDuhamel hL hH ε t F) =
      (∫ s in (0 : ℝ)..t, lateralHeatSemigroup hL hH (ε * s) (F (t - s))) ∧
    ‖lateralHeatDuhamel hL hH ε t F‖ ≤ (t + 2 * Real.sqrt t / Real.sqrt ε) * M := by
  let K (s : ℝ) := lateralHeatSobolevSemigroup hL hH (ε * s) (F (t - s))
  let w (s : ℝ) := (1 + (Real.sqrt ε)⁻¹ * s ^ (-1 / 2 : ℝ)) * M
  have hM0 : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0 ⟨le_rfl, ht.le⟩)
  have hbound (s : ℝ) (hs : s ∈ Ioc 0 t) : ‖K s‖ ≤ w s := calc
    _ ≤ Real.sqrt (1 + (ε * s)⁻¹) * ‖F (t - s)‖ :=
      lateralHeatSobolevSemigroup_norm_le hL hH _ (mul_pos hε hs.1)
    _ ≤ Real.sqrt (1 + (ε * s)⁻¹) * M :=
      mul_le_mul_of_nonneg_left (hM _ ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1.le⟩)
        (Real.sqrt_nonneg _)
    _ ≤ w s := mul_le_mul_of_nonneg_right (lateralHeatDuhamel_kernel_le hε hs.1) hM0
  have hc : ContinuousOn K (Ioc 0 t) := by
    intro s hs
    have hmaps : MapsTo (fun v : ℝ => t - v) (Ioc 0 t) (Icc 0 t) :=
      fun v hv => ⟨sub_nonneg.mpr hv.2, sub_le_self t hv.1.le⟩
    apply lateralHeatSobolevSemigroup_continuousWithinAt hL hH
    · exact (continuous_const.mul continuous_id).continuousWithinAt
    · exact (hF (t - s) (hmaps hs)).comp
        (continuous_const.sub continuous_id).continuousWithinAt hmaps
    · exact mul_pos hε hs.1
  have hi : IntervalIntegrable (fun s : ℝ => s ^ (-1 / 2 : ℝ)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hiw : IntervalIntegrable w volume 0 t :=
    (intervalIntegrable_const.add (hi.const_mul (Real.sqrt ε)⁻¹)).mul_const M
  have hiK : IntervalIntegrable K volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    refine (hiw.1).mono'
      (hc.aestronglyMeasurable_of_isSeparable measurableSet_Ioc
        (TopologicalSpace.IsSeparable.of_separableSpace _)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hbound s hs
  refine ⟨hiK, ?_, ?_⟩
  · change J (∫ s in (0 : ℝ)..t, K s) = _
    rw [← (J).intervalIntegral_comp_comm hiK]
    exact intervalIntegral.integral_congr_Ioo_of_le ht.le fun s hs =>
      lateralHeatSobolevSemigroup_toL2 hL hH _ (mul_pos hε hs.1)
  · have hwInt : (∫ s in (0 : ℝ)..t, w s) = (t + 2 * Real.sqrt t / Real.sqrt ε) * M := by
      have hpow : (∫ s in (0 : ℝ)..t, s ^ (-1 / 2 : ℝ)) = 2 * Real.sqrt t := by
        have hhalf : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
        rw [integral_rpow (Or.inl (by norm_num)), hhalf, Real.zero_rpow (by norm_num),
          sub_zero, ← Real.sqrt_eq_rpow]
        ring
      unfold w
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hpow]
      rw [sub_zero]
      ring
    have h := intervalIntegral.norm_integral_le_of_norm_le ht.le
      (Eventually.of_forall hbound) hiw
    exact h.trans_eq hwInt

end

end ElmanSilvesterWathen.Chapter11
