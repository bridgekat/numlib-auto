/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPlateMass
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousPressure

/-! # Physical volume projection on a disjoint brick Taylor–Hood tiling -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Module Set TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I A : Type*} (M : PoissonBrickMesh Ω I)

/-- A disjoint tiling by actual one-by-two-by-two plates. Each fine cell
occurs precisely once among all local plate cell slots. -/
structure StokesBrickTaylorHoodTilePartition where
  plate : A → StokesBrickTaylorHoodPlatePatch M
  cell_bijective : Function.Bijective
    (fun z : A × (Fin 2 × Fin 2) => (plate z.1).cell z.2)

namespace StokesBrickTaylorHoodTilePartition

variable {M} (T : StokesBrickTaylorHoodTilePartition (A := A) M)

local notation "K" e => (M.partition.cell e : Set V)
/-- The open-cell integration domain of one physical tile. -/
def tile (a : A) : Opens V := (T.plate a).domain

local notation "D" a => (T.tile a : Set V)
local notation "mΩ" => volume.restrict (Ω : Set V)
local notation "m[" a "]" => volume.restrict (D a)
local notation "P" => StokesPressure Ω

private theorem mem_tile {a : A} {x : V} :
    x ∈ (T.tile a : Set V) ↔ ∃ c : Fin 2 × Fin 2, x ∈ M.partition.cell ((T.plate a).cell c) := by
  change x ∈ ((⨆ c : Fin 2 × Fin 2, M.partition.cell ((T.plate a).cell c) : Opens V) : Set V) ↔ _
  rw [Opens.coe_iSup, Set.mem_iUnion]
  rfl

/-- A fine cell in one tile does not occur in any other tile. -/
theorem cell_notMem_range_of_ne {a b : A} (h : a ≠ b) (c : Fin 2 × Fin 2) :
    (T.plate a).cell c ∉ range (T.plate b).cell := by
  rintro ⟨d, hd⟩
  apply h
  exact congrArg Prod.fst
    (T.cell_bijective.injective (a₁ := (a, c)) (a₂ := (b, d)) hd.symm)

/-- The open physical tile domains are pairwise disjoint. -/
theorem disjoint : Pairwise fun a b => Disjoint (D a) (D b) := by
  intro a b hab
  refine Set.disjoint_left.2 fun x hx hy => ?_
  obtain ⟨c, hc⟩ := (T.mem_tile).1 hx
  obtain ⟨d, hd⟩ := (T.mem_tile).1 hy
  have hn : (T.plate a).cell c ≠ (T.plate b).cell d :=
    fun he => T.cell_notMem_range_of_ne hab c ⟨d, he.symm⟩
  exact Set.disjoint_left.1 (M.partition.cell_disjoint hn) hc hd

/-- The tile domains cover the fitted domain up to its null fine-cell skeleton. -/
def elementPartition [Finite I] : StokesElementPartition Ω A where
  cell := T.tile
  cell_le a := (T.plate a).domain_le
  cover := by
    have he : (⋃ a, D a) = ⋃ e, K e := by
      ext x
      simp only [Set.mem_iUnion, T.mem_tile]
      constructor
      · rintro ⟨a, c, hx⟩
        exact ⟨(T.plate a).cell c, hx⟩
      · rintro ⟨e, hx⟩
        obtain ⟨⟨a, c⟩, rfl⟩ := T.cell_bijective.surjective e
        exact ⟨a, c, hx⟩
    rw [he]
    exact M.partition.iUnion_cell_ae_eq
  disjoint := fun _ _ h => (T.disjoint h).aedisjoint

variable [Finite I] [Fintype A]

/-- The domain volume is the sum of the physical tile volumes as measures. -/
theorem volume_restrict_eq_sum : mΩ = ∑ a : A, m[a] := by
  rw [← Measure.restrict_congr_set T.elementPartition.cover]
  change volume.restrict (⋃ a, D a) = _
  rw [Measure.restrict_iUnion T.disjoint (fun a => (T.tile a).isOpen.measurableSet),
    Measure.sum_fintype]

/-- An integrable physical function integrates by summing its tile integrals. -/
theorem integral_eq_sum {f : V → ℝ} (hf : Integrable f mΩ) :
    (∫ x in (Ω : Set V), f x) = ∑ a : A, ∫ x in D a, f x := by
  rw [T.volume_restrict_eq_sum]
  exact integral_finsetSum_measure fun a _ =>
    hf.mono_measure (Measure.restrict_mono (T.plate a).domain_le le_rfl)

/-- The physical mean of a volume pressure on one tile. -/
def pressureMean (p : P) (a : A) : ℝ :=
  (∫ x in D a, p x) / (T.plate a).volumeReal

/-- The physical pressure indicator of one tile. -/
def coarseHat (a : A) : P :=
  stokesCellConstantPressure T.elementPartition a (T.plate a).finiteVolume

omit [Fintype A] in
private theorem coarseHat_ae (a : A) :
    (T.coarseHat a : V → ℝ) =ᵐ[mΩ] (D a).indicator (fun _ => 1) := by
  unfold coarseHat stokesCellConstantPressure
  exact stokesCellPressureExtension_ae _ _ _ _

/-- Assign one independent volume pressure constant to each tile. -/
def coarseExpansion : (A → ℝ) →ₗ[ℝ] P :=
  ∑ a, (LinearMap.proj a).smulRight (T.coarseHat a)

/-- The piecewise constant space on the physical tiles. -/
def coarseSpace : Submodule ℝ P := LinearMap.range T.coarseExpansion

/-- The plate-constant space admits its physical L² orthogonal projection. -/
instance coarseSpace_complete : CompleteSpace T.coarseSpace := by
  let _ : FiniteDimensional ℝ T.coarseSpace := LinearMap.finiteDimensional_range _
  exact FiniteDimensional.complete ℝ _

/-- The tile constant expansion has the prescribed value on each physical tile. -/
theorem coarseExpansion_ae (c : A → ℝ) (a : A) :
    (T.coarseExpansion c : V → ℝ) =ᵐ[m[a]] fun _ => c a := by
  classical
  have he : T.coarseExpansion c = ∑ b, c b • T.coarseHat b := by
    simp [coarseExpansion, LinearMap.sum_apply]
  have hμ : m[a] ≤ mΩ := Measure.restrict_mono (T.plate a).domain_le le_rfl
  have hs (b : A) : ((c b • T.coarseHat b : P) : V → ℝ) =ᵐ[m[a]]
      fun x => c b * (D b).indicator (fun _ => 1) x :=
    ((Lp.coeFn_smul (c b) (T.coarseHat b)).filter_mono (ae_mono hμ)).trans
      (((T.coarseHat_ae b).filter_mono (ae_mono hμ)).mono
        fun x hx => congrArg (fun y => c b * y) hx)
  rw [he]
  filter_upwards [(Lp.coeFn_finsetSum Finset.univ (fun b => c b • T.coarseHat b)).filter_mono
    (ae_mono hμ), ae_all_iff.2 hs, ae_restrict_mem (T.plate a).domain.isOpen.measurableSet]
    with x hx hb hxa
  rw [hx, Finset.sum_apply]
  simp_rw [hb]
  rw [Finset.sum_eq_single a]
  · rw [indicator_of_mem hxa, mul_one]
  · intro b _ hba
    rw [indicator_of_notMem (fun hxb => Set.disjoint_left.1 (T.disjoint hba.symm) hxa hxb),
      mul_zero]
  · simp

omit [Fintype A] in
private theorem inner_coarseHat (p : P) (a : A) :
    ⟪p, T.coarseHat a⟫_ℝ = ∫ x in D a, p x := by
  rw [L2.inner_eq_integral_mul]
  have he (x : V) : p x * (D a).indicator (fun _ => 1) x = (D a).indicator (fun y => p y) x := by
    by_cases h : x ∈ D a <;> simp [h]
  calc
    _ = ∫ x, (D a).indicator (fun y => p y) x ∂mΩ := by
      apply integral_congr_ae
      filter_upwards [T.coarseHat_ae a] with x hx
      rw [hx, he]
    _ = _ := by
      rw [integral_indicator (T.tile a).isOpen.measurableSet,
        Measure.restrict_restrict_of_subset (show (T.tile a : Set V) ⊆ (Ω : Set V) from
          (T.plate a).domain_le)]

omit [Finite I] [Fintype A] in
private theorem volumeReal_set (a : A) :
    (T.plate a).volumeReal = volume.real (D a) := by
  simp [tile, StokesBrickTaylorHoodPlatePatch.volumeReal, Measure.real]

/-- Physical tile averaging is the orthogonal volume L² projection
onto the actual piecewise constant pressure space. -/
theorem starProjection_eq_coarseExpansion (p : P) :
    T.coarseSpace.starProjection p = T.coarseExpansion (T.pressureMean p) := by
  let q := T.coarseExpansion (T.pressureMean p)
  refine T.coarseSpace.eq_starProjection_of_mem_of_inner_eq_zero
    (show q ∈ T.coarseSpace from ⟨_, rfl⟩) ?_
  rintro _ ⟨c, rfl⟩
  change ⟪p - q, T.coarseExpansion c⟫_ℝ = 0
  have hz (a : A) : ⟪p - q, T.coarseHat a⟫_ℝ = 0 := by
    rw [inner_sub_left, T.inner_coarseHat, T.inner_coarseHat,
      integral_congr_ae (T.coarseExpansion_ae (T.pressureMean p) a), setIntegral_const,
      smul_eq_mul, ← T.volumeReal_set]
    dsimp only [pressureMean]
    rw [mul_comm, div_mul_cancel₀ _ (T.plate a).volumeReal_pos.ne', sub_self]
  simp only [coarseExpansion, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, inner_sum, real_inner_smul_right, hz, mul_zero, Finset.sum_const_zero]

/-- The pressure mass of tile constants uses the actual physical tile volumes. -/
theorem coarseExpansion_norm_sq (c : A → ℝ) :
    ‖T.coarseExpansion c‖ ^ 2 = ∑ a, (T.plate a).volumeReal * c a ^ 2 := by
  let g := T.coarseExpansion c
  rw [L2.norm_sq_eq_integral_sq]
  change (∫ x in (Ω : Set V), g x ^ 2) = _
  rw [T.integral_eq_sum (Lp.memLp g).integrable_sq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_congr_ae ((T.coarseExpansion_ae c a).mono
    (fun x hx => congrArg (fun t : ℝ => t ^ 2) hx)), setIntegral_const, smul_eq_mul,
    T.volumeReal_set]

/-- A globally mean-zero pressure has volume-weighted mean-zero tile averages. -/
theorem pressureMean_sum_volume_eq_zero [IsFiniteMeasure mΩ] (p : P)
    (hp : p ∈ stokesMeanZeroPressure Ω) :
    (∑ a, (T.plate a).volumeReal * T.pressureMean p a) = 0 := by
  calc
    _ = ∑ a, ∫ x in D a, p x := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [pressureMean, mul_comm, div_mul_cancel₀ _ (T.plate a).volumeReal_pos.ne']
    _ = ∫ x in (Ω : Set V), p x := (T.integral_eq_sum ((Lp.memLp p).integrable (by norm_num))).symm
    _ = 0 := (mem_stokesMeanZeroPressure Ω p).1 hp

/-- The physical pressure row of a tile-constant vector is the sum of
the corresponding tile divergence integrals with their coefficients. -/
theorem pressureForm_coarseExpansion (c : A → ℝ) (v : StokesVelocity Ω) :
    stokesPressureForm Ω (T.coarseExpansion c) v =
      ∑ a, c a * ∫ x in D a, stokesDivergence Ω v x := by
  have h (a : A) : stokesPressureForm Ω (T.coarseHat a) v =
      ∫ x in D a, stokesDivergence Ω v x := by
    unfold coarseHat stokesCellConstantPressure
    rw [stokesPressureForm_cellExtension]
    simp only [one_mul]
    rfl
  simp only [coarseExpansion, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, h]

/-- The squared norm of the global orthogonal fluctuation is exactly the
sum of the squared physical local mean-zero norms. -/
theorem fluctuation_norm_sq (c : (M.nodalAssembly poissonQ1BrickFamily).nodes → ℝ) :
    let p := stokesBrickTaylorHoodPressure M c
    ‖p - T.coarseSpace.starProjection p‖ ^ 2 = ∑ a, ‖(T.plate a).fluctuation c‖ ^ 2 := by
  intro p
  let q := T.coarseExpansion (T.pressureMean p)
  have hq : T.coarseSpace.starProjection p = q := T.starProjection_eq_coarseExpansion p
  rw [hq, L2.norm_sq_eq_integral_sq, T.integral_eq_sum (Lp.memLp (p - q)).integrable_sq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [L2.norm_sq_eq_integral_sq]
  apply integral_congr_ae
  have hμ : m[a] ≤ mΩ := Measure.restrict_mono (T.plate a).domain_le le_rfl
  let S := T.plate a
  let r := S.pressure c
  let t := T.pressureMean p a
  have hr : (r : V → ℝ) =ᵐ[m[a]] p := Lp.coeFn_monoMeasureL hμ p
  have hmean : (∫ x in D a, r x) / S.volumeReal = t := by
    rw [integral_congr_ae hr]
    rfl
  have hvol : S.volumeReal = (volume (S.domain : Set V)).toReal := T.volumeReal_set a
  have hfl : S.fluctuation c = r - t • stokesConstantPressure S.domain := by
    change stokesPressureMeanZeroProjection S.domain r = _
    rw [stokesPressureMeanZeroProjection_eq_sub_average, ← hvol]
    change r - ((∫ x in D a, r x) / S.volumeReal) • _ = _
    rw [hmean]
  have h1 : (stokesConstantPressure S.domain : V → ℝ) =ᵐ[m[a]] fun _ => 1 := by
    change (stokesConstantPressure S.domain : V → ℝ) =ᵐ[volume.restrict (S.domain : Set V)]
      fun _ => 1
    exact (memLp_const (1 : ℝ)).coeFn_toLp
  filter_upwards [(Lp.coeFn_sub p q).filter_mono (ae_mono hμ), T.coarseExpansion_ae
    (T.pressureMean p) a, hr,
    Lp.coeFn_sub r (t • stokesConstantPressure S.domain),
    Lp.coeFn_smul t (stokesConstantPressure S.domain), h1] with x hsub hqx hpx hs hx h1x
  rw [hfl, hsub, hs, Pi.sub_apply, Pi.sub_apply, hx, Pi.smul_apply, h1x, smul_eq_mul,
    mul_one, hpx]
  exact congrArg (fun y : ℝ => (p x - y) ^ 2) hqx

end StokesBrickTaylorHoodTilePartition
end
end ElmanSilvesterWathen.Chapter03
