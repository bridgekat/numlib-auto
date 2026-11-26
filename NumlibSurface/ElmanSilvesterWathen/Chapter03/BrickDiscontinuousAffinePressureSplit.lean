/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickDiscontinuousAffineSlopeEnergy
import Mathlib.Algebra.Order.Chebyshev

/-! # Physical L² pressure split for discontinuous affine brick pressures -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonBrickMesh Ω I)
local notation "mΩ" => volume.restrict (Ω : Set V)
local notation "K[" i "]" => (M.partition.cell i : Set V)
local notation "P" => StokesPressure Ω

private def elements : StokesElementPartition Ω I where
  cell := M.partition.cell
  cell_le := M.partition.cell_le
  cover := M.partition.iUnion_cell_ae_eq
  disjoint := fun _ _ h => (M.partition.cell_disjoint h).aedisjoint

private abbrev cellVolumeFinite (i : I) : IsFiniteMeasure (volume.restrict K[i]) :=
  isFiniteMeasure_restrict.2 (M.bounded.subset (M.partition.cell_le i)).measure_lt_top.ne

private def cellOne (i : I) : P := stokesCellConstantPressure (elements M) i (cellVolumeFinite M i)

private theorem cellOne_ae (i : I) : (cellOne M i : V → ℝ) =ᵐ[mΩ] K[i].indicator (fun _ => 1) :=
  let _ : IsFiniteMeasure (volume.restrict ((elements M).cell i : Set V)) := cellVolumeFinite M i
  stokesCellPressureExtension_ae (elements M) i _ (memLp_const (1 : ℝ))

omit [Finite I] in
private theorem restrict_le (i : I) : volume.restrict K[i] ≤ mΩ :=
  Measure.restrict_mono (M.partition.cell_le i) le_rfl

/-- Assemble one independent constant pressure value on each physical open brick. -/
def stokesBrickCellConstantExpansion : (I → ℝ) →ₗ[ℝ] P :=
  let _ := Fintype.ofFinite I
  ∑ i : I, (LinearMap.id.smulRight (cellOne M i)).comp (LinearMap.proj i)

/-- The reconstructed L² pressure has its assigned constant on the entire open brick a.e. -/
theorem stokesBrickCellConstantExpansion_ae (c : I → ℝ) (i : I) :
    (stokesBrickCellConstantExpansion M c : V → ℝ) =ᵐ[volume.restrict K[i]] fun _ => c i := by
  classical
  let _ := Fintype.ofFinite I
  let f (j : I) := c j • cellOne M j
  have he : stokesBrickCellConstantExpansion M c = ∑ j, f j := by
    simp only [stokesBrickCellConstantExpansion, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.smulRight_apply, LinearMap.id_apply, f]
  have hj (j : I) : (f j : V → ℝ) =ᵐ[volume.restrict K[i]]
      fun x => c j * (K[j].indicator (fun _ => (1 : ℝ))) x := by
    filter_upwards [ae_mono (restrict_le M i) (Lp.coeFn_smul (c j) (cellOne M j)),
      ae_mono (restrict_le M i) (cellOne_ae M j)] with x h₁ h₂
    change (c j • cellOne M j) x = _
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
  rw [he]
  filter_upwards [ae_mono (restrict_le M i) (Lp.coeFn_fun_finsetSum Finset.univ f),
    ae_all_iff.2 hj, ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx hh hi
  rw [hx]
  change ∑ j, f j x = _
  rw [Finset.sum_eq_single i]
  · rw [hh i, indicator_of_mem hi, mul_one]
  · intro j _ hji
    have hnot : x ∉ K[j] := fun he => Set.disjoint_left.1 (M.partition.cell_disjoint hji) he hi
    rw [hh j, indicator_of_notMem hnot, mul_zero]
  · simp

/-- The closed physical cellwise constant subspace of ambient L² pressure. -/
def stokesBrickCellConstants : Submodule ℝ P := LinearMap.range (stokesBrickCellConstantExpansion M)

instance : FiniteDimensional ℝ (stokesBrickCellConstants M) := by
  let _ := Fintype.ofFinite I
  exact LinearMap.finiteDimensional_range _

instance : CompleteSpace (stokesBrickCellConstants M) := FiniteDimensional.complete ℝ _

/-- Every pressure in the coarse subspace has a cellwise constant physical representative. -/
theorem stokesBrickCellConstants_rep (p : P) (hp : p ∈ stokesBrickCellConstants M) :
    ∃ c : I → ℝ, ∀ i, (p : V → ℝ) =ᵐ[volume.restrict K[i]] fun _ => c i := by
  obtain ⟨c, rfl⟩ := hp
  exact ⟨c, stokesBrickCellConstantExpansion_ae M c⟩

private theorem ambientOne_mem [IsFiniteMeasure mΩ] :
    stokesConstantPressure Ω ∈ stokesBrickCellConstants M := by
  classical
  let _ := Fintype.ofFinite I
  refine ⟨fun _ => 1, Lp.ext ?_⟩
  let q := stokesBrickCellConstantExpansion M (fun _ => 1)
  have he : (q : V → ℝ) =ᵐ[mΩ] fun _ => 1 := by
    let f : V → ℝ := q
    change ∀ᵐ x ∂mΩ, f x = 1
    rw [M.partition.volume_restrict_eq_sum, ae_finsetSum_measure_iff]
    exact fun i _ => stokesBrickCellConstantExpansion_ae M (fun _ => 1) i
  exact he.trans ((memLp_const (μ := mΩ) (p := 2) (1 : ℝ)).coeFn_toLp).symm

/-- Orthogonal projection onto physical cell constants preserves the volume-mean gauge. -/
theorem stokesBrickCellConstants_project_meanZero [IsFiniteMeasure mΩ] (p : P)
    (hp : p ∈ stokesMeanZeroPressure Ω) :
    (stokesBrickCellConstants M).starProjection p ∈ stokesMeanZeroPressure Ω := by
  let A := stokesBrickCellConstants M
  let one := stokesConstantPressure Ω
  have ho := A.starProjection_inner_eq_zero p one (ambientOne_mem M)
  have hg := (mem_stokesMeanZeroPressure_iff_inner Ω p).mp hp
  apply (mem_stokesMeanZeroPressure_iff_inner Ω _).mpr
  change ⟪one, A.starProjection p⟫_ℝ = 0
  change ⟪p - A.starProjection p, one⟫_ℝ = 0 at ho
  rw [inner_sub_left, real_inner_comm one p, hg, zero_sub, neg_eq_zero] at ho
  simpa only [real_inner_comm one (A.starProjection p)] using ho

omit [Finite I] in
private theorem slope_sq_le {i : I} (C : StokesBrickCartesianCell M i)
    (c : Option (Fin 3) → ℝ) {x : V} (hx : x ∈ K[i]) :
    (stokesBrickAffinePressure M i c x - c none) ^ 2 ≤ 3 * ∑ k : Fin 3, c (some k) ^ 2 := by
  let a (k : Fin 3) := poissonBrickCoords (M.linear i) (M.origin i) x k
  have ha (k : Fin 3) : |a k| ≤ 1 := by
    change |poissonBrickCoords (M.linear i) (M.origin i) x k| ≤ 1
    rw [C.coords_eq x hx k, abs_le]
    have h := C.unitCoord_mem hx k
    constructor
    · linarith only [h.1]
    · linarith only [h.2]
  have hpoly : stokesBrickAffinePressure M i c x - c none = ∑ k : Fin 3, c (some k) * a k := by
    simp [stokesBrickAffinePressure, a, add_comm (c none)]
  rw [hpoly]
  calc
    _ ≤ ((Finset.univ : Finset (Fin 3)).card : ℝ) * ∑ k : Fin 3, (c (some k) * a k) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, mul_pow]
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
      have hk : (a k) ^ 2 ≤ 1 := by
        rw [← sq_abs, ← one_pow 2]
        exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (ha k)
      exact (mul_le_mul_of_nonneg_left hk (sq_nonneg _)).trans_eq (mul_one _)

set_option maxHeartbeats 1800000 in
-- Compare the orthogonal projection with the admissible affine center values.
/-- The squared physical fluctuation off the cell constants is bounded by
three times the volume-weighted squared centered affine slopes. -/
theorem stokesBrickAffinePressure_fluctuation_sq_le [Fintype I]
    (C : ∀ i, StokesBrickCartesianCell M i) (p : P) (c : I → Option (Fin 3) → ℝ)
    (hp : ∀ i, (p : V → ℝ) =ᵐ[volume.restrict K[i]] stokesBrickAffinePressure M i (c i)) :
    ‖p - (stokesBrickCellConstants M).starProjection p‖ ^ 2 ≤
      3 * stokesBrickAffineSlopeEnergy M c := by
  let A := stokesBrickCellConstants M
  let q := stokesBrickCellConstantExpansion M (fun i => c i none)
  let r := p - q
  have hmin : ‖p - A.starProjection p‖ ≤ ‖r‖ := by
    rw [Submodule.starProjection_minimal]
    refine ciInf_le ?_ (⟨q, ⟨_, rfl⟩⟩ : A)
    exact ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩
  refine ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hmin).trans ?_
  rw [← real_inner_self_eq_norm_sq r, L2.inner_eq_integral_mul, (elements M).integral_mul_eq_sum,
    stokesBrickAffineSlopeEnergy, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let B : ℝ := 3 * ∑ k : Fin 3, c i (some k) ^ 2
  have hbound : ∀ᵐ x ∂volume.restrict K[i], r x * r x ≤ B := by
    filter_upwards [ae_mono (restrict_le M i) (Lp.coeFn_sub p q), hp i,
      stokesBrickCellConstantExpansion_ae M (fun j => c j none) i,
      ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hr hpx hqx hx
    change r x = _ at hr
    rw [hr, Pi.sub_apply, hpx, hqx, ← pow_two]
    exact slope_sq_le M (C i) (c i) hx
  have hI := ((Lp.memLp r).integrable_mul (Lp.memLp r)).mono_measure (restrict_le M i)
  let _ := cellVolumeFinite M i
  change (∫ x in K[i], r x * r x) ≤ _
  calc
    _ ≤ ∫ _ in K[i], B := integral_mono_ae hI (integrable_const _) hbound
    _ = _ := by rw [setIntegral_const, smul_eq_mul]; dsimp [B]; ring

end
end ElmanSilvesterWathen.Chapter03
