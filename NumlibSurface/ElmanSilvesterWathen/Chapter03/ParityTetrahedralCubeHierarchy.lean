/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.ParityTetrahedralCubeCorner

/-! # A shape-regular nested hierarchy carrying the corner pressure obstruction -/

namespace ElmanSilvesterWathen.Chapter03.ParityTetrahedralCube

open Chapter01 EuclideanSpace Filter Set TopologicalSpace
open scoped Topology

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

private abbrev ReferenceIndex := Bool × FiveTetrahedralCube.CellIndex

private def referenceCondition (j : ReferenceIndex) : ℝ :=
  ‖(referenceLinear j.1 j.2).toContinuousLinearMap‖ *
    ‖(referenceLinear j.1 j.2).symm.toContinuousLinearMap‖

/-- The physical affine chart condition number is bounded uniformly over
all positive side counts, positions and tetrahedral orientations. -/
theorem shape_regular : ∃ σ : ℝ, 0 < σ ∧ ∀ (N : ℕ) (hN : 0 < N) (i : CellIndex N),
    ‖(linear hN i).toContinuousLinearMap‖ *
      ‖(linear hN i).symm.toContinuousLinearMap‖ ≤ σ := by
  let σ := 1 + ∑ j : ReferenceIndex, referenceCondition j
  have hp : ∀ j, 0 ≤ referenceCondition j := fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hs : 0 ≤ ∑ j : ReferenceIndex, referenceCondition j := Finset.sum_nonneg (fun j _ => hp j)
  refine ⟨σ, by dsimp [σ]; positivity, fun N hN i => ?_⟩
  obtain ⟨hf, hb⟩ := chart_norms hN i
  rw [hf, hb]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : (N : ℝ)⁻¹ * (N : ℝ) = 1 := inv_mul_cancel₀ hn
  rw [mul_mul_mul_comm, he, one_mul]
  exact (Finset.single_le_sum (fun j _ => hp j)
      (Finset.mem_univ (parity i.1, i.2))).trans (by dsimp [σ]; linarith)

/-- Every physical parity tetrahedron has diameter at most three Cartesian widths. -/
theorem cell_diam_le {N : ℕ} (hN : 0 < N) (i : CellIndex N) :
    Metric.diam (cell hN i : Set V) ≤ 3 / (N : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hdiv : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
  have hcoord (k : Fin 3) : |(x - y) k| ≤ 1 / (N : ℝ) := by
    have h₀ := relativeCoord_mem_Ioo hN i hx k
    have h₁ := relativeCoord_mem_Ioo hN i hy k
    simp only [relativeCoord, mem_Ioo] at h₀ h₁
    rw [PiLp.sub_apply, abs_le]
    constructor
    · apply (mul_le_mul_iff_of_pos_left hn).1
      rw [mul_neg, hdiv, mul_sub]
      linarith [h₀.1, h₁.2]
    · apply (mul_le_mul_iff_of_pos_left hn).1
      rw [hdiv, mul_sub]
      linarith [h₀.2, h₁.1]
  rw [dist_eq_norm]
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs]
  calc
    _ ≤ ∑ _ : Fin 3, (1 / (N : ℝ)) ^ 2 :=
      Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hs : 0 ≤ (1 / (N : ℝ)) ^ 2 := sq_nonneg _
      rw [show (3 : ℝ) / N = 3 * (1 / (N : ℝ)) by ring, mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) hs

private def referenceInverseNorm (j : ReferenceIndex) : ℝ :=
  ‖(referenceLinear j.1 j.2).symm.toContinuousLinearMap‖

private def referenceInverseBound : ℝ := 1 + ∑ j : ReferenceIndex, referenceInverseNorm j

private theorem referenceInverseBound_pos : 0 < referenceInverseBound := by
  have h : 0 ≤ ∑ j : ReferenceIndex, referenceInverseNorm j :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  unfold referenceInverseBound
  linarith

private theorem inverse_norm_le {N : ℕ} (hN : 0 < N) (i : CellIndex N) :
    ‖(linear hN i).symm.toContinuousLinearMap‖ ≤ (N : ℝ) * referenceInverseBound := by
  rw [(chart_norms hN i).2]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change referenceInverseNorm (parity i.1, i.2) ≤ referenceInverseBound
  have he : referenceInverseNorm (parity i.1, i.2) ≤
      ∑ j : ReferenceIndex, referenceInverseNorm j :=
    Finset.single_le_sum (f := referenceInverseNorm) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (parity i.1, i.2))
  unfold referenceInverseBound
  linarith

/-- Each parity tetrahedron contains a physical closed ball of radius
at least a fixed positive constant times the Cartesian width. -/
theorem cell_contains_scaled_ball : ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (N : ℕ) (hN : 0 < N) (i : CellIndex N),
      ∃ z : V, Metric.closedBall z (ρ / (N : ℝ)) ⊆ cell hN i := by
  let ρ := 1 / (16 * referenceInverseBound)
  have hρ : 0 < ρ := by dsimp [ρ]; exact div_pos one_pos (mul_pos (by norm_num)
    referenceInverseBound_pos)
  refine ⟨ρ, hρ, fun N hN i => ?_⟩
  let T := linear hN i
  let o := origin hN i
  let u : V := WithLp.toLp 2 (fun _ => 1 / 4)
  let z := T u + o
  refine ⟨z, fun y hy => ?_⟩
  let d := T.symm (y - z)
  have hd : ‖d‖ ≤ 1 / 16 := by
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hy₀ : ‖y - z‖ ≤ ρ / (N : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
    calc
      ‖d‖ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖y - z‖ :=
        T.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ((N : ℝ) * referenceInverseBound) * (ρ / (N : ℝ)) :=
        mul_le_mul (inverse_norm_le hN i) hy₀ (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) referenceInverseBound_pos.le)
      _ = 1 / 16 := by dsimp [ρ]; field_simp [referenceInverseBound_pos.ne', hn]
  have hk (k : Fin 3) : -(1 / 16 : ℝ) ≤ d k ∧ d k ≤ 1 / 16 :=
    abs_le.1 ((PiLp.norm_apply_le d k).trans hd)
  have href : u + d ∈ referenceTetrahedron := by
    apply mem_referenceTetrahedron.2
    constructor
    · intro k
      change (0 : ℝ) < (u + d) k
      rw [PiLp.add_apply]
      change (0 : ℝ) < 1 / 4 + d k
      linarith [(hk k).1]
    · change (u + d) 0 + (u + d) 1 + (u + d) 2 < (1 : ℝ)
      simp only [PiLp.add_apply]
      change (1 / 4 + d 0) + (1 / 4 + d 1) + (1 / 4 + d 2) < (1 : ℝ)
      linarith [(hk 0).2, (hk 1).2, (hk 2).2]
  change y ∈ (poissonAffineTetrahedron T o : Set V)
  rw [← poissonAffineTetrahedron_image]
  refine ⟨u + d, href, ?_⟩
  change T (u + d) + o = y
  rw [map_add]
  change T u + T (T.symm (y - z)) + o = y
  rw [T.apply_symm_apply]
  dsimp only [z]
  abel

/-- The actual mesh diameter is the supremum of the physical cell diameters. -/
def meshDiameter {N : ℕ} (hN : 0 < N) : ℝ :=
  ⨆ i : CellIndex N, Metric.diam (cell hN i : Set V)

theorem meshDiameter_bounds {N : ℕ} (hN : 0 < N) :
    0 ≤ meshDiameter hN ∧ meshDiameter hN ≤ 3 / (N : ℝ) := by
  let _ : Nonempty (CellIndex N) := ⟨cornerCell hN⟩
  refine ⟨?_, ciSup_le (cell_diam_le hN)⟩
  have hb : BddAbove (range fun i : CellIndex N => Metric.diam (cell hN i : Set V)) :=
    ⟨3 / (N : ℝ), by rintro _ ⟨i, rfl⟩; exact cell_diam_le hN i⟩
  exact Metric.diam_nonneg.trans (le_ciSup hb (cornerCell hN))

/-- Ternary side counts start at three so every level has interior velocity nodes. -/
def sideCount (n : ℕ) : ℕ := 3 ^ (n + 1)

theorem sideCount_pos (n : ℕ) : 0 < sideCount n := by
  unfold sideCount
  positivity

theorem one_lt_sideCount (n : ℕ) : 1 < sideCount n := by
  rw [sideCount, pow_succ]
  have hp : 0 < (3 : ℕ) ^ n := by positivity
  omega

/-- The enclosed physical mesh at the given ternary refinement level. -/
def levelMesh (n : ℕ) : PoissonTetrahedralMesh cube (CellIndex (sideCount n)) :=
  mesh (sideCount_pos n)

/-- Each physical closed fine cell is contained in a physical closed coarse cell. -/
theorem level_refines (n : ℕ) (j : CellIndex (sideCount (n + 1))) :
    ∃ i : CellIndex (sideCount n),
      closure (cell (sideCount_pos (n + 1)) j : Set V) ⊆
        closure (cell (sideCount_pos n) i : Set V) := by
  apply exists_coarse_cell_containing (m := 3) (by decide) (by decide)
    (sideCount_pos n) (sideCount_pos (n + 1)) _ j
  unfold sideCount
  rw [pow_succ']

/-- The physical maximum cell diameter tends to zero on the nested hierarchy. -/
theorem level_meshDiameter_tendsto :
    Tendsto (fun n => meshDiameter (sideCount_pos n)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (meshDiameter_bounds (sideCount_pos n)).1)
    (fun n => (meshDiameter_bounds (sideCount_pos n)).2) ?_
  have h : ∀ n : ℕ, 3 / (sideCount n : ℝ) = ((3 : ℝ)⁻¹) ^ n := by
    intro n
    rw [sideCount, Nat.cast_pow, pow_succ, inv_pow]
    norm_num
    field_simp
  simpa only [h] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (3 : ℝ)⁻¹ by norm_num)
      (show (3 : ℝ)⁻¹ < 1 by norm_num))

/-- Every level has a nonzero mean-zero pressure annihilator on its
nonzero physical homogeneous Taylor–Hood velocity space. -/
theorem level_pressure_annihilator (n : ℕ) :
    stokesTetrahedronP2Velocity (levelMesh n) ≠ ⊥ ∧
      ∃ q : StokesPressure cube, IsTetrahedronTaylorHoodPressure (levelMesh n) q ∧ q ≠ 0 ∧
        ∀ u : stokesTetrahedronP2Velocity (levelMesh n), stokesPressureForm cube q u = 0 :=
  ⟨velocity_ne_bot (sideCount_pos n) (one_lt_sideCount n),
    corner_pressure_annihilator (sideCount_pos n)⟩

end
end ElmanSilvesterWathen.Chapter03.ParityTetrahedralCube
