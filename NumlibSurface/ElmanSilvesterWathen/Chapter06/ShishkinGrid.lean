/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section04
import Numlib.Approximation.Partition
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Shishkin grids for the reference square -/

open MeasureTheory Set TopologicalSpace WithLp

namespace ElmanSilvesterWathen.Chapter06

open Chapter01

noncomputable section

/-- The vertical transition line in Figure 6.11 and Table 6.3. Here $n$
is the number of panels in either direction on the whole square. -/
def shishkinTransition (ε : ℝ) (n : ℕ) : ℝ :=
  1 - 2 * ε * Real.log n

/-- The transition lies inside the square when the prescribed upper strip
has positive width less than two. -/
theorem shishkinTransition_mem_Ioo {ε : ℝ} {n : ℕ} (hε : 0 < ε) (hn : 1 < n)
    (hstrip : ε * Real.log n < 1) : shishkinTransition ε n ∈ Ioo (-1 : ℝ) 1 := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hp := mul_pos hε hlog
  constructor <;> unfold shishkinTransition <;> linarith

/-- At the prescribed transition the exponential in (6.7) equals $n^{-2}$. -/
theorem shishkinTransition_exponential {ε : ℝ} {n : ℕ} (hε : 0 < ε) (hn : 0 < n) :
    Real.exp (-(1 / ε) * (1 - shishkinTransition ε n)) = ((n : ℝ) ^ 2)⁻¹ := by
  have hx : -(1 / ε) * (1 - shishkinTransition ε n) =
      -(Real.log n + Real.log n) := by
    unfold shishkinTransition
    field_simp
    ring
  rw [hx, Real.exp_neg, Real.exp_add, Real.exp_log (by exact_mod_cast hn), pow_two]

/-- Uniform horizontal nodes for the two $2m$ by $m$ subgrids. -/
def shishkinHorizontalNode (m j : ℕ) : ℝ := -1 + (j : ℝ) / m

/-- The lower and upper halves each have $m$ uniform vertical panels. -/
def shishkinVerticalNode (ε : ℝ) (m j : ℕ) : ℝ :=
  let y := shishkinTransition ε (2 * m)
  if j ≤ m then -1 + (j : ℝ) / m * (y + 1)
  else y + ((j : ℝ) - m) / m * (1 - y)

/-- The widths and heights of the panels are constant within each strip. -/
theorem shishkinGrid_steps {ε : ℝ} {m : ℕ} (hm : 0 < m) (j : ℕ) :
    shishkinHorizontalNode m (j + 1) - shishkinHorizontalNode m j = 1 / m ∧
    shishkinVerticalNode ε m (j + 1) - shishkinVerticalNode ε m j =
      if j < m then (shishkinTransition ε (2 * m) + 1) / m
      else (1 - shishkinTransition ε (2 * m)) / m := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  constructor
  · unfold shishkinHorizontalNode
    push_cast
    ring
  · by_cases hj : j < m
    · simp only [shishkinVerticalNode, ite_eq_left hj, ite_eq_left hj.le, ite_eq_left (Nat.succ_le_of_lt hj),
        Nat.cast_add, Nat.cast_one]
      ring
    · by_cases he : j = m
      · subst j
        simp only [shishkinVerticalNode, ite_eq_right (show ¬m < m from lt_irrefl m),
          ite_eq_left le_rfl, ite_eq_right (show ¬ m + 1 ≤ m by omega), Nat.cast_add, Nat.cast_one,
          div_self hm']
        ring
      · have hgt : m < j := lt_of_le_of_ne (Nat.le_of_not_gt hj) (Ne.symm he)
        have hgt' : m < j + 1 := by omega
        simp only [shishkinVerticalNode, ite_eq_right hj, ite_eq_right (not_le_of_gt hgt),
          ite_eq_right (not_le_of_gt hgt'), Nat.cast_add, Nat.cast_one]
        ring

/-- The coordinates give interval partitions and meet at the source transition. -/
theorem shishkinGrid_partitions {ε : ℝ} {m : ℕ} (hm : 0 < m)
    (hy : shishkinTransition ε (2 * m) ∈ Ioo (-1 : ℝ) 1) :
    IsIntervalPartition (-1) 1 (2 * m) (shishkinHorizontalNode m) ∧
    IsIntervalPartition (-1) 1 (2 * m) (shishkinVerticalNode ε m) ∧
    shishkinVerticalNode ε m m = shishkinTransition ε (2 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have htwo : ¬ (2 * m ≤ m) := by omega
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j _
    exact sub_pos.mp ((shishkinGrid_steps (ε := ε) hm j).1.symm ▸ div_pos one_pos hm')
  · simp [shishkinHorizontalNode]
  · simp only [shishkinHorizontalNode, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hm'.ne']
    norm_num
  · intro j _
    apply (sub_pos (a := shishkinVerticalNode ε m (j + 1))
      (b := shishkinVerticalNode ε m j)).mp
    rw [(shishkinGrid_steps hm j).2]
    split
    · exact div_pos (by linarith only [hy.1]) hm'
    · exact div_pos (sub_pos.mpr hy.2) hm'
  · simp [shishkinVerticalNode]
  · simp only [shishkinVerticalNode, ite_eq_right htwo, Nat.cast_mul, Nat.cast_ofNat]
    rw [show (2 : ℝ) * m - m = m by ring, div_self hm'.ne']
    ring
  · simp [shishkinVerticalNode, div_self hm'.ne']

/-- The gradient errors $E_h$ and $E_h^*$ in Table 6.3. -/
def shishkinGradientErrors {Ω : Opens (FlowSpace 2)}
    (u galerkin streamline : SobolevEuclidean 2 1 2 Ω) : ℝ × ℝ :=
  (SobolevMultiIndex.gradNorm (u - galerkin), SobolevMultiIndex.gradNorm (u - streamline))

private theorem ae_avoid_grid_lines (x y : ℕ → ℝ) :
    ∀ᵐ z : FlowSpace 2 ∂volume, ∀ j : ℕ, z 0 ≠ x j ∧ z 1 ≠ y j := by
  rw [ae_all_iff]
  intro j
  have havoid (i : Fin 2) (t : ℝ) : ∀ᵐ z : FlowSpace 2 ∂volume, z i ≠ t := by
    have h : ∀ᵐ w : Fin 2 → ℝ ∂volume, w i ≠ t := by
      rw [show (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ : Fin 2 => volume) from rfl]
      exact Measure.ae_eval_ne (α := fun _ : Fin 2 => ℝ) (fun _ => volume) i t
    exact QuasiMeasurePreserving.ae
      (MeasurePreserving.quasiMeasurePreserving (PiLp.volume_preserving_ofLp (ι := Fin 2))) h
  exact (havoid 0 (x j)).and (havoid 1 (y j))

private def panelRectangle {m : ℕ} {x y : ℕ → ℝ}
    (hx : IsIntervalPartition (-1) 1 m x) (hy : IsIntervalPartition (-1) 1 m y)
    (ij : Fin m × Fin m) : PoissonRectangle where
  center := toLp 2 ![(x ij.1 + x (ij.1 + 1)) / 2, (y ij.2 + y (ij.2 + 1)) / 2]
  width := x (ij.1 + 1) - x ij.1
  height := y (ij.2 + 1) - y ij.2
  width_pos := sub_pos.mpr (hx.step _ ij.1.isLt)
  height_pos := sub_pos.mpr (hy.step _ ij.2.isLt)

private theorem panelRectangle_mem {m : ℕ} {x y : ℕ → ℝ}
    (hx : IsIntervalPartition (-1) 1 m x) (hy : IsIntervalPartition (-1) 1 m y)
    (ij : Fin m × Fin m) (z : FlowSpace 2) :
    z ∈ (panelRectangle hx hy ij).cell ↔
      z 0 ∈ Ioo (x ij.1) (x (ij.1 + 1)) ∧ z 1 ∈ Ioo (y ij.2) (y (ij.2 + 1)) := by
  change (_ < z 0 ∧ z 0 < _ ∧ _ < z 1 ∧ z 1 < _) ↔ _
  simp only [Set.mem_Ioo, and_assoc]
  simp only [panelRectangle, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (x ↑ij.1 + x (↑ij.1 + 1)) / 2 - (x (↑ij.1 + 1) - x ↑ij.1) / 2 = x ij.1 by ring,
    show (x ↑ij.1 + x (↑ij.1 + 1)) / 2 + (x (↑ij.1 + 1) - x ↑ij.1) / 2 = x (ij.1 + 1) by ring,
    show (y ↑ij.2 + y (↑ij.2 + 1)) / 2 - (y (↑ij.2 + 1) - y ↑ij.2) / 2 = y ij.2 by ring,
    show (y ↑ij.2 + y (↑ij.2 + 1)) / 2 + (y (↑ij.2 + 1) - y ↑ij.2) / 2 = y (ij.2 + 1) by ring]

private theorem partition_panel_unique {m : ℕ} {x : ℕ → ℝ}
    (hx : IsIntervalPartition (-1) 1 m x) {i j : Fin m} {t : ℝ}
    (hi : t ∈ Ioo (x i) (x (i + 1))) (hj : t ∈ Ioo (x j) (x (j + 1))) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hi.2.not_ge ((hx.mono (by exact h) j.isLt.le).trans hj.1.le)).elim
  · exact h
  · exact (hj.2.not_ge ((hx.mono (by exact h) i.isLt.le).trans hi.1.le)).elim

/-- The actual $2m$ by $2m$ rectangular partition of the reference square.
Its open cells are disjoint and omit only the finite grid lines. -/
def shishkinRectanglePartition {ε : ℝ} {m : ℕ} (hm : 0 < m)
    (hy : shishkinTransition ε (2 * m) ∈ Ioo (-1 : ℝ) 1) :
    PoissonRectanglePartition poissonReferenceSquare (Fin (2 * m) × Fin (2 * m)) := by
  obtain ⟨hx, hy, _⟩ := shishkinGrid_partitions hm hy
  let cell := panelRectangle hx hy
  have hcell (ij : Fin (2 * m) × Fin (2 * m)) : (cell ij).cell ≤ poissonReferenceSquare := by
    intro z hz
    obtain ⟨h₁, h₂⟩ := (panelRectangle_mem hx hy ij z).1 hz
    change (-1 : ℝ) < z 0 ∧ z 0 < 1 ∧ (-1 : ℝ) < z 1 ∧ z 1 < 1
    exact ⟨(hx.left_le ij.1.isLt.le).trans_lt h₁.1, h₁.2.trans_le (hx.le_right ij.1.isLt),
      (hy.left_le ij.2.isLt.le).trans_lt h₂.1, h₂.2.trans_le (hy.le_right ij.2.isLt)⟩
  refine ⟨cell, hcell, ?_, ?_⟩
  · intro ij kl hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hi hj
    obtain ⟨hi₁, hi₂⟩ := (panelRectangle_mem hx hy ij z).1 hi
    obtain ⟨hj₁, hj₂⟩ := (panelRectangle_mem hx hy kl z).1 hj
    exact hne (Prod.ext (partition_panel_unique hx hi₁ hj₁) (partition_panel_unique hy hi₂ hj₂))
  · filter_upwards [ae_avoid_grid_lines (shishkinHorizontalNode m) (shishkinVerticalNode ε m)]
      with z hz
    apply propext
    change z ∈ (⋃ i, ((cell i).cell : Set (FlowSpace 2))) ↔ z ∈ poissonReferenceSquare
    rw [Set.mem_iUnion]
    refine ⟨fun ⟨ij, hij⟩ => hcell ij hij, fun h => ?_⟩
    change (-1 : ℝ) < z 0 ∧ z 0 < 1 ∧ (-1 : ℝ) < z 1 ∧ z 1 < 1 at h
    obtain ⟨i, hi₀, hi₁, hi⟩ := hx.exists_mem_panel (by omega) ⟨h.1.le, h.2.1.le⟩
    obtain ⟨j, hj₀, hj₁, hj⟩ := hy.exists_mem_panel (by omega) ⟨h.2.2.1.le, h.2.2.2.le⟩
    let i' : Fin (2 * m) := ⟨i - 1, by omega⟩
    let j' : Fin (2 * m) := ⟨j - 1, by omega⟩
    refine ⟨(i', j'), (panelRectangle_mem hx hy _ z).2 ?_⟩
    have hi' : (i' : ℕ) + 1 = i := by dsimp [i']; omega
    have hj' : (j' : ℕ) + 1 = j := by dsimp [j']; omega
    rw [hi', hj']
    exact ⟨⟨hi.1.1.lt_of_ne (Ne.symm (hz (i - 1)).1), hi.1.2.lt_of_ne (hz i).1⟩,
      ⟨hj.1.1.lt_of_ne (Ne.symm (hz (j - 1)).2), hj.1.2.lt_of_ne (hz j).2⟩⟩

end
end ElmanSilvesterWathen.Chapter06
