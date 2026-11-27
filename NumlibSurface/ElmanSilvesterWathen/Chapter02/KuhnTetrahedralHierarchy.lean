/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.KuhnTetrahedralFaces
import NumlibSurface.ElmanSilvesterWathen.Chapter02.KuhnTetrahedralRefinement
import NumlibSurface.ElmanSilvesterWathen.Chapter02.TetrahedralP1PointJacobi

/-! # A fitted unit-cube tetrahedral P₁ hierarchy with fixed integral stride -/

namespace ElmanSilvesterWathen.Chapter02.KuhnTetrahedra

open Chapter01 EuclideanSpace Set TopologicalSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- Number of Cartesian cells along each axis at a level. Each refinement
divides every Cartesian width by the same positive integer stride. -/
def levelCount (N m : ℕ) : ℕ → ℕ
  | 0 => N
  | n + 1 => m * levelCount N m n

/-- All levels have at least one Cartesian cell in each coordinate. -/
theorem levelCount_pos {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (n : ℕ) :
    0 < levelCount N m n := by
  induction n with
  | zero => exact hN
  | succ n ih => exact Nat.mul_pos hm ih

private theorem levelSize_eq_mul {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (n : ℕ) :
    3 / (levelCount N m n : ℝ) = (m : ℝ) * (3 / (levelCount N m (n + 1) : ℝ)) := by
  have ha : (levelCount N m n : ℝ) ≠ 0 := by exact_mod_cast (levelCount_pos hN hm n).ne'
  have hb : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [levelCount, Nat.cast_mul]
  field_simp

/-- The actual nested fitted tetrahedral P₁ hierarchy of the unit cube.
The coarse-to-fine size ratio is the prescribed stride. -/
def hierarchy {N m : ℕ} (hN : 0 < N) (hm : 0 < m) :
    TetrahedralP1Hierarchy unitCube (fun n => CellIndex (levelCount N m n)) where
  level n := mesh (levelCount_pos hN hm n)
  refines n := exists_coarse_cell_containing hm (levelCount_pos hN hm n)
  size n := 3 / (levelCount N m n : ℝ)
  scale := by
    refine ⟨(1 : ℝ) / 24, by norm_num, fun n => ⟨?_, ?_, ?_⟩⟩
    · exact div_pos (by norm_num) (by exact_mod_cast levelCount_pos hN hm n)
    · intro i
      have he : (1 : ℝ) / 24 * (3 / (levelCount N m n : ℝ)) / 2 =
          1 / (16 * (levelCount N m n : ℝ)) := by
        ring
      rw [he]
      exact (cell_uniform_scale (levelCount_pos hN hm n) i).2
    · exact fun i => (cell_uniform_scale (levelCount_pos hN hm n) i).1
  coarseRatio := ⟨(m : ℝ), by exact_mod_cast hm,
    fun n => (levelSize_eq_mul hN hm n).le⟩

/-- The mesh scale satisfies the exact adjacent-level ratio. -/
theorem hierarchy_size_eq_mul {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (n : ℕ) :
    (hierarchy hN hm).size n = (m : ℝ) * (hierarchy hN hm).size (n + 1) :=
  levelSize_eq_mul hN hm n

/-- The unit cube contains its center. -/
theorem unitCube_nonempty : (unitCube : Set V).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ => 1 / 2), mem_axisBox.2 fun _ => ?_⟩
  norm_num

/-- The open cube is the interior of its closure. -/
theorem unitCube_regularOpen : interior (closure (unitCube : Set V)) = unitCube := by
  have h : (interior (unitCube : Set V)).Nonempty := by
    rw [unitCube.isOpen.interior_eq]
    exact unitCube_nonempty
  exact (Convex.interior_closure_eq_interior_of_nonempty_interior
    (convex_axisBox (fun _ => 0) (fun _ => 1)) h).trans
    unitCube.isOpen.interior_eq

/-- The fixed domain admits the Sobolev extension used by the weak
tetrahedral Galerkin approximation theorem. -/
theorem unitCube_extension : IsSobolevExtensionDomainAll 3 unitCube :=
  isSobolevExtensionDomainAll_axisUnitBox 3

end
end ElmanSilvesterWathen.Chapter02.KuhnTetrahedra
