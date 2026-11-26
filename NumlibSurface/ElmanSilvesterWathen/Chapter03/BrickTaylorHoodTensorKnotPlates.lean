/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTensorKnotNodes
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTensorInterfaces

/-! # Exact physical paired plate certificates from ordered Cartesian knots -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3

namespace StokesBrickTaylorHoodTensorGrid

variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I} {nx ny nz : ℕ}
  (G : StokesBrickTaylorHoodPairedTensorGrid M nx ny nz)

local notation "Tiles" => StokesBrickTensorTileIndex nx ny nz
local notation "Fine" => StokesBrickFineTensorIndex nx (2 * ny) (2 * nz)
local notation "Slot" => Fin 2 × Fin 2
local notation "ix[" a "," c "]" => stokesBrickTensorTileCell a c
local notation "ord[" i "]" => stokesBrickFineTensorCoord i
local notation "ncell" => stokesBrickFineTensorCount nx (2 * ny) (2 * nz)
local notation "E₁" => M.nodalAssembly poissonQ1BrickFamily
local notation "E₂" => M.nodalAssembly poissonQ2BrickFamily

private def cellsAt (a : Tiles) : Slot ↪ I where
  toFun c := G.cells (ix[a, c])
  inj' c d h := by
    have he := G.cells.injective h
    have h₁ := congrArg (fun e : Fine => e.2.1.val) he
    have h₂ := congrArg (fun e : Fine => e.2.2.val) he
    change 2 * a.2.1.val + c.1.val = 2 * a.2.1.val + d.1.val at h₁
    change 2 * a.2.2.val + c.2.val = 2 * a.2.2.val + d.2.val at h₂
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private def plateWidths (a : Tiles) : StokesBrickPlateWidths where
  thin := G.width (ix[a, (0, 0)]) 0
  first s := G.width (ix[a, (s, 0)]) 1
  second s := G.width (ix[a, (0, s)]) 2
  thin_pos := G.width_pos _ _
  first_pos _ := G.width_pos _ _
  second_pos _ := G.width_pos _ _

private theorem width_eq_plateWidths (a : Tiles) (c : Slot) :
    G.width (ix[a, c]) =
      ![(G.plateWidths a).thin, (G.plateWidths a).first c.1, (G.plateWidths a).second c.2] := by
  funext k
  fin_cases k <;> rfl

private def pickCell (i : Fin 3) : Fin 2 := if i = 2 then 1 else 0
private def pickVertex (i : Fin 3) : Fin 2 := if i = 0 then 0 else 1
private def pickTest (i : Fin 3) : Fin 3 := if i = 1 then 2 else 1

private theorem pickVertex_index (i : Fin 3) : (pickCell i).val + (pickVertex i).val = i.val := by
  fin_cases i <;> decide

private theorem pickTest_index (i : Fin 3) :
    2 * (pickCell i).val + (pickTest i).val = i.val + 1 := by
  fin_cases i <;> decide

private def vertex (a : Tiles) (s : Fin 2) (i j : Fin 3) : (E₁).nodes :=
  (E₁).nodeIndex (G.cells (ix[a, (pickCell i, pickCell j)])) ![s, pickVertex i, pickVertex j]

private theorem vertex_eq (a : Tiles) (c : Slot) (b : Fin 3 → Fin 2) :
    (E₁).nodeIndex (G.cells (ix[a, c])) b =
      G.vertex a (b 0) (stokesTwoCellQ1Vertex c.1 (b 1)) (stokesTwoCellQ1Vertex c.2 (b 2)) := by
  apply Subtype.ext
  change (E₁).node (G.cells (ix[a, c])) b =
    (E₁).node (G.cells (ix[a, (pickCell _, pickCell _)])) ![b 0, pickVertex _, pickVertex _]
  ext k
  rw [G.q1_node_coordinate, G.q1_node_coordinate]
  congr 1
  fin_cases k
  · rfl
  · change 2 * a.2.1.val + c.1.val + (b 1).val =
      2 * a.2.1.val + (pickCell (stokesTwoCellQ1Vertex c.1 (b 1))).val +
        (pickVertex (stokesTwoCellQ1Vertex c.1 (b 1))).val
    have hh := pickVertex_index (stokesTwoCellQ1Vertex c.1 (b 1))
    change _ = c.1.val + (b 1).val at hh
    omega
  · change 2 * a.2.2.val + c.2.val + (b 2).val =
      2 * a.2.2.val + (pickCell (stokesTwoCellQ1Vertex c.2 (b 2))).val +
        (pickVertex (stokesTwoCellQ1Vertex c.2 (b 2))).val
    have hh := pickVertex_index (stokesTwoCellQ1Vertex c.2 (b 2))
    change _ = c.2.val + (b 2).val at hh
    omega

private def testOrdinal (a : Tiles) (i j : Fin 3) : Fin 3 → ℕ :=
  ![2 * a.1.val + 1, 4 * a.2.1.val + i.val + 1, 4 * a.2.2.val + j.val + 1]

private theorem testOrd_eq (a : Tiles) (i j k : Fin 3) :
    2 * ord[ix[a, (pickCell i, pickCell j)]] k +
      ((![1, pickTest i, pickTest j] : Fin 3 → Fin 3) k).val = testOrdinal a i j k := by
  fin_cases k
  · rfl
  · change 2 * (2 * a.2.1.val + (pickCell i).val) + (pickTest i).val = 4 * a.2.1.val + i.val + 1
    have hi := pickTest_index i
    omega
  · change 2 * (2 * a.2.2.val + (pickCell j).val) + (pickTest j).val = 4 * a.2.2.val + j.val + 1
    have hj := pickTest_index j
    omega

private def testPoint (a : Tiles) (i j : Fin 3) : V :=
  (E₂).node (G.cells (ix[a, (pickCell i, pickCell j)])) ![1, pickTest i, pickTest j]

private theorem testPoint_coord (a : Tiles) (i j k : Fin 3) :
    G.testPoint a i j k = G.refinedKnot k (testOrdinal a i j k) := by
  unfold testPoint
  rw [G.q2_node_coordinate, testOrd_eq]

private theorem testOrdinal_interior (a : Tiles) (i j k : Fin 3) :
    0 < testOrdinal a i j k ∧ testOrdinal a i j k < 2 * ncell k := by
  have hx := a.1.isLt
  have hy := a.2.1.isLt
  have hz := a.2.2.isLt
  have hi := i.isLt
  have hj := j.isLt
  fin_cases k
  · change 0 < 2 * a.1.val + 1 ∧ 2 * a.1.val + 1 < 2 * nx
    omega
  · change 0 < 4 * a.2.1.val + i.val + 1 ∧ 4 * a.2.1.val + i.val + 1 < 2 * (2 * ny)
    omega
  · change 0 < 4 * a.2.2.val + j.val + 1 ∧ 4 * a.2.2.val + j.val + 1 < 2 * (2 * nz)
    omega

private theorem testPoint_mem (a : Tiles) (i j : Fin 3) : G.testPoint a i j ∈ (Ω : Set V) := by
  let x := G.testPoint a i j
  change x ∈ (Ω : Set V)
  rw [G.domain_eq]
  apply mem_axisBox.2
  intro k
  change G.knot k 0 < G.testPoint a i j k ∧ G.testPoint a i j k < G.knot k (ncell k)
  rw [G.testPoint_coord]
  have hr := testOrdinal_interior a i j k
  have hm : testOrdinal a i j k ∈ Iic (2 * ncell k) := hr.2.le
  constructor
  · rw [← show G.refinedKnot k 0 = G.knot k 0 from G.refinedKnot_even k 0]
    exact (G.refinedKnot_strictMonoOn k) (show (0 : ℕ) ≤ 2 * ncell k by omega) hm hr.1
  · rw [← G.refinedKnot_even]
    have hend : 2 * ncell k ∈ Iic (2 * ncell k) := Set.mem_Iic.mpr le_rfl
    exact (G.refinedKnot_strictMonoOn k) hm hend hr.2

private def test (a : Tiles) (i j : Fin 3) : (E₂).freeNodes :=
  ⟨G.testPoint a i j,
    ⟨⟨⟨_, ![1, pickTest i, pickTest j]⟩, rfl⟩,
      fun h => h.2 (by rw [Ω.isOpen.interior_eq]; exact G.testPoint_mem a i j)⟩⟩

private theorem test_eq_iff_ord (a : Tiles) (i j : Fin 3) (p : Fine) (b : Fin 3 → Fin 3) :
    (E₂).node (G.cells p) b = (G.test a i j : V) ↔
      ∀ k, 2 * ord[p] k + (b k).val = testOrdinal a i j k := by
  constructor
  · intro h k
    change (E₂).node (G.cells p) b =
      (E₂).node (G.cells (ix[a, (pickCell i, pickCell j)])) ![1, pickTest i, pickTest j] at h
    exact (G.q2_node_ordinal_eq h k).trans (testOrd_eq a i j k)
  · intro h
    ext k
    change (E₂).node (G.cells p) b k = G.testPoint a i j k
    rw [G.q2_node_coordinate, G.testPoint_coord, h k]

private theorem twoCell_local_iff (i : Fin 3) (s : Fin 2) (b : Fin 3) :
    stokesTwoCellQ2LocalNode i s = some b ↔ 2 * s.val + b.val = i.val + 1 := by
  fin_cases i <;> fin_cases s <;> fin_cases b <;> decide

private theorem vec_eq_iff (x y z : Fin 3) (b : Fin 3 → Fin 3) :
    ![x, y, z] = b ↔ b 0 = x ∧ y = b 1 ∧ z = b 2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h₀,h₁,h₂⟩
    funext k
    fin_cases k
    · exact h₀.symm
    · exact h₁
    · exact h₂

private theorem local_iff (i j : Fin 3) (c : Slot) (b : Fin 3 → Fin 3) :
    stokesBrickPlateLocalNode i j c = some b ↔
      b 0 = 1 ∧ 2 * c.1.val + (b 1).val = i.val + 1 ∧
        2 * c.2.val + (b 2).val = j.val + 1 := by
  rw [← twoCell_local_iff, ← twoCell_local_iff]
  unfold stokesBrickPlateLocalNode
  cases stokesTwoCellQ2LocalNode i c.1 <;> cases stokesTwoCellQ2LocalNode j c.2 <;>
    simp [vec_eq_iff]

set_option maxHeartbeats 1600000 in
-- Compare the refined integer ordinates in the three physical directions.
private theorem test_on (a : Tiles) (i j : Fin 3) (c : Slot) (b : Fin 3 → Fin 3) :
    (E₂).node (G.cells (ix[a, c])) b = (G.test a i j : V) ↔
      stokesBrickPlateLocalNode i j c = some b := by
  rw [G.test_eq_iff_ord, local_iff]
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    change 2 * a.1.val + (b 0).val = 2 * a.1.val + 1 at h₀
    change 2 * (2 * a.2.1.val + c.1.val) + (b 1).val = 4 * a.2.1.val + i.val + 1 at h₁
    change 2 * (2 * a.2.2.val + c.2.val) + (b 2).val = 4 * a.2.2.val + j.val + 1 at h₂
    exact ⟨Fin.ext (by omega), by omega, by omega⟩
  · rintro ⟨h₀,h₁,h₂⟩ k
    fin_cases k
    · change 2 * a.1.val + (b 0).val = 2 * a.1.val + 1
      rw [h₀]
      rfl
    · change 2 * (2 * a.2.1.val + c.1.val) + (b 1).val = 4 * a.2.1.val + i.val + 1
      omega
    · change 2 * (2 * a.2.2.val + c.2.val) + (b 2).val = 4 * a.2.2.val + j.val + 1
      omega

private theorem test_off (a : Tiles) (i j : Fin 3) (e : I) (he : e ∉ range (G.cellsAt a))
    (b : Fin 3 → Fin 3) : (E₂).node e b ≠ (G.test a i j : V) := by
  intro hh
  obtain ⟨p, rfl⟩ := G.cells.surjective e
  have ho := (G.test_eq_iff_ord a i j p b).1 hh
  have h₀ := ho 0
  have h₁ := ho 1
  have h₂ := ho 2
  change 2 * p.1.val + (b 0).val = 2 * a.1.val + 1 at h₀
  change 2 * p.2.1.val + (b 1).val = 4 * a.2.1.val + i.val + 1 at h₁
  change 2 * p.2.2.val + (b 2).val = 4 * a.2.2.val + j.val + 1 at h₂
  have hi := i.isLt
  have hj := j.isLt
  have hby := (b 1).isLt
  have hbz := (b 2).isLt
  let y : Fin 2 := ⟨p.2.1.val - 2 * a.2.1.val, by omega⟩
  let z : Fin 2 := ⟨p.2.2.val - 2 * a.2.2.val, by omega⟩
  apply he
  refine ⟨(y, z), congrArg G.cells ?_⟩
  have hx : a.1 = p.1 := Fin.ext (by omega)
  have hy : stokesBrickPairedCellSlot a.2.1 y = p.2.1 := Fin.ext (by
    change 2 * a.2.1.val + (p.2.1.val - 2 * a.2.1.val) = p.2.1.val
    omega)
  have hz : stokesBrickPairedCellSlot a.2.2 z = p.2.2 := Fin.ext (by
    change 2 * a.2.2.val + (p.2.2.val - 2 * a.2.2.val) = p.2.2.val
    omega)
  exact Prod.ext hx (Prod.ext hy hz)

set_option maxHeartbeats 1700000 in
-- The constructor reuses the existing physical shape and zero-support theorems.
/-- The physical one-by-two-by-two plate at a paired tensor position.
Knot order gives positive widths, actual vertices, and all nine free test nodes. -/
def pairedPlate (a : Tiles) : StokesBrickTaylorHoodPlatePatch M :=
  StokesBrickTaylorHoodPlatePatch.ofNodalIncidences M (G.cellsAt a) (G.plateWidths a)
    (fun c => G.lower (ix[a, c]))
    (fun c => by
      rw [← G.width_eq_plateWidths]
      exact G.cell_eq _)
    (fun c x _ k => by
      rw [← G.width_eq_plateWidths]
      exact G.coords_eq _ x k)
    (G.vertex a) (G.vertex_eq a) (G.test a) (G.test_on a) (G.test_off a)

/-- The certificate uses the actual fine knot width in each direction. -/
theorem pairedPlate_width (a : Tiles) (c : Slot) (k : Fin 3) :
    (G.pairedPlate a).cellWidths c k = G.width (ix[a, c]) k :=
  congrFun (G.width_eq_plateWidths a c).symm k

/-- The paired physical tiling of the ordered tensor grid. -/
def pairedTiling : StokesBrickTaylorHoodTensorTiling G where
  plate := G.pairedPlate
  cell_eq _ _ := rfl

end StokesBrickTaylorHoodTensorGrid
end
end ElmanSilvesterWathen.Chapter03
