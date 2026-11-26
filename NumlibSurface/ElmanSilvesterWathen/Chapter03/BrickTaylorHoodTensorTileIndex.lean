/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPairedTiles
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTensorGrid

/-! # Indices of the fine faces crossing the paired brick tiling -/

namespace ElmanSilvesterWathen.Chapter03

open SimpleGraph

noncomputable section

/-- The tensor numbering of one-by-two-by-two tiles. -/
abbrev StokesBrickTensorTileIndex (nx ny nz : ℕ) := Fin nx × Fin ny × Fin nz

/-- The Cartesian ordinal of a tile in a specified direction. -/
def stokesBrickTensorTileCoord {nx ny nz : ℕ} (a : StokesBrickTensorTileIndex nx ny nz) :
    Fin 3 → ℕ :=
  ![a.1.val, a.2.1.val, a.2.2.val]

/-- The number of tiles on an axis. -/
def stokesBrickTensorTileCount (nx ny nz : ℕ) : Fin 3 → ℕ := ![nx, ny, nz]

/-- The fine brick in a tile, at the two long-axis slots. -/
def stokesBrickTensorTileCell {nx ny nz : ℕ} (a : StokesBrickTensorTileIndex nx ny nz)
    (s : Fin 2 × Fin 2) : StokesBrickFineTensorIndex nx (2 * ny) (2 * nz) :=
  (a.1, stokesBrickPairedCellSlot a.2.1 s.1, stokesBrickPairedCellSlot a.2.2 s.2)

/-- All positive normal fine faces across distinct tiles. The two
long-axis normal directions start at the upper slot in that direction;
the tangential fine slots remain free. -/
abbrev StokesBrickTensorTileFaceIndex (nx ny nz : ℕ) :=
  {e : Fin 3 × StokesBrickTensorTileIndex nx ny nz × (Fin 2 × Fin 2) //
    stokesBrickTensorTileCoord e.2.1 e.1 + 1 < stokesBrickTensorTileCount nx ny nz e.1 ∧
      (e.1 = 1 → e.2.2.1 = 1) ∧ (e.1 = 2 → e.2.2.2 = 1)}

namespace StokesBrickTensorTileFaceIndex

variable {nx ny nz : ℕ} (e : StokesBrickTensorTileFaceIndex nx ny nz)

/-- The physical outward direction from the lower tile. -/
abbrev axis : Fin 3 := e.val.1

/-- The tile on the lower side of the selected face. -/
abbrev low : StokesBrickTensorTileIndex nx ny nz := e.val.2.1

/-- The fine slots of the lower cell in that tile. -/
abbrev lowSlot : Fin 2 × Fin 2 := e.val.2.2

private theorem axis_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> decide

/-- The next tile on the positive normal axis. -/
def high : StokesBrickTensorTileIndex nx ny nz :=
  if h₀ : e.axis = 0 then
    (⟨e.low.1.val + 1, by
      simpa [h₀, stokesBrickTensorTileCoord, stokesBrickTensorTileCount] using e.property.1⟩,
      e.low.2)
  else if h₁ : e.axis = 1 then
    (e.low.1, ⟨e.low.2.1.val + 1, by
      simpa [h₁, stokesBrickTensorTileCoord, stokesBrickTensorTileCount] using e.property.1⟩,
      e.low.2.2)
  else
    (e.low.1, e.low.2.1, ⟨e.low.2.2.val + 1, by
      have h₂ := ((axis_cases e.axis).resolve_left h₀).resolve_left h₁
      simpa [h₂, stokesBrickTensorTileCoord, stokesBrickTensorTileCount] using e.property.1⟩)

/-- The upper fine cell uses its lower slot along a paired normal axis. -/
def highSlot : Fin 2 × Fin 2 :=
  (if e.axis = 1 then 0 else e.lowSlot.1, if e.axis = 2 then 0 else e.lowSlot.2)

/-- The fine brick on the lower side of the face. -/
abbrev lowFine : StokesBrickFineTensorIndex nx (2 * ny) (2 * nz) :=
  stokesBrickTensorTileCell e.low e.lowSlot

/-- The fine brick on the upper side of the face. -/
abbrev highFine : StokesBrickFineTensorIndex nx (2 * ny) (2 * nz) :=
  stokesBrickTensorTileCell e.high e.highSlot

/-- Coarse ordinals advance only in the oriented normal direction. -/
theorem high_coord (k : Fin 3) :
    stokesBrickTensorTileCoord e.high k =
      stokesBrickTensorTileCoord e.low k + if k = e.axis then 1 else 0 := by
  rcases axis_cases e.axis with h | h | h <;>
    fin_cases k <;> simp [high, h, stokesBrickTensorTileCoord]

/-- The two tiles of a selected face are distinct. -/
theorem low_ne_high : e.low ≠ e.high := by
  intro h
  have he := e.high_coord e.axis
  rw [← h, ite_eq_left rfl] at he
  omega

set_option maxHeartbeats 1200000 in
-- Across a paired normal axis the last lower slot meets the first upper slot.
/-- Fine ordinals advance by one on the normal axis and agree tangentially. -/
theorem highFine_coord (k : Fin 3) :
    stokesBrickFineTensorCoord e.highFine k =
      stokesBrickFineTensorCoord e.lowFine k + if k = e.axis then 1 else 0 := by
  have p (h : e.axis = 1) : e.lowSlot.1 = 1 := e.property.2.1 h
  have q (h : e.axis = 2) : e.lowSlot.2 = 1 := e.property.2.2 h
  rcases axis_cases e.axis with h | h | h
  · fin_cases k <;>
      simp [high, highSlot, h, stokesBrickFineTensorCoord, stokesBrickTensorTileCell]
  · fin_cases k <;>
      simp [high, highSlot, h, p h, stokesBrickFineTensorCoord, stokesBrickTensorTileCell,
        stokesBrickPairedCellSlot]
    omega
  · fin_cases k <;>
      simp [high, highSlot, h, q h, stokesBrickFineTensorCoord, stokesBrickTensorTileCell,
        stokesBrickPairedCellSlot]
    omega

/-- Choose one of the fine faces for a prescribed positive normal tile step. -/
def atStep (a : StokesBrickTensorTileIndex nx ny nz) (k : Fin 3)
    (h : stokesBrickTensorTileCoord a k + 1 < stokesBrickTensorTileCount nx ny nz k) :
    StokesBrickTensorTileFaceIndex nx ny nz :=
  ⟨(k, a, (if k = 1 then 1 else 0, if k = 2 then 1 else 0)),
    h, fun hk => ite_eq_left hk, fun hk => ite_eq_left hk⟩

private theorem fineCoord_injective :
    Function.Injective
      (stokesBrickFineTensorCoord (nx := nx) (ny := 2 * ny) (nz := 2 * nz)) := by
  intro a b h
  exact Prod.ext (Fin.ext (congrFun h 0))
    (Prod.ext (Fin.ext (congrFun h 1)) (Fin.ext (congrFun h 2)))

private theorem tileCell_injective :
    Function.Injective (fun p : StokesBrickTensorTileIndex nx ny nz × (Fin 2 × Fin 2) =>
      stokesBrickTensorTileCell p.1 p.2) := by
  rintro ⟨⟨x, y, z⟩, s, t⟩ ⟨⟨x', y', z'⟩, s', t'⟩ h
  have hx := congrArg Prod.fst h
  have hy := congrArg (fun i : StokesBrickFineTensorIndex nx (2 * ny) (2 * nz) => i.2.1.val) h
  have hz := congrArg (fun i : StokesBrickFineTensorIndex nx (2 * ny) (2 * nz) => i.2.2.val) h
  change x = x' at hx
  change 2 * y.val + s.val = 2 * y'.val + s'.val at hy
  change 2 * z.val + t.val = 2 * z'.val + t'.val at hz
  have hyy : y = y' := Fin.ext (by omega)
  have hzz : z = z' := Fin.ext (by omega)
  have hss : s = s' := Fin.ext (by omega)
  have htt : t = t' := Fin.ext (by omega)
  exact Prod.ext (Prod.ext hx (Prod.ext hyy hzz)) (Prod.ext hss htt)

set_option maxHeartbeats 2000000 in
-- Consecutive normal slots can cross a paired tile only at the end of a pair.
/-- Every positive normal fine-brick neighbor pair in distinct tiles
has its interface in the selected collection, with the actual fine slots. -/
theorem exists_of_crossTile {a b : StokesBrickTensorTileIndex nx ny nz}
    (s t : Fin 2 × Fin 2) (k : Fin 3) (hab : a ≠ b)
    (hnext : ∀ l, stokesBrickFineTensorCoord (stokesBrickTensorTileCell b t) l =
      stokesBrickFineTensorCoord (stokesBrickTensorTileCell a s) l + if l = k then 1 else 0) :
    ∃ f : StokesBrickTensorTileFaceIndex nx ny nz,
      f.axis = k ∧ f.low = a ∧ f.lowSlot = s ∧ f.high = b ∧ f.highSlot = t := by
  have hx : b.1.val = a.1.val + if (0 : Fin 3) = k then 1 else 0 := hnext 0
  have hy : 2 * b.2.1.val + t.1.val =
      2 * a.2.1.val + s.1.val + if (1 : Fin 3) = k then 1 else 0 := hnext 1
  have hz : 2 * b.2.2.val + t.2.val =
      2 * a.2.2.val + s.2.val + if (2 : Fin 3) = k then 1 else 0 := hnext 2
  have hvalid : stokesBrickTensorTileCoord a k + 1 < stokesBrickTensorTileCount nx ny nz k ∧
      (k = 1 → s.1 = 1) ∧ (k = 2 → s.2 = 1) := by
    rcases axis_cases k with hk | hk | hk
    · subst k
      norm_num at hx
      refine ⟨?_, by simp, by simp⟩
      change a.1.val + 1 < nx
      exact hx ▸ b.1.isLt
    · subst k
      norm_num at hx hy hz
      have hx' : a.1 = b.1 := Fin.ext hx.symm
      have hz' : a.2.2 = b.2.2 := Fin.ext (by omega)
      have hy' : a.2.1.val ≠ b.2.1.val :=
        fun h => hab (Prod.ext hx' (Prod.ext (Fin.ext h) hz'))
      refine ⟨?_, fun _ => Fin.ext (by omega), by simp⟩
      change a.2.1.val + 1 < ny
      omega
    · subst k
      norm_num at hx hy hz
      have hx' : a.1 = b.1 := Fin.ext hx.symm
      have hy' : a.2.1 = b.2.1 := Fin.ext (by omega)
      have hz' : a.2.2.val ≠ b.2.2.val :=
        fun h => hab (Prod.ext hx' (Prod.ext hy' (Fin.ext h)))
      refine ⟨?_, by simp, fun _ => Fin.ext (by omega)⟩
      change a.2.2.val + 1 < nz
      omega
  let f : StokesBrickTensorTileFaceIndex nx ny nz := ⟨(k, a, s), hvalid⟩
  have hcell : f.highFine = stokesBrickTensorTileCell b t := by
    apply fineCoord_injective
    funext l
    exact (f.highFine_coord l).trans (hnext l).symm
  have hf : (f.high, f.highSlot) = (b, t) := tileCell_injective hcell
  exact ⟨f, rfl, rfl, rfl, congrArg Prod.fst hf, congrArg Prod.snd hf⟩

end StokesBrickTensorTileFaceIndex

variable (nx ny nz : ℕ)

/-- The undirected adjacency graph obtained from the selected fine faces. -/
def stokesBrickTensorTileFaceGraph : SimpleGraph (StokesBrickTensorTileIndex nx ny nz) :=
  fromRel fun a b => ∃ e : StokesBrickTensorTileFaceIndex nx ny nz, e.low = a ∧ e.high = b

variable {nx ny nz}

private theorem fineFaceGraph_adj_of_oriented
    (e : StokesBrickTensorTileFaceIndex nx ny nz) :
    (stokesBrickTensorTileFaceGraph nx ny nz).Adj e.low e.high :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨e.low_ne_high, Or.inl ⟨e, rfl, rfl⟩⟩

private theorem fineFaceGraph_adj_x (a b : Fin nx) (y : Fin ny) (z : Fin nz)
    (h : a.val + 1 = b.val) :
    (stokesBrickTensorTileFaceGraph nx ny nz).Adj (a, y, z) (b, y, z) := by
  let e := StokesBrickTensorTileFaceIndex.atStep (a, y, z) 0
    (show a.val + 1 < nx by rw [h]; exact b.isLt)
  have he : e.high = (b, y, z) := by
    have hf : e.high.1 = b := Fin.ext (by simpa [e, StokesBrickTensorTileFaceIndex.atStep,
      StokesBrickTensorTileFaceIndex.high,
      StokesBrickTensorTileFaceIndex.axis] using h)
    exact Prod.ext hf (by simp [e, StokesBrickTensorTileFaceIndex.atStep,
      StokesBrickTensorTileFaceIndex.high,
      StokesBrickTensorTileFaceIndex.axis])
  exact he ▸ fineFaceGraph_adj_of_oriented e

private theorem fineFaceGraph_adj_y (x : Fin nx) (a b : Fin ny) (z : Fin nz)
    (h : a.val + 1 = b.val) :
    (stokesBrickTensorTileFaceGraph nx ny nz).Adj (x, a, z) (x, b, z) := by
  let e := StokesBrickTensorTileFaceIndex.atStep (x, a, z) 1
    (show a.val + 1 < ny by rw [h]; exact b.isLt)
  have he : e.high = (x, b, z) := by
    have hf : e.high.2.1 = b := Fin.ext (by simpa [e, StokesBrickTensorTileFaceIndex.atStep,
      StokesBrickTensorTileFaceIndex.high,
      StokesBrickTensorTileFaceIndex.axis] using h)
    exact Prod.ext (by simp [e, StokesBrickTensorTileFaceIndex.atStep,
      StokesBrickTensorTileFaceIndex.high,
      StokesBrickTensorTileFaceIndex.axis]) (Prod.ext hf (by simp [e,
      StokesBrickTensorTileFaceIndex.atStep, StokesBrickTensorTileFaceIndex.high,
      StokesBrickTensorTileFaceIndex.axis]))
  exact he ▸ fineFaceGraph_adj_of_oriented e

private theorem fineFaceGraph_adj_z (x : Fin nx) (y : Fin ny) (a b : Fin nz)
    (h : a.val + 1 = b.val) :
    (stokesBrickTensorTileFaceGraph nx ny nz).Adj (x, y, a) (x, y, b) := by
  let e := StokesBrickTensorTileFaceIndex.atStep (x, y, a) 2
    (show a.val + 1 < nz by rw [h]; exact b.isLt)
  have he : e.high = (x, y, b) := by
    have hf : e.high.2.2 = b := Fin.ext (by simpa [e, StokesBrickTensorTileFaceIndex.atStep,
      StokesBrickTensorTileFaceIndex.high,
      StokesBrickTensorTileFaceIndex.axis] using h)
    exact Prod.ext (by simp [e, StokesBrickTensorTileFaceIndex.atStep,
      StokesBrickTensorTileFaceIndex.high,
      StokesBrickTensorTileFaceIndex.axis]) (Prod.ext (by simp [e,
      StokesBrickTensorTileFaceIndex.atStep, StokesBrickTensorTileFaceIndex.high,
      StokesBrickTensorTileFaceIndex.axis]) hf)
  exact he ▸ fineFaceGraph_adj_of_oriented e

/-- Each step of the product of the three coordinate paths crosses a
selected fine interface. -/
theorem stokesBrickTensorTileFaceGraph_path_le :
    (pathGraph nx).boxProd ((pathGraph ny).boxProd (pathGraph nz)) ≤
      stokesBrickTensorTileFaceGraph nx ny nz := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  change (_ ∧ (y, z) = (y', z')) ∨ (_ ∧ x = x') at h
  rcases h with ⟨hd, he⟩ | ⟨hd, rfl⟩
  · cases he
    rcases pathGraph_adj.1 hd with hp | hp
    · exact fineFaceGraph_adj_x _ _ _ _ hp
    · exact (fineFaceGraph_adj_x _ _ _ _ hp).symm
  · change (_ ∧ z = z') ∨ (_ ∧ y = y') at hd
    rcases hd with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
    · rcases pathGraph_adj.1 hd with hp | hp
      · exact fineFaceGraph_adj_y _ _ _ _ hp
      · exact (fineFaceGraph_adj_y _ _ _ _ hp).symm
    · rcases pathGraph_adj.1 hd with hp | hp
      · exact fineFaceGraph_adj_z _ _ _ _ hp
      · exact (fineFaceGraph_adj_z _ _ _ _ hp).symm

private theorem oriented_pathAdj (e : StokesBrickTensorTileFaceIndex nx ny nz) :
    ((pathGraph nx).boxProd ((pathGraph ny).boxProd (pathGraph nz))).Adj e.low e.high := by
  have hx : e.high.1.val = e.low.1.val + if (0 : Fin 3) = e.axis then 1 else 0 := e.high_coord 0
  have hy : e.high.2.1.val = e.low.2.1.val + if (1 : Fin 3) = e.axis then 1 else 0 := e.high_coord 1
  have hz : e.high.2.2.val = e.low.2.2.val + if (2 : Fin 3) = e.axis then 1 else 0 := e.high_coord 2
  rcases StokesBrickTensorTileFaceIndex.axis_cases e.axis with hk | hk | hk
  · norm_num [hk] at hx hy hz
    exact Or.inl ⟨pathGraph_adj.2 (Or.inl hx.symm),
      Prod.ext (Fin.ext hy.symm) (Fin.ext hz.symm)⟩
  · norm_num [hk] at hx hy hz
    exact Or.inr ⟨Or.inl ⟨pathGraph_adj.2 (Or.inl hy.symm), Fin.ext hz.symm⟩, Fin.ext hx.symm⟩
  · norm_num [hk] at hx hy hz
    exact Or.inr ⟨Or.inr ⟨pathGraph_adj.2 (Or.inl hz.symm), Fin.ext hy.symm⟩, Fin.ext hx.symm⟩

/-- The graph of selected fine interfaces is exactly the product of paths
on the three coarse coordinates. -/
theorem stokesBrickTensorTileFaceGraph_eq_path :
    stokesBrickTensorTileFaceGraph nx ny nz =
      (pathGraph nx).boxProd ((pathGraph ny).boxProd (pathGraph nz)) := by
  refine le_antisymm ?_ stokesBrickTensorTileFaceGraph_path_le
  intro a b hab
  rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · exact oriented_pathAdj e
  · exact (oriented_pathAdj e).symm

/-- The selected fine interfaces connect the whole tensor tile numbering. -/
theorem stokesBrickTensorTileFaceGraph_preconnected :
    (stokesBrickTensorTileFaceGraph nx ny nz).Preconnected :=
  SimpleGraph.Preconnected.mono stokesBrickTensorTileFaceGraph_path_le
    ((preconnected_pathGraph _).boxProd ((preconnected_pathGraph _).boxProd
      (preconnected_pathGraph _)))

end
end ElmanSilvesterWathen.Chapter03
