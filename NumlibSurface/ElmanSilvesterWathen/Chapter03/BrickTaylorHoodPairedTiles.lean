/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTilePressure

/-! # Disjoint pairs of long-axis slots for a Cartesian plate tiling -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 TopologicalSpace

noncomputable section

/-- The two consecutive cells at the paired long-axis position. -/
def stokesBrickPairedCellSlot {n : ℕ} (a : Fin n) (s : Fin 2) : Fin (2 * n) :=
  ⟨2 * a.val + s.val, by omega⟩

private theorem pairedCellSlot_bijective (n : ℕ) :
    Function.Bijective (fun z : Fin n × Fin 2 => stokesBrickPairedCellSlot z.1 z.2) := by
  constructor
  · rintro ⟨a, s⟩ ⟨b, t⟩ h
    have he : 2 * a.val + s.val = 2 * b.val + t.val := congrArg Fin.val h
    have ha : a = b := Fin.ext (by omega)
    have hs : s = t := Fin.ext (by omega)
    exact Prod.ext ha hs
  · intro i
    let a : Fin n := ⟨i.val / 2, by omega⟩
    let s : Fin 2 := ⟨i.val % 2, by omega⟩
    refine ⟨(a, s), Fin.ext ?_⟩
    change 2 * (i.val / 2) + i.val % 2 = i.val
    omega

variable {Ω : Opens (FlowSpace 3)} {I : Type*}

/-- A tensor box with even counts on the two long axes has a disjoint
tile indexing. The input supplies its physical cell numbering and the
actual plates at all paired positions. Each physical fine cell is used once. -/
def stokesBrickTaylorHoodPairedTensorTiles (M : PoissonBrickMesh Ω I) (nx ny nz : ℕ)
    (cells : (Fin nx × Fin (2 * ny) × Fin (2 * nz)) ≃ I)
    (P : Fin nx × Fin ny × Fin nz → StokesBrickTaylorHoodPlatePatch M)
    (hc : ∀ a (c : Fin 2 × Fin 2), (P a).cell c =
      cells (a.1, stokesBrickPairedCellSlot a.2.1 c.1, stokesBrickPairedCellSlot a.2.2 c.2)) :
    StokesBrickTaylorHoodTilePartition (A := Fin nx × Fin ny × Fin nz) M where
  plate := P
  cell_bijective := by
    constructor
    · rintro ⟨⟨x, y, z⟩, s, t⟩ ⟨⟨x', y', z'⟩, s', t'⟩ h
      change (P (x, y, z)).cell (s, t) = (P (x', y', z')).cell (s', t') at h
      rw [hc, hc] at h
      have he := cells.injective h
      have hx : x = x' := congrArg Prod.fst he
      have hy := (pairedCellSlot_bijective ny).injective (a₁ := (y, s)) (a₂ := (y', s'))
        (congrArg (fun w => w.2.1) he)
      have hz := (pairedCellSlot_bijective nz).injective (a₁ := (z, t)) (a₂ := (z', t'))
        (congrArg (fun w => w.2.2) he)
      have hy' : y = y' := congrArg (fun w : Fin ny × Fin 2 => w.1) hy
      have hz' : z = z' := congrArg (fun w : Fin nz × Fin 2 => w.1) hz
      have hs' : s = s' := congrArg (fun w : Fin ny × Fin 2 => w.2) hy
      have ht' : t = t' := congrArg (fun w : Fin nz × Fin 2 => w.2) hz
      exact Prod.ext (Prod.ext hx (Prod.ext hy' hz')) (Prod.ext hs' ht')
    · intro i
      obtain ⟨⟨x, y, z⟩, rfl⟩ := cells.surjective i
      obtain ⟨⟨u, s⟩, hu⟩ := (pairedCellSlot_bijective ny).surjective y
      obtain ⟨⟨v, t⟩, hv⟩ := (pairedCellSlot_bijective nz).surjective z
      refine ⟨((x, u, v), (s, t)), ?_⟩
      change (P (x, u, v)).cell (s, t) = _
      rw [hc]
      change stokesBrickPairedCellSlot u s = y at hu
      change stokesBrickPairedCellSlot v t = z at hv
      change cells (x, stokesBrickPairedCellSlot u s, stokesBrickPairedCellSlot v t) = _
      rw [hu, hv]

end
end ElmanSilvesterWathen.Chapter03
