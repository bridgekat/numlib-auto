/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.KuhnTetrahedralFaces
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodPatchGraph

/-! # Physical free midpoint edges on the Kuhn cube meshes -/

namespace ElmanSilvesterWathen.Chapter03.KuhnTaylorHood

open Approximation.SimplexLagrange Chapter01 Chapter02.KuhnTetrahedra EuclideanSpace
  Set TopologicalSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "K" => unitCube

private def vertexBit (a : Fin 4) (k : Fin 3) : ℕ :=
  if (a : ℕ) ≠ 0 ∧ (a : ℕ) ≤ (k : ℕ) + 1 then 1 else 0

private theorem vertex_relative {N : ℕ} (hN : 0 < N) (i : CellIndex N) (a : Fin 4) (k : Fin 3) :
    relativeCoord i.1 (vertex hN i a) k = (vertexBit a (i.2.symm k) : ℝ) := by
  have h := relativeCoord_vertex hN i a (i.2.symm k)
  rw [Equiv.apply_symm_apply] at h
  rw [h, vertexBit]
  split <;> norm_num

private theorem bit_comparable : ∀ a b : Fin 4,
    (∀ k, vertexBit a k ≤ vertexBit b k) ∨ (∀ k, vertexBit b k ≤ vertexBit a k) := by
  decide

/-- Vertices of every Kuhn tetrahedron belong to one coordinatewise chain. -/
theorem vertex_comparable {N : ℕ} (hN : 0 < N) (i : CellIndex N) (a b : Fin 4) :
    (∀ k : Fin 3, vertex hN i a k ≤ vertex hN i b k) ∨
      (∀ k : Fin 3, vertex hN i b k ≤ vertex hN i a k) := by
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have mono {r s : Fin 4} (h : ∀ k, vertexBit r k ≤ vertexBit s k) (k : Fin 3) :
      vertex hN i r k ≤ vertex hN i s k := by
    have hr := vertex_relative hN i r k
    have hs := vertex_relative hN i s k
    have hc : (vertexBit r (i.2.symm k) : ℝ) ≤ (vertexBit s (i.2.symm k) : ℝ) := by
      exact_mod_cast h (i.2.symm k)
    simp only [relativeCoord] at hr hs
    exact (mul_le_mul_iff_of_pos_left hpos).1 (by linarith)
  exact (bit_comparable a b).imp mono mono

private theorem upper_relative {N : ℕ} (hN : 0 < N) (i : CellIndex N) (k : Fin 3) :
    relativeCoord i.1 (vertex hN i 1) k = 1 := by
  rw [vertex_relative]
  have h : 1 ≤ ((i.2.symm k : Fin 3) : ℕ) + 1 := by omega
  simp [vertexBit, h]

private theorem lower_relative {N : ℕ} (hN : 0 < N) (i : CellIndex N) (k : Fin 3) :
    relativeCoord i.1 (vertex hN i 0) k = 0 := by
  simp [vertex_relative, vertexBit]

/-- The free-edge graph is connected on every Kuhn tetrahedron whose
Cartesian box avoids all upper walls or avoids all lower walls. -/
theorem freeEdgeGraph_preconnected_of_one_sided_box {N : ℕ} (hN : 0 < N) (i : CellIndex N)
    (h : (∀ k, (i.1 k : ℕ) + 1 < N) ∨ (∀ k, 0 < (i.1 k : ℕ))) :
    (stokesTetrahedronFreeEdgeGraph (mesh hN) i).Preconnected := by
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  apply stokesTetrahedronFreeEdgeGraph_preconnected_of_interior_vertex (mesh hN) i
  rcases h with h | h
  · refine ⟨1, mem_axisBox.2 fun k => ?_⟩
    change 0 < vertex hN i 1 k ∧ vertex hN i 1 k < 1
    have hk := upper_relative hN i k
    simp only [relativeCoord] at hk
    have hlo : 0 ≤ ((i.1 k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hhi : ((i.1 k : ℕ) : ℝ) + 1 < N := by exact_mod_cast h k
    exact ⟨(mul_pos_iff_of_pos_left hpos).1 (by linarith),
      (mul_lt_mul_iff_of_pos_left hpos).1 (by linarith)⟩
  · refine ⟨0, mem_axisBox.2 fun k => ?_⟩
    change 0 < vertex hN i 0 k ∧ vertex hN i 0 k < 1
    have hk := lower_relative hN i k
    simp only [relativeCoord] at hk
    have hlo : 0 < ((i.1 k : ℕ) : ℝ) := by exact_mod_cast h k
    have hhi : ((i.1 k : ℕ) : ℝ) < N := by exact_mod_cast (i.1 k).isLt
    exact ⟨(mul_pos_iff_of_pos_left hpos).1 (by linarith),
      (mul_lt_mul_iff_of_pos_left hpos).1 (by linarith)⟩

/-- The physical body diagonal of each tetrahedron joins the lower
and upper corners of its Cartesian box. -/
def bodyEdge : Edge 3 := stokesTetrahedronEdgeOf (0 : Fin 4) (1 : Fin 4) (by decide)

/-- The physical midpoint of a Cartesian subcube. -/
def boxCenter {N : ℕ} (a : Fin 3 → Fin N) : V :=
  WithLp.toLp 2 (fun k => (((a k : ℕ) : ℝ) + 1 / 2) / (N : ℝ))

/-- All six body-diagonal slots in one Cartesian cube have the same physical node. -/
theorem bodyNode_eq {N : ℕ} (hN : 0 < N) (i : CellIndex N) :
    stokesTetrahedronP2Node (mesh hN) i (.inr bodyEdge) = boxCenter i.1 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [stokesTetrahedronP2Node_edge_eq (mesh hN) i bodyEdge (show (0 : Fin 4) ≠ 1 by decide) rfl]
  ext k
  change ((1 / 2 : ℝ) • (vertex hN i 0 + vertex hN i 1)) k = boxCenter i.1 k
  rw [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  apply mul_left_cancel₀ hn
  have h₀ := lower_relative hN i k
  have h₁ := upper_relative hN i k
  simp only [relativeCoord] at h₀ h₁
  change (N : ℝ) * (1 / 2 * (vertex hN i 0 k + vertex hN i 1 k)) =
    (N : ℝ) * ((((i.1 k : ℕ) : ℝ) + 1 / 2) / (N : ℝ))
  rw [mul_div_cancel₀ _ hn]
  nlinarith only [h₀, h₁]

private theorem boxCenter_mem_cube {N : ℕ} (hN : 0 < N) (a : Fin 3 → Fin N) :
    boxCenter a ∈ (K : Set V) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  apply mem_axisBox.2
  intro k
  change 0 < (((a k : ℕ) : ℝ) + 1 / 2) / (N : ℝ) ∧ _ < 1
  have h₀ : (0 : ℝ) ≤ (a k : ℕ) := Nat.cast_nonneg _
  have h₁ : ((a k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt (a k).isLt
  exact ⟨div_pos (by linarith) hn, (div_lt_one hn).2 (by linarith)⟩

/-- The common body midpoint is a free node of the actual homogeneous quadratic space. -/
theorem bodyNode_free {N : ℕ} (hN : 0 < N) (a : Fin 3 → Fin N) :
    boxCenter a ∈ (mesh hN).freeNodes (p2Node (d := 3)) := by
  refine ⟨⟨⟨(a, 1), .inr bodyEdge⟩, bodyNode_eq hN (a, 1)⟩, ?_⟩
  intro h
  exact h.2 (unitCube.isOpen.interior_eq.symm ▸ boxCenter_mem_cube hN a)

private theorem localNode_mem_closure {N : ℕ} (hN : 0 < N) (i : CellIndex N) (q : P2Index 3) :
    stokesTetrahedronP2Node (mesh hN) i q ∈ closure (cell hN i : Set V) := by
  apply (mem_poissonAffineTetrahedron_closure (linear hN i) (origin i) _).2
  change (linear hN i).symm
    (linear hN i (WithLp.toLp 2 (p2Node q)) + origin i - origin i) ∈ _
  rw [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  exact poissonTetrahedronReferencePoint_mem_closure (p2Node_mem q)

private theorem localNode_injective {N : ℕ} (hN : 0 < N) (i : CellIndex N) :
    Function.Injective (stokesTetrahedronP2Node (mesh hN) i) := by
  intro a b h
  have hp : p2Node a = p2Node b :=
    WithLp.toLp_injective 2 ((linear hN i).injective (add_right_cancel h))
  by_contra hn
  have he := (p2_isNodal 3).eval_of_ne a b hn
  rw [← hp, (p2_isNodal 3).eval_self] at he
  exact one_ne_zero he

/-- The only local quadratic slots at a Cartesian box center are its own
six body-diagonal slots. -/
theorem bodyNode_eq_iff {N : ℕ} (hN : 0 < N)
    (a : Fin 3 → Fin N) (i : CellIndex N) (q : P2Index 3) :
    stokesTetrahedronP2Node (mesh hN) i q = boxCenter a ↔ i.1 = a ∧ q = .inr bodyEdge := by
  constructor
  · intro h
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hc := localNode_mem_closure hN i q
    rw [h] at hc
    have ha : i.1 = a := by
      funext k
      apply Fin.ext
      have hk := relativeCoord_mem_Icc hN i hc k
      change 0 ≤ (N : ℝ) * ((((a k : ℕ) : ℝ) + 1 / 2) / (N : ℝ)) - (i.1 k : ℕ) ∧
        (N : ℝ) * ((((a k : ℕ) : ℝ) + 1 / 2) / (N : ℝ)) - (i.1 k : ℕ) ≤ 1 at hk
      rw [mul_div_cancel₀ _ hn] at hk
      have h₀ : (i.1 k : ℕ) < (a k : ℕ) + 1 := by
        exact_mod_cast (show ((i.1 k : ℕ) : ℝ) < (a k : ℕ) + 1 by linarith [hk.1])
      have h₁ : (a k : ℕ) < (i.1 k : ℕ) + 1 := by
        exact_mod_cast (show ((a k : ℕ) : ℝ) < (i.1 k : ℕ) + 1 by linarith [hk.2])
      omega
    exact ⟨ha, localNode_injective hN i (h.trans (ha ▸ bodyNode_eq hN i).symm)⟩
  · rintro ⟨ha, rfl⟩
    exact (bodyNode_eq hN i).trans (congrArg boxCenter ha)

private theorem node_closure_cube {N : ℕ} (hN : 0 < N) (i : CellIndex N) (q : P2Index 3) :
    stokesTetrahedronP2Node (mesh hN) i q ∈ closure (K : Set V) :=
  closure_mono (cell_le_unitCube hN i) (localNode_mem_closure hN i q)

private theorem vertex_closure_cube {N : ℕ} (hN : 0 < N) (i : CellIndex N) (a : Fin 4) :
    vertex hN i a ∈ closure (K : Set V) :=
  node_closure_cube hN i (.inl a)

/-- A Kuhn vertex on both a lower and an upper cube wall has no free
midpoint on any edge incident to it. -/
theorem mixedWalls_not_freeEdge {N : ℕ} (hN : 0 < N) (i : CellIndex N)
    {a b : Fin 4} (hab : a ≠ b) (k l : Fin 3)
    (hlo : vertex hN i a k = 0) (hhi : vertex hN i a l = 1) :
    stokesTetrahedronEdgeOf a b hab ∉ stokesTetrahedronFreeEdges (mesh hN) i := by
  intro he
  have hf := ((mem_stokesTetrahedronFreeEdges (mesh hN)).1 he).2
  apply hf
  rw [frontier, unitCube.isOpen.interior_eq]
  refine ⟨node_closure_cube hN i _, fun hx => ?_⟩
  rw [stokesTetrahedronP2Node_edge_eq (mesh hN) i _ hab rfl] at hx
  have hb := closure_axisBox_subset (fun _ => 0) (fun _ => 1) (vertex_closure_cube hN i b)
  rcases vertex_comparable hN i a b with h | h
  · have h1 := h l
    rw [hhi] at h1
    have hbl : vertex hN i b l = 1 := le_antisymm (hb l).2 h1
    have hm := (mem_axisBox.1 hx l).2
    change ((1 / 2 : ℝ) • (vertex hN i a + vertex hN i b)) l < 1 at hm
    rw [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hhi, hbl] at hm
    norm_num at hm
  · have h0 := h k
    rw [hlo] at h0
    have hbk : vertex hN i b k = 0 := le_antisymm h0 (hb k).1
    have hm := (mem_axisBox.1 hx k).1
    change 0 < ((1 / 2 : ℝ) • (vertex hN i a + vertex hN i b)) k at hm
    rw [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hlo, hbk] at hm
    norm_num at hm

/-- The grid box touching the physical corner $(1,0,0)$. -/
def mixedBox {N : ℕ} (hN : 0 < N) (k : Fin 3) : Fin N :=
  if k = 0 then ⟨N - 1, by omega⟩ else ⟨0, hN⟩

/-- One Kuhn cell containing the corner $(1,0,0)$, in its third nonzero slot. -/
def mixedCell {N : ℕ} (hN : 0 < N) : CellIndex N :=
  (mixedBox hN, Equiv.swap 0 2)

/-- The physical cube corner with one upper and two lower coordinates. -/
abbrev mixedPoint : V := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private theorem mixedPoint_relative {N : ℕ} (hN : 0 < N) (k : Fin 3) :
    relativeCoord (mixedBox hN) mixedPoint k = if k = 0 then 1 else 0 := by
  have hs : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  fin_cases k <;>
    norm_num [relativeCoord, mixedBox, EuclideanSpace.single, Pi.single_apply, hs]

private theorem mixedBit_iff : ∀ (s : Equiv.Perm (Fin 3)) (b : Fin 4),
    (∀ k, vertexBit b (s.symm k) = if k = 0 then 1 else 0) ↔ b = 3 ∧ s 2 = 0 := by
  decide

/-- In the corner box, exactly those Kuhn cells whose last ordered axis
is the upper-wall axis contain the mixed corner. Its local slot is three. -/
theorem vertex_eq_mixedPoint_iff {N : ℕ} (hN : 0 < N) (s : Equiv.Perm (Fin 3)) (b : Fin 4) :
    vertex hN (mixedBox hN, s) b = mixedPoint ↔ b = 3 ∧ s 2 = 0 := by
  rw [← mixedBit_iff]
  have h (k : Fin 3) : relativeCoord (mixedBox hN) (vertex hN (mixedBox hN, s) b) k =
      relativeCoord (mixedBox hN) mixedPoint k ↔
      vertexBit b (s.symm k) = if k = 0 then 1 else 0 := by
    rw [vertex_relative hN (mixedBox hN, s), mixedPoint_relative]
    split <;> norm_cast
  constructor
  · intro he k
    exact (h k).1 (by rw [he])
  · intro hb
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    ext k
    apply mul_left_cancel₀ hn
    have he := (h k).2 (hb k)
    exact sub_left_inj.1 he

/-- The mixed upper/lower corner is an actual pressure vertex of the Kuhn mesh. -/
theorem mixedCorner_vertex {N : ℕ} (hN : 0 < N) :
    vertex hN (mixedCell hN) 3 = mixedPoint :=
  (vertex_eq_mixedPoint_iff hN _ _).2 (by decide)

/-- Reference vertex just before the indicated coordinate increases. -/
def stepBefore (r : Fin 3) : Fin 4 := ![2, 3, 0] r

private theorem step_bits : ∀ r k : Fin 3,
    (vertexBit r.succ k : ℤ) - (vertexBit (stepBefore r) k : ℤ) =
      if k = r then 1 else 0 := by
  decide

/-- The consecutive physical chord changing the ordered coordinate $r$. -/
theorem coordinateChord {N : ℕ} (hN : 0 < N) (i : CellIndex N) (r : Fin 3) :
    vertex hN i r.succ - vertex hN i (stepBefore r) =
      (N : ℝ)⁻¹ • EuclideanSpace.single (i.2 r) (1 : ℝ) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  ext k
  change (vertex hN i r.succ - vertex hN i (stepBefore r)) k =
    ((N : ℝ)⁻¹ • EuclideanSpace.single (i.2 r) (1 : ℝ)) k
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  apply mul_left_cancel₀ hn
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have h₀ := vertex_relative hN i r.succ k
  have h₁ := vertex_relative hN i (stepBefore r) k
  simp only [relativeCoord] at h₀ h₁
  have hb : (vertexBit r.succ (i.2.symm k) : ℝ) -
      (vertexBit (stepBefore r) (i.2.symm k) : ℝ) =
        EuclideanSpace.single (i.2 r) (1 : ℝ) k := by
    have he := step_bits r (i.2.symm k)
    by_cases hk : k = i.2 r
    · subst k
      simp only [Equiv.symm_apply_apply, ite_true] at he
      simpa [EuclideanSpace.single] using (show
        (vertexBit r.succ r : ℝ) - (vertexBit (stepBefore r) r : ℝ) = 1 by exact_mod_cast he)
    · have hne : i.2.symm k ≠ r := by
        intro h
        apply hk
        simpa only [Equiv.apply_symm_apply] using congrArg i.2 h
      rw [ite_eq_right hne] at he
      simpa [EuclideanSpace.single, Pi.single_apply, hk] using (show
        (vertexBit r.succ (i.2.symm k) : ℝ) -
          (vertexBit (stepBefore r) (i.2.symm k) : ℝ) = 0 by exact_mod_cast he)
  linarith only [h₀, h₁, hb]

/-- Nodal data of the mixed-corner affine pressure hat. -/
def mixedHatData (x : V) : ℝ := by
  classical
  exact if x = mixedPoint then 1 else 0

/-- The affine hat at the mixed corner increases in the first direction
on every incident Kuhn cell, and is zero on the other cells of its box. -/
theorem mixedHat_derivative {N : ℕ} (hN : 0 < N) (s : Equiv.Perm (Fin 3)) (c : ℝ) :
    stokesTetrahedronP1Derivative (mesh hN) (fun x => mixedHatData x - c) (mixedBox hN, s)
      (EuclideanSpace.single 0 1) = if s 2 = 0 then (N : ℝ) else 0 := by
  classical
  let r := s.symm 0
  have hc := coordinateChord hN (mixedBox hN, s) r
  have hr : s r = 0 := s.apply_symm_apply 0
  change vertex hN (mixedBox hN, s) r.succ - vertex hN (mixedBox hN, s) (stepBefore r) =
    (N : ℝ)⁻¹ • EuclideanSpace.single (s r) (1 : ℝ) at hc
  rw [hr] at hc
  let p (x : V) := mixedHatData x - c
  have hd := stokesTetrahedronP1Derivative_chord (mesh hN) p (mixedBox hN, s) (stepBefore r) r.succ
  change stokesTetrahedronP1Derivative (mesh hN) p (mixedBox hN, s)
      (vertex hN (mixedBox hN, s) r.succ - vertex hN (mixedBox hN, s) (stepBefore r)) =
    p (vertex hN (mixedBox hN, s) r.succ) -
      p (vertex hN (mixedBox hN, s) (stepBefore r)) at hd
  rw [hc, map_smul, smul_eq_mul] at hd
  dsimp only [p] at hd
  rw [sub_sub_sub_cancel_right] at hd
  have hb : ∀ r : Fin 3, stepBefore r = 3 → r ≠ 2 := by decide
  have ha : ∀ r : Fin 3, r.succ = 3 ↔ r = 2 := by decide
  have he : r = 2 ↔ s 2 = 0 := ⟨fun h => h ▸ hr, fun h => s.injective (hr.trans h.symm)⟩
  have hbefore : ¬ vertex hN (mixedBox hN, s) (stepBefore r) = mixedPoint := by
    rw [vertex_eq_mixedPoint_iff]
    exact fun h => hb r h.1 (he.2 h.2)
  have hafter : vertex hN (mixedBox hN, s) r.succ = mixedPoint ↔ s 2 = 0 := by
    rw [vertex_eq_mixedPoint_iff, ha, he, and_self]
  simp only [mixedHatData, hbefore, ite_false, hafter, sub_zero] at hd
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  by_cases h : s 2 = 0
  · rw [ite_eq_left h] at hd ⊢
    apply (mul_left_cancel₀ (inv_ne_zero hn))
    exact hd.trans (inv_mul_cancel₀ hn).symm
  · rw [ite_eq_right h] at hd ⊢
    exact (mul_eq_zero.1 hd).resolve_left (inv_ne_zero hn)

/-- The mixed corner has no neighbors in the actual free-midpoint facet-patch graph. -/
theorem mixedCorner_patchNeighborSet_eq_empty {N : ℕ} (hN : 0 < N) :
    (stokesTetrahedronFacetPatchFreeEdgeGraph (mesh hN) (mixedCell hN)).neighborSet
      (stokesTetrahedronFacetPatchCenterVertex (mesh hN) (mixedCell hN) 3) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro x hx
  change (stokesTetrahedronFacetPatchFreeEdgeGraph (mesh hN) (mixedCell hN)).Adj
    (stokesTetrahedronFacetPatchCenterVertex (mesh hN) (mixedCell hN) 3) x at hx
  obtain ⟨_, i, _, a, b, hab, hf, ha, _⟩ := hx
  change vertex hN i a = vertex hN (mixedCell hN) 3 at ha
  rw [mixedCorner_vertex hN] at ha
  exact mixedWalls_not_freeEdge hN i hab 1 0 (by simp [ha]) (by simp [ha]) hf

/-- The existing free-chord patch connectivity condition fails for
the genuine Kuhn triangulation at every positive grid count. -/
theorem not_facetPatchEdgeConnected {N : ℕ} (hN : 0 < N) :
    ¬ StokesTetrahedronFacetPatchEdgeConnected (mesh hN) := by
  intro h
  have hne : stokesTetrahedronFacetPatchCenterVertex (mesh hN) (mixedCell hN) 3 ≠
      stokesTetrahedronFacetPatchCenterVertex (mesh hN) (mixedCell hN) 0 := by
    intro he
    have hv : vertex hN (mixedCell hN) 3 = vertex hN (mixedCell hN) 0 :=
      congrArg Subtype.val he
    have ha := relativeCoord_vertex hN (mixedCell hN) 3 2
    rw [hv, relativeCoord_vertex] at ha
    norm_num at ha
  exact SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hne
    (mixedCorner_patchNeighborSet_eq_empty hN) (h (mixedCell hN) 3 0)

end
end ElmanSilvesterWathen.Chapter03.KuhnTaylorHood
