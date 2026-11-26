/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTensorTileIndex
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTileFaceAssembly

/-!
# Physical fine-face interfaces of the disjoint brick tensor tiling

Tiles fitted tensor grid and the physical plate patches determine all
positive-direction fine faces between tiles. The centered Q₂ face
nodes are actual free mesh nodes. The underlying physical adjacency
contains the product of the three tile-coordinate paths.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 Chapter08 EuclideanSpace Set SimpleGraph TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3

variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I} {nx ny nz : ℕ}

local notation "Tiles" => StokesBrickTensorTileIndex nx ny nz
local notation "FaceIx" => StokesBrickTensorTileFaceIndex nx ny nz
local notation "Fine" => StokesBrickFineTensorIndex nx (2 * ny) (2 * nz)
local notation "E₂" => M.nodalAssembly poissonQ2BrickFamily

/-- Physical plates at the paired positions of the fitted tensor grid. -/
structure StokesBrickTaylorHoodTensorTiling
    (G : StokesBrickTaylorHoodPairedTensorGrid M nx ny nz) where
  plate : Tiles → StokesBrickTaylorHoodPlatePatch M
  cell_eq : ∀ a s, (plate a).cell s = G.cells (stokesBrickTensorTileCell a s)

namespace StokesBrickTaylorHoodTensorTiling

variable {G : StokesBrickTaylorHoodPairedTensorGrid M nx ny nz}
  (S : StokesBrickTaylorHoodTensorTiling G)

/-- The disjoint physical tile partition induced by the paired slots. -/
def partition : StokesBrickTaylorHoodTilePartition (A := Tiles) M :=
  stokesBrickTaylorHoodPairedTensorTiles M nx ny nz G.cells S.plate S.cell_eq

private theorem normalIndex (e : FaceIx) :
    stokesBrickFineTensorCoord e.highFine e.axis =
      stokesBrickFineTensorCoord e.lowFine e.axis + 1 :=
  (e.highFine_coord e.axis).trans (by rw [ite_eq_left rfl])

private theorem tangentIndex (e : FaceIx) (k : Fin 3) (hk : k ≠ e.axis) :
    stokesBrickFineTensorCoord e.highFine k = stokesBrickFineTensorCoord e.lowFine k :=
  (e.highFine_coord k).trans (by rw [ite_eq_right hk, add_zero])

/-- The actual conforming interface of the indicated positive normal fine face.
The free node and the exact fine-cell incidences are derived from the knots. -/
def face (e : FaceIx) : StokesBrickTaylorHoodTileInterface S.partition :=
  StokesBrickTaylorHoodTileInterface.ofCartesianFace S.partition e.low e.high e.low_ne_high
    e.lowSlot e.highSlot e.axis
    (G.cartesianCell e.lowFine (S.cell_eq e.low e.lowSlot))
    (G.cartesianCell e.highFine (S.cell_eq e.high e.highSlot))
    (G.normal_eq (normalIndex e))
    (fun k hk => (G.tangent_eq (tangentIndex e k hk)).1)
    (fun k hk => (G.tangent_eq (tangentIndex e k hk)).2)
    (G.faceCenter_mem (S.cell_eq e.low e.lowSlot) (normalIndex e))

/-- Any positive normal pair of fine neighbors in distinct tiles is
represented by its physical interface in the selected family. -/
theorem exists_face_of_crossTile {a b : Tiles} (s t : Fin 2 × Fin 2) (k : Fin 3) (hab : a ≠ b)
    (hnext : ∀ l, stokesBrickFineTensorCoord (stokesBrickTensorTileCell b t) l =
      stokesBrickFineTensorCoord (stokesBrickTensorTileCell a s) l + if l = k then 1 else 0) :
    ∃ e : FaceIx, (S.face e).axis = k ∧ (S.face e).low = a ∧ (S.face e).high = b ∧
      (S.face e).lowCell = G.cells (stokesBrickTensorTileCell a s) ∧
      (S.face e).highCell = G.cells (stokesBrickTensorTileCell b t) := by
  obtain ⟨e, hk, ha, hs, hb, ht⟩ :=
    StokesBrickTensorTileFaceIndex.exists_of_crossTile s t k hab hnext
  refine ⟨e, hk, ha, hb, ?_, ?_⟩
  · change (S.plate e.low).cell e.lowSlot = _
    rw [ha, hs, S.cell_eq]
  · change (S.plate e.high).cell e.highSlot = _
    rw [hb, ht, S.cell_eq]

private theorem upperSlot_ne_lowerSlot (a b : Fin 3) :
    stokesBrickFaceQ2Slot a true ≠ stokesBrickFaceQ2Slot b false := by
  intro h
  have he := congrFun h a
  by_cases hab : a = b <;> simp [stokesBrickFaceQ2Slot, hab] at he

private theorem upperSlot_injective :
    Function.Injective (fun a : Fin 3 => stokesBrickFaceQ2Slot a true) := by
  intro a b h
  by_contra hab
  have he := congrFun h a
  simp [stokesBrickFaceQ2Slot, hab] at he

private theorem lowCell_eq_of_node_eq {T : StokesBrickTaylorHoodTilePartition (A := Tiles) M}
    {F H : StokesBrickTaylorHoodTileInterface T} (hn : F.node = H.node) :
    F.lowCell = H.lowCell := by
  by_contra hl
  have hval : (F.node : V) = (H.node : V) := congrArg Subtype.val hn
  have hh : F.lowCell = H.highCell := by
    by_contra he
    exact H.node_off F.lowCell hl he _ (F.low_node.trans hval)
  have hslot :
      stokesBrickFaceQ2Slot F.axis true = stokesBrickFaceQ2Slot H.axis false := by
    apply (E₂).node_injective F.lowCell
    have hn' : (E₂).node F.lowCell (stokesBrickFaceQ2Slot H.axis false) = (H.node : V) := by
      rw [hh]
      exact H.high_node
    exact (F.low_node.trans hval).trans hn'.symm
  exact upperSlot_ne_lowerSlot _ _ hslot

/-- Distinct tensor face indices give distinct actual free Q₂ nodes. -/
theorem face_node_injective : Function.Injective (fun e : FaceIx => (S.face e).node) := by
  intro e f hn
  have hl := lowCell_eq_of_node_eq hn
  have hh : (S.face e).axis = (S.face f).axis := by
    apply upperSlot_injective
    apply (E₂).node_injective (S.face e).lowCell
    have hf : (E₂).node (S.face e).lowCell (stokesBrickFaceQ2Slot (S.face f).axis true) =
        ((S.face f).node : V) := by
      rw [hl]
      exact (S.face f).low_node
    exact ((S.face e).low_node.trans (congrArg Subtype.val hn)).trans hf.symm
  have htile : (e.low, e.lowSlot) = (f.low, f.lowSlot) :=
    S.partition.cell_bijective.injective hl
  exact Subtype.ext (Prod.ext hh htile)

/-- All cross-tile fine faces constitute one distinct-node physical family. -/
def faceFamily : StokesBrickTaylorHoodTileFaceFamily S.partition FaceIx where
  face := S.face
  node_injective := S.face_node_injective

/-- Physical tile adjacency through the selected conforming interfaces. -/
def faceGraph : SimpleGraph Tiles :=
  fromRel fun a b => ∃ e : FaceIx, (S.face e).low = a ∧ (S.face e).high = b

/-- Physical interfaces realize exactly the product of the three coarse
coordinate paths. -/
theorem faceGraph_eq_path :
    S.faceGraph = (pathGraph nx).boxProd ((pathGraph ny).boxProd (pathGraph nz)) :=
  stokesBrickTensorTileFaceGraph_eq_path

/-- The selected physical interfaces connect every pair of tiles. -/
theorem faceGraph_preconnected : S.faceGraph.Preconnected :=
  stokesBrickTensorTileFaceGraph_preconnected

/-- On a nonempty tensor tiling, the actual interface graph is connected. -/
theorem faceGraph_connected [Nonempty Tiles] : S.faceGraph.Connected :=
  ⟨S.faceGraph_preconnected⟩

private theorem endpoints_of_eq {l u l' u' : Fin 3 → ℝ}
    (hlu : ∀ k, l k < u k) (hlu' : ∀ k, l' k < u' k)
    (h : axisBox l u = axisBox l' u') :
    ∀ k, l' k ≤ l k ∧ u k ≤ u' k := by
  let x : V := WithLp.toLp 2 l
  let y : V := WithLp.toLp 2 u
  have hx : x ∈ closure (axisBox l u : Set V) :=
    (mem_closure_axisBox_iff _ _ hlu).2 fun k => ⟨le_rfl, (hlu k).le⟩
  have hy : y ∈ closure (axisBox l u : Set V) :=
    (mem_closure_axisBox_iff _ _ hlu).2 fun k => ⟨(hlu k).le, le_rfl⟩
  rw [h] at hx hy
  exact fun k => ⟨((mem_closure_axisBox_iff _ _ hlu').1 hx k).1,
    ((mem_closure_axisBox_iff _ _ hlu').1 hy k).2⟩

/-- The tensor-knot widths equal the physical widths used by the plate test
on every actual fine brick. -/
theorem width_eq_plate (a : Tiles) (s : Fin 2 × Fin 2) (k : Fin 3) :
    G.width (stokesBrickTensorTileCell a s) k = (S.plate a).cellWidths s k := by
  let i := stokesBrickTensorTileCell a s
  let P := S.plate a
  have h : axisBox (G.lower i) (G.lower i + G.width i) =
      axisBox (P.lower s) (P.lower s + P.cellWidths s) := by
    rw [← G.cell_eq, ← S.cell_eq a s]
    exact P.cell_eq s
  have hG (j : Fin 3) : G.lower i j < (G.lower i + G.width i) j := by
    change G.lower i j < G.lower i j + G.width i j
    linarith only [G.width_pos i j]
  have hP (j : Fin 3) : P.lower s j < (P.lower s + P.cellWidths s) j := by
    change P.lower s j < P.lower s j + P.cellWidths s j
    linarith only [P.cellWidths_pos s j]
  have h₁ := endpoints_of_eq hG hP h k
  have h₂ := endpoints_of_eq hP hG h.symm k
  have hl := le_antisymm h₂.1 h₁.1
  have hu := le_antisymm h₁.2 h₂.2
  change G.lower i k + G.width i k = P.lower s k + P.cellWidths s k at hu
  change G.width i k = P.cellWidths s k
  linarith only [hl, hu]

/-- The shape hypothesis used by the disjoint fluctuation theorem directly
implies the aspect-ratio bound used on all the selected faces. -/
theorem aspect_of_plateShape {ρ : ℝ} (hρ : 0 ≤ ρ) (h : Tiles → ℝ)
    (hshape : ∀ a s k, h a ≤ (S.plate a).cellWidths s k ∧
      (S.plate a).cellWidths s k ≤ ρ * h a) (i : Fine) (k l : Fin 3) :
    G.width i k ≤ ρ * G.width i l := by
  obtain ⟨⟨a, s⟩, hcell⟩ := S.partition.cell_bijective.surjective (G.cells i)
  have he : stokesBrickTensorTileCell a s = i :=
    G.cells.injective ((S.cell_eq a s).symm.trans hcell)
  rw [← he, S.width_eq_plate, S.width_eq_plate]
  exact (hshape a s k).2.trans (mul_le_mul_of_nonneg_left (hshape a s l).1 hρ)

private theorem tangentAxis_ne (a : Fin 3) : a + 1 ≠ a := by
  fin_cases a <;> decide

/-- Tiles common interface length scale uses a shared tangential width divided by
the aspect-ratio bound. The tangent is the next axis in cyclic order. -/
def faceScale (ρ : ℝ) (e : FaceIx) : ℝ := (S.face e).lowerCell.width (e.axis + 1) / ρ

/-- The chosen face scale is positive for a positive aspect-ratio bound. -/
theorem faceScale_pos {ρ : ℝ} (hρ : 0 < ρ) (e : FaceIx) : 0 < S.faceScale ρ e :=
  div_pos (G.width_pos _ _) hρ

set_option maxHeartbeats 1700000 in
-- Tiles shared tangent compares the widths of both incident bricks.
/-- Tiles fine-cell aspect ratio at most $ρ$ gives simultaneous width
bounds $h_e ≤ w ≤ ρ^2 h_e$ on the two incident bricks. -/
theorem faceScale_bounds {ρ : ℝ} (hρ : 0 < ρ)
    (ha : ∀ (i : Fine) k l, G.width i k ≤ ρ * G.width i l) (e : FaceIx) :
    (∀ k, S.faceScale ρ e ≤ (S.face e).lowerCell.width k ∧
      (S.face e).lowerCell.width k ≤ ρ ^ 2 * S.faceScale ρ e) ∧
    (∀ k, S.faceScale ρ e ≤ (S.face e).upperCell.width k ∧
      (S.face e).upperCell.width k ≤ ρ ^ 2 * S.faceScale ρ e) := by
  let t := e.axis + 1
  let w := G.width e.lowFine t
  have ht : w = G.width e.highFine t :=
    (G.tangent_eq (tangentIndex e t (tangentAxis_ne e.axis))).2
  have hmul : ρ * S.faceScale ρ e = w := by
    change ρ * (w / ρ) = w
    rw [mul_comm, div_mul_cancel₀ _ hρ.ne']
  have hsq : ρ ^ 2 * S.faceScale ρ e = ρ * w := by
    rw [pow_two, mul_assoc, hmul]
  have hwidth (i : Fine) (hi : G.width i t = w) (k : Fin 3) :
      S.faceScale ρ e ≤ G.width i k ∧ G.width i k ≤ ρ ^ 2 * S.faceScale ρ e := by
    constructor
    · change w / ρ ≤ G.width i k
      exact (div_le_iff₀ hρ).2 (by rw [mul_comm, ← hi]; exact ha i t k)
    · rw [hsq, ← hi]
      exact ha i k t
  exact ⟨hwidth e.lowFine rfl, hwidth e.highFine ht.symm⟩

/-- The physical face area is comparable to the square of the common scale. -/
theorem faceArea_bounds {ρ : ℝ} (hρ : 0 < ρ)
    (ha : ∀ (i : Fine) k l, G.width i k ≤ ρ * G.width i l) (e : FaceIx) :
    (S.faceScale ρ e) ^ 2 ≤ (S.face e).area ∧
      (S.face e).area ≤ (ρ ^ 2 * S.faceScale ρ e) ^ 2 := by
  classical
  let F := S.face e
  let h := S.faceScale ρ e
  let U := Finset.univ.erase F.axis
  have hc : U.card = 2 := by
    simp [U, Finset.card_erase_of_mem (Finset.mem_univ F.axis)]
  have hwidth := (S.faceScale_bounds hρ ha e).1
  change h ^ 2 ≤ (∏ k ∈ U, F.lowerCell.width k) ∧
    (∏ k ∈ U, F.lowerCell.width k) ≤ (ρ ^ 2 * h) ^ 2
  constructor
  · rw [show h ^ 2 = ∏ _k ∈ U, h by rw [Finset.prod_const, hc]]
    exact Finset.prod_le_prod₀ (fun _ _ => (S.faceScale_pos hρ e).le) (fun k _ => (hwidth k).1)
  · rw [show (ρ ^ 2 * h) ^ 2 = ∏ _k ∈ U, ρ ^ 2 * h by rw [Finset.prod_const, hc]]
    exact Finset.prod_le_prod₀ (fun k _ => (F.lowerCell.width_pos k).le) (fun k _ => (hwidth k).2)

set_option maxHeartbeats 1900000 in
-- Feed the common face scales into the certified overlap and energy estimate.
/-- Prescribed signed tensor face fluxes have a uniform assembled gradient bound
under the fine-brick aspect ratio bound. -/
theorem correction_grad_sq_le {ρ : ℝ} (hρ : 0 < ρ)
    (ha : ∀ (i : Fine) k l, G.width i k ≤ ρ * G.width i l) (t : FaceIx → ℝ) :
    let _ : Finite I := Finite.of_injective G.cells.symm G.cells.symm.injective
    stokesVelocityGradientNorm (S.faceFamily.correction t).val ^ 2 ≤
      2916 * ρ ^ 6 * ∑ e : FaceIx, (t e) ^ 2 / (S.faceScale ρ e) ^ 3 := by
  let _ : Finite I := Finite.of_injective G.cells.symm G.cells.symm.injective
  simpa only [← pow_mul] using S.faceFamily.correction_grad_sq_le_of_shape
    (sq_pos_of_pos hρ) (S.faceScale ρ) (S.faceScale_pos hρ)
    (fun e => (S.faceScale_bounds hρ ha e).1) (fun e => (S.faceScale_bounds hρ ha e).2) t

end StokesBrickTaylorHoodTensorTiling
end
end ElmanSilvesterWathen.Chapter03
