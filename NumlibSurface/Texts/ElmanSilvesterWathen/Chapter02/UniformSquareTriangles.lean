/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.UniformSquarePartition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Elman, Silvester and Wathen, Chapter 2: Triangular refinement of the uniform square grid

This module accompanies Chapter 2 of [elman2014finite]. The physical uniform square grid
triangulated by the same diagonal in each cell. The two triangles have disjoint interiors and are
conforming across all cell edges, including at boundary vertices.
-/

open EuclideanSpace MeasureTheory Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter02

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "Cell[" n "]" => Fin (n + 1) × Fin (n + 1)

private def gridPoint (h i j : ℝ) : V := WithLp.toLp 2 ![i * h, j * h]

private def squareTriangle (h : ℝ) {n : ℕ} (e : Cell[n]) (upper : Bool) : Fin 3 → V :=
  let i : ℝ := (e.1 : ℕ)
  let j : ℝ := (e.2 : ℕ)
  if upper then ![gridPoint h (i + 1) (j + 1), gridPoint h i (j + 1), gridPoint h (i + 1) j]
  else ![gridPoint h i j, gridPoint h (i + 1) j, gridPoint h i (j + 1)]

private def triangleScale (upper : Bool) (s : ℝ) : ℝ := if upper then 1 - s else s

private theorem triangleAffine_squareTriangle {n : ℕ} (h : ℝ) (e : Cell[n])
    (upper : Bool) (s t : ℝ) :
    (squareTriangle h e upper) 0 + s • ((squareTriangle h e upper) 1 - (squareTriangle h e upper) 0)
        + t • ((squareTriangle h e upper) 2 - (squareTriangle h e upper) 0) =
      gridPoint h ((e.1 : ℕ) + triangleScale upper s) ((e.2 : ℕ) + triangleScale upper t) := by
  ext k
  cases upper <;> fin_cases k <;> simp [squareTriangle, gridPoint, triangleScale, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private theorem squareTriangle_linearIndependent {n : ℕ} {h : ℝ} (hh : 0 < h) (e : Cell[n])
    (upper : Bool) :
    LinearIndependent ℝ ![squareTriangle h e upper 1 - squareTriangle h e upper 0,
      squareTriangle h e upper 2 - squareTriangle h e upper 0] := by
  refine Fintype.linearIndependent_iff.mpr fun a ha k => ?_
  have hx := congrArg (fun x : V => x k) ha
  rw [Fin.sum_univ_two] at hx
  have hr : (0 : V) k = 0 := rfl
  rw [hr] at hx
  cases upper <;> fin_cases k <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      squareTriangle, Bool.false_eq_true, ↓reduceIte, gridPoint, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val, Matrix.cons_val_fin_one, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, sub_self, mul_zero, add_zero, zero_add,
      mul_eq_zero] at hx ⊢ <;>
    exact hx.resolve_right (by intro he; linarith)

private def squareCoordinate (h i x : ℝ) : ℝ := x / h - i

private theorem squareCoordinate_eq {h i x : ℝ} (hh : 0 < h) :
    (i + squareCoordinate h i x) * h = x := by
  dsimp [squareCoordinate]
  field_simp
  ring

private theorem squareCoordinate_mem_Icc {h i x : ℝ} (hh : 0 < h) :
    squareCoordinate h i x ∈ Icc 0 1 ↔ x ∈ Icc (i * h) ((i + 1) * h) := by
  simp only [mem_Icc, squareCoordinate, sub_nonneg, sub_le_iff_le_add, add_comm (1 : ℝ),
    le_div_iff₀ hh, div_le_iff₀ hh]

private theorem squareCoordinate_mem_Ioo {h i x : ℝ} (hh : 0 < h) :
    squareCoordinate h i x ∈ Ioo 0 1 ↔ x ∈ Ioo (i * h) ((i + 1) * h) := by
  simp only [mem_Ioo, squareCoordinate, sub_pos, sub_lt_iff_lt_add, add_comm (1 : ℝ),
    lt_div_iff₀ hh, div_lt_iff₀ hh]

private theorem squareTriangle_affine_iff {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Cell[n]) (upper : Bool) (s t : ℝ) (x : V) :
    x = (squareTriangle h e upper) 0
        + s • ((squareTriangle h e upper) 1 - (squareTriangle h e upper) 0)
        + t • ((squareTriangle h e upper) 2 - (squareTriangle h e upper) 0) ↔
      squareCoordinate h (e.1 : ℕ) (x 0) = triangleScale upper s ∧
      squareCoordinate h (e.2 : ℕ) (x 1) = triangleScale upper t := by
  rw [triangleAffine_squareTriangle]
  constructor
  · rintro rfl
    change ((↑↑e.1 + triangleScale upper s) * h) / h - ↑↑e.1 = triangleScale upper s ∧
      ((↑↑e.2 + triangleScale upper t) * h) / h - ↑↑e.2 = triangleScale upper t
    simp [hh.ne']
  · rintro ⟨hs, ht⟩
    ext k
    fin_cases k
    · change x 0 = (↑↑e.1 + triangleScale upper s) * h
      rw [← hs, squareCoordinate_eq hh]
    · change x 1 = (↑↑e.2 + triangleScale upper t) * h
      rw [← ht, squareCoordinate_eq hh]

private theorem squareTriangle_mem_closed {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Cell[n]) (upper : Bool) (x : V) :
    x ∈ closedTriangle (squareTriangle h e upper 0) (squareTriangle h e upper 1)
        (squareTriangle h e upper 2) ↔
      let u := triangleScale upper (squareCoordinate h (e.1 : ℕ) (x 0))
      let v := triangleScale upper (squareCoordinate h (e.2 : ℕ) (x 1))
      0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 := by
  rw [mem_closedTriangle]
  simp only [squareTriangle_affine_iff hh]
  cases upper <;> simp only [triangleScale, Bool.false_eq_true, ite_false, ite_true] <;>
    constructor
  · rintro ⟨s, t, hs, ht, hst, he₁, he₂⟩
    rw [he₁, he₂]
    exact ⟨hs, ht, hst⟩
  · rintro ⟨hs, ht, hst⟩
    exact ⟨_, _, hs, ht, hst, rfl, rfl⟩
  · rintro ⟨s, t, hs, ht, hst, he₁, he₂⟩
    rw [he₁, he₂]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨hs, ht, hst⟩
    exact ⟨_, _, hs, ht, hst, by ring, by ring⟩

private theorem squareTriangle_mem_open {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Cell[n]) (upper : Bool) (x : V) :
    x ∈ openTriangle (squareTriangle h e upper 0) (squareTriangle h e upper 1)
        (squareTriangle h e upper 2) ↔
      let u := triangleScale upper (squareCoordinate h (e.1 : ℕ) (x 0))
      let v := triangleScale upper (squareCoordinate h (e.2 : ℕ) (x 1))
      0 < u ∧ 0 < v ∧ u + v < 1 := by
  rw [mem_openTriangle]
  simp only [squareTriangle_affine_iff hh]
  cases upper <;> simp only [triangleScale, Bool.false_eq_true, ite_false, ite_true] <;>
    constructor
  · rintro ⟨s, t, hs, ht, hst, he₁, he₂⟩
    rw [he₁, he₂]
    exact ⟨hs, ht, hst⟩
  · rintro ⟨hs, ht, hst⟩
    exact ⟨_, _, hs, ht, hst, rfl, rfl⟩
  · rintro ⟨s, t, hs, ht, hst, he₁, he₂⟩
    rw [he₁, he₂]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨hs, ht, hst⟩
    exact ⟨_, _, hs, ht, hst, by ring, by ring⟩

private theorem mem_closedSquareCell {n : ℕ} {h : ℝ} (hh : 0 < h) (e : Cell[n])
    (x : V) :
    x ∈ closure ((poissonUniformSquareCell hh e).cell : Set V) ↔
      squareCoordinate h (e.1 : ℕ) (x 0) ∈ Icc 0 1 ∧
      squareCoordinate h (e.2 : ℕ) (x 1) ∈ Icc 0 1 := by
  let p := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  let a : Fin 2 → ℝ := ![↑↑e.1, ↑↑e.2]
  let I (k : Fin 2) := Ioo (a k * h) ((a k + 1) * h)
  have hcell : ((poissonUniformSquareCell hh e).cell : Set V) =
      p ⁻¹' Set.pi univ I := by
    ext y
    rw [mem_poissonUniformSquareCell]
    change _ ↔ ∀ k ∈ (univ : Set (Fin 2)), (p y) k ∈ I k
    simp only [mem_univ, forall_const, Fin.forall_fin_two]
    rfl
  rw [hcell, ← p.preimage_closure, closure_pi_set]
  have hI (k : Fin 2) : closure (I k) = Icc (a k * h) ((a k + 1) * h) :=
    closure_Ioo (mul_lt_mul_of_pos_right (lt_add_one _) hh).ne
  simp only [mem_preimage, Set.mem_pi, mem_univ, forall_const, hI, Fin.forall_fin_two,
    squareCoordinate_mem_Icc hh]
  rfl

private theorem squareTriangle_open_subset_cell {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Cell[n]) (b : Bool) :
    openTriangle (squareTriangle h e b 0) (squareTriangle h e b 1) (squareTriangle h e b 2) ⊆
      (poissonUniformSquareCell hh e).cell := by
  intro x hx
  rw [squareTriangle_mem_open hh] at hx
  rw [mem_poissonUniformSquareCell, ← squareCoordinate_mem_Ioo hh, ← squareCoordinate_mem_Ioo hh]
  cases b <;> simp only [triangleScale, Bool.false_eq_true, ite_false, ite_true] at hx <;>
    obtain ⟨hu, hv, huv⟩ := hx <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem squareTriangle_closed_subset_cell {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Cell[n]) (b : Bool) :
    closedTriangle (squareTriangle h e b 0) (squareTriangle h e b 1) (squareTriangle h e b 2) ⊆
      closure ((poissonUniformSquareCell hh e).cell : Set V) :=
  (closure_openTriangle _ _ _).symm ▸ closure_mono (squareTriangle_open_subset_cell hh e b)

private theorem squareTriangle_covers_cell {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Cell[n]) {x : V} (hx : x ∈ closure ((poissonUniformSquareCell hh e).cell : Set V)) :
    ∃ b, x ∈ closedTriangle (squareTriangle h e b 0) (squareTriangle h e b 1)
      (squareTriangle h e b 2) := by
  obtain ⟨⟨hu, hu'⟩, ⟨hv, hv'⟩⟩ := (mem_closedSquareCell hh e x).1 hx
  obtain hle | hge := le_total (squareCoordinate h (e.1 : ℕ) (x 0) +
    squareCoordinate h (e.2 : ℕ) (x 1)) 1
  · exact ⟨false, (squareTriangle_mem_closed hh e false x).2 ⟨hu, hv, hle⟩⟩
  · refine ⟨true, (squareTriangle_mem_closed hh e true x).2 ?_⟩
    change 0 ≤ 1 - squareCoordinate h (e.1 : ℕ) (x 0) ∧
      0 ≤ 1 - squareCoordinate h (e.2 : ℕ) (x 1) ∧
      1 - squareCoordinate h (e.1 : ℕ) (x 0) +
        (1 - squareCoordinate h (e.2 : ℕ) (x 1)) ≤ 1
    exact ⟨by linarith, by linarith, by linarith⟩

private theorem squareTriangle_disjoint {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e f : Cell[n]) (b c : Bool) (hne : (e, b) ≠ (f, c)) :
    Disjoint (openTriangle (squareTriangle h e b 0) (squareTriangle h e b 1)
      (squareTriangle h e b 2)) (openTriangle (squareTriangle h f c 0)
      (squareTriangle h f c 1) (squareTriangle h f c 2)) := by
  by_cases he : e = f
  · subst f
    rw [Set.disjoint_left]
    intro x hb hc
    have hbc : b ≠ c := fun h => hne (Prod.ext rfl h)
    rw [squareTriangle_mem_open hh] at hb hc
    cases b <;> cases c <;> simp [triangleScale] at hb hc hbc <;> linarith [hb.2.2, hc.2.2]
  · exact (poissonUniformSquarePartition n hh).pairwise_disjoint he |>.mono
      (squareTriangle_open_subset_cell hh e b) (squareTriangle_open_subset_cell hh f c)

private theorem squareAxisIndex_overlap {n : ℕ} {i j : Fin (n + 1)} {h x : ℝ}
    (hi : squareCoordinate h (i : ℕ) x ∈ Icc 0 1)
    (hj : squareCoordinate h (j : ℕ) x ∈ Icc 0 1) :
    i = j ∨ (↑(j : ℕ) = ↑(i : ℕ) + (1 : ℝ) ∧ squareCoordinate h (i : ℕ) x = 1) ∨
      (↑(i : ℕ) = ↑(j : ℕ) + (1 : ℝ) ∧ squareCoordinate h (j : ℕ) x = 1) := by
  dsimp only [squareCoordinate] at hi hj ⊢
  obtain hlt | rfl | hgt := lt_trichotomy i j
  · have h₁ : (↑(i : ℕ) : ℝ) + 1 ≤ ↑(j : ℕ) := by
      exact_mod_cast (show (i : ℕ) + 1 ≤ (j : ℕ) from hlt)
    exact Or.inr (Or.inl ⟨by linarith [hi.2, hj.1], by linarith [hi.2, hj.1]⟩)
  · exact Or.inl rfl
  · have h₁ : (↑(j : ℕ) : ℝ) + 1 ≤ ↑(i : ℕ) := by
      exact_mod_cast (show (j : ℕ) + 1 ≤ (i : ℕ) from hgt)
    exact Or.inr (Or.inr ⟨by linarith [hi.1, hj.2], by linarith [hi.1, hj.2]⟩)

private theorem squareTriangle_injective {n : ℕ} {h : ℝ} (hh : 0 < h) :
    Function.Injective (fun p : Cell[n] × Bool => squareTriangle h p.1 p.2) := by
  rintro ⟨e, b⟩ ⟨f, c⟩ hT
  have he₀ := congrArg (fun T : Fin 3 → V => T 0 0) hT
  have he₁ := congrArg (fun T : Fin 3 → V => T 0 1) hT
  have he₂ := congrArg (fun T : Fin 3 → V => T 1 0) hT
  cases b <;> cases c <;>
    simp only [Fin.isValue, squareTriangle, Bool.false_eq_true, ↓reduceIte, gridPoint,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_eq_mul_right_iff,
      add_left_inj, Nat.cast_inj, hh.ne', or_false] at he₀ he₁ he₂
  · exact Prod.ext (Prod.ext (Fin.ext (by exact_mod_cast he₀))
      (Fin.ext (by exact_mod_cast he₁))) rfl
  · exfalso
    nlinarith only [he₀, he₂, hh]
  · exfalso
    nlinarith only [he₀, he₂, hh]
  · exact Prod.ext (Prod.ext (Fin.ext (by exact_mod_cast he₀))
      (Fin.ext (by exact_mod_cast he₁))) rfl

private theorem squareCell_closed_cover {n : ℕ} {h : ℝ} (hh : 0 < h) {x : V}
    (hx : x ∈ (poissonUniformSquareDomain n h : Set V)) :
    ∃ e : Cell[n], x ∈ closure ((poissonUniformSquareCell hh e).cell : Set V) := by
  let D := poissonUniformSquareDomain n h
  let P := poissonUniformSquarePartition n hh
  let F := ⋃ e : Cell[n], closure ((P.cells e).cell : Set V)
  have hF : IsClosed F := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hsub : (⋃ e : Cell[n], ((P.cells e).cell : Set V)) ⊆ F :=
    iUnion_mono fun _ => subset_closure
  have hnull : volume ((D : Set V) \ F) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_right hsub) (ae_eq_set.mp P.ae_union).2
  by_contra h
  have hxF : x ∉ F := fun hmem => h (mem_iUnion.1 hmem)
  exact (IsOpen.measure_pos volume (D.isOpen.sdiff hF) ⟨x, hx, hxF⟩).ne' hnull

private theorem eq_gridPoint_of_squareCoordinates {h i j : ℝ} (hh : 0 < h) {x : V}
    {u v : ℝ} (hu : squareCoordinate h i (x 0) = u) (hv : squareCoordinate h j (x 1) = v) :
    x = gridPoint h (i + u) (j + v) := by
  ext k
  fin_cases k
  · change x 0 = (i + u) * h
    rw [← hu, squareCoordinate_eq hh]
  · change x 1 = (j + v) * h
    rw [← hv, squareCoordinate_eq hh]

private theorem mem_gridPoint_segment {h i j : ℝ} (hh : 0 < h) {x : V}
    {a b c d t : ℝ} (ht : t ∈ Icc 0 1)
    (hu : squareCoordinate h i (x 0) = (1 - t) * a + t * c)
    (hv : squareCoordinate h j (x 1) = (1 - t) * b + t * d) :
    x ∈ segment ℝ (gridPoint h (i + a) (j + b)) (gridPoint h (i + c) (j + d)) := by
  have hseg := lineMap_mem_segment ℝ (gridPoint h (i + a) (j + b))
    (gridPoint h (i + c) (j + d)) ht
  have he : AffineMap.lineMap (gridPoint h (i + a) (j + b))
      (gridPoint h (i + c) (j + d)) t = x := by
    rw [eq_gridPoint_of_squareCoordinates hh hu hv, AffineMap.lineMap_apply_module]
    ext k
    fin_cases k <;> simp [gridPoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  rwa [he] at hseg

private def squareGridOffsets {n : ℕ} (e f : Cell[n]) (a b : ℝ) : Prop :=
  ↑(f.1 : ℕ) = ↑(e.1 : ℕ) + a ∧ ↑(f.2 : ℕ) = ↑(e.2 : ℕ) + b

private theorem squareCell_contacts {n : ℕ} {h : ℝ} (hh : 0 < h) {e f : Cell[n]} {x : V}
    (horder : e.1 < f.1 ∨ e.1 = f.1 ∧ e.2 < f.2)
    (he : x ∈ closure ((poissonUniformSquareCell hh e).cell : Set V))
    (hf : x ∈ closure ((poissonUniformSquareCell hh f).cell : Set V)) :
    let u := squareCoordinate h (e.1 : ℕ) (x 0)
    let v := squareCoordinate h (e.2 : ℕ) (x 1)
    (squareGridOffsets e f 0 1 ∧ v = 1) ∨
    (squareGridOffsets e f 1 0 ∧ u = 1) ∨
    (squareGridOffsets e f 1 1 ∧ u = 1 ∧ v = 1) ∨
    (squareGridOffsets e f 1 (-1) ∧ u = 1 ∧ v = 0) := by
  obtain ⟨hu, hv⟩ := (mem_closedSquareCell hh e x).1 he
  obtain ⟨hu', hv'⟩ := (mem_closedSquareCell hh f x).1 hf
  obtain h₀ | ⟨hx, hxe⟩ | ⟨hx, hxe⟩ := squareAxisIndex_overlap hu hu'
  · have hlt : e.2 < f.2 := (horder.resolve_left (not_lt_of_ge h₀.ge)).2
    rcases squareAxisIndex_overlap hv hv' with h₁ | ⟨hy, hye⟩ | ⟨hy, hye⟩
    · exact (hlt.ne h₁).elim
    · exact Or.inl ⟨⟨by rw [h₀, add_zero], hy⟩, hye⟩
    · have hy' : (↑(e.2 : ℕ) : ℝ) < ↑(f.2 : ℕ) := by exact_mod_cast hlt
      linarith
  · rcases squareAxisIndex_overlap hv hv' with h₁ | ⟨hy, hye⟩ | ⟨hy, hyf⟩
    · exact Or.inr (Or.inl ⟨⟨hx, by rw [h₁, add_zero]⟩, hxe⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨hx, hy⟩, hxe, hye⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨⟨hx, by linarith⟩, hxe, ?_⟩))
      dsimp only [squareCoordinate] at hyf ⊢
      linarith
  · obtain hlt | ⟨heq, _⟩ := horder
    · have hlt' : (↑(e.1 : ℕ) : ℝ) < ↑(f.1 : ℕ) := by exact_mod_cast hlt
      linarith
    · rw [heq] at hx
      linarith

private def squareVertexOffset : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 0), (1, 1), (0, 1)]

private theorem squareCell_vertex_gridPoint {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Cell[n]) (a : Fin 4) :
    (poissonUniformSquareCell hh e).vertex a = gridPoint h
      (↑(e.1 : ℕ) + (squareVertexOffset a).1) (↑(e.2 : ℕ) + (squareVertexOffset a).2) := by
  ext k
  change ((poissonUniformSquareCell hh e).linearPart
      (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex a)) +
      (poissonUniformSquareCell hh e).center) k = _
  rw [PiLp.add_apply, PoissonRectangle.linearPart_apply]
  fin_cases a <;> fin_cases k <;>
    norm_num [poissonUniformSquareCell, poissonReferenceTensorNode,
      Approximation.TensorLagrange.node, quadrilateralVertexIndex, q1Axis,
      squareVertexOffset, gridPoint] <;> ring

private theorem squareCell_meet_ordered {n : ℕ} {h : ℝ} (hh : 0 < h) {e f : Cell[n]}
    {x : V} (horder : e.1 < f.1 ∨ e.1 = f.1 ∧ e.2 < f.2)
    (he : x ∈ closure ((poissonUniformSquareCell hh e).cell : Set V))
    (hf : x ∈ closure ((poissonUniformSquareCell hh f).cell : Set V)) :
    (∃ a b, x = (poissonUniformSquareCell hh e).vertex a ∧
      x = (poissonUniformSquareCell hh f).vertex b) ∨
    (∃ s t, (poissonUniformSquareCell hh e).vertex (PoissonRectangle.edgeStart s) =
        (poissonUniformSquareCell hh f).vertex (PoissonRectangle.edgeStart t) ∧
      (poissonUniformSquareCell hh e).vertex (PoissonRectangle.edgeEnd s) =
        (poissonUniformSquareCell hh f).vertex (PoissonRectangle.edgeEnd t) ∧
      x ∈ (poissonUniformSquareCell hh e).edge s) := by
  obtain ⟨hu, hv⟩ := (mem_closedSquareCell hh e x).1 he
  obtain ⟨⟨h₀, h₁⟩, hv1⟩ | ⟨⟨h₀, h₁⟩, hu1⟩ |
      ⟨⟨h₀, h₁⟩, hu1, hv1⟩ | ⟨⟨h₀, h₁⟩, hu1, hv0⟩ := squareCell_contacts hh horder he hf
  · right
    refine ⟨2, 0, ?_, ?_, ?_⟩
    · simp [PoissonRectangle.edgeStart, squareCell_vertex_gridPoint, squareVertexOffset, h₀, h₁]
    · simp [PoissonRectangle.edgeEnd, squareCell_vertex_gridPoint, squareVertexOffset, h₀, h₁]
    · simpa [PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
        squareCell_vertex_gridPoint, squareVertexOffset] using
        mem_gridPoint_segment hh (a := 0) (b := 1) (c := 1) (d := 1) hu
          (by ring) (by rw [hv1]; ring)
  · right
    refine ⟨1, 3, ?_, ?_, ?_⟩
    · simp [PoissonRectangle.edgeStart, squareCell_vertex_gridPoint, squareVertexOffset, h₀, h₁]
    · simp [PoissonRectangle.edgeEnd, squareCell_vertex_gridPoint, squareVertexOffset, h₀, h₁]
    · simpa [PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
        squareCell_vertex_gridPoint, squareVertexOffset] using
        mem_gridPoint_segment hh (a := 1) (b := 0) (c := 1) (d := 1) hv
          (by rw [hu1]; ring) (by ring)
  · left
    refine ⟨2, 0, ?_, ?_⟩
    · simpa [squareCell_vertex_gridPoint, squareVertexOffset] using
        eq_gridPoint_of_squareCoordinates hh hu1 hv1
    · simpa [squareCell_vertex_gridPoint, squareVertexOffset, h₀, h₁] using
        eq_gridPoint_of_squareCoordinates hh hu1 hv1
  · left
    refine ⟨1, 3, ?_, ?_⟩
    · simpa [squareCell_vertex_gridPoint, squareVertexOffset] using
        eq_gridPoint_of_squareCoordinates hh hu1 hv0
    · simpa [squareCell_vertex_gridPoint, squareVertexOffset, h₀, h₁, sub_add_cancel] using
        eq_gridPoint_of_squareCoordinates hh hu1 hv0

private theorem squareCell_meet {n : ℕ} {h : ℝ} (hh : 0 < h) {e f : Cell[n]}
    {x : V} (hne : e ≠ f)
    (he : x ∈ closure ((poissonUniformSquareCell hh e).cell : Set V))
    (hf : x ∈ closure ((poissonUniformSquareCell hh f).cell : Set V)) :
    (∃ a b, x = (poissonUniformSquareCell hh e).vertex a ∧
      x = (poissonUniformSquareCell hh f).vertex b) ∨
    (∃ s t, (poissonUniformSquareCell hh e).vertex (PoissonRectangle.edgeStart s) =
        (poissonUniformSquareCell hh f).vertex (PoissonRectangle.edgeStart t) ∧
      (poissonUniformSquareCell hh e).vertex (PoissonRectangle.edgeEnd s) =
        (poissonUniformSquareCell hh f).vertex (PoissonRectangle.edgeEnd t) ∧
      x ∈ (poissonUniformSquareCell hh e).edge s) := by
  by_cases ho : e.1 < f.1 ∨ e.1 = f.1 ∧ e.2 < f.2
  · exact squareCell_meet_ordered hh ho he hf
  have ho' : f.1 < e.1 ∨ f.1 = e.1 ∧ f.2 < e.2 := by
    obtain hlt | heq | hgt := lt_trichotomy e.1 f.1
    · exact (ho (Or.inl hlt)).elim
    · exact Or.inr ⟨heq.symm, lt_of_le_of_ne
        (le_of_not_gt fun h => ho (Or.inr ⟨heq, h⟩))
        (fun h => hne (Prod.ext heq h.symm))⟩
    · exact Or.inl hgt
  rcases squareCell_meet_ordered hh ho' hf he with ⟨a, b, ha, hb⟩ | ⟨s, t, hs, ht, hx⟩
  · exact Or.inl ⟨b, a, hb, ha⟩
  · exact Or.inr ⟨t, s, hs.symm, ht.symm, by simpa only [PoissonRectangle.edge, hs, ht] using hx⟩

private def SquareTriangleMeet (T S : Fin 3 → V) (x : V) : Prop :=
  (∃ a b, x = T a ∧ T a = S b) ∨
  (∃ a b a' b', a ≠ b ∧ T a = S a' ∧ T b = S b' ∧ x ∈ segment ℝ (T a) (T b))

private theorem SquareTriangleMeet.symm {T S : Fin 3 → V} {x : V}
    (h : SquareTriangleMeet T S x) : SquareTriangleMeet S T x := by
  rcases h with ⟨a, b, hx, hab⟩ | ⟨a, b, a', b', hne, ha, hb, hx⟩
  · exact Or.inl ⟨b, a, hx.trans hab, hab.symm⟩
  · by_cases he : a' = b'
    · have hs : T a = T b := ha.trans (he ▸ hb.symm)
      have hx' : x = T a := by simpa only [← hs, segment_same, mem_singleton_iff] using hx
      exact Or.inl ⟨a', a, hx'.trans ha, ha.symm⟩
    · exact Or.inr ⟨a', b', a, b, he, ha.symm, hb.symm,
        by simpa only [ha, hb] using hx⟩

private theorem squareTriangle_meet_sameCell {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Cell[n]) {x : V}
    (h₀ : x ∈ closedTriangle (squareTriangle h e false 0) (squareTriangle h e false 1)
      (squareTriangle h e false 2))
    (h₁ : x ∈ closedTriangle (squareTriangle h e true 0) (squareTriangle h e true 1)
      (squareTriangle h e true 2)) :
    SquareTriangleMeet (squareTriangle h e false) (squareTriangle h e true) x := by
  obtain ⟨hu, hv, hle⟩ := (squareTriangle_mem_closed hh e false x).1 h₀
  simp only [triangleScale, Bool.false_eq_true, ite_false] at hu hv hle
  have hge := ((squareTriangle_mem_closed hh e true x).1 h₁).2.2
  change 1 - squareCoordinate h (e.1 : ℕ) (x 0) +
    (1 - squareCoordinate h (e.2 : ℕ) (x 1)) ≤ 1 at hge
  have huI : squareCoordinate h (e.1 : ℕ) (x 0) ∈ Icc 0 1 := ⟨hu, by linarith⟩
  refine Or.inr ⟨2, 1, 1, 2, by decide, rfl, rfl, ?_⟩
  simpa [squareTriangle] using
    mem_gridPoint_segment hh (i := (e.1 : ℕ)) (j := (e.2 : ℕ))
      (a := 0) (b := 1) (c := 1) (d := 0) huI (by ring) (by linarith)

private theorem squareTriangle_meet_ordered {n : ℕ} {h : ℝ} (hh : 0 < h) {e f : Cell[n]}
    {b c : Bool} {x : V} (horder : e.1 < f.1 ∨ e.1 = f.1 ∧ e.2 < f.2)
    (hb : x ∈ closedTriangle (squareTriangle h e b 0) (squareTriangle h e b 1)
      (squareTriangle h e b 2))
    (hc : x ∈ closedTriangle (squareTriangle h f c 0) (squareTriangle h f c 1)
      (squareTriangle h f c 2)) :
    SquareTriangleMeet (squareTriangle h e b) (squareTriangle h f c) x := by
  have he := squareTriangle_closed_subset_cell hh e b hb
  have hf := squareTriangle_closed_subset_cell hh f c hc
  obtain ⟨hu, hv⟩ := (mem_closedSquareCell hh e x).1 he
  rw [squareTriangle_mem_closed hh] at hb hc
  let u := squareCoordinate h (e.1 : ℕ) (x 0)
  let v := squareCoordinate h (e.2 : ℕ) (x 1)
  let u' := squareCoordinate h (f.1 : ℕ) (x 0)
  let v' := squareCoordinate h (f.2 : ℕ) (x 1)
  change 0 ≤ triangleScale b u ∧ 0 ≤ triangleScale b v ∧
    triangleScale b u + triangleScale b v ≤ 1 at hb
  change 0 ≤ triangleScale c u' ∧ 0 ≤ triangleScale c v' ∧
    triangleScale c u' + triangleScale c v' ≤ 1 at hc
  change u ∈ Icc 0 1 at hu
  change v ∈ Icc 0 1 at hv
  have htranslate {a d : ℝ} (hq : squareGridOffsets e f a d) : u' = u - a ∧ v' = v - d := by
    obtain ⟨h₀, h₁⟩ := hq
    exact ⟨by dsimp [u', u, squareCoordinate]; linarith,
      by dsimp [v', v, squareCoordinate]; linarith⟩
  rcases squareCell_contacts hh horder he hf with
    ⟨hoff, hv1⟩ | ⟨hoff, hu1⟩ | ⟨hoff, hu1, hv1⟩ | ⟨hoff, hu1, hv0⟩
  · -- Horizontally oriented common side.
    change v = 1 at hv1
    obtain ⟨hu', hv'⟩ := htranslate hoff
    obtain ⟨h₀, h₁⟩ := hoff
    have huv' : u' = u := by linarith
    have hvzero : v' = 0 := by linarith
    cases b <;> cases c <;> simp only [triangleScale, Bool.false_eq_true, ite_false, ite_true,
      hv1, huv', hvzero] at hb hc
    · refine Or.inl ⟨2, 0, ?_, ?_⟩
      · have hu0 : u = 0 := by linarith [hu.1, hb.2.2]
        simpa [squareTriangle] using eq_gridPoint_of_squareCoordinates hh hu0 hv1
      · simp [squareTriangle, h₀, h₁]
    · exfalso
      linarith [hb.2.2, hc.2.2]
    · refine Or.inr ⟨1, 0, 0, 1, by decide, ?_, ?_, ?_⟩
      · simp [squareTriangle, h₀, h₁]
      · simp [squareTriangle, h₀, h₁]
      · simpa [squareTriangle] using
          mem_gridPoint_segment hh (a := 0) (b := 1) (c := 1) (d := 1) hu
            (by ring) (by
              change v = (1 - u) * 1 + u * 1
              rw [hv1]
              ring)
    · refine Or.inl ⟨0, 2, ?_, ?_⟩
      · have hu1 : u = 1 := by linarith [hu.2, hc.2.2]
        simpa [squareTriangle] using eq_gridPoint_of_squareCoordinates hh hu1 hv1
      · simp [squareTriangle, h₀, h₁]
  · -- Vertically oriented common side.
    change u = 1 at hu1
    obtain ⟨hu', hv'⟩ := htranslate hoff
    obtain ⟨h₀, h₁⟩ := hoff
    have huzero : u' = 0 := by linarith
    have hvv' : v' = v := by linarith
    cases b <;> cases c <;> simp only [triangleScale, Bool.false_eq_true, ite_false, ite_true,
      hu1, huzero, hvv'] at hb hc
    · refine Or.inl ⟨1, 0, ?_, ?_⟩
      · have hv0 : v = 0 := by linarith [hv.1, hb.2.2]
        simpa [squareTriangle] using eq_gridPoint_of_squareCoordinates hh hu1 hv0
      · simp [squareTriangle, h₀, h₁]
    · exfalso
      linarith [hb.2.2, hc.2.2]
    · refine Or.inr ⟨2, 0, 0, 2, by decide, ?_, ?_, ?_⟩
      · simp [squareTriangle, h₀, h₁]
      · simp [squareTriangle, h₀, h₁]
      · simpa [squareTriangle] using
          mem_gridPoint_segment hh (a := 1) (b := 0) (c := 1) (d := 1) hv
            (by
              change u = (1 - v) * 1 + v * 1
              rw [hu1]
              ring) (by ring)
    · refine Or.inl ⟨0, 1, ?_, ?_⟩
      · have hv1 : v = 1 := by linarith [hv.2, hc.2.2]
        simpa [squareTriangle] using eq_gridPoint_of_squareCoordinates hh hu1 hv1
      · simp [squareTriangle, h₀, h₁]
  · -- The northeast corner of the first cell.
    change u = 1 at hu1
    change v = 1 at hv1
    obtain ⟨hu', hv'⟩ := htranslate hoff
    obtain ⟨h₀, h₁⟩ := hoff
    have hu0' : u' = 0 := by linarith
    have hv0' : v' = 0 := by linarith
    cases b <;> cases c <;> norm_num [triangleScale, hu1, hv1] at hb
    all_goals norm_num [triangleScale, hu0', hv0'] at hc
    refine Or.inl ⟨0, 0, ?_, ?_⟩
    · exact eq_gridPoint_of_squareCoordinates hh hu1 hv1
    · simp [squareTriangle, h₀, h₁]
  · -- The southeast corner of the first cell.
    change u = 1 at hu1
    change v = 0 at hv0
    obtain ⟨h₀, h₁⟩ := hoff
    have hx := eq_gridPoint_of_squareCoordinates hh hu1 hv0
    refine Or.inl ⟨if b then 2 else 1, if c then 1 else 2, ?_, ?_⟩ <;>
      cases b <;> cases c <;> simp [squareTriangle, h₀, h₁, hx]

private theorem squareTriangle_meet {n : ℕ} {h : ℝ} (hh : 0 < h) {e f : Cell[n]}
    {b c : Bool} {x : V} (hne : (e, b) ≠ (f, c))
    (hb : x ∈ closedTriangle (squareTriangle h e b 0) (squareTriangle h e b 1)
      (squareTriangle h e b 2))
    (hc : x ∈ closedTriangle (squareTriangle h f c 0) (squareTriangle h f c 1)
      (squareTriangle h f c 2)) :
    SquareTriangleMeet (squareTriangle h e b) (squareTriangle h f c) x := by
  obtain h | h | h := lt_trichotomy e.1 f.1
  · exact squareTriangle_meet_ordered hh (Or.inl h) hb hc
  · obtain h' | h' | h' := lt_trichotomy e.2 f.2
    · exact squareTriangle_meet_ordered hh (Or.inr ⟨h, h'⟩) hb hc
    · have hef : e = f := Prod.ext h h'
      subst f
      have hbc : b ≠ c := fun h => hne (Prod.ext rfl h)
      cases b <;> cases c
      · exact (hbc rfl).elim
      · exact squareTriangle_meet_sameCell hh e hb hc
      · exact (squareTriangle_meet_sameCell hh e hc hb).symm
      · exact (hbc rfl).elim
    · exact (squareTriangle_meet_ordered hh (Or.inr ⟨h.symm, h'⟩) hc hb).symm
  · exact (squareTriangle_meet_ordered hh (Or.inl h) hc hb).symm

private def squareTriangleEmbedding (n : ℕ) {h : ℝ} (hh : 0 < h) :
    Cell[n] × Bool ↪ (Fin 3 → V) :=
  ⟨fun p => squareTriangle h p.1 p.2, squareTriangle_injective hh⟩

/-- The physical uniform square grid triangulated by the same diagonal in
each cell. The two triangles have disjoint interiors and are conforming
across all cell edges, including at boundary vertices. -/
def poissonUniformSquareTriangulation (n : ℕ) {h : ℝ} (hh : 0 < h) :
    Triangulation (poissonUniformSquareDomain n h) := by
  classical
  let E := squareTriangleEmbedding n hh
  refine
    { elems := Finset.univ.map E
      linearIndependent := ?_
      openTriangle_subset := ?_
      subset_iUnion := ?_
      disjoint := ?_
      conforming := ?_ }
  · intro T hT
    obtain ⟨⟨e, b⟩, _, rfl⟩ := Finset.mem_map.1 hT
    exact squareTriangle_linearIndependent hh e b
  · intro T hT
    obtain ⟨⟨e, b⟩, _, rfl⟩ := Finset.mem_map.1 hT
    exact (squareTriangle_open_subset_cell hh e b).trans
      ((poissonUniformSquarePartition n hh).cell_le e)
  · intro x hx
    obtain ⟨e, he⟩ := squareCell_closed_cover hh hx
    obtain ⟨b, hb⟩ := squareTriangle_covers_cell hh e he
    refine mem_iUnion.2 ⟨E (e, b), mem_iUnion.2 ⟨?_, hb⟩⟩
    exact Finset.mem_map.2 ⟨(e, b), Finset.mem_univ _, rfl⟩
  · intro T hT S hS hne
    obtain ⟨⟨e, b⟩, _, rfl⟩ := Finset.mem_map.1 hT
    obtain ⟨⟨f, c⟩, _, rfl⟩ := Finset.mem_map.1 hS
    exact squareTriangle_disjoint hh e f b c (fun h => hne (congrArg E h))
  · intro T hT S hS hne x hx hy
    obtain ⟨⟨e, b⟩, _, rfl⟩ := Finset.mem_map.1 hT
    obtain ⟨⟨f, c⟩, _, rfl⟩ := Finset.mem_map.1 hS
    exact squareTriangle_meet hh (fun h => hne (congrArg E h)) hx hy

/-- The fitted physical Q₁ mesh on the square of side ((n+1)h),
including its conforming triangulation and the owner of every triangle. -/
def poissonUniformSquareMesh (n : ℕ) {h : ℝ} (hh : 0 < h) :
    PoissonUniformSquareMesh n hh := by
  classical
  let P := poissonUniformSquarePartition n hh
  let T := poissonUniformSquareTriangulation n hh
  let E := squareTriangleEmbedding n hh
  have hex (t : T.elems) : ∃ p : Cell[n] × Bool, E p = t.val := by
    obtain ⟨p, _, hp⟩ := Finset.mem_map.1 t.property
    exact ⟨p, hp⟩
  let index (t : T.elems) := (hex t).choose
  let owner (t : T.elems) := (index t).1
  refine ⟨{ toPoissonRectanglePartition := P
            triangulation := T
            owner := owner
            triangle_in_cell := ?_
            cell_covered := ?_
            meet := ?_ }, fun _ => rfl⟩
  · intro t x hx
    change x ∈ closedTriangle (t.val 0) (t.val 1) (t.val 2) at hx
    rw [← (hex t).choose_spec] at hx
    exact squareTriangle_closed_subset_cell hh (index t).1 (index t).2 hx
  · intro e x hx
    obtain ⟨b, hb⟩ := squareTriangle_covers_cell hh e hx
    let t : T.elems := ⟨E (e, b), Finset.mem_map.2 ⟨(e, b), Finset.mem_univ _, rfl⟩⟩
    have hi : index t = (e, b) := E.injective (hex t).choose_spec
    exact ⟨t, congrArg Prod.fst hi, hb⟩
  · exact fun _ _ hne _ he hf => squareCell_meet hh hne he hf

/-- A grid cell and the choice of lower or upper triangle index every
physical element of the uniform square triangulation. -/
def poissonUniformSquareTriangulationIndex (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (Cell[n] × Bool) ≃ (poissonUniformSquareTriangulation n hh).elems := by
  classical
  let E := squareTriangleEmbedding n hh
  let f (p : Cell[n] × Bool) : (poissonUniformSquareTriangulation n hh).elems :=
    ⟨E p, Finset.mem_map.2 ⟨p, Finset.mem_univ _, rfl⟩⟩
  refine Equiv.ofBijective f ⟨fun _ _ he => E.injective (congrArg Subtype.val he), ?_⟩
  intro t
  obtain ⟨p, _, he⟩ := Finset.mem_map.1 t.property
  exact ⟨p, Subtype.ext he⟩

/-- The lower and upper triangles use these slots of the four cyclic cell corners. -/
def poissonSquareTriangleSlot (upper : Bool) : Fin 3 → Fin 4 :=
  if upper then ![2, 3, 1] else ![0, 1, 3]

/-- The triangle's local nodal map agrees with the physical rectangular cell vertices. -/
theorem poissonUniformSquareTriangulation_vertex {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Cell[n]) (upper : Bool) (a : Fin 3) :
    (poissonUniformSquareTriangulationIndex n hh (e, upper)).val a =
      (poissonUniformSquareCell hh e).vertex (poissonSquareTriangleSlot upper a) := by
  change squareTriangle h e upper a = _
  rw [squareCell_vertex_gridPoint hh]
  cases upper <;> fin_cases a <;>
    simp [squareTriangle, poissonSquareTriangleSlot, squareVertexOffset]

/-- In cell coordinates, the two closed triangles lie on either side of the
antidiagonal $X + Y = 1$ of the closed unit square. -/
theorem poissonUniformSquareTriangulation_mem_closedK {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Cell[n]) (upper : Bool) (x : V) :
    x ∈ (poissonUniformSquareTriangulation n hh).closedK
        (poissonUniformSquareTriangulationIndex n hh (e, upper)) ↔
      let X := x 0 / h - (e.1 : ℕ)
      let Y := x 1 / h - (e.2 : ℕ)
      (0 ≤ X ∧ X ≤ 1) ∧ (0 ≤ Y ∧ Y ≤ 1) ∧
        (if upper then 1 ≤ X + Y else X + Y ≤ 1) := by
  change x ∈ closedTriangle (squareTriangle h e upper 0) (squareTriangle h e upper 1)
    (squareTriangle h e upper 2) ↔ _
  rw [squareTriangle_mem_closed hh]
  dsimp only [squareCoordinate]
  cases upper <;> simp only [triangleScale, Bool.false_eq_true, ite_false, ite_true]
  · constructor
    · rintro ⟨hX, hY, hXY⟩
      exact ⟨⟨hX, by linarith⟩, ⟨hY, by linarith⟩, hXY⟩
    · exact fun ⟨⟨hX, _⟩, ⟨hY, _⟩, hXY⟩ => ⟨hX, hY, hXY⟩
  · constructor
    · rintro ⟨hX, hY, hXY⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨_, hX⟩, ⟨_, hY⟩, hXY⟩
      exact ⟨by linarith, by linarith, by linarith⟩

/-- Both physical triangles have identically oriented Jacobian of determinant (h^2). -/
theorem poissonUniformSquareTriangulation_jacobian_det {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Cell[n]) (upper : Bool) :
    let t := (poissonUniformSquareTriangulationIndex n hh (e, upper)).val
    (triangleJacobian (t 0) (t 1) (t 2)).det = h ^ 2 := by
  change (triangleJacobian (squareTriangle h e upper 0) (squareTriangle h e upper 1)
    (squareTriangle h e upper 2)).det = h ^ 2
  rw [Matrix.det_fin_two]
  cases upper <;> simp [triangleJacobian, squareTriangle, gridPoint] <;> ring

/-- The square's triangular and rectangular discretizations have the same
physical nodal points, including their boundary vertices. -/
theorem poissonUniformSquareTriangulation_vertices_eq (n : ℕ) {h : ℝ} (hh : 0 < h) :
    ((poissonUniformSquareTriangulation n hh).vertices : Set V) =
      (poissonUniformSquareMesh n hh).mesh.vertexSet := by
  let T := poissonUniformSquareTriangulation n hh
  let M := poissonUniformSquareMesh n hh
  let E := poissonUniformSquareTriangulationIndex n hh
  ext x
  change x ∈ T.vertices ↔ x ∈ M.mesh.vertexSet
  constructor
  · intro hx
    obtain ⟨t, a, ha⟩ := T.exists_vertex_of_mem_vertices hx
    obtain ⟨⟨e, b⟩, rfl⟩ := E.surjective t
    refine ⟨⟨e, poissonSquareTriangleSlot b a⟩, ?_⟩
    change (M.mesh.cells e).vertex (poissonSquareTriangleSlot b a) = x
    rw [M.cells_eq e, ← poissonUniformSquareTriangulation_vertex hh e b a]
    exact ha
  · rintro ⟨⟨e, k⟩, he⟩
    change (M.mesh.cells e).vertex k = x at he
    have hc : ∃ (b : Bool) (a : Fin 3), poissonSquareTriangleSlot b a = k := by
      fin_cases k <;> decide
    obtain ⟨b, a, hk⟩ := hc
    have hv := T.vertex_mem_vertices (E (e, b)) a
    rw [poissonUniformSquareTriangulation_vertex hh e b a, hk, ← M.cells_eq e, he] at hv
    exact hv

/-- The physical affine Jacobian is multiplication by the signed grid width. -/
theorem poissonUniformSquareTriangulation_linearPart {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Cell[n]) (b : Bool) (x : V) :
    (poissonUniformSquareTriangulation n hh).linearPart
      (poissonUniformSquareTriangulationIndex n hh (e, b)) x = (if b then -h else h) • x := by
  rw [Triangulation.linearPart, triangleEquiv_apply]
  change x 0 • (squareTriangle h e b 1 - squareTriangle h e b 0) +
    x 1 • (squareTriangle h e b 2 - squareTriangle h e b 0) = _
  ext k
  cases b <;> fin_cases k <;> simp [squareTriangle, gridPoint, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul] <;> ring

/-- Pullback of a displacement from either physical triangle to its reference element. -/
theorem poissonUniformSquareTriangulation_linearPart_symm {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Cell[n]) (b : Bool) (x : V) :
    ((poissonUniformSquareTriangulation n hh).linearPart
      (poissonUniformSquareTriangulationIndex n hh (e, b))).symm x =
      (if b then -h else h)⁻¹ • x := by
  apply ((poissonUniformSquareTriangulation n hh).linearPart
    (poissonUniformSquareTriangulationIndex n hh (e, b))).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, poissonUniformSquareTriangulation_linearPart,
    smul_smul, mul_inv_cancel₀, one_smul]
  cases b <;> simp [hh.ne']

private theorem grid_edge_subset_boundary {n : ℕ} {h : ℝ} (hh : 0 < h)
    (t : (poissonUniformSquareTriangulation n hh).elems) (a b : Fin 3) (k : Fin 2)
    {c : ℝ} (hc : c = 0 ∨ c = ((n : ℝ) + 1) * h)
    (ha : t.val a k = c) (hb : t.val b k = c) :
    segment ℝ (t.val a) (t.val b) ⊆ frontier (poissonUniformSquareDomain n h : Set V) := by
  let T := poissonUniformSquareTriangulation n hh
  let D := poissonUniformSquareDomain n h
  intro x hx
  change x ∈ frontier (D : Set V)
  rw [D.isOpen.frontier_eq]
  refine ⟨T.closedK_subset_closure t (T.segment_subset_closedK t a b hx), ?_⟩
  have hk : x k = c := by
    obtain ⟨s, r, hs, hr, hsr, h⟩ := hx
    have he := congrArg (fun z : V => z k) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha, hb] at he
    calc
      x k = s * c + r * c := he.symm
      _ = c := by rw [← add_mul, hsr, one_mul]
  intro hd
  fin_cases k <;> rcases hc with rfl | rfl
  · exact (ne_of_gt hd.1) hk
  · exact (ne_of_lt hd.2.1) hk
  · exact (ne_of_gt hd.2.2.1) hk
  · exact (ne_of_lt hd.2.2.2) hk

/-- The square boundary is covered by full boundary edges of the conforming triangles. -/
theorem poissonUniformSquareTriangulation_frontierSubsetEdges {n : ℕ} {h : ℝ} (hh : 0 < h) :
    (poissonUniformSquareTriangulation n hh).FrontierSubsetEdges := by
  let T := poissonUniformSquareTriangulation n hh
  let E := poissonUniformSquareTriangulationIndex n hh
  intro x hx
  have hxu : x ∈ closure (poissonUniformSquareDomain n h : Set V) := frontier_subset_closure hx
  rw [T.closure_eq_iUnion_closedK] at hxu
  obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hxu
  let eb := E.symm t
  have hE : E eb = t := E.apply_symm_apply t
  rw [← hE] at ht
  change x ∈ closedTriangle (squareTriangle h eb.1 eb.2 0) (squareTriangle h eb.1 eb.2 1)
    (squareTriangle h eb.1 eb.2 2) at ht
  obtain ⟨hu, hv⟩ := (mem_closedSquareCell hh eb.1 x).1
    (squareTriangle_closed_subset_cell hh eb.1 eb.2 ht)
  let i : ℝ := (eb.1.1 : ℕ)
  let j : ℝ := (eb.1.2 : ℕ)
  let L : ℝ := ((n : ℝ) + 1) * h
  change squareCoordinate h i (x 0) ∈ Icc 0 1 at hu
  change squareCoordinate h j (x 1) ∈ Icc 0 1 at hv
  have hi : 0 ≤ i ∧ i ≤ n := ⟨by positivity, by
    dsimp [i]
    exact_mod_cast Nat.le_of_lt_succ eb.1.1.isLt⟩
  have hj : 0 ≤ j ∧ j ≤ n := ⟨by positivity, by
    dsimp [j]
    exact_mod_cast Nat.le_of_lt_succ eb.1.2.isLt⟩
  have haxis (a v : ℝ) (ha : 0 ≤ a ∧ a ≤ n) (hv : squareCoordinate h a v ∈ Icc 0 1) :
      0 ≤ v ∧ v ≤ L := by
    obtain ⟨vlo, vhi⟩ := (squareCoordinate_mem_Icc hh).mp hv
    exact ⟨(mul_nonneg ha.1 hh.le).trans vlo,
      vhi.trans (mul_le_mul_of_nonneg_right (add_le_add_left ha.2 1) hh.le)⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, x k = 0 ∨ x k = L := by
    by_contra! hn
    let D := poissonUniformSquareDomain n h
    change x ∈ frontier (D : Set V) at hx
    rw [D.isOpen.frontier_eq] at hx
    exact hx.2 ⟨lt_of_le_of_ne (haxis i _ hi hu).1 (hn 0).1.symm,
      lt_of_le_of_ne (haxis i _ hi hu).2 (hn 0).2,
      lt_of_le_of_ne (haxis j _ hj hv).1 (hn 1).1.symm,
      lt_of_le_of_ne (haxis j _ hj hv).2 (hn 1).2⟩
  have side (a : ℝ) (ha : 0 ≤ a ∧ a ≤ n) (v : ℝ)
      (hv : squareCoordinate h a v ∈ Icc 0 1) :
      (v = 0 → a = 0 ∧ squareCoordinate h a v = 0) ∧
        (v = L → (a + 1) * h = L ∧ squareCoordinate h a v = 1) := by
    have hcoord := squareCoordinate_eq (i := a) (x := v) hh
    have hlo := (squareCoordinate_mem_Icc hh).mp hv
    constructor
    · intro he
      have haz : a = 0 := le_antisymm ((nonpos_of_mul_nonpos_left
        (hlo.1.trans_eq he) hh)) ha.1
      exact ⟨haz, by simp [squareCoordinate, he, haz]⟩
    · intro he
      have htop : (a + 1) * h = L :=
        le_antisymm (mul_le_mul_of_nonneg_right (add_le_add_left ha.2 1) hh.le)
          (he.symm.trans_le hlo.2)
      refine ⟨htop, ?_⟩
      have := mul_right_cancel₀ hh.ne' (hcoord.trans (he.trans htop.symm))
      linarith
  fin_cases k
  · rcases hk with h0 | h1
    · obtain ⟨hi0, hcoord⟩ := (side i hi (x 0) hu).1 h0
      refine ⟨E (eb.1, false), 0, 2, by decide, ?_,
        grid_edge_subset_boundary hh _ _ _ 0 (Or.inl rfl) ?_ ?_⟩
      · have hseg := mem_gridPoint_segment hh (a := 0) (b := 0) (c := 0) (d := 1)
          hv (by rw [hcoord]; ring) (by ring)
        change x ∈ segment ℝ (gridPoint h i j) (gridPoint h i (j + 1))
        simpa only [add_zero] using hseg
      · change i * h = 0
        simp [hi0]
      · change i * h = 0
        simp [hi0]
    · obtain ⟨hi1, hcoord⟩ := (side i hi (x 0) hu).2 h1
      refine ⟨E (eb.1, true), 2, 0, by decide, ?_,
        grid_edge_subset_boundary hh _ _ _ 0 (Or.inr rfl) ?_ ?_⟩
      · have hseg := mem_gridPoint_segment hh (a := 1) (b := 0) (c := 1) (d := 1)
          hv (by rw [hcoord]; ring) (by ring)
        change x ∈ segment ℝ (gridPoint h (i + 1) j) (gridPoint h (i + 1) (j + 1))
        simpa only [add_zero] using hseg
      · exact hi1
      · exact hi1
  · rcases hk with h0 | h1
    · obtain ⟨hj0, hcoord⟩ := (side j hj (x 1) hv).1 h0
      refine ⟨E (eb.1, false), 0, 1, by decide, ?_,
        grid_edge_subset_boundary hh _ _ _ 1 (Or.inl rfl) ?_ ?_⟩
      · have hseg := mem_gridPoint_segment hh (a := 0) (b := 0) (c := 1) (d := 0)
          hu (by ring) (by rw [hcoord]; ring)
        change x ∈ segment ℝ (gridPoint h i j) (gridPoint h (i + 1) j)
        simpa only [add_zero] using hseg
      · change j * h = 0
        simp [hj0]
      · change j * h = 0
        simp [hj0]
    · obtain ⟨hj1, hcoord⟩ := (side j hj (x 1) hv).2 h1
      refine ⟨E (eb.1, true), 1, 0, by decide, ?_,
        grid_edge_subset_boundary hh _ _ _ 1 (Or.inr rfl) ?_ ?_⟩
      · have hseg := mem_gridPoint_segment hh (a := 0) (b := 1) (c := 1) (d := 1)
          hu (by ring) (by rw [hcoord]; ring)
        change x ∈ segment ℝ (gridPoint h i (j + 1)) (gridPoint h (i + 1) (j + 1))
        simpa only [add_zero] using hseg
      · exact hj1
      · exact hj1


private theorem norm_referenceTriangleVertex_le (a : Fin 3) :
    ‖referenceTriangleVertex a‖ ≤ (1 : ℝ) := by
  fin_cases a <;> norm_num [referenceTriangleVertex, EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- Every triangle has diameter at most twice the square side length. -/
theorem poissonUniformSquareTriangulation_meshSize_le {n : ℕ} {h : ℝ} (hh : 0 < h) :
    (poissonUniformSquareTriangulation n hh).meshSize ≤ 2 * h := by
  let T := poissonUniformSquareTriangulation n hh
  let E := poissonUniformSquareTriangulationIndex n hh
  change (sSup (Set.range fun t => Metric.diam (T.K t))) ≤ _
  refine csSup_le ⟨_, ⟨E ((0, 0), false), rfl⟩⟩ ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨⟨e, b⟩, rfl⟩ := E.surjective t
  let t := E (e, b)
  change Metric.diam (T.K t) ≤ _
  rw [← poissonTriangleSize_eq_diam_K]
  apply Metric.diam_le_of_forall_dist_le (by positivity : 0 ≤ 2 * h)
  rintro _ ⟨a, rfl⟩ _ ⟨c, rfl⟩
  let ℓ : ℝ := if b then -h else h
  have habs : |ℓ| = h := by cases b <;> simp [ℓ, abs_of_pos hh]
  have hV (k : Fin 3) :
      t.val k = ℓ • referenceTriangleVertex k + t.val 0 := by
    rw [← T.affine_referenceTriangleVertex t k]
    rw [poissonUniformSquareTriangulation_linearPart]
  change dist (t.val a) (t.val c) ≤ _
  rw [hV a, hV c, dist_add_right, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, habs]
  calc
    _ ≤ h * (‖referenceTriangleVertex a‖ + ‖referenceTriangleVertex c‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hh.le
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left
        (add_le_add (norm_referenceTriangleVertex_le a) (norm_referenceTriangleVertex_le c)) hh.le]

/-- The fitted square triangular meshes have a common positive angle floor.
The bound (1/4) is in radians. -/
theorem poissonUniformSquareTriangulation_minAngle {n : ℕ} {h : ℝ} (hh : 0 < h)
    (t : (poissonUniformSquareTriangulation n hh).elems) :
    1 / 4 ≤ poissonTriangleMinAngle
      (poissonTriangleSimplex (poissonUniformSquareTriangulation n hh) t) := by
  let T := poissonUniformSquareTriangulation n hh
  let E := poissonUniformSquareTriangulationIndex n hh
  let Δ := poissonTriangleSimplex T t
  let θ := poissonTriangleMinAngle Δ
  have hθ := poissonTriangleMinAngle_pos Δ
  have hθ' := poissonTriangleMinAngle_le_pi_div_three Δ
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.le (by linarith)
  have harea : poissonTriangleArea Δ = h ^ 2 / 2 := by
    have hd := triangleJacobian_area (t.val 0) (t.val 1) (t.val 2) (T.li t)
    have hj : (triangleJacobian (t.val 0) (t.val 1) (t.val 2)).det = h ^ 2 := by
      obtain ⟨⟨e, b⟩, rfl⟩ := E.surjective t
      exact poissonUniformSquareTriangulation_jacobian_det hh e b
    rw [hj, abs_of_nonneg (sq_nonneg h)] at hd
    change h ^ 2 = 2 * poissonTriangleArea Δ at hd
    linarith
  have hb : poissonTriangleSize Δ ≤ 2 * h := by
    rw [poissonTriangleSize_eq_diam_K]
    exact (T.diam_le_meshSize t).trans (poissonUniformSquareTriangulation_meshSize_le hh)
  have he :
      h ^ 2 / 2 ≤ (2 * h) ^ 2 / 2 * Real.sin θ := by
    rw [← harea]
    exact (proposition_1_14 Δ).2.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ Metric.diam_nonneg hb 2) (by norm_num)) hs)
  have hsin : 1 / 4 ≤ Real.sin θ := by
    apply le_of_mul_le_mul_left _ (show 0 < h ^ 2 from by positivity)
    nlinarith only [he]
  have hz : (1 / 4 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_gt_three]
  have ht : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  exact (Real.strictMonoOn_sin.le_iff_le hz ht).mp
    ((Real.sin_le (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans hsin)

end
end ElmanSilvesterWathen.Chapter02


namespace ElmanSilvesterWathen.Chapter01

open Chapter02 Filter Asymptotics

/-- **Equations (1.123)–(1.124)** of [elman2014finite] give the exact
spectrum of the homogeneous Dirichlet Q₁ stiffness matrix of the
constructed physical grid. -/
theorem uniformSquareQ1Spectrum_geometric (n : ℕ) {h : ℝ} (hh : 0 < h) (μ : ℝ) :
    let M := poissonUniformSquareMesh n hh
    Module.End.HasEigenvalue M.poissonSquarePhysicalStiffness.mulVecLin μ ↔
      ∃ i : Fin n × Fin n, poissonSquareQ1Eigenvalue n i = μ :=
  (poissonUniformSquareMesh n hh).uniformSquareQ1Spectrum_of_physicalMesh μ

/-- **Equation (1.125)** of [elman2014finite] is the condition-number
expansion on the constructed physical square grids of fixed side length. -/
theorem uniformSquareQ1ConditionNumber_geometric {L : ℝ} (hL : 0 < L) :
    let h := fun n : ℕ => L / ((n : ℝ) + 2)
    let M := fun n : ℕ => poissonUniformSquareMesh (n + 1) (h := h n) (by dsimp [h]; positivity)
    (fun n => poissonMatrixConditionNumber (M n).poissonSquarePhysicalStiffness -
      (2 * L ^ 2 / (Real.pi ^ 2 * (h n) ^ 2) - 1 / 6)) =O[atTop] (fun n => (h n) ^ 2) :=
  poissonSquarePhysicalConditionNumber_asymptotic hL
    (fun n => poissonUniformSquareMesh (n + 1) (by positivity))

end ElmanSilvesterWathen.Chapter01
