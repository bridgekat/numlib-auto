/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.KuhnTetrahedralCells

/-! # Face incidence of physical Kuhn tetrahedra -/

namespace ElmanSilvesterWathen.Chapter02.KuhnTetrahedra

open Approximation Chapter01 EuclideanSpace Function MvPolynomial Set TopologicalSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

private def weight {N : ℕ} (hN : 0 < N) (i : CellIndex N) (x : V) (a : Fin 4) : ℝ :=
  MvPolynomial.eval (fun k => (linear hN i).symm (x - origin i) k) (SimplexLagrange.bary a)

private theorem weight_coords {N : ℕ} (hN : 0 < N) (i : CellIndex N) (x : V) (a : Fin 4) :
    let f := relativeCoord i.1 x ∘ i.2
    weight hN i x a = (![1 - f 2, f 0, f 1 - f 0, f 2 - f 1] : Fin 4 → ℝ) a := by
  let y := (linear hN i).symm (x - origin i)
  let f := relativeCoord i.1 x ∘ i.2
  obtain ⟨h0, h1, h2⟩ := chart_pullback_coordinates hN i x
  change weight hN i x a = (![1 - f 2, f 0, f 1 - f 0, f 2 - f 1] : Fin 4 → ℝ) a
  fin_cases a
  · change MvPolynomial.eval (fun k => y k) (1 - ∑ k : Fin 3, X k) = 1 - f 2
    simp only [map_sub, map_one, map_add, eval_X, Fin.sum_univ_three]
    change y 0 = f 0 at h0
    change y 1 = f 1 - f 0 at h1
    change y 2 = f 2 - f 1 at h2
    rw [h0, h1, h2]
    ring
  · change MvPolynomial.eval (fun k => y k) (X 0) = f 0
    rw [eval_X]
    exact h0
  · change MvPolynomial.eval (fun k => y k) (X 1) = f 1 - f 0
    rw [eval_X]
    exact h1
  · change MvPolynomial.eval (fun k => y k) (X 2) = f 2 - f 1
    rw [eval_X]
    exact h2

private theorem mem_closure_iff_weight_nonneg {N : ℕ} (hN : 0 < N) (i : CellIndex N) (x : V) :
    x ∈ closure (cell hN i : Set V) ↔ ∀ a, 0 ≤ weight hN i x a := by
  let f := relativeCoord i.1 x ∘ i.2
  rw [mem_closure_cell]
  change (0 ≤ f 0 ∧ f 0 ≤ f 1 ∧ f 1 ≤ f 2 ∧ f 2 ≤ 1) ↔ _
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ a
    rw [weight_coords]
    fin_cases a
    · exact sub_nonneg.mpr h3
    · exact h0
    · exact sub_nonneg.mpr h1
    · exact sub_nonneg.mpr h2
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    rw [weight_coords] at h0 h1 h2 h3
    exact ⟨h1, sub_nonneg.mp h2, sub_nonneg.mp h3, sub_nonneg.mp h0⟩

private theorem mem_face_iff_weight {N : ℕ} (hN : 0 < N) (i : CellIndex N)
    (s : Finset (Fin 4)) (x : V) :
    x ∈ poissonTetrahedronFace (linear hN i) (origin i) s ↔
      x ∈ closure (cell hN i : Set V) ∧ ∀ a ∉ s, weight hN i x a = 0 := by
  change ((∀ a, 0 ≤ weight hN i x a) ∧ ∀ a ∉ s, weight hN i x a = 0) ↔ _
  rw [← mem_closure_iff_weight_nonneg]

private theorem vertex_mem_cell_closure {N : ℕ} (hN : 0 < N) (i : CellIndex N) (a : Fin 4) :
    vertex hN i a ∈ closure (cell hN i : Set V) := by
  apply (mem_poissonAffineTetrahedron_closure (linear hN i) (origin i) _).2
  rw [vertex, poissonTetrahedronVertex, add_sub_cancel_right,
    ContinuousLinearEquiv.symm_apply_apply]
  exact poissonTetrahedronReferencePoint_mem_closure (SimplexLagrange.p1Node_mem a)

private theorem sum_weights {N : ℕ} (hN : 0 < N) (i : CellIndex N) (x : V) :
    ∑ a : Fin 4, weight hN i x a = 1 :=
  SimplexLagrange.sum_bary _

private theorem sum_weight_vertices {N : ℕ} (hN : 0 < N) (i : CellIndex N) (x : V) :
    ∑ a : Fin 4, weight hN i x a • vertex hN i a = x := by
  let y := (linear hN i).symm (x - origin i)
  have hy : (∑ a : Fin 4, weight hN i x a •
      (WithLp.toLp 2 (SimplexLagrange.p1Node a) : V)) = y := by
    ext k
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, weight,
      SimplexLagrange.p1Node, SimplexLagrange.point, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, SimplexLagrange.bary, Fin.cases_succ, eval_X]
    rfl
  simp only [vertex, poissonTetrahedronVertex, smul_add, Finset.sum_add_distrib,
    ← map_smul, ← _root_.map_sum (linear hN i), ← Finset.sum_smul, sum_weights, one_smul, hy]
  exact (congrArg (· + origin i) ((linear hN i).apply_symm_apply _)).trans (sub_add_cancel _ _)

private theorem affine_sum_weight_vertices {N : ℕ} (hN : 0 < N) (i : CellIndex N) (x : V)
    (L : V →ₗ[ℝ] ℝ) (c : ℝ) :
    ∑ a : Fin 4, weight hN i x a * (L (vertex hN i a) + c) = L x + c := by
  calc
    _ = L (∑ a : Fin 4, weight hN i x a • vertex hN i a) +
        (∑ a : Fin 4, weight hN i x a) * c := by
      rw [Finset.sum_mul, _root_.map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_add]
    _ = _ := by rw [sum_weight_vertices, sum_weights, one_mul]

private theorem weight_affine {N : ℕ} (hN : 0 < N) (j : CellIndex N) (b : Fin 4) :
    ∃ L : V →ₗ[ℝ] ℝ, ∃ c : ℝ, ∀ x, weight hN j x b = L x + c := by
  let P (k : Fin 3) : V →ₗ[ℝ] ℝ := (EuclideanSpace.proj (j.2 k)).toLinearMap
  let a (k : Fin 3) : ℝ := (j.1 (j.2 k) : ℕ)
  fin_cases b
  · refine ⟨-(N : ℝ) • P 2, 1 + a 2, fun x => ?_⟩
    rw [weight_coords]
    change 1 - ((N : ℝ) * x (j.2 2) - a 2) = -(N : ℝ) * x (j.2 2) + (1 + a 2)
    ring
  · refine ⟨(N : ℝ) • P 0, -a 0, fun x => ?_⟩
    rw [weight_coords]
    exact sub_eq_add_neg _ _
  · refine ⟨(N : ℝ) • (P 1 - P 0), a 0 - a 1, fun x => ?_⟩
    rw [weight_coords]
    change (N : ℝ) * x (j.2 1) - a 1 - ((N : ℝ) * x (j.2 0) - a 0) =
      (N : ℝ) * (x (j.2 1) - x (j.2 0)) + (a 0 - a 1)
    ring
  · refine ⟨(N : ℝ) • (P 2 - P 1), a 1 - a 2, fun x => ?_⟩
    rw [weight_coords]
    change (N : ℝ) * x (j.2 2) - a 2 - ((N : ℝ) * x (j.2 1) - a 1) =
      (N : ℝ) * (x (j.2 2) - x (j.2 1)) + (a 1 - a 2)
    ring

private theorem sum_weight_other_weight {N : ℕ} (hN : 0 < N) (i j : CellIndex N)
    (x : V) (b : Fin 4) :
    ∑ a : Fin 4, weight hN i x a * weight hN j (vertex hN i a) b = weight hN j x b := by
  obtain ⟨L, c, he⟩ := weight_affine hN j b
  simp only [he]
  exact affine_sum_weight_vertices hN i x L c


private theorem coordDiff_variation_le {N : ℕ} (hN : 0 < N) (i : CellIndex N)
    {x y : V} (hx : x ∈ closure (cell hN i : Set V)) (hy : y ∈ closure (cell hN i : Set V))
    (k l : Fin 3) :
    (relativeCoord i.1 x l - relativeCoord i.1 x k) -
      (relativeCoord i.1 y l - relativeCoord i.1 y k) ≤ 1 := by
  have hxk := relativeCoord_mem_Icc hN i hx k
  have hxl := relativeCoord_mem_Icc hN i hx l
  have hyk := relativeCoord_mem_Icc hN i hy k
  have hyl := relativeCoord_mem_Icc hN i hy l
  rcases le_total (i.2.symm k) (i.2.symm l) with hk | hl
  · have h := relativeCoord_monotone hN i hy hk
    simp only [comp_apply, Equiv.apply_symm_apply] at h
    linarith [hxl.2, hxk.1]
  · have h := relativeCoord_monotone hN i hx hl
    simp only [comp_apply, Equiv.apply_symm_apply] at h
    linarith [hyl.1, hyk.2]

private theorem weight_variation_le {N : ℕ} (hN : 0 < N) (i j : CellIndex N)
    {x y : V} (hx : x ∈ closure (cell hN i : Set V)) (hy : y ∈ closure (cell hN i : Set V))
    (b : Fin 4) : weight hN j x b - weight hN j y b ≤ 1 := by
  have hs (z : V) (k : Fin 3) : relativeCoord j.1 z k =
      relativeCoord i.1 z k + (i.1 k : ℕ) - (j.1 k : ℕ) := by
    simp only [relativeCoord]
    ring
  rw [weight_coords, weight_coords]
  fin_cases b
  · change (1 - relativeCoord j.1 x (j.2 2)) - (1 - relativeCoord j.1 y (j.2 2)) ≤ 1
    simp only [hs]
    linarith [(relativeCoord_mem_Icc hN i hx (j.2 2)).1,
      (relativeCoord_mem_Icc hN i hy (j.2 2)).2]
  · change relativeCoord j.1 x (j.2 0) - relativeCoord j.1 y (j.2 0) ≤ 1
    simp only [hs]
    linarith [(relativeCoord_mem_Icc hN i hx (j.2 0)).2,
      (relativeCoord_mem_Icc hN i hy (j.2 0)).1]
  · change (relativeCoord j.1 x (j.2 1) - relativeCoord j.1 x (j.2 0)) -
      (relativeCoord j.1 y (j.2 1) - relativeCoord j.1 y (j.2 0)) ≤ 1
    simp only [hs]
    linarith [coordDiff_variation_le hN i hx hy (j.2 0) (j.2 1)]
  · change (relativeCoord j.1 x (j.2 2) - relativeCoord j.1 x (j.2 1)) -
      (relativeCoord j.1 y (j.2 2) - relativeCoord j.1 y (j.2 1)) ≤ 1
    simp only [hs]
    linarith [coordDiff_variation_le hN i hx hy (j.2 1) (j.2 2)]

private def IsGridPoint (N : ℕ) (x : V) : Prop :=
  ∀ k : Fin 3, ∃ z : ℤ, (N : ℝ) * x k = (z : ℝ)

private theorem vertex_gridPoint {N : ℕ} (hN : 0 < N) (i : CellIndex N) (a : Fin 4) :
    IsGridPoint N (vertex hN i a) := by
  intro k
  obtain ⟨l, rfl⟩ := i.2.surjective k
  have he := relativeCoord_vertex hN i a l
  unfold relativeCoord at he
  split at he
  · refine ⟨(i.1 (i.2 l) : ℕ) + 1, ?_⟩
    push_cast
    linarith
  · refine ⟨(i.1 (i.2 l) : ℕ), ?_⟩
    push_cast
    linarith

private theorem relativeCoord_integral {N : ℕ} {x : V}
    (hx : IsGridPoint N x) (i : CellIndex N) (k : Fin 3) :
    ∃ z : ℤ, relativeCoord i.1 x k = (z : ℝ) := by
  obtain ⟨z, hz⟩ := hx k
  refine ⟨z - (i.1 k : ℕ), ?_⟩
  rw [relativeCoord, hz]
  push_cast
  rfl

private theorem weight_integral {N : ℕ} (hN : 0 < N) (i : CellIndex N)
    {x : V} (hx : IsGridPoint N x) (k : Fin 4) :
    ∃ z : ℤ, weight hN i x k = (z : ℝ) := by
  obtain ⟨z0, h0⟩ := relativeCoord_integral hx i (i.2 0)
  obtain ⟨z1, h1⟩ := relativeCoord_integral hx i (i.2 1)
  obtain ⟨z2, h2⟩ := relativeCoord_integral hx i (i.2 2)
  rw [weight_coords]
  fin_cases k
  · refine ⟨1 - z2, ?_⟩
    change 1 - relativeCoord i.1 x (i.2 2) = _
    rw [h2]
    push_cast
    rfl
  · exact ⟨z0, h0⟩
  · refine ⟨z1 - z0, ?_⟩
    change relativeCoord i.1 x (i.2 1) - relativeCoord i.1 x (i.2 0) = _
    rw [h1, h0, Int.cast_sub]
  · refine ⟨z2 - z1, ?_⟩
    change relativeCoord i.1 x (i.2 2) - relativeCoord i.1 x (i.2 1) = _
    rw [h2, h1, Int.cast_sub]

private theorem weight_nonpos_of_neg_vertex {N : ℕ} (hN : 0 < N)
    (i j : CellIndex N) (a b c : Fin 4) (h : weight hN j (vertex hN i a) b < 0) :
    weight hN j (vertex hN i c) b ≤ 0 := by
  have hvar := weight_variation_le hN i j
    (vertex_mem_cell_closure hN i c) (vertex_mem_cell_closure hN i a) b
  obtain ⟨p, hp⟩ := weight_integral hN j (vertex_gridPoint hN i c) b
  obtain ⟨q, hq⟩ := weight_integral hN j (vertex_gridPoint hN i a) b
  rw [hp, hq] at hvar
  rw [hq] at h
  rw [hp]
  have hq' : q < 0 := by exact_mod_cast h
  have hvar' : p - q ≤ 1 := by exact_mod_cast hvar
  exact Int.cast_nonpos.2 (by omega)

private theorem vertex_in_other_of_pos_weight {N : ℕ} (hN : 0 < N) (i j : CellIndex N)
    {x : V} (hx : x ∈ closure (cell hN i : Set V)) (hy : x ∈ closure (cell hN j : Set V))
    (a : Fin 4) (ha : 0 < weight hN i x a) :
    vertex hN i a ∈ closure (cell hN j : Set V) := by
  apply (mem_closure_iff_weight_nonneg hN j _).2
  intro b
  by_contra! hneg
  have hw := (mem_closure_iff_weight_nonneg hN i x).1 hx
  have hnonpos (c : Fin 4) : weight hN i x c * weight hN j (vertex hN i c) b ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hw c) (weight_nonpos_of_neg_vertex hN i j a b c hneg)
  have hf : (∑ c : Fin 4, weight hN i x c * weight hN j (vertex hN i c) b) <
      ∑ _ : Fin 4, (0 : ℝ) :=
    Finset.sum_lt_sum (fun c _ => hnonpos c) ⟨a, Finset.mem_univ _, mul_neg_of_pos_of_neg ha hneg⟩
  rw [sum_weight_other_weight, Finset.sum_const_zero] at hf
  exact hf.not_ge ((mem_closure_iff_weight_nonneg hN j x).1 hy b)


private theorem exists_vertex_of_gridPoint {N : ℕ} (hN : 0 < N) (i : CellIndex N)
    {x : V} (hx : x ∈ closure (cell hN i : Set V)) (hg : IsGridPoint N x) :
    ∃ a : Fin 4, vertex hN i a = x := by
  classical
  have hw := (mem_closure_iff_weight_nonneg hN i x).1 hx
  have hwpos : ∃ a, 0 < weight hN i x a := by
    by_contra! h
    have hf : (∑ a : Fin 4, weight hN i x a) ≤ 0 := Finset.sum_nonpos fun a _ => h a
    rw [sum_weights] at hf
    norm_num at hf
  obtain ⟨a, ha⟩ := hwpos
  obtain ⟨z, hz⟩ := weight_integral hN i hg a
  have hz₀ : 0 < z := by rw [hz] at ha; exact_mod_cast ha
  have hz₁ : 1 ≤ z := by omega
  have hwa : weight hN i x a = 1 := by
    apply le_antisymm
    · rw [← sum_weights hN i x]
      exact Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ a)
    · rw [hz]
      exact_mod_cast hz₁
  have hone := Finset.sum_erase_add Finset.univ (weight hN i x) (Finset.mem_univ a)
  rw [sum_weights, hwa] at hone
  have hsum : ∑ b ∈ Finset.univ.erase a, weight hN i x b = 0 := by linarith
  have hzero (b : Fin 4) (hb : b ≠ a) : weight hN i x b = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hw k)).1 hsum b
      (Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩)
  refine ⟨a, ?_⟩
  have h := sum_weight_vertices hN i x
  rwa [Fintype.sum_eq_single a (fun b hb => by rw [hzero b hb, zero_smul]), hwa, one_smul] at h

private theorem intersection_eq_face {N : ℕ} (hN : 0 < N) (i j : CellIndex N)
    [∀ a : Fin 4, Decidable (vertex hN i a ∈ closure (cell hN j : Set V))] :
    let s := Finset.univ.filter (fun a : Fin 4 => vertex hN i a ∈ closure (cell hN j : Set V))
    closure (cell hN i : Set V) ∩ closure (cell hN j : Set V) =
      poissonTetrahedronFace (linear hN i) (origin i) s := by
  intro s
  ext x
  rw [mem_inter_iff, mem_face_iff_weight]
  have hs (a : Fin 4) : a ∈ s ↔ vertex hN i a ∈ closure (cell hN j : Set V) := by
    simp [s]
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨hx, fun a ha => le_antisymm ?_ ((mem_closure_iff_weight_nonneg hN i x).1 hx a)⟩
    exact not_lt.1 fun h => ha ((hs a).2 (vertex_in_other_of_pos_weight hN i j hx hy a h))
  · rintro ⟨hx, hw⟩
    refine ⟨hx, (mem_closure_iff_weight_nonneg hN j _).2 fun b => ?_⟩
    rw [← sum_weight_other_weight hN i j x b]
    refine Finset.sum_nonneg fun a _ => ?_
    by_cases ha : a ∈ s
    · exact mul_nonneg ((mem_closure_iff_weight_nonneg hN i x).1 hx a)
        ((mem_closure_iff_weight_nonneg hN j _).1 ((hs a).1 ha) b)
    · rw [hw a ha, zero_mul]

/-- The intersection of any two closed Kuhn tetrahedra is a common face,
with the same physical vertices from either side. -/
theorem shared_faces {N : ℕ} (hN : 0 < N) (i j : CellIndex N) :
    ∃ s t : Finset (Fin 4),
      closure (cell hN i : Set V) ∩ closure (cell hN j : Set V) =
        poissonTetrahedronFace (linear hN i) (origin i) s ∧
      vertex hN i '' (s : Set (Fin 4)) = vertex hN j '' (t : Set (Fin 4)) := by
  classical
  let s := Finset.univ.filter (fun a : Fin 4 => vertex hN i a ∈ closure (cell hN j : Set V))
  let t := Finset.univ.filter (fun b : Fin 4 => vertex hN j b ∈ closure (cell hN i : Set V))
  refine ⟨s, t, intersection_eq_face hN i j, ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨a, ha, rfl⟩
    have h := (Finset.mem_filter.1 ha).2
    obtain ⟨b, hb⟩ := exists_vertex_of_gridPoint hN j h (vertex_gridPoint hN i a)
    refine ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hb⟩
    rw [hb]
    exact vertex_mem_cell_closure hN i a
  · rintro _ ⟨b, hb, rfl⟩
    have h := (Finset.mem_filter.1 hb).2
    obtain ⟨a, ha⟩ := exists_vertex_of_gridPoint hN i h (vertex_gridPoint hN j b)
    refine ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ha⟩
    rw [ha]
    exact vertex_mem_cell_closure hN j b


private theorem supporting_face {N : ℕ} (hN : 0 < N) (i : CellIndex N)
    {x : V} (hx : x ∈ closure (cell hN i : Set V)) (L : V →ₗ[ℝ] ℝ) (c : ℝ)
    (hpos : ∀ y ∈ closure (cell hN i : Set V), 0 ≤ L y + c) (hzero : L x + c = 0) :
    ∃ s : Finset (Fin 4), x ∈ poissonTetrahedronFace (linear hN i) (origin i) s ∧
      ∀ y ∈ poissonTetrahedronFace (linear hN i) (origin i) s, L y + c = 0 := by
  classical
  let s := Finset.univ.filter (fun a : Fin 4 => L (vertex hN i a) + c = 0)
  have hs (a : Fin 4) : a ∈ s ↔ L (vertex hN i a) + c = 0 := by simp [s]
  refine ⟨s, (mem_face_iff_weight hN i s x).2 ⟨hx, fun a ha => ?_⟩, fun y hy => ?_⟩
  · have hw := (mem_closure_iff_weight_nonneg hN i x).1 hx
    have hv : 0 < L (vertex hN i a) + c :=
      lt_of_le_of_ne (hpos _ (vertex_mem_cell_closure hN i a)) (fun h => ha ((hs a).2 h.symm))
    have ht : weight hN i x a * (L (vertex hN i a) + c) ≤
        ∑ b : Fin 4, weight hN i x b * (L (vertex hN i b) + c) :=
      Finset.single_le_sum (fun b _ => mul_nonneg (hw b) (hpos _ (vertex_mem_cell_closure hN i b)))
        (Finset.mem_univ a)
    rw [affine_sum_weight_vertices, hzero] at ht
    exact le_antisymm (nonpos_of_mul_nonpos_left ht hv) (hw a)
  · have hw := ((mem_face_iff_weight hN i s y).1 hy).2
    rw [← affine_sum_weight_vertices hN i y L c]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a ∈ s
    · rw [(hs a).1 ha, mul_zero]
    · rw [hw a ha, zero_mul]

private theorem exists_boundary_coordinate {x : V} (hx : x ∈ frontier (unitCube : Set V)) :
    ∃ k : Fin 3, x k = 0 ∨ x k = 1 := by
  rw [frontier, unitCube.isOpen.interior_eq] at hx
  have hm : ¬ ∀ k : Fin 3, 0 < x k ∧ x k < 1 := fun h => hx.2 (mem_axisBox.2 h)
  obtain ⟨k, hk⟩ := not_forall.mp hm
  have hi := closure_axisBox_subset (fun _ => 0) (fun _ => 1) hx.1 k
  refine ⟨k, ?_⟩
  by_cases h0 : x k = 0
  · exact Or.inl h0
  · have hpos : 0 < x k := lt_of_le_of_ne hi.1 (fun e => h0 e.symm)
    exact Or.inr (le_antisymm hi.2 (not_lt.1 fun h => hk ⟨hpos, h⟩))

private theorem boundary_face_of_affine {N : ℕ} (hN : 0 < N) (i : CellIndex N)
    {x : V} (hx : x ∈ closure (cell hN i : Set V)) (L : V →ₗ[ℝ] ℝ) (c : ℝ)
    (hpos : ∀ y ∈ closure (cell hN i : Set V), 0 ≤ L y + c)
    (hstrict : ∀ y ∈ unitCube, 0 < L y + c) (hxzero : L x + c = 0) :
    ∃ s : Finset (Fin 4), x ∈ poissonTetrahedronFace (linear hN i) (origin i) s ∧
      poissonTetrahedronFace (linear hN i) (origin i) s ⊆ frontier (unitCube : Set V) := by
  obtain ⟨s, hs, hw⟩ := supporting_face hN i hx L c hpos hxzero
  refine ⟨s, hs, fun y hy => ?_⟩
  rw [frontier, unitCube.isOpen.interior_eq]
  refine ⟨closure_mono (SetLike.coe_subset_coe.2 (cell_le_unitCube hN i))
    ((mem_face_iff_weight hN i s y).1 hy).1, fun hy' => ?_⟩
  exact (hstrict y hy').ne' (hw y hy)

/-- Each physical exterior point belongs to a closed tetrahedral face
contained in the boundary of the fixed unit cube. -/
theorem boundary_faces {N : ℕ} (hN : 0 < N) :
    ∀ x ∈ frontier (unitCube : Set V), ∃ i : CellIndex N, ∃ s : Finset (Fin 4),
      x ∈ poissonTetrahedronFace (linear hN i) (origin i) s ∧
      poissonTetrahedronFace (linear hN i) (origin i) s ⊆ frontier (unitCube : Set V) := by
  intro x hx
  have hx' : x ∈ closure (unitCube : Set V) := frontier_subset_closure hx
  rw [closure_unitCube_eq hN] at hx'
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
  obtain ⟨k, hk⟩ := exists_boundary_coordinate hx
  let L : V →ₗ[ℝ] ℝ := (EuclideanSpace.proj k).toLinearMap
  have hcoord (y : V) (hy : y ∈ closure (cell hN i : Set V)) : y k ∈ Icc (0 : ℝ) 1 :=
    closure_axisBox_subset _ _
      (closure_mono (SetLike.coe_subset_coe.2 (cell_le_unitCube hN i)) hy) k
  refine ⟨i, ?_⟩
  rcases hk with hl | hu
  · apply boundary_face_of_affine hN i hi L 0
    · intro y hy
      change 0 ≤ y k + 0
      rw [add_zero]
      exact (hcoord y hy).1
    · intro y hy
      change 0 < y k + 0
      rw [add_zero]
      exact (mem_axisBox.1 hy k).1
    · change x k + 0 = 0
      rwa [add_zero]
  · apply boundary_face_of_affine hN i hi (-L) 1
    · intro y hy
      change 0 ≤ -y k + 1
      linarith [(hcoord y hy).2]
    · intro y hy
      change 0 < -y k + 1
      linarith [(mem_axisBox.1 hy k).2]
    · change -x k + 1 = 0
      linarith

/-- The conforming physical Kuhn mesh of the unit cube with $N^3$
Cartesian cubes and six affine tetrahedra in each. -/
def mesh {N : ℕ} (hN : 0 < N) : PoissonTetrahedralMesh unitCube (CellIndex N) where
  linear := linear hN
  origin := origin
  cell_le := cell_le_unitCube hN
  closure_eq := closure_unitCube_eq hN
  cell_disjoint := pairwise_disjoint_cell hN
  bounded := axisBox_isBounded _ _
  shared_faces := shared_faces hN
  boundary_faces := boundary_faces hN

end
end ElmanSilvesterWathen.Chapter02.KuhnTetrahedra
