/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fin.Tuple.Sort
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedralMeshGeometry
import Numlib.FiniteElement.SpatialNodalMass

/-! # Physical Kuhn tetrahedra in the unit cube -/

namespace ElmanSilvesterWathen.Chapter02.KuhnTetrahedra

open Chapter01 EuclideanSpace Function Set TopologicalSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The unit open cube on which all levels are fitted. -/
abbrev unitCube : Opens V := axisBox (fun _ => 0) (fun _ => 1)

/-- A cube index and an ordering of its three local coordinates. -/
abbrev CellIndex (N : ℕ) := (Fin 3 → Fin N) × Equiv.Perm (Fin 3)

/-- Relative coordinates in a Cartesian cell, in units of the grid width. -/
def relativeCoord {N : ℕ} (a : Fin 3 → Fin N) (x : V) (i : Fin 3) : ℝ :=
  (N : ℝ) * x i - (a i : ℕ)

private def cumulative (x : V) : V :=
  WithLp.toLp 2 ![x 0, x 0 + x 1, x 0 + x 1 + x 2]

private def differences (x : V) : V :=
  WithLp.toLp 2 ![x 0, x 1 - x 0, x 2 - x 1]

private theorem cumulative_differences (x : V) : cumulative (differences x) = x := by
  ext i
  fin_cases i <;> simp [cumulative, differences]

private theorem differences_cumulative (x : V) : differences (cumulative x) = x := by
  ext i
  fin_cases i <;> simp [cumulative, differences]

private def chartLinearEquiv (N : ℕ) (hN : 0 < N) (p : Equiv.Perm (Fin 3)) :
    V ≃ₗ[ℝ] V where
  toFun x := WithLp.toLp 2 (fun i => (N : ℝ)⁻¹ * cumulative x (p.symm i))
  invFun x := differences (WithLp.toLp 2 (fun i => (N : ℝ) * x (p i)))
  left_inv x := by
    change differences (WithLp.toLp 2 (fun i =>
      (N : ℝ) * ((N : ℝ)⁻¹ * cumulative x (p.symm (p i))))) = x
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [Equiv.symm_apply_apply, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    exact differences_cumulative x
  right_inv x := by
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    ext i
    change (N : ℝ)⁻¹ * cumulative
      (differences (WithLp.toLp 2 (fun k => (N : ℝ) * x (p k)))) (p.symm i) = x i
    rw [cumulative_differences]
    change (N : ℝ)⁻¹ * ((N : ℝ) * x (p (p.symm i))) = x i
    rw [Equiv.apply_symm_apply, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  map_add' x y := by
    ext i
    have he (k : Fin 3) : cumulative (x + y) k = cumulative x k + cumulative y k := by
      fin_cases k <;> simp [cumulative, PiLp.add_apply] <;> ring
    change (N : ℝ)⁻¹ * cumulative (x + y) (p.symm i) =
      (N : ℝ)⁻¹ * cumulative x (p.symm i) + (N : ℝ)⁻¹ * cumulative y (p.symm i)
    rw [he, mul_add]
  map_smul' c x := by
    ext i
    have he (k : Fin 3) : cumulative (c • x) k = c * cumulative x k := by
      fin_cases k <;> simp [cumulative, PiLp.smul_apply, smul_eq_mul] <;> ring
    change (N : ℝ)⁻¹ * cumulative (c • x) (p.symm i) =
      c * ((N : ℝ)⁻¹ * cumulative x (p.symm i))
    rw [he]
    ring

/-- The physical affine chart first takes cumulative coordinates, then
permutes the axes and divides by the number of cells along each axis. -/
def linear {N : ℕ} (hN : 0 < N) (i : CellIndex N) : V ≃L[ℝ] V :=
  (chartLinearEquiv N hN i.2).toContinuousLinearEquiv

/-- The lower corner of the Cartesian cube containing the tetrahedron. -/
def origin {N : ℕ} (i : CellIndex N) : V :=
  WithLp.toLp 2 (fun k => ((i.1 k : ℕ) : ℝ) / (N : ℝ))

/-- The open physical affine Kuhn tetrahedron. -/
def cell {N : ℕ} (hN : 0 < N) (i : CellIndex N) : Opens V :=
  poissonAffineTetrahedron (linear hN i) (origin i)

private theorem chart_pullback {N : ℕ} (hN : 0 < N) (i : CellIndex N) (x : V) :
    (linear hN i).symm (x - origin i) =
      differences (WithLp.toLp 2 (fun k => relativeCoord i.1 x (i.2 k))) := by
  change differences (WithLp.toLp 2 (fun k =>
    (N : ℝ) * (x - origin i) (i.2 k))) = _
  congr 1
  ext k
  change (N : ℝ) * (x (i.2 k) - ((i.1 (i.2 k) : ℕ) : ℝ) / (N : ℝ)) =
    relativeCoord i.1 x (i.2 k)
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [relativeCoord, mul_sub, mul_div_cancel₀ _ hn]

private theorem forall_three (p : Fin 3 → Prop) :
    (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- Strictly increasing relative coordinates describe the open cell. -/
theorem mem_cell {N : ℕ} (hN : 0 < N) (i : CellIndex N) (x : V) :
    x ∈ cell hN i ↔
      0 < relativeCoord i.1 x (i.2 0) ∧
      relativeCoord i.1 x (i.2 0) < relativeCoord i.1 x (i.2 1) ∧
      relativeCoord i.1 x (i.2 1) < relativeCoord i.1 x (i.2 2) ∧
      relativeCoord i.1 x (i.2 2) < 1 := by
  change (linear hN i).symm x + -(linear hN i).symm (origin i) ∈ referenceTetrahedron ↔ _
  rw [← map_neg, ← map_add, ← sub_eq_add_neg, chart_pullback, mem_referenceTetrahedron,
    forall_three]
  dsimp [differences]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, hs⟩
    exact ⟨h0, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, hs⟩
    exact ⟨⟨h0, by linarith, by linarith⟩, by linarith⟩

/-- Weak coordinate ordering describes the entire closed tetrahedron. -/
theorem mem_closure_cell {N : ℕ} (hN : 0 < N) (i : CellIndex N) (x : V) :
    x ∈ closure (cell hN i : Set V) ↔
      0 ≤ relativeCoord i.1 x (i.2 0) ∧
      relativeCoord i.1 x (i.2 0) ≤ relativeCoord i.1 x (i.2 1) ∧
      relativeCoord i.1 x (i.2 1) ≤ relativeCoord i.1 x (i.2 2) ∧
      relativeCoord i.1 x (i.2 2) ≤ 1 := by
  rw [cell, mem_poissonAffineTetrahedron_closure, chart_pullback,
    mem_closure_referenceTetrahedron_iff, forall_three]
  dsimp [differences]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, hs⟩
    exact ⟨h0, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, hs⟩
    exact ⟨⟨h0, by linarith, by linarith⟩, by linarith⟩

/-- Every closed-cell relative coordinate belongs to the unit interval. -/
theorem relativeCoord_mem_Icc {N : ℕ} (hN : 0 < N) (i : CellIndex N) {x : V}
    (hx : x ∈ closure (cell hN i : Set V)) (k : Fin 3) :
    relativeCoord i.1 x k ∈ Icc 0 1 := by
  obtain ⟨j, rfl⟩ := i.2.surjective k
  obtain ⟨h0, h1, h2, h3⟩ := (mem_closure_cell hN i x).1 hx
  fin_cases j
  · exact ⟨h0, h1.trans (h2.trans h3)⟩
  · exact ⟨h0.trans h1, h2.trans h3⟩
  · exact ⟨h0.trans (h1.trans h2), h3⟩

/-- Every open-cell relative coordinate belongs to the open unit interval. -/
theorem relativeCoord_mem_Ioo {N : ℕ} (hN : 0 < N) (i : CellIndex N) {x : V}
    (hx : x ∈ cell hN i) (k : Fin 3) :
    relativeCoord i.1 x k ∈ Ioo 0 1 := by
  obtain ⟨j, rfl⟩ := i.2.surjective k
  obtain ⟨h0, h1, h2, h3⟩ := (mem_cell hN i x).1 hx
  fin_cases j
  · exact ⟨h0, h1.trans (h2.trans h3)⟩
  · exact ⟨h0.trans h1, h2.trans h3⟩
  · exact ⟨h0.trans (h1.trans h2), h3⟩

/-- Each physical open tetrahedron lies inside the fixed unit cube. -/
theorem cell_le_unitCube {N : ℕ} (hN : 0 < N) (i : CellIndex N) :
    cell hN i ≤ unitCube := by
  intro x hx
  apply mem_axisBox.2
  intro k
  obtain ⟨hl, hu⟩ := relativeCoord_mem_Ioo hN i hx k
  change 0 < (N : ℝ) * x k - (i.1 k : ℕ) at hl
  change (N : ℝ) * x k - (i.1 k : ℕ) < 1 at hu
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hk : ((i.1 k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt (i.1 k).isLt
  constructor
  · exact (mul_pos_iff_of_pos_left hn).1 (by linarith [Nat.cast_nonneg (α := ℝ) (i.1 k : ℕ)])
  · apply (mul_lt_mul_iff_of_pos_left hn).1
    linarith


/-- The ordered relative coordinates are nondecreasing throughout a closed cell. -/
theorem relativeCoord_monotone {N : ℕ} (hN : 0 < N) (i : CellIndex N) {x : V}
    (hx : x ∈ closure (cell hN i : Set V)) :
    Monotone (relativeCoord i.1 x ∘ i.2) := by
  obtain ⟨_, h01, h12, _⟩ := (mem_closure_cell hN i x).1 hx
  refine Fin.monotone_iff_le_succ.2 fun k => ?_
  fin_cases k
  · exact h01
  · exact h12

private theorem relativeCoord_strictMono {N : ℕ} (hN : 0 < N) (i : CellIndex N) {x : V}
    (hx : x ∈ cell hN i) : StrictMono (relativeCoord i.1 x ∘ i.2) := by
  obtain ⟨_, h01, h12, _⟩ := (mem_cell hN i x).1 hx
  refine Fin.strictMono_iff_lt_succ.2 fun k => ?_
  fin_cases k
  · exact h01
  · exact h12

/-- The union of the closed physical tetrahedra is the closed unit cube. -/
theorem closure_unitCube_eq {N : ℕ} (hN : 0 < N) :
    closure (unitCube : Set V) = ⋃ i : CellIndex N, closure (cell hN i : Set V) := by
  classical
  apply Subset.antisymm
  · apply closure_minimal _ (isClosed_iUnion_of_finite fun _ => isClosed_closure)
    intro x hx
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    have hxk (k : Fin 3) := mem_axisBox.1 hx k
    have h0 (k : Fin 3) : 0 ≤ (N : ℝ) * x k := mul_nonneg hn.le (hxk k).1.le
    have h1 (k : Fin 3) : (N : ℝ) * x k < N := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left (hxk k).2 hn
    let a (k : Fin 3) : Fin N := ⟨⌊(N : ℝ) * x k⌋₊, (Nat.floor_lt (h0 k)).2 (h1 k)⟩
    let f := relativeCoord a x
    let p := Tuple.sort f
    have hf (k : Fin 3) : f k ∈ Icc 0 1 := by
      have hl := Nat.floor_le (h0 k)
      have hu := Nat.lt_floor_add_one ((N : ℝ) * x k)
      change 0 ≤ (N : ℝ) * x k - (⌊(N : ℝ) * x k⌋₊ : ℝ) ∧
        (N : ℝ) * x k - (⌊(N : ℝ) * x k⌋₊ : ℝ) ≤ 1
      constructor <;> linarith
    have hm : Monotone (f ∘ p) := Tuple.monotone_sort f
    refine mem_iUnion.2 ⟨(a, p), (mem_closure_cell hN (a, p) x).2 ?_⟩
    exact ⟨(hf (p 0)).1, hm (show (0 : Fin 3) ≤ 1 by decide),
      hm (show (1 : Fin 3) ≤ 2 by decide), (hf (p 2)).2⟩
  · exact iUnion_subset fun i => closure_mono (SetLike.coe_subset_coe.2 (cell_le_unitCube hN i))

/-- Different Cartesian cubes or different strict coordinate orders have
disjoint physical interiors. -/
theorem pairwise_disjoint_cell {N : ℕ} (hN : 0 < N) :
    Pairwise (fun i j : CellIndex N => Disjoint (cell hN i : Set V) (cell hN j : Set V)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun x hi hj => hij ?_
  have ha : i.1 = j.1 := by
    funext k
    apply Fin.ext
    have hi' := relativeCoord_mem_Ioo hN i hi k
    have hj' := relativeCoord_mem_Ioo hN j hj k
    simp only [relativeCoord, mem_Ioo] at hi' hj'
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have hc : ((i.1 k : ℕ) : ℝ) + 1 ≤ (j.1 k : ℕ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hi'.2, hj'.1]
    · have hc : ((j.1 k : ℕ) : ℝ) + 1 ≤ (i.1 k : ℕ) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hj'.2, hi'.1]
  apply Prod.ext ha
  let f := relativeCoord i.1 x
  have hp : StrictMono (f ∘ i.2) := relativeCoord_strictMono hN i hi
  have hq : StrictMono (f ∘ j.2) := by
    change StrictMono (relativeCoord i.1 x ∘ j.2)
    rw [ha]
    exact relativeCoord_strictMono hN j hj
  have he : f ∘ i.2 = f ∘ j.2 :=
    (Tuple.comp_sort_eq_comp_iff_monotone.2 hp.monotone).trans
      (Tuple.comp_sort_eq_comp_iff_monotone.2 hq.monotone).symm
  have hf : Injective f := by
    intro k l hk
    have he' : i.2.symm k = i.2.symm l := hp.injective (by simpa only [comp_apply,
      Equiv.apply_symm_apply] using hk)
    exact i.2.symm.injective he'
  exact Equiv.ext fun k => hf (congrFun he k)

/-- A physical Cartesian mesh scale bounds the tetrahedra independently
of their permutation and location. Every cell has diameter at most $3/N$
and contains a closed ball of radius $1/(16N)$. -/
theorem cell_uniform_scale {N : ℕ} (hN : 0 < N) (i : CellIndex N) :
    Metric.diam (cell hN i : Set V) ≤ 3 / (N : ℝ) ∧
      ∃ z : V, Metric.closedBall z (1 / (16 * (N : ℝ))) ⊆ cell hN i := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hdiv : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp
  constructor
  · refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
    have hxk (k : Fin 3) := relativeCoord_mem_Ioo hN i hx k
    have hyk (k : Fin 3) := relativeCoord_mem_Ioo hN i hy k
    have hk (k : Fin 3) : |(x - y) k| ≤ 1 / (N : ℝ) := by
      have hx' := hxk k
      have hy' := hyk k
      simp only [relativeCoord, mem_Ioo] at hx' hy'
      rw [PiLp.sub_apply, abs_le]
      constructor
      · apply (mul_le_mul_iff_of_pos_left hn).1
        rw [mul_neg, hdiv, mul_sub]
        linarith [hx'.1, hy'.2]
      · apply (mul_le_mul_iff_of_pos_left hn).1
        rw [hdiv, mul_sub]
        linarith [hx'.2, hy'.1]
    rw [dist_eq_norm]
    apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs]
    calc
      _ ≤ ∑ _ : Fin 3, (1 / (N : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (abs_nonneg _) (hk k) 2
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hb : 0 ≤ (1 / (N : ℝ)) ^ 2 := sq_nonneg _
        rw [show (3 : ℝ) / N = 3 * (1 / (N : ℝ)) by ring, mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num) hb
  · let w : Fin 3 → ℝ := ![1 / 4, 1 / 2, 3 / 4]
    let z : V := WithLp.toLp 2 (fun k => (((i.1 k : ℕ) : ℝ) + w (i.2.symm k)) / (N : ℝ))
    refine ⟨z, fun x hx => ?_⟩
    have hz (k : Fin 3) : relativeCoord i.1 z (i.2 k) = w k := by
      change (N : ℝ) * ((((i.1 (i.2 k) : ℕ) : ℝ) + w (i.2.symm (i.2 k))) / (N : ℝ)) -
        (i.1 (i.2 k) : ℕ) = _
      rw [Equiv.symm_apply_apply, mul_div_cancel₀ _ hn.ne', add_sub_cancel_left]
    have η : (N : ℝ) * (1 / (16 * (N : ℝ))) = 1 / 16 := by field_simp
    have hb (k : Fin 3) : |relativeCoord i.1 x (i.2 k) - w k| ≤ 1 / 16 := by
      rw [← hz, relativeCoord, relativeCoord]
      have he : (N : ℝ) * x (i.2 k) - (i.1 (i.2 k) : ℕ) -
          ((N : ℝ) * z (i.2 k) - (i.1 (i.2 k) : ℕ)) = (N : ℝ) * (x - z) (i.2 k) := by
        rw [PiLp.sub_apply]
        ring
      rw [he, abs_mul, abs_of_pos hn, ← η]
      apply mul_le_mul_of_nonneg_left _ hn.le
      exact (PiLp.norm_apply_le (x - z) (i.2 k)).trans
        (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx)
    have h0 := abs_le.1 (hb 0)
    have h1 := abs_le.1 (hb 1)
    have h2 := abs_le.1 (hb 2)
    norm_num [w] at h0 h1 h2
    exact (mem_cell hN i x).2 ⟨by linarith [h0.1], by linarith [h0.2, h1.1],
      by linarith [h1.2, h2.1], by linarith [h2.2]⟩

/-- The pullback coordinates are the successive differences of the ordered
relative coordinates. -/
theorem chart_pullback_coordinates {N : ℕ} (hN : 0 < N) (i : CellIndex N) (x : V) :
    let y := (linear hN i).symm (x - origin i)
    let f := relativeCoord i.1 x ∘ i.2
    y 0 = f 0 ∧ y 1 = f 1 - f 0 ∧ y 2 = f 2 - f 1 := by
  dsimp only
  rw [chart_pullback]
  exact ⟨rfl, rfl, rfl⟩

/-- A physical vertex of a Kuhn cell, in reference-simplex numbering. -/
abbrev vertex {N : ℕ} (hN : 0 < N) (i : CellIndex N) (a : Fin 4) : V :=
  poissonTetrahedronVertex (linear hN i) (origin i) a

/-- Each ordered vertex coordinate is the corresponding zero or one on
the cumulative-coordinate staircase. -/
theorem relativeCoord_vertex {N : ℕ} (hN : 0 < N) (i : CellIndex N) (a : Fin 4) (k : Fin 3) :
    relativeCoord i.1 (vertex hN i a) (i.2 k) =
      if (a : ℕ) ≠ 0 ∧ (a : ℕ) ≤ (k : ℕ) + 1 then 1 else 0 := by
  let y : V := WithLp.toLp 2 (Approximation.SimplexLagrange.p1Node a)
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h : relativeCoord i.1 (vertex hN i a) (i.2 k) = cumulative y k := by
    change (N : ℝ) * ((N : ℝ)⁻¹ * cumulative y (i.2.symm (i.2 k)) +
      ((i.1 (i.2 k) : ℕ) : ℝ) / (N : ℝ)) - (i.1 (i.2 k) : ℕ) = _
    rw [Equiv.symm_apply_apply, mul_add, ← mul_assoc, mul_inv_cancel₀ hn, one_mul,
      mul_div_cancel₀ _ hn, add_sub_cancel_right]
  rw [h]
  fin_cases a <;> fin_cases k <;>
    norm_num [y, cumulative, Approximation.SimplexLagrange.p1Node,
      Approximation.SimplexLagrange.point]

end
end ElmanSilvesterWathen.Chapter02.KuhnTetrahedra
