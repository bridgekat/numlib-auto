/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FiveTetrahedralCubeCorner

/-! # A parity subdivision of all Cartesian subcubes -/

namespace ElmanSilvesterWathen.Chapter03.ParityTetrahedralCube

open Chapter01 EuclideanSpace Set TopologicalSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "refLinear" => FiveTetrahedralCube.linear
local notation "refOrigin" => FiveTetrahedralCube.origin
local notation "refCell" => FiveTetrahedralCube.cell

/-- The fixed physical unit cube. -/
abbrev cube : Opens V := FiveTetrahedralCube.cube

/-- A Cartesian box index and one of its five tetrahedral charts. -/
abbrev CellIndex (N : ℕ) := (Fin 3 → Fin N) × FiveTetrahedralCube.CellIndex

/-- Integral coordinates of a Cartesian box's lower lattice vertex. -/
def lower {N : ℕ} (a : Fin 3 → Fin N) (k : Fin 3) : ℤ := (a k : ℕ)

/-- Odd box indices reflect the first local coordinate. -/
def parity {N : ℕ} (a : Fin 3 → Fin N) : Bool :=
  decide ((∑ k, lower a k) % 2 = 1)

/-- Coordinate flipped to make the isolated local corners even on the global lattice. -/
def flips (p : Bool) (k : Fin 3) : Bool := p && (k == 0)

/-- An affine coordinate reflection, valid for both integral and real coordinates. -/
def flipCoord {R : Type*} [One R] [Sub R] (p : Bool) (k : Fin 3) (t : R) : R :=
  if flips p k then 1 - t else t

private def flipSign (p : Bool) (k : Fin 3) : ℝ := if flips p k then -1 else 1

private theorem flipSign_sq (p : Bool) (k : Fin 3) :
    flipSign p k * flipSign p k = 1 := by
  unfold flipSign
  split <;> norm_num

private def reflectLinear (p : Bool) : V ≃ₗ[ℝ] V where
  toFun x := WithLp.toLp 2 (fun k => flipSign p k * x k)
  invFun x := WithLp.toLp 2 (fun k => flipSign p k * x k)
  left_inv x := by
    ext k
    change flipSign p k * (flipSign p k * x k) = x k
    rw [← mul_assoc, flipSign_sq, one_mul]
  right_inv x := by
    ext k
    change flipSign p k * (flipSign p k * x k) = x k
    rw [← mul_assoc, flipSign_sq, one_mul]
  map_add' x y := by
    ext k
    change flipSign p k * (x + y) k = flipSign p k * x k + flipSign p k * y k
    rw [PiLp.add_apply, mul_add]
  map_smul' t x := by
    ext k
    change flipSign p k * (t • x) k = t * (flipSign p k * x k)
    rw [PiLp.smul_apply, smul_eq_mul]
    ring

private def reflect (p : Bool) : V ≃L[ℝ] V := (reflectLinear p).toContinuousLinearEquiv

private theorem reflect_apply (p : Bool) (x : V) (k : Fin 3) :
    reflect p x k = flipSign p k * x k := rfl

private theorem reflect_symm (p : Bool) : (reflect p).symm = reflect p := by
  ext x k
  rfl

private def scale {N : ℕ} (hN : 0 < N) : V ≃L[ℝ] V :=
  LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.smulOfNeZero ℝ V (N : ℝ)⁻¹ (inv_ne_zero (by exact_mod_cast hN.ne')))

private theorem scale_apply {N : ℕ} (hN : 0 < N) (x : V) :
    scale hN x = (N : ℝ)⁻¹ • x := rfl

private theorem scale_symm_apply {N : ℕ} (hN : 0 < N) (x : V) :
    (scale hN).symm x = (N : ℝ) • x := by
  change ((N : ℝ)⁻¹)⁻¹ • x = _
  rw [inv_inv]

private def shift {N : ℕ} (a : Fin 3 → Fin N) : V :=
  WithLp.toLp 2 (fun k => (lower a k : ℝ) + if flips (parity a) k then 1 else 0)

/-- The unscaled linear chart, one of ten fixed reference maps. -/
def referenceLinear (p : Bool) (i : FiveTetrahedralCube.CellIndex) : V ≃L[ℝ] V :=
  (refLinear i).trans (reflect p)

/-- The physical affine chart's linear part is the reference chart scaled by $1/N$. -/
def linear {N : ℕ} (hN : 0 < N) (i : CellIndex N) : V ≃L[ℝ] V :=
  (referenceLinear (parity i.1) i.2).trans (scale hN)

/-- The physical image of the reference origin. -/
def origin {N : ℕ} (hN : 0 < N) (i : CellIndex N) : V :=
  scale hN (reflect (parity i.1) (refOrigin i.2) + shift i.1)

/-- The open affine physical tetrahedron. -/
def cell {N : ℕ} (hN : 0 < N) (i : CellIndex N) : Opens V :=
  poissonAffineTetrahedron (linear hN i) (origin hN i)

/-- The physical vertex with the given reference slot. -/
abbrev vertex {N : ℕ} (hN : 0 < N) (i : CellIndex N) :=
  poissonTetrahedronVertex (linear hN i) (origin hN i)

/-- The coordinates of a physical point in the reflected local unit cube. -/
def localPoint {N : ℕ} (hN : 0 < N) (a : Fin 3 → Fin N) (x : V) : V :=
  (reflect (parity a)).symm ((scale hN).symm x - shift a)

/-- Normalizing a fixed positive-width Cartesian box is injective. -/
theorem localPoint_injective {N : ℕ} (hN : 0 < N) (a : Fin 3 → Fin N) :
    Function.Injective (localPoint hN a) := by
  intro x y h
  apply (scale hN).symm.injective
  exact sub_left_inj.mp ((reflect (parity a)).symm.injective h)

/-- Relative coordinates measured from the lower Cartesian vertex, prior to reflection. -/
def relativeCoord {N : ℕ} (a : Fin 3 → Fin N) (x : V) (k : Fin 3) : ℝ :=
  (N : ℝ) * x k - (lower a k : ℝ)

theorem localPoint_apply {N : ℕ} (hN : 0 < N) (a : Fin 3 → Fin N) (x : V) (k : Fin 3) :
    localPoint hN a x k = flipCoord (parity a) k (relativeCoord a x k) := by
  rw [localPoint, reflect_symm, reflect_apply, PiLp.sub_apply, scale_symm_apply, PiLp.smul_apply]
  change flipSign (parity a) k * ((N : ℝ) * x k -
    ((lower a k : ℝ) + if flips (parity a) k then 1 else 0)) = _
  by_cases hk : flips (parity a) k <;> simp [flipSign, flipCoord, relativeCoord, hk]; ring

private theorem chart_pullback {N : ℕ} (hN : 0 < N) (i : CellIndex N) (x : V) :
    (linear hN i).symm (x - origin hN i) =
      (refLinear i.2).symm (localPoint hN i.1 x - refOrigin i.2) := by
  unfold linear referenceLinear localPoint origin
  simp only [ContinuousLinearEquiv.symm_trans_apply, map_sub,
    ContinuousLinearEquiv.symm_apply_apply, map_add]
  abel_nf

/-- The physical cell weights are the reference weights at the reflected pullback. -/
theorem weight_eq {N : ℕ} (hN : 0 < N) (i : CellIndex N) (x : V) (b : Fin 4) :
    tetrahedralAffineWeight (linear hN i) (origin hN i) x b =
      tetrahedralAffineWeight (refLinear i.2) (refOrigin i.2) (localPoint hN i.1 x) b := by
  rw [tetrahedralAffineWeight, tetrahedralAffineWeight, chart_pullback]

theorem mem_cell_iff {N : ℕ} (hN : 0 < N) (i : CellIndex N) (x : V) :
    x ∈ cell hN i ↔ localPoint hN i.1 x ∈ refCell i.2 := by
  exact (mem_openTetrahedron_iff_affineWeight (linear hN i) (origin hN i) x).trans
    (by simp only [weight_eq, ← mem_openTetrahedron_iff_affineWeight]; rfl)

theorem mem_closure_cell_iff {N : ℕ} (hN : 0 < N) (i : CellIndex N) (x : V) :
    x ∈ closure (cell hN i : Set V) ↔ localPoint hN i.1 x ∈ closure (refCell i.2 : Set V) := by
  rw [cell, FiveTetrahedralCube.cell, mem_closedTetrahedron_iff_affineWeight,
    mem_closedTetrahedron_iff_affineWeight]
  simp only [weight_eq]

theorem flipCoord_mem_Icc (p : Bool) (k : Fin 3) (t : ℝ) :
    flipCoord p k t ∈ Icc 0 1 ↔ t ∈ Icc 0 1 := by
  by_cases h : flips p k
  · simp only [flipCoord, ite_eq_left h, mem_Icc]
    constructor <;> intro H <;> exact ⟨by linarith [H.1, H.2], by linarith [H.1, H.2]⟩
  · simp [flipCoord, h]

private theorem flipCoord_mem_Ioo (p : Bool) (k : Fin 3) (t : ℝ) :
    flipCoord p k t ∈ Ioo 0 1 ↔ t ∈ Ioo 0 1 := by
  by_cases h : flips p k
  · simp only [flipCoord, ite_eq_left h, mem_Ioo]
    constructor <;> intro H <;> exact ⟨by linarith [H.1, H.2], by linarith [H.1, H.2]⟩
  · simp [flipCoord, h]

theorem relativeCoord_mem_Icc {N : ℕ} (hN : 0 < N) (i : CellIndex N) {x : V}
    (hx : x ∈ closure (cell hN i : Set V)) (k : Fin 3) : relativeCoord i.1 x k ∈ Icc 0 1 := by
  obtain hx := (mem_closure_cell_iff hN i x).1 hx
  have hc := closure_mono (SetLike.coe_subset_coe.2 (FiveTetrahedralCube.cell_le_cube i.2)) hx
  have hk := closure_axisBox_subset (fun _ => 0) (fun _ => 1) hc k
  rwa [localPoint_apply, flipCoord_mem_Icc] at hk

theorem relativeCoord_mem_Ioo {N : ℕ} (hN : 0 < N) (i : CellIndex N) {x : V}
    (hx : x ∈ cell hN i) (k : Fin 3) : relativeCoord i.1 x k ∈ Ioo 0 1 := by
  have hc := FiveTetrahedralCube.cell_le_cube i.2 ((mem_cell_iff hN i x).1 hx)
  have hk := mem_axisBox.1 hc k
  change localPoint hN i.1 x k ∈ Ioo 0 1 at hk
  rwa [localPoint_apply, flipCoord_mem_Ioo] at hk

/-- Every open parity tetrahedron lies in the physical cube. -/
theorem cell_le_cube {N : ℕ} (hN : 0 < N) (i : CellIndex N) : cell hN i ≤ cube := by
  intro x hx
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  apply mem_axisBox.2
  intro k
  have hk := relativeCoord_mem_Ioo hN i hx k
  have hl : 0 ≤ (lower i.1 k : ℝ) := by simp [lower]
  have hu : (lower i.1 k : ℝ) + 1 ≤ N := by
    simp only [lower, Int.cast_natCast]
    exact_mod_cast (Nat.succ_le_of_lt (i.1 k).isLt)
  change 0 < (N : ℝ) * x k - (lower i.1 k : ℝ) ∧
    (N : ℝ) * x k - (lower i.1 k : ℝ) < 1 at hk
  refine ⟨(mul_pos_iff_of_pos_left hn).1 (by linarith [hk.1]), ?_⟩
  exact (mul_lt_mul_iff_of_pos_left hn).1 (by linarith [hk.2])

/-- The closures of the open tetrahedra cover the physical closed cube. -/
theorem closure_cube_eq {N : ℕ} (hN : 0 < N) :
    closure (cube : Set V) = ⋃ i : CellIndex N, closure (cell hN i : Set V) := by
  classical
  apply Subset.antisymm
  · apply closure_minimal _ (isClosed_iUnion_of_finite fun _ => isClosed_closure)
    intro x hx
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    have h0 (k : Fin 3) : 0 ≤ (N : ℝ) * x k :=
      mul_nonneg hn.le (mem_axisBox.1 hx k).1.le
    have h1 (k : Fin 3) : (N : ℝ) * x k < N := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_axisBox.1 hx k).2 hn
    let a (k : Fin 3) : Fin N := ⟨⌊(N : ℝ) * x k⌋₊, (Nat.floor_lt (h0 k)).2 (h1 k)⟩
    have hlocal : localPoint hN a x ∈ closure (cube : Set V) := by
      apply (mem_closure_axisBox_iff (fun _ => 0) (fun _ => 1) (fun _ => zero_lt_one)).2
      intro k
      rw [localPoint_apply, flipCoord_mem_Icc]
      have hl := Nat.floor_le (h0 k)
      have hu := Nat.lt_floor_add_one ((N : ℝ) * x k)
      change 0 ≤ (N : ℝ) * x k - (⌊(N : ℝ) * x k⌋₊ : ℝ) ∧
        (N : ℝ) * x k - (⌊(N : ℝ) * x k⌋₊ : ℝ) ≤ 1
      constructor <;> linarith
    rw [FiveTetrahedralCube.closure_cube_eq] at hlocal
    obtain ⟨i, hi⟩ := mem_iUnion.1 hlocal
    exact mem_iUnion.2 ⟨(a, i), (mem_closure_cell_iff hN (a, i) x).2 hi⟩
  · exact iUnion_subset fun i => closure_mono (SetLike.coe_subset_coe.2 (cell_le_cube hN i))

/-- Distinct parity tetrahedra have disjoint physical interiors. -/
theorem pairwise_disjoint_cell {N : ℕ} (hN : 0 < N) :
    Pairwise (fun i j : CellIndex N => Disjoint (cell hN i : Set V) (cell hN j : Set V)) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ hij
  refine disjoint_left.2 fun x hx hy => ?_
  have he : a = b := by
    funext k
    apply Fin.ext
    have hi := relativeCoord_mem_Ioo hN (a, i) hx k
    have hj := relativeCoord_mem_Ioo hN (b, j) hy k
    change 0 < (N : ℝ) * x k - (lower a k : ℝ) ∧
      (N : ℝ) * x k - (lower a k : ℝ) < 1 at hi
    change 0 < (N : ℝ) * x k - (lower b k : ℝ) ∧
      (N : ℝ) * x k - (lower b k : ℝ) < 1 at hj
    have h₁ : lower a k < lower b k + 1 := by
      exact_mod_cast (show (lower a k : ℝ) < (lower b k : ℝ) + 1 by linarith [hi.1, hj.2])
    have h₂ : lower b k < lower a k + 1 := by
      exact_mod_cast (show (lower b k : ℝ) < (lower a k : ℝ) + 1 by linarith [hj.1, hi.2])
    simp only [lower] at h₁ h₂
    omega
  subst b
  have hn : i ≠ j := fun h => hij (congrArg (a, ·) h)
  exact disjoint_left.1 (FiveTetrahedralCube.pairwise_disjoint_cell hn)
    ((mem_cell_iff hN (a, i) x).1 hx) ((mem_cell_iff hN (a, j) x).1 hy)

/-- The bit offsets of physical vertices relative to the unreflected lower corner. -/
def vertexBit (p : Bool) (i : FiveTetrahedralCube.CellIndex) (b : Fin 4) (k : Fin 3) : ℤ :=
  flipCoord p k (FiveTetrahedralCube.vertexCoord i b k)

theorem vertexBit_cases : ∀ p i b k, vertexBit p i b k = 0 ∨ vertexBit p i b k = 1 := by
  decide

/-- The exact integer lattice coordinates of the physical chart vertices. -/
def latticeVertex {N : ℕ} (i : CellIndex N) (b : Fin 4) (k : Fin 3) : ℤ :=
  lower i.1 k + vertexBit (parity i.1) i.2 b k

theorem latticeVertex_eq {N : ℕ} (hN : 0 < N) (i : CellIndex N) (b : Fin 4) (k : Fin 3) :
    (N : ℝ) * vertex hN i b k = (latticeVertex i b k : ℝ) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : vertex hN i b =
      scale hN (reflect (parity i.1) (FiveTetrahedralCube.vertex i.2 b) + shift i.1) := by
    simp only [poissonTetrahedronVertex, linear, referenceLinear, origin,
      ContinuousLinearEquiv.trans_apply, map_add]
    abel
  rw [he, scale_apply, PiLp.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul,
    PiLp.add_apply, reflect_apply, FiveTetrahedralCube.vertex_coordinate, latticeVertex,
    Int.cast_add]
  change _ + ((lower i.1 k : ℝ) + if flips (parity i.1) k then 1 else 0) =
    (lower i.1 k : ℝ) + (vertexBit (parity i.1) i.2 b k : ℝ)
  by_cases hk : flips (parity i.1) k
  · simp [flipSign, vertexBit, flipCoord, hk]
    ring
  · simp [flipSign, vertexBit, flipCoord, hk]
    ring

/-- Both chart condition factors have their exact scaling relative to the reference chart. -/
theorem chart_norms {N : ℕ} (hN : 0 < N) (i : CellIndex N) :
    ‖(linear hN i).toContinuousLinearMap‖ =
      (N : ℝ)⁻¹ * ‖(referenceLinear (parity i.1) i.2).toContinuousLinearMap‖ ∧
    ‖(linear hN i).symm.toContinuousLinearMap‖ =
      (N : ℝ) * ‖(referenceLinear (parity i.1) i.2).symm.toContinuousLinearMap‖ := by
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hf : (linear hN i).toContinuousLinearMap =
      (N : ℝ)⁻¹ • (referenceLinear (parity i.1) i.2).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    change linear hN i x = (N : ℝ)⁻¹ • referenceLinear (parity i.1) i.2 x
    exact scale_apply hN _
  have hb : (linear hN i).symm.toContinuousLinearMap =
      (N : ℝ) • (referenceLinear (parity i.1) i.2).symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    change (linear hN i).symm x = (N : ℝ) • (referenceLinear (parity i.1) i.2).symm x
    rw [linear, ContinuousLinearEquiv.symm_trans_apply, scale_symm_apply, map_smul]
  rw [hf, hb, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hn, abs_of_nonneg (inv_nonneg.2 hn)]
  exact ⟨rfl, rfl⟩

end
end ElmanSilvesterWathen.Chapter03.ParityTetrahedralCube
