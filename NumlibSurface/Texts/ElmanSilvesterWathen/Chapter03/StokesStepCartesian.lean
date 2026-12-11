/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.HausdorffMeasure
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.MeasureSupport
import Numlib.Analysis.Sobolev.Inequality.DenyLions
import Numlib.LinearAlgebra.Matrix.SaddlePoint
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PoissonRectangleRefinement
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleLipschitzGeometry
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementMassConservation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularOutletSubinterval
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section05

/-!
# Elman, Silvester and Wathen, Chapter 3: Fitted $Q_1$–$P_0$ pressure rows on the step

The mesh uses the square cells of width $1/m$ on the actual L-shaped domain of Example 3.1.2. Both
velocity components are free on the relative interior of the right outlet. The essential trace is
homogeneous for the velocity test functions, including at the inlet. This material accompanies
Chapter 3 of [elman2014finite].

## Deviations from the source

* **Remark 3.31** of [elman2014finite]. The assembled divergence transpose on the step is injective
  for at least two cells across the inlet. Neighboring interior rows transfer both local parity
  classes to the free outlet. The pressure Schur complement is positive definite at each such
  resolution.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Matrix Set EuclideanSpace TopologicalSpace MeasureTheory Function

noncomputable section

local notation "V" => FlowSpace 2

/-- The cell in column $i$ and row $j$ is present exactly when it lies above
the step or downstream of it. Indices start at the lower left of the
bounding rectangle. -/
abbrev StokesStepCell (m : ℕ) :=
  {c : Fin (6 * m) × Fin (2 * m) // m ≤ c.1.val ∨ m ≤ c.2.val}

/-- Free velocity nodes on the step, with the whole open right side kept.
The two outlet endpoints belong to the essential walls. -/
abbrev StokesStepFreeNode (m : ℕ) :=
  {v : Fin (6 * m + 1) × Fin (2 * m + 1) //
    0 < v.1.val ∧ 0 < v.2.val ∧ v.2.val < 2 * m ∧ (m < v.1.val ∨ m < v.2.val)}

/-- A free vertex carries two bilinear velocity components. -/
abbrev StokesStepVelocityIndex (m : ℕ) := Fin 2 × StokesStepFreeNode m

/-- The cells on the uniform step grid are physical squares of this width. -/
def stokesStepWidth (m : ℕ) : ℝ := (m : ℝ)⁻¹

private theorem step_width_pos {m : ℕ} (hm : 0 < m) : 0 < stokesStepWidth m := by
  unfold stokesStepWidth
  positivity

/-- The physical grid point with lower-left origin $(-1,-1)$. -/
def stokesStepVertex (m i j : ℕ) : V :=
  planeVector (-1 + (i : ℝ) * stokesStepWidth m) (-1 + (j : ℝ) * stokesStepWidth m)

/-- The signed scatter of exact bilinear cell fluxes into the two velocity
components. Opposite vertical edges have coefficients $\pm h/2$ in the
horizontal component. The horizontal edges give the vertical component. -/
def stokesStepDivergence (m : ℕ) :
    Matrix (StokesStepCell m) (StokesStepVelocityIndex m) ℝ :=
  fun c av =>
    let i := c.val.1.val
    let j := c.val.2.val
    let x := av.2.val.1.val
    let y := av.2.val.2.val
    let sw : ℝ := if i = x ∧ j = y then 1 else 0
    let se : ℝ := if i + 1 = x ∧ j = y then 1 else 0
    let ne : ℝ := if i + 1 = x ∧ j + 1 = y then 1 else 0
    let nw : ℝ := if i = x ∧ j + 1 = y then 1 else 0
    stokesStepWidth m / 2 *
      (if av.1 = 0 then se + ne - sw - nw else nw + ne - sw - se)

/-- Cell data extended by zero across the masked corner and out of the mesh.
This is used only to write the incidence formula at a free vertex. -/
def stokesStepPressureAt {m : ℕ} (p : StokesStepCell m → ℝ) (i j : ℕ) : ℝ :=
  if hi : i < 6 * m then
    if hj : j < 2 * m then
      if h : m ≤ i ∨ m ≤ j then p ⟨(⟨i, hi⟩, ⟨j, hj⟩), h⟩ else 0
    else 0
  else 0

private theorem pressureAt_cell {m : ℕ} (p : StokesStepCell m → ℝ) (c : StokesStepCell m) :
    stokesStepPressureAt p c.val.1.val c.val.2.val = p c := by
  unfold stokesStepPressureAt
  rw [dite_eq_left c.val.1.isLt, dite_eq_left c.val.2.isLt, dite_eq_left c.property]

private theorem sum_pressureAt {m : ℕ} (p : StokesStepCell m → ℝ) (i j : ℕ) :
    ∑ c, (if c.val.1.val = i ∧ c.val.2.val = j then p c else 0) =
      stokesStepPressureAt p i j := by
  classical
  by_cases h : i < 6 * m ∧ j < 2 * m ∧ (m ≤ i ∨ m ≤ j)
  · let c : StokesStepCell m := ⟨(⟨i, h.1⟩, ⟨j, h.2.1⟩), h.2.2⟩
    rw [Finset.sum_eq_single c]
    · simp [c, stokesStepPressureAt, h.1, h.2.1, h.2.2]
    · intro d _ hdc
      apply ite_eq_right
      rintro ⟨hi, hj⟩
      exact hdc (Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext hj)))
    · simp
  · have hz : stokesStepPressureAt p i j = 0 := by
      unfold stokesStepPressureAt
      split_ifs <;> tauto
    rw [hz]
    refine Finset.sum_eq_zero fun c _ => ite_eq_right fun he => h ?_
    exact he.1 ▸ he.2 ▸ ⟨c.val.1.isLt, c.val.2.isLt, c.property⟩

private theorem sum_pressureAt_succ {m : ℕ} (p : StokesStepCell m → ℝ)
    (i j : ℕ) (b c : Bool) :
    (∑ q, (if q.val.1.val + b.toNat = i + 1 ∧ q.val.2.val + c.toNat = j + 1 then p q
      else 0)) = stokesStepPressureAt p (i + (!b).toNat) (j + (!c).toNat) := by
  cases b <;> cases c
  · simpa using sum_pressureAt p (i + 1) (j + 1)
  · simpa using sum_pressureAt p (i + 1) j
  · simpa using sum_pressureAt p i (j + 1)
  · simpa using sum_pressureAt p i j

/-- The assembled transpose stencil at $(i+1,j+1)$. The same equation
includes the exact one-sided outlet rows because the exterior cells are absent. -/
theorem stokesStepDivergence_transpose_row {m : ℕ} (p : StokesStepCell m → ℝ)
    (v : StokesStepFreeNode m) (a : Fin 2) {i j : ℕ}
    (hi : v.val.1.val = i + 1) (hj : v.val.2.val = j + 1) :
    ((stokesStepDivergence m)ᵀ *ᵥ p) (a, v) =
      stokesStepWidth m / 2 *
        (if a = 0 then stokesStepPressureAt p i j + stokesStepPressureAt p i (j + 1) -
          stokesStepPressureAt p (i + 1) (j + 1) - stokesStepPressureAt p (i + 1) j
        else stokesStepPressureAt p (i + 1) j + stokesStepPressureAt p i j -
          stokesStepPressureAt p (i + 1) (j + 1) - stokesStepPressureAt p i (j + 1)) := by
  classical
  have h (b c : Bool) := sum_pressureAt_succ p i j b c
  have h00 := h false false
  have h01 := h false true
  have h10 := h true false
  have h11 := h true true
  simp only [Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true, add_zero]
    at h00 h01 h10 h11
  rw [mulVec, dotProduct]
  simp only [transpose_apply, stokesStepDivergence, hi, hj]
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  split_ifs with ha
  · simp_rw [sub_mul, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h10, h11, h00, h01, add_comm (stokesStepPressureAt p i (j + 1))]
  · simp_rw [sub_mul, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h01, h11, h00, h10]

private theorem step_pressure_diagonal_equations {m : ℕ} (hm : 0 < m)
    {p : StokesStepCell m → ℝ} (hp : (stokesStepDivergence m)ᵀ *ᵥ p = 0)
    {i j : ℕ} (hi : i + 1 ≤ 6 * m) (hj : j + 1 < 2 * m) (hmask : m ≤ i ∨ m ≤ j) :
    stokesStepPressureAt p i j = stokesStepPressureAt p (i + 1) (j + 1) ∧
    stokesStepPressureAt p i (j + 1) = stokesStepPressureAt p (i + 1) j := by
  let v : StokesStepFreeNode m :=
    ⟨(⟨i + 1, by omega⟩, ⟨j + 1, by omega⟩), by simp; omega⟩
  have h0 := stokesStepDivergence_transpose_row p v 0 (i := i) (j := j) rfl rfl
  have h1 := stokesStepDivergence_transpose_row p v 1 (i := i) (j := j) rfl rfl
  rw [hp, Pi.zero_apply, ite_eq_left rfl] at h0
  rw [hp, Pi.zero_apply, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at h1
  have hne : stokesStepWidth m / 2 ≠ 0 := div_ne_zero (step_width_pos hm).ne' two_ne_zero
  have hz0 := (mul_eq_zero.mp h0.symm).resolve_left hne
  have hz1 := (mul_eq_zero.mp h1.symm).resolve_left hne
  exact ⟨by linarith only [hz0, hz1], by linarith only [hz0, hz1]⟩

private theorem step_vertical_pair {m i j : ℕ} (hm : 2 ≤ m) (hj : j < 2 * m)
    (hmask : m ≤ i ∨ m ≤ j) :
    ∃ t, t + 1 < 2 * m ∧ (m ≤ i ∨ m ≤ t) ∧ (j = t ∨ j = t + 1) := by
  by_cases htop : j + 1 < 2 * m
  · exact ⟨j, htop, hmask, Or.inl rfl⟩
  · exact ⟨j - 1, by omega, Or.inr (by omega), Or.inr (by omega)⟩

/-- At each free outlet node the normal row is the half-edge pressure
sum and the tangential row is the half-edge pressure difference. -/
theorem stokesStepDivergence_outlet_rows {m : ℕ} (hm : 0 < m) (p : StokesStepCell m → ℝ)
    (j : ℕ) (hj : j + 1 < 2 * m) :
    let v : StokesStepFreeNode m :=
      ⟨(⟨6 * m, by omega⟩, ⟨j + 1, by omega⟩), by simp; omega⟩
    let i := 6 * m - 1
    ((stokesStepDivergence m)ᵀ *ᵥ p) (0, v) =
      stokesStepWidth m / 2 * (stokesStepPressureAt p i j + stokesStepPressureAt p i (j + 1)) ∧
    ((stokesStepDivergence m)ᵀ *ᵥ p) (1, v) =
      stokesStepWidth m / 2 * (stokesStepPressureAt p i j - stokesStepPressureAt p i (j + 1)) := by
  intro v i
  have hi : v.val.1.val = i + 1 := by dsimp [v, i]; omega
  have horiz := stokesStepDivergence_transpose_row p v 0 hi (j := j) rfl
  have vert := stokesStepDivergence_transpose_row p v 1 hi (j := j) rfl
  have hout (t : ℕ) : stokesStepPressureAt p (i + 1) t = 0 := by
    unfold stokesStepPressureAt
    rw [dite_eq_right (show ¬ i + 1 < 6 * m by dsimp [i]; omega)]
  rw [ite_eq_left rfl, hout, hout, sub_zero, sub_zero] at horiz
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hout, hout, zero_add, sub_zero] at vert
  exact ⟨horiz, vert⟩

/-- The fitted step with the open right outlet has full pressure rank on
every uniform fitted mesh with at least two cells across the inlet height.
In particular the right boundary removes the constant and checkerboard
null modes without a pressure gauge. -/
theorem stokesStepDivergence_transpose_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (stokesStepDivergence m)ᵀ.mulVec := by
  change Function.Injective (stokesStepDivergence m)ᵀ.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro p hp
  change (stokesStepDivergence m)ᵀ *ᵥ p = 0 at hp
  have hcol (k : ℕ) : ∀ i j : ℕ, i + 1 + k = 6 * m → j < 2 * m →
      (m ≤ i ∨ m ≤ j) → stokesStepPressureAt p i j = 0 := by
    induction k with
    | zero =>
      intro i j hi hj hij
      obtain ⟨t, ht, hmask, he⟩ := step_vertical_pair hm hj hij
      have h := step_pressure_diagonal_equations (by omega : 0 < m) hp (by omega : i + 1 ≤ 6 * m)
        ht hmask
      have hout (s : ℕ) : stokesStepPressureAt p (i + 1) s = 0 := by
        unfold stokesStepPressureAt
        rw [dite_eq_right (by omega : ¬ i + 1 < 6 * m)]
      rcases he with he | he
      · rw [he]
        exact h.1.trans (hout (t + 1))
      · rw [he]
        exact h.2.trans (hout t)
    | succ k ih =>
      intro i j hi hj hij
      obtain ⟨t, ht, hmask, he⟩ := step_vertical_pair hm hj hij
      have h := step_pressure_diagonal_equations (by omega : 0 < m) hp (by omega : i + 1 ≤ 6 * m)
        ht hmask
      have hn (s : ℕ) (hts : t ≤ s) (hs : s < 2 * m) :
          stokesStepPressureAt p (i + 1) s = 0 :=
        ih (i + 1) s (by omega) hs (by omega)
      rcases he with he | he
      · rw [he]
        exact h.1.trans (hn (t + 1) (by omega) ht)
      · rw [he]
        exact h.2.trans (hn t le_rfl (by omega))
  funext c
  rw [Pi.zero_apply, ← pressureAt_cell p c]
  exact hcol (6 * m - (c.val.1.val + 1)) c.val.1.val c.val.2.val
    (by have := c.val.1.isLt; omega) c.val.2.isLt c.property

/-- The rank is the number of active pressure cells in the step mask. -/
theorem stokesStepDivergence_rank {m : ℕ} (hm : 2 ≤ m) :
    (stokesStepDivergence m).rank = Fintype.card (StokesStepCell m) := by
  rw [← Matrix.rank_transpose]
  exact Matrix.mulVec_injective_iff_rank_eq_card.mp (stokesStepDivergence_transpose_injective hm)

private def stepCoord (m k : ℕ) : ℝ := -1 + (k : ℝ) * stokesStepWidth m

private theorem stepCoord_strictMono {m : ℕ} (hm : 0 < m) : StrictMono (stepCoord m) := by
  intro i j hij
  have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  exact add_lt_add_right (mul_lt_mul_of_pos_right hij' (step_width_pos hm)) _

private theorem stepCoord_mul {m : ℕ} (hm : 0 < m) (k : ℕ) :
    stepCoord m (k * m) = -1 + (k : ℝ) := by
  unfold stepCoord stokesStepWidth
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Nat.cast_mul, mul_assoc, mul_inv_cancel₀ hmr, mul_one]

private theorem stepCoord_zero (m : ℕ) : stepCoord m 0 = -1 := by simp [stepCoord]

private theorem stepCoord_step {m : ℕ} (hm : 0 < m) : stepCoord m m = 0 := by
  simpa using stepCoord_mul hm 1

private theorem stepCoord_top {m : ℕ} (hm : 0 < m) : stepCoord m (2 * m) = 1 := by
  rw [stepCoord_mul hm 2]
  norm_num

private theorem stepCoord_right {m : ℕ} (hm : 0 < m) : stepCoord m (6 * m) = 5 := by
  rw [stepCoord_mul hm 6]
  norm_num

/-- The open domain of Example 3.1.2 is the union of the upper and
downstream open rectangles. -/
theorem stokesStepDomain_eq_rectangles :
    stepDomain = (EuclideanSpace.rect (-1) 5 0 1 : Set V) ∪
      (EuclideanSpace.rect 0 5 (-1) 1 : Set V) := by
  ext x
  simp only [stepDomain, mem_sdiff, mem_ofPred_eq, mem_union, EuclideanSpace.mem_rect, mem_Ioo]
  constructor
  · rintro ⟨⟨⟨hxl, hxr⟩, hyl, hyr⟩, hcut⟩
    by_cases hy : 0 < x 1
    · exact Or.inl ⟨hxl, hxr, hy, hyr⟩
    · exact Or.inr ⟨lt_of_not_ge (fun hx => hcut ⟨hx, le_of_not_gt hy⟩), hxr, hyl, hyr⟩
  · rintro (⟨hxl, hxr, hyl, hyr⟩ | ⟨hxl, hxr, hyl, hyr⟩)
    · exact ⟨⟨⟨hxl, hxr⟩, by linarith, hyr⟩, fun h => (not_lt_of_ge h.2) hyl⟩
    · exact ⟨⟨⟨by linarith, hxr⟩, hyl, hyr⟩, fun h => (not_lt_of_ge h.1) hxl⟩

/-- The free nodal mask agrees exactly with physical interior nodes and
nodes in the relative interior of the full natural outlet. -/
theorem stokesStepFreeNode_iff {m : ℕ} (hm : 0 < m)
    (v : Fin (6 * m + 1) × Fin (2 * m + 1)) :
    (0 < v.1.val ∧ 0 < v.2.val ∧ v.2.val < 2 * m ∧ (m < v.1.val ∨ m < v.2.val)) ↔
      stokesStepVertex m v.1.val v.2.val ∈
        stepDomain ∪ (example_3_1_2 0).naturalBoundary := by
  have hmono := stepCoord_strictMono hm
  have hvx : v.1.val ≤ 6 * m := Nat.lt_succ_iff.mp v.1.isLt
  have hright : stepCoord m v.1.val = 5 ↔ v.1.val = 6 * m := by
    rw [← stepCoord_right hm, hmono.injective.eq_iff]
  simp only [stokesStepDomain_eq_rectangles, mem_union, EuclideanSpace.mem_rect,
    example_3_1_2, mem_ofPred_eq, mem_Ioo, stokesStepVertex, planeVector_zero_coord,
    planeVector_one_coord]
  change _ ↔
    ((-1 < stepCoord m v.1.val ∧ stepCoord m v.1.val < 5 ∧
      0 < stepCoord m v.2.val ∧ stepCoord m v.2.val < 1) ∨
     (0 < stepCoord m v.1.val ∧ stepCoord m v.1.val < 5 ∧
      -1 < stepCoord m v.2.val ∧ stepCoord m v.2.val < 1)) ∨
      (stepCoord m v.1.val = 5 ∧ -1 < stepCoord m v.2.val ∧ stepCoord m v.2.val < 1)
  rw [hright, ← stepCoord_zero m, ← stepCoord_step hm, ← stepCoord_right hm, ← stepCoord_top hm]
  simp only [hmono.lt_iff_lt]
  omega

/-- A cell of the masked fitted grid is a physical square, with the
indicated lower-left coordinate and edge length. -/
def stokesStepRectangle {m : ℕ} (hm : 0 < m) (c : StokesStepCell m) : PoissonRectangle where
  center := planeVector (stepCoord m c.val.1.val + stokesStepWidth m / 2)
    (stepCoord m c.val.2.val + stokesStepWidth m / 2)
  width := stokesStepWidth m
  height := stokesStepWidth m
  width_pos := step_width_pos hm
  height_pos := step_width_pos hm

private theorem stepLower0 {m : ℕ} (hm : 0 < m) (c : StokesStepCell m) :
    (stokesStepRectangle hm c).coordLower 0 = stepCoord m c.val.1.val := by
  simp [PoissonRectangle.coordLower, stokesStepRectangle]

private theorem stepLower1 {m : ℕ} (hm : 0 < m) (c : StokesStepCell m) :
    (stokesStepRectangle hm c).coordLower 1 = stepCoord m c.val.2.val := by
  simp [PoissonRectangle.coordLower, stokesStepRectangle]

private theorem stepUpper0 {m : ℕ} (hm : 0 < m) (c : StokesStepCell m) :
    (stokesStepRectangle hm c).coordUpper 0 = stepCoord m (c.val.1.val + 1) := by
  simp [PoissonRectangle.coordUpper, stokesStepRectangle, stepCoord, Nat.cast_add]
  ring

private theorem stepUpper1 {m : ℕ} (hm : 0 < m) (c : StokesStepCell m) :
    (stokesStepRectangle hm c).coordUpper 1 = stepCoord m (c.val.2.val + 1) := by
  simp [PoissonRectangle.coordUpper, stokesStepRectangle, stepCoord, Nat.cast_add]
  ring

private theorem step_cell_subset {m : ℕ} (hm : 0 < m) (c : StokesStepCell m) :
    ((stokesStepRectangle hm c).cell : Set V) ⊆ stepDomain := by
  intro x hx
  have hmono := (stepCoord_strictMono hm).monotone
  have hx0 := ((stokesStepRectangle hm c).mem_cell_iff_coords x).mp hx 0
  have hx1 := ((stokesStepRectangle hm c).mem_cell_iff_coords x).mp hx 1
  rw [stepLower0, stepUpper0] at hx0
  rw [stepLower1, stepUpper1] at hx1
  have h0l := (hmono (Nat.zero_le c.val.1.val)).trans_lt hx0.1
  have h1l := (hmono (Nat.zero_le c.val.2.val)).trans_lt hx1.1
  have h0r := hx0.2.trans_le (hmono (Nat.succ_le_of_lt c.val.1.isLt))
  have h1r := hx1.2.trans_le (hmono (Nat.succ_le_of_lt c.val.2.isLt))
  rw [stepCoord_zero] at h0l h1l
  rw [stepCoord_right hm] at h0r
  rw [stepCoord_top hm] at h1r
  refine ⟨⟨⟨h0l, h0r⟩, h1l, h1r⟩, ?_⟩
  rintro ⟨h0, h1⟩
  rcases c.property with hc | hc
  · have h := (hmono hc).trans_lt hx0.1
    rw [stepCoord_step hm] at h
    exact (not_lt_of_ge h0) h
  · have h := (hmono hc).trans_lt hx1.1
    rw [stepCoord_step hm] at h
    exact (not_lt_of_ge h1) h

private theorem step_cells_disjoint {m : ℕ} (hm : 0 < m) :
    Pairwise (Disjoint on fun c : StokesStepCell m =>
      ((stokesStepRectangle hm c).cell : Set V)) := by
  intro c d hcd
  rw [Function.onFun, Set.disjoint_left]
  intro x hc hd
  have hmono := (stepCoord_strictMono hm).monotone
  have hx0 := ((stokesStepRectangle hm c).mem_cell_iff_coords x).mp hc 0
  have hx1 := ((stokesStepRectangle hm c).mem_cell_iff_coords x).mp hc 1
  have hy0 := ((stokesStepRectangle hm d).mem_cell_iff_coords x).mp hd 0
  have hy1 := ((stokesStepRectangle hm d).mem_cell_iff_coords x).mp hd 1
  rw [stepLower0, stepUpper0] at hx0 hy0
  rw [stepLower1, stepUpper1] at hx1 hy1
  apply hcd
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    rcases lt_trichotomy c.val.1.val d.val.1.val with hl | he | hr
    · exact False.elim ((not_lt_of_ge (hmono (Nat.succ_le_of_lt hl)))
        (hy0.1.trans hx0.2))
    · exact he
    · exact False.elim ((not_lt_of_ge (hmono (Nat.succ_le_of_lt hr)))
        (hx0.1.trans hy0.2))
  · apply Fin.ext
    rcases lt_trichotomy c.val.2.val d.val.2.val with hl | he | hr
    · exact False.elim ((not_lt_of_ge (hmono (Nat.succ_le_of_lt hl)))
        (hy1.1.trans hx1.2))
    · exact he
    · exact False.elim ((not_lt_of_ge (hmono (Nat.succ_le_of_lt hr)))
        (hx1.1.trans hy1.2))

private theorem stepCoord_exists_cell {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : -1 < a) :
    ∃ k : ℕ, stepCoord m k ≤ a ∧ a < stepCoord m (k + 1) := by
  let h := stokesStepWidth m
  have hp : 0 < h := step_width_pos hm
  let t := (a + 1) / h
  have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
  refine ⟨⌊t⌋₊, ?_, ?_⟩
  · have hlo := (le_div_iff₀ hp).mp (Nat.floor_le ht)
    change -1 + (⌊t⌋₊ : ℝ) * h ≤ a
    linarith
  · have hhi := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one t)
    change a < -1 + ((⌊t⌋₊ + 1 : ℕ) : ℝ) * h
    push_cast
    linarith

private theorem step_closed_cells_cover {m : ℕ} (hm : 0 < m) {x : V}
    (hx : x ∈ stepDomain) :
    ∃ c : StokesStepCell m, x ∈ closure ((stokesStepRectangle hm c).cell : Set V) := by
  rcases hx with ⟨⟨⟨hxl, hxr⟩, hyl, hyr⟩, hcut⟩
  obtain ⟨i, hi, hi'⟩ := stepCoord_exists_cell hm hxl
  obtain ⟨j, hj, hj'⟩ := stepCoord_exists_cell hm hyl
  have hmono := (stepCoord_strictMono hm).monotone
  have hib : i < 6 * m := by
    by_contra! hbad
    have h := (hmono hbad).trans hi
    rw [stepCoord_right hm] at h
    exact (not_lt_of_ge h) hxr
  have hjb : j < 2 * m := by
    by_contra! hbad
    have h := (hmono hbad).trans hj
    rw [stepCoord_top hm] at h
    exact (not_lt_of_ge h) hyr
  have hmask : m ≤ i ∨ m ≤ j := by
    by_contra! hz
    have h0 := hi'.trans_le (hmono (Nat.succ_le_of_lt hz.1))
    have h1 := hj'.trans_le (hmono (Nat.succ_le_of_lt hz.2))
    rw [stepCoord_step hm] at h0 h1
    exact hcut ⟨h0.le, h1.le⟩
  let c : StokesStepCell m := ⟨(⟨i, hib⟩, ⟨j, hjb⟩), hmask⟩
  refine ⟨c, ((stokesStepRectangle hm c).mem_closure_cell_iff_coords x).mpr ?_⟩
  intro a
  fin_cases a
  · change x 0 ∈ Icc ((stokesStepRectangle hm c).coordLower 0)
      ((stokesStepRectangle hm c).coordUpper 0)
    rw [stepLower0, stepUpper0]
    exact ⟨hi, hi'.le⟩
  · change x 1 ∈ Icc ((stokesStepRectangle hm c).coordLower 1)
      ((stokesStepRectangle hm c).coordUpper 1)
    rw [stepLower1, stepUpper1]
    exact ⟨hj, hj'.le⟩

/-- The square cell mask is an almost-everywhere partition of the actual
step domain. The only omitted points are mesh interfaces. -/
def stokesStepPartition {m : ℕ} (hm : 0 < m) :
    PoissonRectanglePartition (⟨stepDomain, isOpen_stepDomain⟩ : Opens V) (StokesStepCell m) where
  cells := stokesStepRectangle hm
  cell_le := step_cell_subset hm
  pairwise_disjoint := step_cells_disjoint hm
  ae_union := by
    have heq : (⋃ c, closure ((stokesStepRectangle hm c).cell : Set V)) =ᵐ[volume]
        (⋃ c, ((stokesStepRectangle hm c).cell : Set V)) :=
      Filter.EventuallyEqSet.iUnion fun c =>
        closure_ae_eq_of_null_frontier (stokesStepRectangle hm c).volume_frontier_cell
    filter_upwards [heq] with x hx
    apply propext
    constructor
    · intro h
      obtain ⟨c, hc⟩ := mem_iUnion.mp h
      exact step_cell_subset hm c hc
    · intro h
      obtain ⟨c, hc⟩ := step_closed_cells_cover hm h
      exact hx.mp (mem_iUnion.mpr ⟨c, hc⟩)

private theorem step_vertex_injective {m : ℕ} (hm : 0 < m)
    {i j k l : ℕ} :
    stokesStepVertex m i j = stokesStepVertex m k l ↔ i = k ∧ j = l := by
  have hg := (stepCoord_strictMono hm).injective
  constructor
  · intro h
    constructor
    · apply hg
      simpa only [stokesStepVertex, planeVector_zero_coord, stepCoord] using
        congrArg (fun x : V => x 0) h
    · apply hg
      simpa only [stokesStepVertex, planeVector_one_coord, stepCoord] using
        congrArg (fun x : V => x 1) h
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The four physical vertices agree with the grid coordinates used by
the pressure and stiffness scatter. -/
theorem stokesStepRectangle_vertex {m : ℕ} (hm : 0 < m) (c : StokesStepCell m) (k : Fin 4) :
    let i := c.val.1.val
    let j := c.val.2.val
    (stokesStepRectangle hm c).vertex k =
      (![stokesStepVertex m i j, stokesStepVertex m (i + 1) j,
        stokesStepVertex m (i + 1) (j + 1), stokesStepVertex m i (j + 1)] : Fin 4 → V) k := by
  intro i j
  apply PiLp.ext
  intro a
  fin_cases k <;> fin_cases a <;>
    norm_num [PoissonRectangle.vertex_coordinate, stokesStepRectangle,
      stokesStepVertex, stepCoord, quadrilateralVertexIndex, q1Axis, i, j, Nat.cast_add] <;> ring

private theorem rectangle_interpolate_contDiff (T : PoissonRectangle) (g : V → ℝ) :
    ContDiff ℝ 1 (T.interpolate g) := by
  obtain ⟨a, b, c, d, he⟩ := Chapter06.poissonRectangle_interpolate_eq_rectangularQ1 T g
  rw [he]
  unfold Chapter06.rectangularQ1
  fun_prop

private theorem rectangle_interpolate_side_flux (T : PoissonRectangle) (g : V → ℝ) (e : Fin 4) :
    let P := T.vertex (PoissonRectangle.edgeStart e)
    let Q := T.vertex (PoissonRectangle.edgeEnd e)
    (∫ x, T.interpolate g x ∂edgeMeasure P Q) =
      poissonRectangleSideLength T e * ((g P + g Q) / 2) := by
  intro P Q
  rw [integral_edgeMeasure (rectangle_interpolate_contDiff T g).continuous.continuousOn]
  have hlen : ‖Q - P‖ = poissonRectangleSideLength T e := by
    change ‖T.vertex (PoissonRectangle.edgeEnd e) - T.vertex (PoissonRectangle.edgeStart e)‖ =
      poissonRectangleSideLength T e
    rw [poissonRectangle_side_chord_eq_tangent, norm_smul, Real.norm_eq_abs,
      abs_of_pos (poissonRectangleSideLength_pos T e)]
    simp [EuclideanSpace.single]
  rw [hlen]
  congr 1
  have he (t : ℝ) : T.interpolate g (AffineMap.lineMap P Q t) =
      g P + t * (g Q - g P) := by
    change T.interpolate g (AffineMap.lineMap (T.vertex _) (T.vertex _) t) = _
    rw [T.interpolate_lineMap g e t]
    ring
  rw [intervalIntegral.integral_congr (fun t _ => he t)]
  have h₀ : IntervalIntegrable (fun _ : ℝ => g P) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have h₁ : IntervalIntegrable (fun t => t * (g Q - g P)) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h₀ h₁, intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const, integral_id]
  norm_num
  ring

/-- The physical scalar $Q_1$ hat of a grid point on this cell. Cell
interpolation gives zero on any cell without that vertex. -/
def stokesStepLocalHat {m : ℕ} (hm : 0 < m) (c : StokesStepCell m)
    (v : Fin (6 * m + 1) × Fin (2 * m + 1)) : V → ℝ := by
  classical
  exact (stokesStepRectangle hm c).interpolate
    (fun x => if x = stokesStepVertex m v.1.val v.2.val then 1 else 0)

/-- The matrix entry is exactly the physical cell integral of the tested
velocity divergence against the unit cell pressure. -/
theorem stokesStepDivergence_eq_integral {m : ℕ} (hm : 0 < m) (c : StokesStepCell m)
    (a : StokesStepVelocityIndex m) :
    stokesStepDivergence m c a =
      ∫ x in ((stokesStepRectangle hm c).cell : Set V),
        fderiv ℝ (stokesStepLocalHat hm c a.2.val) x (EuclideanSpace.single a.1 1) := by
  classical
  let T := stokesStepRectangle hm c
  let g : V → ℝ := fun x =>
    if x = stokesStepVertex m a.2.val.1.val a.2.val.2.val then 1 else 0
  change _ = ∫ x in (T.cell : Set V), fderiv ℝ (T.interpolate g) x (EuclideanSpace.single a.1 1)
  rw [poissonRectangle_integral_partial_eq_side_flux T a.1 (rectangle_interpolate_contDiff T g)]
  simp only [rectangle_interpolate_side_flux]
  have hlen (e : Fin 4) : poissonRectangleSideLength T e = stokesStepWidth m := by
    fin_cases e <;> rfl
  rcases a with ⟨a, v⟩
  fin_cases a <;>
    norm_num [T, g, hlen, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
      stokesStepRectangle_vertex, step_vertex_injective hm, stokesStepDivergence,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

private theorem step_coord_touch {m i j : ℕ} (hm : 0 < m) (hne : i ≠ j) {a : ℝ}
    (hi : a ∈ Icc (stepCoord m i) (stepCoord m (i + 1)))
    (hj : a ∈ Icc (stepCoord m j) (stepCoord m (j + 1))) :
    (i + 1 = j ∧ a = stepCoord m j) ∨ (j + 1 = i ∧ a = stepCoord m i) := by
  have hmono := stepCoord_strictMono hm
  rcases lt_or_gt_of_ne hne with h | h
  · have h₁ := hmono.monotone (Nat.succ_le_of_lt h)
    have h₂ := hj.1.trans hi.2
    exact Or.inl ⟨hmono.injective (le_antisymm h₁ h₂), le_antisymm (hi.2.trans h₁) hj.1⟩
  · have h₁ := hmono.monotone (Nat.succ_le_of_lt h)
    have h₂ := hi.1.trans hj.2
    exact Or.inr ⟨hmono.injective (le_antisymm h₁ h₂), le_antisymm (hj.2.trans h₁) hi.1⟩

private theorem step_mem_axis_segment {x p q : V} (i : Fin 2) (horder : p i < q i)
    (hx : x i ∈ Icc (p i) (q i)) (hother : ∀ j, j ≠ i → x j = p j ∧ p j = q j) :
    x ∈ segment ℝ p q := by
  let t := (x i - p i) / (q i - p i)
  have hpos : 0 < q i - p i := sub_pos.mpr horder
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hpos.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith [hx.2])
  rw [segment_eq_image_lineMap]
  refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
  apply PiLp.ext
  intro j
  rw [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
  change (1 - t) * p j + t * q j = x j
  by_cases hj : j = i
  · subst j
    dsimp only [t]
    field_simp [hpos.ne']
    ring
  · obtain ⟨h₁, h₂⟩ := hother j hj
    rw [h₁, ← h₂]
    ring

private theorem step_hsegment {m i j : ℕ} {x : V} (hm : 0 < m)
    (hx : x 0 ∈ Icc (stepCoord m i) (stepCoord m (i + 1))) (hy : x 1 = stepCoord m j) :
    x ∈ segment ℝ (stokesStepVertex m i j) (stokesStepVertex m (i + 1) j) := by
  apply step_mem_axis_segment 0
  · simpa only [stokesStepVertex, planeVector_zero_coord, stepCoord] using
      stepCoord_strictMono hm (Nat.lt_succ_self i)
  · simpa only [stokesStepVertex, planeVector_zero_coord, stepCoord] using hx
  · intro k hk
    fin_cases k
    · exact (hk rfl).elim
    · change x 1 = (stokesStepVertex m i j) 1 ∧
        (stokesStepVertex m i j) 1 = (stokesStepVertex m (i + 1) j) 1
      simpa [stepCoord, stokesStepVertex] using hy

private theorem step_vsegment {m i j : ℕ} {x : V} (hm : 0 < m)
    (hx : x 0 = stepCoord m i) (hy : x 1 ∈ Icc (stepCoord m j) (stepCoord m (j + 1))) :
    x ∈ segment ℝ (stokesStepVertex m i j) (stokesStepVertex m i (j + 1)) := by
  apply step_mem_axis_segment 1
  · simpa only [stokesStepVertex, planeVector_one_coord, stepCoord] using
      stepCoord_strictMono hm (Nat.lt_succ_self j)
  · simpa only [stokesStepVertex, planeVector_one_coord, stepCoord] using hy
  · intro k hk
    fin_cases k
    · change x 0 = (stokesStepVertex m i j) 0 ∧
        (stokesStepVertex m i j) 0 = (stokesStepVertex m i (j + 1)) 0
      simpa [stepCoord, stokesStepVertex] using hx
    · exact (hk rfl).elim

private theorem step_point_eq_vertex {m i j : ℕ} {x : V}
    (hx : x 0 = stepCoord m i) (hy : x 1 = stepCoord m j) :
    x = stokesStepVertex m i j := by
  apply PiLp.ext
  intro k
  fin_cases k
  · change x 0 = (stokesStepVertex m i j) 0
    simpa only [stokesStepVertex, planeVector_zero_coord, stepCoord] using hx
  · change x 1 = (stokesStepVertex m i j) 1
    simpa only [stokesStepVertex, planeVector_one_coord, stepCoord] using hy

set_option maxHeartbeats 1400000 in
-- Check the four side contacts and the four corner contacts with exact grid coordinates.
/-- The step mask is a conforming face-to-face partition. Its diagonal
refinement produces the conforming physical bilinear mesh. -/
theorem stokesStepPartition_faceToFace {m : ℕ} (hm : 0 < m) :
    (stokesStepPartition hm).FaceToFace := by
  intro c d hcd x hc hd
  change x ∈ closure ((stokesStepRectangle hm c).cell : Set V) at hc
  change x ∈ closure ((stokesStepRectangle hm d).cell : Set V) at hd
  have hcx := ((stokesStepRectangle hm c).mem_closure_cell_iff_coords x).mp hc 0
  have hcy := ((stokesStepRectangle hm c).mem_closure_cell_iff_coords x).mp hc 1
  have hdx := ((stokesStepRectangle hm d).mem_closure_cell_iff_coords x).mp hd 0
  have hdy := ((stokesStepRectangle hm d).mem_closure_cell_iff_coords x).mp hd 1
  rw [stepLower0, stepUpper0] at hcx hdx
  rw [stepLower1, stepUpper1] at hcy hdy
  let i := c.val.1.val
  let j := c.val.2.val
  let k := d.val.1.val
  let l := d.val.2.val
  change x 0 ∈ Icc (stepCoord m i) (stepCoord m (i + 1)) at hcx
  change x 1 ∈ Icc (stepCoord m j) (stepCoord m (j + 1)) at hcy
  change x 0 ∈ Icc (stepCoord m k) (stepCoord m (k + 1)) at hdx
  change x 1 ∈ Icc (stepCoord m l) (stepCoord m (l + 1)) at hdy
  have hcvertex (e : Fin 4) : (stokesStepRectangle hm c).vertex e =
      (![stokesStepVertex m i j, stokesStepVertex m (i + 1) j,
        stokesStepVertex m (i + 1) (j + 1), stokesStepVertex m i (j + 1)] : Fin 4 → V) e :=
    stokesStepRectangle_vertex hm c e
  have hdvertex (e : Fin 4) : (stokesStepRectangle hm d).vertex e =
      (![stokesStepVertex m k l, stokesStepVertex m (k + 1) l,
        stokesStepVertex m (k + 1) (l + 1), stokesStepVertex m k (l + 1)] : Fin 4 → V) e :=
    stokesStepRectangle_vertex hm d e
  change (∃ a b, x = (stokesStepRectangle hm c).vertex a ∧
    x = (stokesStepRectangle hm d).vertex b) ∨
    (∃ e f, (stokesStepRectangle hm c).vertex (PoissonRectangle.edgeStart e) =
      (stokesStepRectangle hm d).vertex (PoissonRectangle.edgeStart f) ∧
    (stokesStepRectangle hm c).vertex (PoissonRectangle.edgeEnd e) =
      (stokesStepRectangle hm d).vertex (PoissonRectangle.edgeEnd f) ∧
    x ∈ (stokesStepRectangle hm c).edge e)
  by_cases hx : i = k
  · have hy : j ≠ l := fun h => hcd (Subtype.ext (Prod.ext (Fin.ext hx) (Fin.ext h)))
    rcases step_coord_touch hm hy hcy hdy with ⟨hjl, hxy⟩ | ⟨hlj, hxy⟩
    · refine Or.inr ⟨2, 0, ?_, ?_, ?_⟩
      all_goals norm_num [PoissonRectangle.edge, hcvertex, hdvertex,
        PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd, hx, hjl]
      exact step_hsegment hm hdx hxy
    · refine Or.inr ⟨0, 2, ?_, ?_, ?_⟩
      all_goals norm_num [PoissonRectangle.edge, hcvertex, hdvertex,
        PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd, hx, hlj]
      exact step_hsegment hm hdx hxy
  · by_cases hy : j = l
    · rcases step_coord_touch hm hx hcx hdx with ⟨hik, hxx⟩ | ⟨hki, hxx⟩
      · refine Or.inr ⟨1, 3, ?_, ?_, ?_⟩
        all_goals norm_num [PoissonRectangle.edge, hcvertex, hdvertex,
          PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd, hy, hik]
        exact step_vsegment hm hxx hdy
      · refine Or.inr ⟨3, 1, ?_, ?_, ?_⟩
        all_goals norm_num [PoissonRectangle.edge, hcvertex, hdvertex,
          PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd, hy, hki]
        exact step_vsegment hm hxx hdy
    · rcases step_coord_touch hm hx hcx hdx with ⟨hik, hxx⟩ | ⟨hki, hxx⟩ <;>
        rcases step_coord_touch hm hy hcy hdy with ⟨hjl, hxy⟩ | ⟨hlj, hxy⟩
      · exact Or.inl ⟨2, 0, by simpa [hcvertex, hik, hjl] using step_point_eq_vertex hxx hxy,
          by simpa [hdvertex] using step_point_eq_vertex hxx hxy⟩
      · exact Or.inl ⟨1, 3, by simpa [hcvertex, hik] using step_point_eq_vertex hxx hxy,
          by simpa [hdvertex, hlj] using step_point_eq_vertex hxx hxy⟩
      · exact Or.inl ⟨3, 1, by simpa [hcvertex, hjl] using step_point_eq_vertex hxx hxy,
          by simpa [hdvertex, hki] using step_point_eq_vertex hxx hxy⟩
      · exact Or.inl ⟨0, 2, by simpa [hcvertex] using step_point_eq_vertex hxx hxy,
          by simpa [hdvertex, hki, hlj] using step_point_eq_vertex hxx hxy⟩

/-- The actual fitted conforming Q₁ mesh of the uncovered step domain. -/
def stokesStepQ1Mesh {m : ℕ} (hm : 0 < m) :
    PoissonRectangleQ1Mesh (⟨stepDomain, isOpen_stepDomain⟩ : Opens V) (StokesStepCell m) :=
  (stokesStepPartition hm).diagonalMesh (stokesStepPartition_faceToFace hm)

private def stepVelocityData {m : ℕ} (a : StokesStepVelocityIndex m) (b : Fin 2) (x : V) : ℝ := by
  classical
  exact if b = a.1 ∧ x = stokesStepVertex m a.2.val.1.val a.2.val.2.val then 1 else 0

/-- The physical $Q_1$ velocity basis function at a free step node
in one of the two velocity components. -/
def stokesStepVelocityHat {m : ℕ} (hm : 0 < m) (a : StokesStepVelocityIndex m) :
    StokesVelocity (⟨stepDomain, isOpen_stepDomain⟩ : Opens V) :=
  WithLp.toLp 2 fun b => (stokesStepQ1Mesh hm).q1Interp (stepVelocityData a b)

/-- The masked scatter equals the conforming finite element divergence
pairing on the actual L-shaped domain. -/
theorem stokesStepDivergence_eq_pressureForm {m : ℕ} (hm : 0 < m) (c : StokesStepCell m)
    (a : StokesStepVelocityIndex m) :
    stokesStepDivergence m c a =
      stokesPressureForm (⟨stepDomain, isOpen_stepDomain⟩ : Opens V)
        (stokesRectanglePressureBasis (stokesStepQ1Mesh hm) c) (stokesStepVelocityHat hm a) := by
  classical
  let M := stokesStepQ1Mesh hm
  let g := stepVelocityData a
  let T := stokesStepRectangle hm c
  change _ = stokesPressureForm _ (stokesRectanglePressureBasis M c)
    (WithLp.toLp 2 fun b => M.q1Interp (g b))
  rw [stokesRectanglePressureBasis_pressureForm_eq_cellIntegral]
  rw [stokesRectangle_integral_divergence_of_cellRepresentative M c _ (fun b => T.interpolate (g b))
    (fun b => rectangle_interpolate_contDiff T (g b))
    (fun b => M.fn_q1Interp_on_cell (g b) c)]
  rw [Finset.sum_eq_single a.1]
  · have hg : g a.1 = (fun x => if x = stokesStepVertex m a.2.val.1.val a.2.val.2.val
        then 1 else 0) := by
      funext x
      simp [g, stepVelocityData]
    rw [stokesStepDivergence_eq_integral hm, hg]
    rfl
  · intro b _ hb
    have hzero : T.interpolate (g b) = 0 := by
      have hg : g b = 0 := by
        funext x
        simp [g, stepVelocityData, hb]
      rw [hg]
      funext x
      change T.tensorInterpolate q1Axis (0 : V → ℝ) x = 0
      simpa using T.tensorInterpolate_smul q1Axis 0 (0 : V → ℝ) x
    simp [hzero]
  · simp

/-- The pressure mass matrix uses the actual square cell area, with no
gauge imposed at the natural outlet. -/
def stokesStepPressureMass (m : ℕ) : Matrix (StokesStepCell m) (StokesStepCell m) ℝ :=
  (stokesStepWidth m ^ 2) • 1

/-- The mass quadratic equals the physical norm of a piecewise constant
pressure on the fitted step. -/
theorem stokesStepPressureMass_physical {m : ℕ} (hm : 0 < m) (p : StokesStepCell m → ℝ) :
    p ⬝ᵥ (stokesStepPressureMass m *ᵥ p) =
      ‖stokesRectanglePZeroExpansion (stokesStepQ1Mesh hm) p‖ ^ 2 := by
  rw [stokesRectanglePZeroExpansion_norm_sq]
  simp only [stokesStepPressureMass, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  change p c * (stokesStepWidth m ^ 2 * p c) =
    (stokesStepWidth m * stokesStepWidth m) * p c ^ 2
  ring

private def stepWall (x : V) : Prop :=
  (x 0 = -1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∨
  (x 1 = 1 ∧ -1 ≤ x 0 ∧ x 0 ≤ 5) ∨
  (x 1 = -1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 5) ∨
  (x 0 = 0 ∧ -1 ≤ x 1 ∧ x 1 ≤ 0) ∨
  (x 1 = 0 ∧ -1 ≤ x 0 ∧ x 0 ≤ 0)

private theorem stepWall_of_essential {x : V}
    (hx : x ∈ (example_3_1_2 0).essentialBoundary) : stepWall x := by
  have hc := frontier_subset_closure hx.1
  let U : Set V := {x | (-1 ≤ x 0 ∧ x 0 ≤ 5) ∧ (-1 ≤ x 1 ∧ x 1 ≤ 1) ∧
    (0 ≤ x 0 ∨ 0 ≤ x 1)}
  have hU : IsClosed U := by
    change IsClosed
      (((fun x : V => x 0) ⁻¹' Icc (-1 : ℝ) 5) ∩
        (((fun x : V => x 1) ⁻¹' Icc (-1 : ℝ) 1) ∩
          (((fun x : V => x 0) ⁻¹' Ici (0 : ℝ)) ∪ ((fun x : V => x 1) ⁻¹' Ici (0 : ℝ)))))
    exact (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
      ((isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous).inter
        ((isClosed_Ici.preimage (EuclideanSpace.proj 0).continuous).union
          (isClosed_Ici.preimage (EuclideanSpace.proj 1).continuous)))
  have hsubset : stepDomain ⊆ U := by
    intro y hy
    rw [stokesStepDomain_eq_rectangles, mem_union, EuclideanSpace.mem_rect,
      EuclideanSpace.mem_rect] at hy
    rcases hy with h | h <;>
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    · exact ⟨⟨h₁.le, h₂.le⟩, ⟨by linarith, h₄.le⟩, Or.inr h₃.le⟩
    · exact ⟨⟨by linarith, h₂.le⟩, ⟨h₃.le, h₄.le⟩, Or.inl h₁.le⟩
  obtain ⟨⟨hxl, hxr⟩, ⟨hyl, hyr⟩, hcut⟩ := closure_minimal hsubset hU hc
  have hnotD : x ∉ stepDomain := (isOpen_stepDomain.frontier_eq ▸ hx.1).2
  have hnotO : ¬ (x 0 = 5 ∧ -1 < x 1 ∧ x 1 < 1) := hx.2
  by_cases ht : x 1 = 1
  · exact Or.inr (Or.inl ⟨ht, hxl, hxr⟩)
  by_cases hb : x 1 = -1
  · exact Or.inr (Or.inr (Or.inl ⟨hb, hcut.resolve_right (by linarith), hxr⟩))
  by_cases hl : x 0 = -1
  · exact Or.inl ⟨hl, hcut.resolve_left (by linarith), hyr⟩
  have hr : x 0 < 5 := lt_of_le_of_ne hxr fun h => hnotO
    ⟨h, lt_of_le_of_ne hyl (Ne.symm hb), lt_of_le_of_ne hyr ht⟩
  have hnotpositive : ¬ (0 < x 0 ∨ 0 < x 1) := by
    intro h
    refine hnotD ⟨⟨⟨lt_of_le_of_ne hxl (Ne.symm hl), hr⟩,
      lt_of_le_of_ne hyl (Ne.symm hb), lt_of_le_of_ne hyr ht⟩, ?_⟩
    rintro ⟨h₀, h₁⟩
    exact h.elim (not_lt_of_ge h₀) (not_lt_of_ge h₁)
  push Not at hnotpositive
  rcases hcut with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨le_antisymm hnotpositive.1 h, hyl, hnotpositive.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨le_antisymm hnotpositive.2 h, hxl, hnotpositive.1⟩)))

private theorem stepVelocityData_zero_vertex {m i j : ℕ} (hm : 0 < m)
    (a : StokesStepVelocityIndex m) (b : Fin 2)
    (h : ¬ (0 < i ∧ 0 < j ∧ j < 2 * m ∧ (m < i ∨ m < j))) :
    stepVelocityData a b (stokesStepVertex m i j) = 0 := by
  classical
  unfold stepVelocityData
  apply ite_eq_right
  rintro ⟨_, he⟩
  have he' := (step_vertex_injective hm).mp he
  rw [he'.1, he'.2] at h
  exact h a.2.property

private theorem stepCoord_exists_closed_cell {m l u : ℕ} (hm : 0 < m) (hlu : l < u)
    {a : ℝ} (ha : a ∈ Icc (stepCoord m l) (stepCoord m u)) :
    ∃ k : ℕ, l ≤ k ∧ k < u ∧ a ∈ Icc (stepCoord m k) (stepCoord m (k + 1)) := by
  have hmono := stepCoord_strictMono hm
  by_cases hu : a = stepCoord m u
  · have hlast : u - 1 + 1 = u := by omega
    refine ⟨u - 1, by omega, by omega, ?_⟩
    rw [hu, hlast]
    exact ⟨hmono.monotone (by omega), le_rfl⟩
  · by_cases hl : a = stepCoord m l
    · refine ⟨l, le_rfl, hlu, ?_⟩
      rw [hl]
      exact ⟨le_rfl, hmono.monotone (Nat.le_succ l)⟩
    · have hminus : -1 < a := by
        rw [← stepCoord_zero m]
        exact (hmono.monotone (Nat.zero_le l)).trans_lt (lt_of_le_of_ne ha.1 (Ne.symm hl))
      obtain ⟨k, hk, hk'⟩ := stepCoord_exists_cell hm hminus
      have hlk : l ≤ k := by
        by_contra! h
        exact (not_lt_of_ge ha.1) (hk'.trans_le (hmono.monotone (Nat.succ_le_of_lt h)))
      have hku : k < u := (hmono.lt_iff_lt).mp (hk.trans_lt (lt_of_le_of_ne ha.2 hu))
      exact ⟨k, hlk, hku, hk, hk'.le⟩

private theorem step_glued_zero_of_edge {m : ℕ} (hm : 0 < m)
    (g : V → ℝ) (c : StokesStepCell m) (e : Fin 4) {x : V}
    (hx : x ∈ (stokesStepRectangle hm c).edge e)
    (hstart : g ((stokesStepRectangle hm c).vertex (PoissonRectangle.edgeStart e)) = 0)
    (hend : g ((stokesStepRectangle hm c).vertex (PoissonRectangle.edgeEnd e)) = 0) :
    (stokesStepQ1Mesh hm).glued g x = 0 := by
  let T := stokesStepRectangle hm c
  have hclosed : x ∈ closure (T.cell : Set V) := T.edge_subset_closure_cell e hx
  rw [(stokesStepQ1Mesh hm).glued_on_cell g c hclosed]
  change T.interpolate g x = 0
  change x ∈ segment ℝ (T.vertex (PoissonRectangle.edgeStart e))
    (T.vertex (PoissonRectangle.edgeEnd e)) at hx
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  rw [T.interpolate_lineMap g e t, hstart, hend]
  ring

set_option maxHeartbeats 1600000 in
-- Each of the five essential wall segments is covered by the corresponding fitted cell sides.
private theorem step_glued_zero_on_wall {m : ℕ} (hm : 0 < m)
    (a : StokesStepVelocityIndex m) (b : Fin 2) {x : V} (hx : stepWall x) :
    (stokesStepQ1Mesh hm).glued (stepVelocityData a b) x = 0 := by
  rcases hx with ⟨hfix, hlo, hup⟩ | ⟨hfix, hlo, hup⟩ | ⟨hfix, hlo, hup⟩ |
      ⟨hfix, hlo, hup⟩ | ⟨hfix, hlo, hup⟩
  · have hy : x 1 ∈ Icc (stepCoord m m) (stepCoord m (2 * m)) := by
      simpa only [stepCoord_step hm, stepCoord_top hm, mem_Icc] using And.intro hlo hup
    obtain ⟨j, hj, hj', hy'⟩ := stepCoord_exists_closed_cell hm (by omega) hy
    let c : StokesStepCell m := ⟨(⟨0, by omega⟩, ⟨j, hj'⟩), Or.inr hj⟩
    apply step_glued_zero_of_edge hm _ c 3
    · simpa [c, PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
        stokesStepRectangle_vertex] using step_vsegment hm
          (by simpa only [stepCoord_zero] using hfix) hy'
    all_goals
      norm_num [c, stokesStepRectangle_vertex, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd]
      apply stepVelocityData_zero_vertex hm
      omega
  · have hx' : x 0 ∈ Icc (stepCoord m 0) (stepCoord m (6 * m)) := by
      simpa only [stepCoord_zero, stepCoord_right hm, mem_Icc] using And.intro hlo hup
    obtain ⟨i, _, hi', hx''⟩ := stepCoord_exists_closed_cell hm (by omega) hx'
    have hj : 2 * m - 1 + 1 = 2 * m := by omega
    let c : StokesStepCell m :=
      ⟨(⟨i, hi'⟩, ⟨2 * m - 1, by omega⟩), Or.inr (show m ≤ 2 * m - 1 by omega)⟩
    apply step_glued_zero_of_edge hm _ c 2
    · simpa [c, PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
        stokesStepRectangle_vertex, hj] using step_hsegment hm hx''
          (by simpa only [stepCoord_top hm] using hfix)
    all_goals
      norm_num [c, stokesStepRectangle_vertex, PoissonRectangle.edgeStart,
        PoissonRectangle.edgeEnd, hj]
      apply stepVelocityData_zero_vertex hm
      omega
  · have hx' : x 0 ∈ Icc (stepCoord m m) (stepCoord m (6 * m)) := by
      simpa only [stepCoord_step hm, stepCoord_right hm, mem_Icc] using And.intro hlo hup
    obtain ⟨i, hi, hi', hx''⟩ := stepCoord_exists_closed_cell hm (by omega) hx'
    let c : StokesStepCell m := ⟨(⟨i, hi'⟩, ⟨0, by omega⟩), Or.inl hi⟩
    apply step_glued_zero_of_edge hm _ c 0
    · simpa [c, PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
        stokesStepRectangle_vertex] using step_hsegment hm hx''
          (by simpa only [stepCoord_zero] using hfix)
    all_goals
      norm_num [c, stokesStepRectangle_vertex, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd]
      apply stepVelocityData_zero_vertex hm
      omega
  · have hy : x 1 ∈ Icc (stepCoord m 0) (stepCoord m m) := by
      simpa only [stepCoord_zero, stepCoord_step hm, mem_Icc] using And.intro hlo hup
    obtain ⟨j, _, hj, hy'⟩ := stepCoord_exists_closed_cell hm hm hy
    let c : StokesStepCell m := ⟨(⟨m, by omega⟩, ⟨j, by omega⟩), Or.inl le_rfl⟩
    apply step_glued_zero_of_edge hm _ c 3
    · simpa [c, PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
        stokesStepRectangle_vertex] using step_vsegment hm
          (by simpa only [stepCoord_step hm] using hfix) hy'
    all_goals
      norm_num [c, stokesStepRectangle_vertex, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd]
      apply stepVelocityData_zero_vertex hm
      omega
  · have hx' : x 0 ∈ Icc (stepCoord m 0) (stepCoord m m) := by
      simpa only [stepCoord_zero, stepCoord_step hm, mem_Icc] using And.intro hlo hup
    obtain ⟨i, _, hi, hx''⟩ := stepCoord_exists_closed_cell hm hm hx'
    let c : StokesStepCell m := ⟨(⟨i, by omega⟩, ⟨m, by omega⟩), Or.inr le_rfl⟩
    apply step_glued_zero_of_edge hm _ c 0
    · simpa [c, PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
        stokesStepRectangle_vertex] using step_hsegment hm hx''
          (by simpa only [stepCoord_step hm] using hfix)
    all_goals
      norm_num [c, stokesStepRectangle_vertex, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd]
      apply stepVelocityData_zero_vertex hm
      omega

/-- Each component of a fitted velocity hat has a continuous representative
with zero boundary value everywhere on the essential part of the step.
The inlet data are homogeneous in the velocity test space. -/
theorem stokesStepVelocityHat_zero_essential {m : ℕ} (hm : 0 < m)
    (a : StokesStepVelocityIndex m) (b : Fin 2) :
    ∃ g : V → ℝ, ContinuousOn g (closure stepDomain) ∧
      SobolevMultiIndex.fn (stokesStepVelocityHat hm a b) =ᵐ[volume.restrict stepDomain] g ∧
      EqOn g 0 (example_3_1_2 0).essentialBoundary := by
  let M := stokesStepQ1Mesh hm
  refine ⟨M.glued (stepVelocityData a b), M.continuousOn_glued _,
    M.fn_q1Interp _, ?_⟩
  intro x hx
  exact step_glued_zero_on_wall hm a b (stepWall_of_essential hx)

private theorem stepDomain_isPreconnected : IsPreconnected stepDomain := by
  have hrect (a b c d : ℝ) : Convex ℝ (EuclideanSpace.rect a b c d : Set V) := by
    let P (i : Fin 2) := (EuclideanSpace.proj i : V →L[ℝ] ℝ).toLinearMap
    have h₁ := (convex_Ioo (𝕜 := ℝ) a b).linear_preimage (P 0)
    have h₂ := (convex_Ioo (𝕜 := ℝ) c d).linear_preimage (P 1)
    have hs : (EuclideanSpace.rect a b c d : Set V) =
        ((P 0) ⁻¹' Ioo a b) ∩ ((P 1) ⁻¹' Ioo c d) := by
      ext x
      rw [EuclideanSpace.mem_rect]
      change (a < x 0 ∧ x 0 < b ∧ c < x 1 ∧ x 1 < d) ↔
        (a < x 0 ∧ x 0 < b) ∧ (c < x 1 ∧ x 1 < d)
      tauto
    rw [hs]
    exact h₁.inter h₂
  rw [stokesStepDomain_eq_rectangles]
  let p := planeVector 1 (1 / 2)
  have hu : p ∈ (EuclideanSpace.rect (-1) 5 0 1 : Set V) :=
    EuclideanSpace.mem_rect.mpr (by norm_num [p])
  have hd : p ∈ (EuclideanSpace.rect 0 5 (-1) 1 : Set V) :=
    EuclideanSpace.mem_rect.mpr (by norm_num [p])
  exact IsPreconnected.union p hu hd (hrect _ _ _ _).isPreconnected (hrect _ _ _ _).isPreconnected

private theorem step_vertex_closed {m : ℕ} (hm : 0 < m) {i j : ℕ}
    (hil : 0 < i) (hir : i ≤ 6 * m) (hjl : 0 < j) (hjr : j ≤ 2 * m)
    (hcut : m < i ∨ m < j) :
    stokesStepVertex m i j ∈ closure stepDomain := by
  let c : StokesStepCell m :=
    ⟨(⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩),
      show m ≤ i - 1 ∨ m ≤ j - 1 by omega⟩
  apply closure_mono (step_cell_subset hm c)
  have he : (stokesStepRectangle hm c).vertex 2 = stokesStepVertex m i j := by
    simp [c, stokesStepRectangle_vertex, Nat.sub_add_cancel (show 1 ≤ i by omega),
      Nat.sub_add_cancel (show 1 ≤ j by omega)]
  rw [← he]
  exact (stokesStepRectangle hm c).vertex_mem_closure_cell 2

private theorem step_glued_vertex_of_ne {m : ℕ} (hm : 0 < m) {i j : ℕ} (g : V → ℝ)
    (hil : 0 < i) (hir : i ≤ 6 * m) (hjl : 0 < j) (hjr : j ≤ 2 * m)
    (hcut : m < i ∨ m < j) :
    (stokesStepQ1Mesh hm).glued g (stokesStepVertex m i j) = g (stokesStepVertex m i j) := by
  let c : StokesStepCell m :=
    ⟨(⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩),
      show m ≤ i - 1 ∨ m ≤ j - 1 by omega⟩
  have he : (stokesStepRectangle hm c).vertex 2 = stokesStepVertex m i j := by
    simp [c, stokesStepRectangle_vertex, Nat.sub_add_cancel (show 1 ≤ i by omega),
      Nat.sub_add_cancel (show 1 ≤ j by omega)]
  rw [← he]
  exact (stokesStepQ1Mesh hm).glued_vertex g c 2

/-- The physical velocity stiffness is the exact gradient Gram matrix
of the two-component bilinear nodal velocity. -/
def stokesStepVelocityStiffness {m : ℕ} (hm : 0 < m) :
    Matrix (StokesStepVelocityIndex m) (StokesStepVelocityIndex m) ℝ :=
  SesqForm.gramMatrix (stokesVelocityForm (⟨stepDomain, isOpen_stepDomain⟩ : Opens V))
    (stokesStepVelocityHat hm)

set_option maxHeartbeats 1800000 in
-- Connectedness makes the zero-gradient representatives constant on the entire closure.
/-- The physical stiffness is positive definite. A zero-gradient component is
constant on the step and its value is fixed by the top wall. -/
theorem stokesStepVelocityStiffness_posDef {m : ℕ} (hm : 0 < m) :
    (stokesStepVelocityStiffness hm).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) ?_
  · change (stokesStepVelocityStiffness hm)ᵀ = stokesStepVelocityStiffness hm
    ext i j
    simp only [stokesStepVelocityStiffness, transpose_apply, SesqForm.gramMatrix_apply]
    exact stokesVelocityForm_symmetric _ _ _
  · intro z hz
    rw [star_trivial, stokesStepVelocityStiffness, SesqForm.dotProduct_gramMatrix_mulVec_real,
      stokesVelocityForm_apply]
    simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    intro hzero
    apply hz
    funext w
    let M := stokesStepQ1Mesh hm
    let g : V → ℝ := ∑ a, z a • stepVelocityData a w.1
    let u := M.q1Interp g
    have hu : (∑ a, z a • stokesStepVelocityHat hm a) w.1 = u := by
      change (∑ a, z a • stokesStepVelocityHat hm a) w.1 = M.q1InterpLinear g
      rw [show g = ∑ a, z a • stepVelocityData a w.1 from rfl, map_sum]
      simp [M, stokesStepVelocityHat, PoissonRectangleQ1Mesh.q1InterpLinear]
    have hgrad' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hzero.symm
      w.1 (Finset.mem_univ _)
    rw [hu, sq_eq_zero_iff] at hgrad'
    have hgrad : SobolevMultiIndex.grad u = 0 := norm_eq_zero.mp hgrad'
    have hder (i : Fin 2) : SobolevMultiIndex.weakDeriv u (MultiIndexLE.single i) = 0 := by
      simpa only [SobolevMultiIndex.grad_apply, PiLp.zero_apply] using
        congrArg (fun z => z i) hgrad
    obtain ⟨k, hk⟩ := SobolevMultiIndex.exists_ae_eq_add_const_of_forall_fderiv_apply_ae_eq
      (k := 0) stepDomain_isPreconnected u (g := (0 : V → ℝ)) contDiff_const (fun i => by
        change (fun x => fderiv ℝ (0 : V → ℝ) x ((basisFun (Fin 2) ℝ).toBasis i)) =ᵐ[_]
          ((SobolevMultiIndex.weakDeriv u (MultiIndexLE.single i)) : V → ℝ)
        rw [hder i]
        filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2)
          (μ := volume.restrict stepDomain)] with x hx
        simpa using hx.symm)
    have heq : EqOn (M.glued g) (fun _ => k) (closure stepDomain) := by
      refine (M.continuousOn_glued g).eqOn_closure_of_ae_eq isOpen_stepDomain
        continuousOn_const ((M.fn_q1Interp g).symm.trans ?_)
      simpa using hk
    have hanchor : g (stokesStepVertex m (6 * m) (2 * m)) = 0 := by
      unfold g
      rw [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro a _
      rw [Pi.smul_apply, stepVelocityData_zero_vertex hm a w.1 (by omega), smul_zero]
    have ha := heq (step_vertex_closed hm (by omega) le_rfl (by omega) le_rfl
      (Or.inl (by omega)) : stokesStepVertex m (6 * m) (2 * m) ∈ closure stepDomain)
    have hak : k = 0 := by
      rw [step_glued_vertex_of_ne hm g (by omega) le_rfl (by omega) le_rfl (Or.inl (by omega)),
        hanchor] at ha
      exact ha.symm
    let i := w.2.val.1.val
    let j := w.2.val.2.val
    have hwa : 0 < i ∧ 0 < j ∧ j < 2 * m ∧ (m < i ∨ m < j) := w.2.property
    have hwi : i ≤ 6 * m := Nat.lt_succ_iff.mp w.2.val.1.isLt
    have hva := heq (step_vertex_closed hm hwa.1 hwi hwa.2.1 hwa.2.2.1.le hwa.2.2.2)
    rw [step_glued_vertex_of_ne hm g hwa.1 hwi hwa.2.1 hwa.2.2.1.le hwa.2.2.2] at hva
    have hcoeff : g (stokesStepVertex m i j) = z w := by
      unfold g
      rw [Finset.sum_apply, Finset.sum_eq_single w]
      · simp [stepVelocityData, i, j]
      · intro a _ haw
        rw [Pi.smul_apply]
        suffices stepVelocityData a w.1 (stokesStepVertex m i j) = 0 by rw [this, smul_zero]
        unfold stepVelocityData
        apply ite_eq_right
        rintro ⟨hb, hc⟩
        have hxy := (step_vertex_injective hm).mp hc
        exact haw (Prod.ext hb.symm (Subtype.ext
          (Prod.ext (Fin.ext hxy.1.symm) (Fin.ext hxy.2.symm))))
      · simp
    rw [hcoeff] at hva
    exact hva.trans hak

/-- The physical unstabilized pressure Schur complement is positive
definite on all cell pressures on each of these fitted step grids. -/
theorem stokesStepSchur_posDef {m : ℕ} (hm : 2 ≤ m) :
    (stokesPressureSchur (stokesStepVelocityStiffness (show 0 < m by omega))
      (stokesStepDivergence m)).PosDef := by
  have hA := stokesStepVelocityStiffness_posDef (show 0 < m by omega)
  simpa only [stokesPressureSchur, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    using hA.inv.conjTranspose_mul_mul_same (stokesStepDivergence_transpose_injective hm)

/-- On the coarsest grid the single upstream cell has no free velocity
vertex, so the pressure concentrated on that cell is a null mode. -/
theorem stokesStepDivergence_not_injective_one :
    ¬ Function.Injective (stokesStepDivergence 1)ᵀ.mulVec := by
  classical
  let c : StokesStepCell 1 := ⟨(0, 1), Or.inr (by decide)⟩
  let p : StokesStepCell 1 → ℝ := Pi.single c 1
  have hentry (a : StokesStepVelocityIndex 1) : stokesStepDivergence 1 c a = 0 := by
    have hv := a.2.property
    have hx : 1 < a.2.val.1.val := by omega
    have h₀ : (0 : ℕ) ≠ a.2.val.1.val := by omega
    have h₁ : (1 : ℕ) ≠ a.2.val.1.val := by omega
    simp [stokesStepDivergence, c, h₀, h₁]
  have hp : (stokesStepDivergence 1)ᵀ *ᵥ p = 0 := by
    funext a
    rw [mulVec, dotProduct, Finset.sum_eq_single c]
    · simp [hentry]
    · intro j _ hj
      simp [p, Pi.single_eq_of_ne hj]
    · simp
  intro hi
  have hq := congrFun (hi (hp.trans (Matrix.mulVec_zero _).symm)) c
  simp [p] at hq

/-- Nodal data for one component of an assembled velocity on the step. -/
def stokesStepVelocityNodalData {m : ℕ} (z : StokesStepVelocityIndex m → ℝ) (a : Fin 2) : V → ℝ :=
  ∑ v, z v • stepVelocityData v a

/-- Assembly of the free vector hats is componentwise nodal interpolation. -/
theorem stokesStepVelocityHat_sum {m : ℕ} (hm : 0 < m) (z : StokesStepVelocityIndex m → ℝ) :
    (∑ v, z v • stokesStepVelocityHat hm v) =
      WithLp.toLp 2 fun a => (stokesStepQ1Mesh hm).q1Interp (stokesStepVelocityNodalData z a) := by
  apply PiLp.ext
  intro a
  change _ = (stokesStepQ1Mesh hm).q1InterpLinear (stokesStepVelocityNodalData z a)
  rw [stokesStepVelocityNodalData, map_sum]
  simp [stokesStepVelocityHat, PoissonRectangleQ1Mesh.q1InterpLinear]

/-- The physical stiffness quadratic is the sum of the component gradient norms. -/
theorem stokesStepVelocityStiffness_quadratic {m : ℕ} (hm : 0 < m)
    (z : StokesStepVelocityIndex m → ℝ) :
    z ⬝ᵥ (stokesStepVelocityStiffness hm *ᵥ z) =
      ∑ a : Fin 2, SobolevMultiIndex.gradNorm
        ((stokesStepQ1Mesh hm).q1Interp (stokesStepVelocityNodalData z a)) ^ 2 := by
  rw [stokesStepVelocityStiffness, SesqForm.dotProduct_gramMatrix_mulVec_real,
    stokesStepVelocityHat_sum, stokesVelocityForm_apply]
  simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]

/-- The full divergence evaluated on a coefficient vector is the signed
flux on each square cell, using the exact four vertex values. -/
theorem stokesStepDivergence_mulVec_cellFlux {m : ℕ} (hm : 0 < m)
    (z : StokesStepVelocityIndex m → ℝ) (c : StokesStepCell m) :
    let u (a : Fin 2) (i j : ℕ) := stokesStepVelocityNodalData z a (stokesStepVertex m i j)
    let i := c.val.1.val
    let j := c.val.2.val
    (stokesStepDivergence m *ᵥ z) c =
      stokesStepWidth m / 2 *
        (u 0 (i + 1) j + u 0 (i + 1) (j + 1) - u 0 i j - u 0 i (j + 1) +
          (u 1 i (j + 1) + u 1 (i + 1) (j + 1) - u 1 i j - u 1 (i + 1) j)) := by
  intro u i j
  let M := stokesStepQ1Mesh hm
  let R := (stokesStepPartition hm).diagonalSideRefinement (stokesStepPartition_faceToFace hm)
  have hwork : (stokesStepDivergence m *ᵥ z) c =
      stokesPressureForm _ (stokesRectanglePressureBasis M c)
        (∑ v, z v • stokesStepVelocityHat hm v) := by
    rw [mulVec, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [stokesStepDivergence_eq_pressureForm hm, map_smul, smul_eq_mul, mul_comm]
  rw [hwork, stokesStepVelocityHat_sum, stokesRectanglePressureBasis_pressureForm_eq_cellIntegral,
    stokesRectangleQ1_integral_divergence_eq_nodalFlux M R]
  have hlen (a : Fin 4) :
      ‖(M.cells c).vertex (PoissonRectangle.edgeEnd a) -
        (M.cells c).vertex (PoissonRectangle.edgeStart a)‖ = stokesStepWidth m := by
    rw [poissonRectangle_side_chord_eq_tangent, norm_smul, Real.norm_eq_abs,
      abs_of_pos (poissonRectangleSideLength_pos _ _)]
    have hh : poissonRectangleSideLength (M.cells c) a = stokesStepWidth m := by
      fin_cases a <;> rfl
    simp [EuclideanSpace.single, hh]
  simp only [hlen]
  change (∑ a : Fin 4, poissonRectangleSideNormalSign a *
    (stokesStepWidth m * ((stokesStepVelocityNodalData z (![1, 0, 1, 0] a)
      ((stokesStepRectangle hm c).vertex (PoissonRectangle.edgeStart a)) +
      stokesStepVelocityNodalData z (![1, 0, 1, 0] a)
        ((stokesStepRectangle hm c).vertex (PoissonRectangle.edgeEnd a))) / 2))) = _
  norm_num [Fin.sum_univ_succ, poissonRectangleSideNormalSign, PoissonRectangle.edgeStart,
    PoissonRectangle.edgeEnd, stokesStepRectangle_vertex, u, i, j, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  ring

/-- The closed cell is the product of its exact physical coordinate intervals. -/
theorem stokesStepRectangle_mem_closure_iff {m : ℕ} (hm : 0 < m) (c : StokesStepCell m) (x : V) :
    x ∈ closure ((stokesStepRectangle hm c).cell : Set V) ↔
    let h := stokesStepWidth m
    let i : ℝ := c.val.1.val
    let j : ℝ := c.val.2.val
    x 0 ∈ Icc (-1 + i * h) (-1 + (i + 1) * h) ∧
      x 1 ∈ Icc (-1 + j * h) (-1 + (j + 1) * h) := by
  rw [PoissonRectangle.mem_closure_cell_iff_coords, Fin.forall_fin_two,
    stepLower0, stepLower1, stepUpper0, stepUpper1]
  simp only [stepCoord, Nat.cast_add, Nat.cast_one]

/-- A squared assembled nodal value is the corresponding squared free
coefficient. The value is zero when the grid point is essential. -/
theorem stokesStepVelocityNodalData_vertex_sq {m : ℕ} (hm : 0 < m)
    (z : StokesStepVelocityIndex m → ℝ) (a : Fin 2) (i j : ℕ) :
    stokesStepVelocityNodalData z a (stokesStepVertex m i j) ^ 2 =
      ∑ v : StokesStepFreeNode m,
        if i = v.val.1.val ∧ j = v.val.2.val then z (a, v) ^ 2 else 0 := by
  classical
  by_cases h : ∃ v : StokesStepFreeNode m, i = v.val.1.val ∧ j = v.val.2.val
  · obtain ⟨v, hv⟩ := h
    have hcoords (w : StokesStepFreeNode m) :
        (i = w.val.1.val ∧ j = w.val.2.val) ↔ v = w := by
      rw [hv.1, hv.2]
      constructor
      · rintro ⟨h₁, h₂⟩
        exact Subtype.ext (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
      · rintro rfl
        exact ⟨rfl, rfl⟩
    have hdata (w : StokesStepVelocityIndex m) :
        stepVelocityData w a (stokesStepVertex m i j) = if w = (a, v) then 1 else 0 := by
      have he : (a = w.1 ∧ v = w.2) ↔ w = (a, v) := by
        constructor
        · rintro ⟨h₁, h₂⟩
          exact Prod.ext h₁.symm h₂.symm
        · rintro rfl
          exact ⟨rfl, rfl⟩
      simp [stepVelocityData, step_vertex_injective hm, hcoords w.2, he]
    have heval : stokesStepVelocityNodalData z a (stokesStepVertex m i j) = z (a, v) := by
      rw [stokesStepVelocityNodalData, Finset.sum_apply, Finset.sum_eq_single (a, v)]
      · simp [hdata]
      · intro w _ hw
        simp [hdata, hw]
      · simp
    rw [heval, Finset.sum_eq_single v]
    · simp [hv]
    · intro w _ hw
      simp [(hcoords w).not.mpr (Ne.symm hw)]
    · simp
  · have hnot (v : StokesStepFreeNode m) : ¬ (i = v.val.1.val ∧ j = v.val.2.val) :=
      fun hv => h ⟨v, hv⟩
    have heval : stokesStepVelocityNodalData z a (stokesStepVertex m i j) = 0 := by
      rw [stokesStepVelocityNodalData, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro w _
      simp [stepVelocityData, step_vertex_injective hm, hnot w.2]
    rw [heval]
    simp [hnot]

section StepGeometry

/-- The open backward-facing step equals the interior of its closure. -/
theorem stokesStepDomain_regularOpen : interior (closure stepDomain) = stepDomain := by
  let R : PoissonRectangle := ⟨planeVector 2 0, 6, 2, by norm_num, by norm_num⟩
  let C : Set V := {x | 0 ≤ max (x 0) (x 1)}
  have hc : IsClosed C := isClosed_le continuous_const
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.max (EuclideanSpace.proj 1).continuous)
  have hm (x : V) : x ∈ (R.cell : Set V) ↔
      (-1 < x 0 ∧ x 0 < 5) ∧ -1 < x 1 ∧ x 1 < 1 := by
    rw [R.mem_cell_iff_coords, Fin.forall_fin_two]
    norm_num [R, PoissonRectangle.coordLower, PoissonRectangle.coordUpper]
  have hC (x : V) (hx : x ∈ interior C) : 0 < x 0 ∨ 0 < x 1 := by
    by_contra! h
    let f (t : ℝ) : V := x - t • planeVector 1 1
    have hfc : Continuous f := continuous_const.sub (continuous_id.smul continuous_const)
    have hf : (0 : ℝ) ∈ f ⁻¹' interior C := by simpa [f] using hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hfc) 0 hf
    have ht : r / 2 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hz : f (r / 2) ∈ C := interior_subset (hball ht)
    have hz₀ : f (r / 2) 0 < 0 := by
      dsimp [f]
      simp only [planeVector_zero_coord, mul_one]
      linarith only [h.1, hr]
    have hz₁ : f (r / 2) 1 < 0 := by
      dsimp [f]
      simp only [planeVector_one_coord, mul_one]
      linarith only [h.2, hr]
    exact (not_le_of_gt (max_lt hz₀ hz₁)) hz
  refine Subset.antisymm ?_ (isOpen_stepDomain.subset_interior_iff.mpr subset_closure)
  have hs : stepDomain ⊆ closure (R.cell : Set V) ∩ C := by
    rintro x ⟨hx, hcut⟩
    refine ⟨subset_closure ((hm x).2 hx), ?_⟩
    change 0 ≤ max (x 0) (x 1)
    by_contra! h
    exact hcut ⟨(lt_of_le_of_lt (le_max_left _ _) h).le, (lt_of_le_of_lt (le_max_right _ _) h).le⟩
  have hsubset := interior_mono (closure_minimal hs (isClosed_closure.inter hc))
  rw [interior_inter, R.regularOpen_cell] at hsubset
  intro x hx
  obtain ⟨hrect, hcorner⟩ := hsubset hx
  refine ⟨(hm x).1 hrect, ?_⟩
  rintro ⟨hx₀, hx₁⟩
  rcases hC x hcorner with hpos | hpos
  · exact hpos.not_ge hx₀
  · exact hpos.not_ge hx₁

set_option maxHeartbeats 3500000 in
-- The active cells are upward closed in the two Cartesian index coordinates.
/-- At two occupied opposite corners of the physical step mesh, at least
one intervening slot is occupied. -/
theorem stokesStepQ1Mesh_noPinchedVertices {m : ℕ} (hm : 0 < m) :
    PoissonRectangleNoPinchedVertices (stokesStepQ1Mesh hm) := by
  let M := stokesStepQ1Mesh hm
  have hbase₀ (z : M.Vertex) (p q : StokesStepCell m)
      (hp : (stokesStepRectangle hm p).vertex 0 = z.val)
      (hq : (stokesStepRectangle hm q).vertex 2 = z.val) :
      ∃ v : StokesStepCell m, (stokesStepRectangle hm v).vertex 1 = z.val := by
    have he := hp.trans hq.symm
    rw [stokesStepRectangle_vertex, stokesStepRectangle_vertex] at he
    change stokesStepVertex m p.val.1.val p.val.2.val =
      stokesStepVertex m (q.val.1.val + 1) (q.val.2.val + 1) at he
    have h := (step_vertex_injective hm).mp he
    let v : StokesStepCell m := ⟨(q.val.1, p.val.2), by
      rcases q.property with hcol | hrow
      · exact Or.inl hcol
      · exact Or.inr (by change m ≤ p.val.2.val; omega)⟩
    refine ⟨v, ?_⟩
    rw [← hp]
    rw [stokesStepRectangle_vertex, stokesStepRectangle_vertex]
    change stokesStepVertex m (q.val.1.val + 1) p.val.2.val =
      stokesStepVertex m p.val.1.val p.val.2.val
    exact (step_vertex_injective hm).mpr ⟨h.1.symm, rfl⟩
  have hbase₁ (z : M.Vertex) (p q : StokesStepCell m)
      (hp : (stokesStepRectangle hm p).vertex 1 = z.val)
      (hq : (stokesStepRectangle hm q).vertex 3 = z.val) :
      ∃ v : StokesStepCell m, (stokesStepRectangle hm v).vertex 0 = z.val := by
    have he := hp.trans hq.symm
    rw [stokesStepRectangle_vertex, stokesStepRectangle_vertex] at he
    change stokesStepVertex m (p.val.1.val + 1) p.val.2.val =
      stokesStepVertex m q.val.1.val (q.val.2.val + 1) at he
    have h := (step_vertex_injective hm).mp he
    let v : StokesStepCell m := ⟨(q.val.1, p.val.2), by
      rcases p.property with hcol | hrow
      · exact Or.inl (by change m ≤ q.val.1.val; omega)
      · exact Or.inr hrow⟩
    refine ⟨v, ?_⟩
    rw [← hp]
    rw [stokesStepRectangle_vertex, stokesStepRectangle_vertex]
    change stokesStepVertex m q.val.1.val p.val.2.val =
      stokesStepVertex m (p.val.1.val + 1) p.val.2.val
    exact (step_vertex_injective hm).mpr ⟨h.1.symm, rfl⟩
  intro z k
  fin_cases k
  · rintro ⟨p, hp⟩ ⟨q, hq⟩
    exact Or.inl (hbase₀ z p q hp hq)
  · rintro ⟨p, hp⟩ ⟨q, hq⟩
    exact Or.inr (hbase₁ z p q hp hq)
  · rintro ⟨p, hp⟩ ⟨q, hq⟩
    exact Or.inr (hbase₀ z q p hq hp)
  · rintro ⟨p, hp⟩ ⟨q, hq⟩
    exact Or.inl (hbase₁ z q p hq hp)

/-- The actual backward-facing step of Example 3.1.2 has Lipschitz boundary. -/
theorem stokesStepDomain_isLipschitzDomain : IsLipschitzDomain (d := 1) stepDomain := by
  let M := stokesStepQ1Mesh (m := 1) (by decide)
  exact poissonRectangle_isLipschitzDomain_of_noPinchedVertices M
    (M.toPoissonRectanglePartition.closure_eq_iUnion_closedCells ▸ stokesStepDomain_regularOpen)
    (stokesStepQ1Mesh_noPinchedVertices (by decide))

/-- The open Sobolev domain of the physical backward-facing step. -/
def stokesStepOpenDomain : Opens V := ⟨stepDomain, isOpen_stepDomain⟩

/-- The backward-facing step is spatially bounded. -/
theorem stokesStepDomain_bounded : Bornology.IsBounded stepDomain :=
  Metric.isBounded_closedBall.subset
    ((show stepDomain ⊆ (EuclideanSpace.rect (-1) 5 (-1) 1 : Set V) from
      fun _ hx => EuclideanSpace.mem_rect.mpr ⟨hx.1.1.1, hx.1.1.2, hx.1.2.1, hx.1.2.2⟩).trans
      (EuclideanSpace.rect_subset_closedBall _ _ _ _))

/-- The step has one connected fluid region. -/
theorem stokesStepDomain_isConnected : IsConnected stepDomain := by
  refine ⟨⟨planeVector 1 0, ?_⟩, stepDomain_isPreconnected⟩
  norm_num [stepDomain, planeVector_zero_coord, planeVector_one_coord]

/-- The physical surface measure and normal of the backward-facing step. -/
def stokesStepBoundaryData : BoundaryData stokesStepOpenDomain :=
  stokesStepDomain_isLipschitzDomain.boundaryData stokesStepDomain_bounded

/-- The physical Sobolev trace of the backward-facing step. -/
def stokesStepTraceFamily : stokesStepBoundaryData.TraceFamily :=
  stokesStepDomain_isLipschitzDomain.traceFamily stokesStepDomain_bounded

/-- The essential inlet and walls are a measurable part of the step boundary. -/
theorem measurableSet_stokesStepEssential (A : ℝ) :
    MeasurableSet (example_3_1_2 A).essentialBoundary := by
  have hh : IsClosed {x : V | x 0 = 5} :=
    isClosed_eq (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const
  exact isClosed_frontier.measurableSet.diff
    (hh.measurableSet.inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)

private theorem step_midOutlet_mem_frontier : planeVector 5 0 ∈ frontier stepDomain := by
  have hc := step_vertex_closed (m := 1) (by decide) (i := 6) (j := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide : 1 < 6 ∨ 1 < 1)
  have hp : stokesStepVertex 1 6 1 = planeVector 5 0 := by
    norm_num [stokesStepVertex, stokesStepWidth]
  rw [hp] at hc
  rw [isOpen_stepDomain.frontier_eq]
  exact ⟨hc, by norm_num [stepDomain, planeVector_zero_coord, planeVector_one_coord]⟩

private theorem step_topPoint_mem_frontier : planeVector 1 1 ∈ frontier stepDomain := by
  have hc := step_vertex_closed (m := 1) (by decide) (i := 2) (j := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide : 1 < 2 ∨ 1 < 2)
  have hp : stokesStepVertex 1 2 2 = planeVector 1 1 := by
    norm_num [stokesStepVertex, stokesStepWidth]
  rw [hp] at hc
  rw [isOpen_stepDomain.frontier_eq]
  exact ⟨hc, by norm_num [stepDomain, planeVector_zero_coord, planeVector_one_coord]⟩

/-- The essential part of the physical step surface has positive measure. -/
theorem stokesStepEssential_measure_pos (A : ℝ) :
    0 < stokesStepBoundaryData.σ (example_3_1_2 A).essentialBoundary := by
  let O : Set V := {x | x 0 ≠ 5}
  have hO : IsOpen O := (isClosed_eq (EuclideanSpace.proj (0 : Fin 2)).continuous
    continuous_const).isOpen_compl
  have hne : (O ∩ frontier stepDomain).Nonempty :=
    ⟨planeVector 1 1, by norm_num [O, planeVector_zero_coord], step_topPoint_mem_frontier⟩
  have hpos : 0 < stokesStepBoundaryData.σ O :=
    stokesStepDomain_isLipschitzDomain.boundaryData_σ_pos_of_isOpen
      stokesStepDomain_bounded hO hne
  refine hpos.trans_le (measure_mono_ae ?_)
  filter_upwards [stokesStepBoundaryData.ae_mem_frontier] with x hx hxo
  exact ⟨hx, fun h => hxo h.1⟩

/-- An ambient open neighborhood of the center of the physical right outlet
meets the frontier only in the natural part of Example 3.1.2. -/
theorem stokesStep_exists_openNaturalOutlet (A : ℝ) :
    ∃ O : Set V, IsOpen O ∧ frontier stepDomain ∩ O ⊆ (example_3_1_2 A).essentialBoundaryᶜ ∧
      (O ∩ frontier stepDomain).Nonempty := by
  let O : Set V := {x | 4 < x 0} ∩ (EuclideanSpace.proj (1 : Fin 2)) ⁻¹' Ioo (-1 : ℝ) 1
  have hO : IsOpen O := (isOpen_lt continuous_const
    (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  refine ⟨O, hO, ?_, ⟨planeVector 5 0, ?_, step_midOutlet_mem_frontier⟩⟩
  · intro x hx hessential
    have hc : x ∈ closure stepDomain := frontier_subset_closure hx.1
    have hsub : stepDomain ⊆ {y : V | y 0 ≤ 5} := fun _ h => h.1.1.2.le
    have hle : x 0 ≤ 5 := closure_minimal hsub
      (isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const) hc
    rcases hle.eq_or_lt with he | hl
    · exact hessential.2 ⟨he, hx.2.2⟩
    · have hini : x ∈ stepDomain := by
        refine ⟨⟨⟨?_, hl⟩, hx.2.2⟩, ?_⟩
        · have ht : 4 < x 0 := hx.2.1
          linarith
        · intro h
          have ht : 4 < x 0 := hx.2.1
          linarith only [h.1, ht]
      exact (isOpen_stepDomain.frontier_eq ▸ hx.1).2 hini
  · norm_num [O, planeVector_zero_coord, planeVector_one_coord]


end StepGeometry

end

noncomputable section

local notation "V" => FlowSpace 2

/-- The physical square cells of the step split along their diagonals
into a whole-side conforming triangulation. -/
def stokesStepSideRefinement {m : ℕ} (hm : 0 < m) :
    PoissonRectangleSideRefinement (stokesStepQ1Mesh hm) :=
  (stokesStepPartition hm).diagonalSideRefinement (stokesStepPartition_faceToFace hm)

/-- Two distinct physical cells are present on every positive resolution of the step grid. -/
theorem stokesStepCell_nontrivial {m : ℕ} (hm : 0 < m) : Nontrivial (StokesStepCell m) := by
  let c : StokesStepCell m := ⟨(⟨m, by omega⟩, ⟨0, by omega⟩), Or.inl le_rfl⟩
  let d : StokesStepCell m := ⟨(⟨m + 1, by omega⟩, ⟨0, by omega⟩), Or.inl (show m ≤ m + 1 by omega)⟩
  refine ⟨⟨c, d, ?_⟩⟩
  intro he
  have h := congrArg (fun e : StokesStepCell m => e.val.1.val) he
  change m = m + 1 at h
  omega

/-- The physical cells have aspect one. -/
theorem stokesStepQ1Mesh_aspect {m : ℕ} (hm : 0 < m) (i : StokesStepCell m) :
    ((stokesStepQ1Mesh hm).cells i).aspect = 1 := by
  change max (stokesStepWidth m / stokesStepWidth m) (stokesStepWidth m / stokesStepWidth m) = 1
  simp only [div_self (step_width_pos hm).ne', max_self]

/-- The longest edge of the step mesh has length $1/m$. -/
theorem stokesStepQ1Mesh_meshSize {m : ℕ} (hm : 0 < m) [Nonempty (StokesStepCell m)] :
    (stokesStepQ1Mesh hm).meshSize = stokesStepWidth m := by
  apply le_antisymm
  · unfold PoissonRectangleQ1Mesh.meshSize
    apply Finset.sup'_le
    intro i _
    change max (stokesStepWidth m) (stokesStepWidth m) ≤ stokesStepWidth m
    rw [max_self]
  · obtain ⟨i⟩ := (inferInstance : Nonempty (StokesStepCell m))
    have h := (stokesStepQ1Mesh hm).size_le_meshSize i
    change max (stokesStepWidth m) (stokesStepWidth m) ≤ _ at h
    rwa [max_self] at h

private def stepAxisSegment (i j : Fin 2) (c a b : ℝ) : Set V :=
  {x | x i = c ∧ a ≤ x j ∧ x j ≤ b}

private theorem stepAxisSegment_convex (i j : Fin 2) (c a b : ℝ) :
    Convex ℝ (stepAxisSegment i j c a b) := by
  let L (k : Fin 2) := (EuclideanSpace.proj k : V →L[ℝ] ℝ).toLinearMap
  change Convex ℝ (L i ⁻¹' {c} ∩ L j ⁻¹' Icc a b)
  exact ((convex_singleton c).linear_preimage (L i)).inter
    ((convex_Icc a b).linear_preimage (L j))

set_option maxHeartbeats 5200000 in
-- Each wall side is selected using the exact physical coordinate subdivisions.
private theorem stepWall_exists_cellSide {m : ℕ} (hm : 0 < m) {x : V} (hx : stepWall x) :
    ∃ (c : StokesStepCell m) (e : Fin 4), x ∈ (stokesStepRectangle hm c).edge e ∧
      ∀ y ∈ (stokesStepRectangle hm c).edge e, stepWall y := by
  let hmono := (stepCoord_strictMono hm).monotone
  rcases hx with ⟨hfix, hlo, hup⟩ | ⟨hfix, hlo, hup⟩ | ⟨hfix, hlo, hup⟩ |
      ⟨hfix, hlo, hup⟩ | ⟨hfix, hlo, hup⟩
  · have hy : x 1 ∈ Icc (stepCoord m m) (stepCoord m (2 * m)) := by
      simpa only [stepCoord_step hm, stepCoord_top hm, mem_Icc] using And.intro hlo hup
    obtain ⟨j, hj, hj', hy'⟩ := stepCoord_exists_closed_cell hm (by omega) hy
    let c : StokesStepCell m := ⟨(⟨0, by omega⟩, ⟨j, hj'⟩), Or.inr hj⟩
    refine ⟨c, 3, ?_, ?_⟩
    · simpa [c, PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
        stokesStepRectangle_vertex] using step_vsegment hm
          (by simpa only [stepCoord_zero] using hfix) hy'
    · have hh (l : ℕ) (hl : m ≤ l) (hl' : l ≤ 2 * m) :
          stokesStepVertex m 0 l ∈ stepAxisSegment 0 1 (-1) 0 1 := by
        simp only [stepAxisSegment, mem_ofPred_eq, stokesStepVertex,
          planeVector_zero_coord, planeVector_one_coord]
        change stepCoord m 0 = -1 ∧ 0 ≤ stepCoord m l ∧ stepCoord m l ≤ 1
        rw [stepCoord_zero, ← stepCoord_step hm, ← stepCoord_top hm]
        exact ⟨rfl, hmono hl, hmono hl'⟩
      have hsub := (stepAxisSegment_convex 0 1 (-1) 0 1).segment_subset
        (hh j hj hj'.le) (hh (j + 1) (by omega) (by omega))
      intro y hy
      exact Or.inl (hsub (by
        simpa [c, PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
          stokesStepRectangle_vertex] using hy))
  · have hx' : x 0 ∈ Icc (stepCoord m 0) (stepCoord m (6 * m)) := by
      simpa only [stepCoord_zero, stepCoord_right hm, mem_Icc] using And.intro hlo hup
    obtain ⟨i, _, hi', hx''⟩ := stepCoord_exists_closed_cell hm (by omega) hx'
    have hj : 2 * m - 1 + 1 = 2 * m := by omega
    let c : StokesStepCell m :=
      ⟨(⟨i, hi'⟩, ⟨2 * m - 1, by omega⟩), Or.inr (show m ≤ 2 * m - 1 by omega)⟩
    refine ⟨c, 2, ?_, ?_⟩
    · simpa [c, PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
        stokesStepRectangle_vertex, hj] using step_hsegment hm hx''
          (by simpa only [stepCoord_top hm] using hfix)
    · have hh (l : ℕ) (hl : l ≤ 6 * m) :
          stokesStepVertex m l (2 * m) ∈ stepAxisSegment 1 0 1 (-1) 5 := by
        simp only [stepAxisSegment, mem_ofPred_eq, stokesStepVertex,
          planeVector_zero_coord, planeVector_one_coord]
        change stepCoord m (2 * m) = 1 ∧ -1 ≤ stepCoord m l ∧ stepCoord m l ≤ 5
        rw [stepCoord_top hm, ← stepCoord_zero m, ← stepCoord_right hm]
        exact ⟨rfl, hmono (Nat.zero_le _), hmono hl⟩
      have hsub := (stepAxisSegment_convex 1 0 1 (-1) 5).segment_subset
        (hh i hi'.le) (hh (i + 1) (by omega))
      intro y hy
      exact Or.inr (Or.inl (hsub (by
        simpa [c, PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
          stokesStepRectangle_vertex, hj] using hy)))
  · have hx' : x 0 ∈ Icc (stepCoord m m) (stepCoord m (6 * m)) := by
      simpa only [stepCoord_step hm, stepCoord_right hm, mem_Icc] using And.intro hlo hup
    obtain ⟨i, hi, hi', hx''⟩ := stepCoord_exists_closed_cell hm (by omega) hx'
    let c : StokesStepCell m := ⟨(⟨i, hi'⟩, ⟨0, by omega⟩), Or.inl hi⟩
    refine ⟨c, 0, ?_, ?_⟩
    · simpa [c, PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
        stokesStepRectangle_vertex] using step_hsegment hm hx''
          (by simpa only [stepCoord_zero] using hfix)
    · have hh (l : ℕ) (hl : m ≤ l) (hl' : l ≤ 6 * m) :
          stokesStepVertex m l 0 ∈ stepAxisSegment 1 0 (-1) 0 5 := by
        simp only [stepAxisSegment, mem_ofPred_eq, stokesStepVertex,
          planeVector_zero_coord, planeVector_one_coord]
        change stepCoord m 0 = -1 ∧ 0 ≤ stepCoord m l ∧ stepCoord m l ≤ 5
        rw [stepCoord_zero, ← stepCoord_step hm, ← stepCoord_right hm]
        exact ⟨rfl, hmono hl, hmono hl'⟩
      have hsub := (stepAxisSegment_convex 1 0 (-1) 0 5).segment_subset
        (hh i hi hi'.le) (hh (i + 1) (by omega) (by omega))
      intro y hy
      exact Or.inr (Or.inr (Or.inl (hsub (by
        simpa [c, PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
          stokesStepRectangle_vertex] using hy))))
  · have hy : x 1 ∈ Icc (stepCoord m 0) (stepCoord m m) := by
      simpa only [stepCoord_zero, stepCoord_step hm, mem_Icc] using And.intro hlo hup
    obtain ⟨j, _, hj, hy'⟩ := stepCoord_exists_closed_cell hm hm hy
    let c : StokesStepCell m := ⟨(⟨m, by omega⟩, ⟨j, by omega⟩), Or.inl le_rfl⟩
    refine ⟨c, 3, ?_, ?_⟩
    · simpa [c, PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
        stokesStepRectangle_vertex] using step_vsegment hm
          (by simpa only [stepCoord_step hm] using hfix) hy'
    · have hh (l : ℕ) (hl : l ≤ m) :
          stokesStepVertex m m l ∈ stepAxisSegment 0 1 0 (-1) 0 := by
        simp only [stepAxisSegment, mem_ofPred_eq, stokesStepVertex,
          planeVector_zero_coord, planeVector_one_coord]
        change stepCoord m m = 0 ∧ -1 ≤ stepCoord m l ∧ stepCoord m l ≤ 0
        rw [← stepCoord_zero m, ← stepCoord_step hm]
        exact ⟨rfl, hmono (Nat.zero_le _), hmono hl⟩
      have hsub := (stepAxisSegment_convex 0 1 0 (-1) 0).segment_subset
        (hh j hj.le) (hh (j + 1) (by omega))
      intro y hy
      exact Or.inr (Or.inr (Or.inr (Or.inl (hsub (by
        simpa [c, PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
          stokesStepRectangle_vertex] using hy)))))
  · have hx' : x 0 ∈ Icc (stepCoord m 0) (stepCoord m m) := by
      simpa only [stepCoord_zero, stepCoord_step hm, mem_Icc] using And.intro hlo hup
    obtain ⟨i, _, hi, hx''⟩ := stepCoord_exists_closed_cell hm hm hx'
    let c : StokesStepCell m := ⟨(⟨i, by omega⟩, ⟨m, by omega⟩), Or.inr le_rfl⟩
    refine ⟨c, 0, ?_, ?_⟩
    · simpa [c, PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
        stokesStepRectangle_vertex] using step_hsegment hm hx''
          (by simpa only [stepCoord_step hm] using hfix)
    · have hh (l : ℕ) (hl : l ≤ m) :
          stokesStepVertex m l m ∈ stepAxisSegment 1 0 0 (-1) 0 := by
        simp only [stepAxisSegment, mem_ofPred_eq, stokesStepVertex,
          planeVector_zero_coord, planeVector_one_coord]
        change stepCoord m m = 0 ∧ -1 ≤ stepCoord m l ∧ stepCoord m l ≤ 0
        rw [← stepCoord_zero m, ← stepCoord_step hm]
        exact ⟨rfl, hmono (Nat.zero_le _), hmono hl⟩
      have hsub := (stepAxisSegment_convex 1 0 0 (-1) 0).segment_subset
        (hh i hi.le) (hh (i + 1) (by omega))
      intro y hy
      exact Or.inr (Or.inr (Or.inr (Or.inr (hsub (by
        simpa [c, PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
          stokesStepRectangle_vertex] using hy)))))

private theorem stepWall_mem_essential {A : ℝ} {x : V}
    (hc : x ∈ closure stepDomain) (hx : stepWall x) :
    x ∈ (example_3_1_2 A).essentialBoundary := by
  have hD : x ∉ stepDomain := by
    rintro ⟨⟨⟨hlx, _⟩, hly, huy⟩, hcut⟩
    rcases hx with ⟨he, hlo, hup⟩ | ⟨he, hlo, hup⟩ | ⟨he, hlo, hup⟩ |
        ⟨he, hlo, hup⟩ | ⟨he, hlo, hup⟩
    · linarith
    · linarith
    · linarith
    · exact hcut (by constructor <;> linarith)
    · exact hcut (by constructor <;> linarith)
  have hf : x ∈ frontier stepDomain := by
    rw [isOpen_stepDomain.frontier_eq]
    exact ⟨hc, hD⟩
  refine ⟨hf, ?_⟩
  rintro ⟨hxo, hlo, hup⟩
  rcases hx with ⟨he, hl, hu⟩ | ⟨he, hl, hu⟩ | ⟨he, hl, hu⟩ |
    ⟨he, hl, hu⟩ | ⟨he, hl, hu⟩ <;> linarith

/-- All five walls of the physical step are covered by entire sides
of the fitted mesh. The two outlet endpoints lie on the horizontal walls. -/
theorem stokesStepQ1Mesh_essentialBoundaryFitted {m : ℕ} (hm : 0 < m) (A : ℝ) :
    stokesRectangleEssentialBoundaryFitted (stokesStepQ1Mesh hm)
      (example_3_1_2 A).essentialBoundary := by
  classical
  let M := stokesStepQ1Mesh hm
  let Γ := (example_3_1_2 A).essentialBoundary
  let sides : Finset (StokesStepCell m × Fin 4) :=
    Finset.univ.filter fun e => (M.cells e.1).edge e.2 ⊆ Γ
  refine ⟨sides, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨e, he, heₓ⟩ := mem_iUnion₂.mp hx
    have hΓ : x ∈ Γ := (Finset.mem_filter.mp he).2 heₓ
    exact ⟨hΓ.1, hΓ⟩
  · rintro x ⟨_, hx⟩
    obtain ⟨c, e, he, hwall⟩ := stepWall_exists_cellSide hm (stepWall_of_essential hx)
    refine mem_iUnion₂.mpr ⟨(c, e), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
    intro y hy
    exact stepWall_mem_essential
      (closure_mono (M.cell_le c) ((M.cells c).edge_subset_closure_cell e hy)) (hwall y hy)

private theorem step_eq_rightVector {x : V} (hx : x 0 = 5) :
    x = planeVector 5 (x 1) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change x 0 = planeVector 5 (x 1) 0
    simpa only [planeVector_zero_coord] using hx
  · change x 1 = planeVector 5 (x 1) 1
    rw [planeVector_one_coord]

private theorem stepNaturalBoundary_eq_image (A : ℝ) :
    (example_3_1_2 A).naturalBoundary = planeVector 5 '' Ioo (-1 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨x 1, hy, (step_eq_rightVector hx).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨planeVector_zero_coord _ _, by rwa [planeVector_one_coord]⟩

/-- The closure of the step's physical open outlet is the entire vertical
segment at $x=5$ from $y=-1$ to $y=1$. -/
theorem stokesStep_naturalBoundary_closure (A : ℝ) :
    closure (example_3_1_2 A).naturalBoundary = {x : V | x 0 = 5 ∧ x 1 ∈ Icc (-1 : ℝ) 1} := by
  let S := stepAxisSegment 0 1 5 (-1) 1
  have hS : IsClosed S :=
    (isClosed_eq (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hsub : (example_3_1_2 A).naturalBoundary ⊆ S :=
    fun _ hx => ⟨hx.1, hx.2.1.le, hx.2.2.le⟩
  apply Set.Subset.antisymm (closure_minimal hsub hS)
  intro x hx
  rw [stepNaturalBoundary_eq_image]
  have hcont : Continuous (planeVector 5) := by unfold planeVector; fun_prop
  apply image_closure_subset_closure_image hcont
  refine ⟨x 1, ?_, ?_⟩
  · rw [closure_Ioo (by norm_num : (-1 : ℝ) < 1).ne]
    exact hx.2
  · exact (step_eq_rightVector hx.1).symm

set_option maxHeartbeats 3200000 in
-- Use each physical right side in the last column, including its endpoints.
/-- The closed auxiliary pressure outlet is covered by fitted exterior sides,
and the open physical outlet lies in the step frontier. -/
theorem stokesStepQ1Mesh_naturalOutletFitted {m : ℕ} (hm : 0 < m) (A : ℝ) :
    (example_3_1_2 A).naturalBoundary ⊆ frontier stepDomain ∧
      stokesRectangleEssentialBoundaryFitted (stokesStepQ1Mesh hm)
        (closure (example_3_1_2 A).naturalBoundary) := by
  classical
  let M := stokesStepQ1Mesh hm
  let S := stepAxisSegment 0 1 5 (-1) 1
  let sides : Finset (StokesStepCell m × Fin 4) :=
    Finset.univ.filter fun e => (M.cells e.1).edge e.2 ⊆ S
  have hCover : S ⊆ M.essentialSides sides := by
    intro x hx
    have hx0 : x 0 = stepCoord m (6 * m) := hx.1.trans (stepCoord_right hm).symm
    have hx1 : x 1 ∈ Icc (stepCoord m 0) (stepCoord m (2 * m)) := by
      simpa only [stepCoord_zero, stepCoord_top hm]
        using (show x 1 ∈ Icc (-1 : ℝ) 1 from hx.2)
    obtain ⟨j, _, hj, hxj⟩ := stepCoord_exists_closed_cell hm (by omega) hx1
    have hi : 6 * m - 1 + 1 = 6 * m := by omega
    let c : StokesStepCell m :=
      ⟨(⟨6 * m - 1, by omega⟩, ⟨j, hj⟩), Or.inl (show m ≤ 6 * m - 1 by omega)⟩
    have hedge : (M.cells c).edge 1 =
        segment ℝ (stokesStepVertex m (6 * m) j) (stokesStepVertex m (6 * m) (j + 1)) := by
      change (stokesStepRectangle hm c).edge 1 = _
      simp [c, PoissonRectangle.edge, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
        stokesStepRectangle_vertex, hi]
    have hmono := (stepCoord_strictMono hm).monotone
    have hV (l : ℕ) (hl : l ≤ 2 * m) : stokesStepVertex m (6 * m) l ∈ S := by
      simp only [S, stepAxisSegment, mem_ofPred_eq, stokesStepVertex,
        planeVector_zero_coord, planeVector_one_coord]
      change stepCoord m (6 * m) = 5 ∧ -1 ≤ stepCoord m l ∧ stepCoord m l ≤ 1
      exact ⟨stepCoord_right hm, (stepCoord_zero m).symm ▸ hmono (Nat.zero_le l),
        stepCoord_top hm ▸ hmono hl⟩
    have he : (M.cells c).edge 1 ⊆ S := by
      rw [hedge]
      exact (stepAxisSegment_convex 0 1 5 (-1) 1).segment_subset
        (hV j hj.le) (hV (j + 1) (by omega))
    exact mem_iUnion₂.mpr ⟨(c, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩,
      hedge.symm ▸ step_vsegment hm hx0 hxj⟩
  have hSide : M.essentialSides sides ⊆ frontier stepDomain ∩ S := by
    intro x hx
    obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
    have hS : x ∈ S := (Finset.mem_filter.mp he).2 hx
    have hcl : x ∈ closure stepDomain :=
      closure_mono (M.cell_le e.1) ((M.cells e.1).edge_subset_closure_cell e.2 hx)
    refine ⟨?_, hS⟩
    rw [isOpen_stepDomain.frontier_eq]
    refine ⟨hcl, fun h => ?_⟩
    exact h.1.1.2.ne hS.1
  rw [stokesStep_naturalBoundary_closure]
  exact ⟨fun _ hx => (hSide (hCover ⟨hx.1, hx.2.1.le, hx.2.2.le⟩)).1,
    ⟨sides, Set.Subset.antisymm hSide fun _ hx => hCover hx.2⟩⟩

/-- Closing the physical open outlet changes only two arclength-null endpoints. -/
theorem stokesStep_naturalBoundary_closure_ae_eq (A : ℝ) :
    closure (example_3_1_2 A).naturalBoundary =ᵐ[stokesStepBoundaryData.σ]
      (example_3_1_2 A).naturalBoundary := by
  rw [ae_eq_set]
  refine ⟨?_, measure_mono_null (fun _ hx => hx.2 (subset_closure hx.1)) measure_empty⟩
  rw [stokesStep_naturalBoundary_closure]
  have hsubset :
      {x : V | x 0 = 5 ∧ x 1 ∈ Icc (-1 : ℝ) 1} \ (example_3_1_2 A).naturalBoundary ⊆
        ({planeVector 5 (-1)} : Set V) ∪ {planeVector 5 1} := by
    rintro x ⟨⟨hx, hlo, hup⟩, h⟩
    by_cases hl : x 1 = -1
    · left
      exact (step_eq_rightVector hx).trans (congrArg (planeVector 5) hl)
    · right
      have hu : x 1 = 1 := by
        by_contra hn
        exact h ⟨hx, lt_of_le_of_ne hlo (Ne.symm hl), lt_of_le_of_ne hup hn⟩
      exact (step_eq_rightVector hx).trans (congrArg (planeVector 5) hu)
  apply measure_mono_null hsubset
  have hσ : stokesStepBoundaryData.σ = μH[1].restrict (frontier stepDomain) :=
    stokesStepDomain_isLipschitzDomain.boundaryData_σ_eq_restrict_hausdorffArclength
      (Ω := stokesStepOpenDomain) stokesStepDomain_bounded
  rw [hσ]
  let μ : Measure V := μH[1]
  have : NullSingletonClass μ := Measure.nullSingletonClass_hausdorff V (by norm_num)
  have hnull : μ (({planeVector 5 (-1)} : Set V) ∪ {planeVector 5 1}) = 0 :=
    measure_union_null (measure_singleton _) (measure_singleton _)
  rw [Measure.restrict_apply (by measurability)]
  exact measure_mono_null inter_subset_left hnull

end

end ElmanSilvesterWathen.Chapter03
