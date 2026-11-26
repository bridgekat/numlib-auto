/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTensorGrid

/-! # Affine Cartesian brick cells from consecutive physical knots -/

namespace ElmanSilvesterWathen.Chapter03.StokesBrickKnotGeometry

open Chapter01 Chapter08 EuclideanSpace Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {nx ny nz : ℕ} (knot : Fin 3 → ℕ → ℝ)
local notation "J" => StokesBrickFineTensorIndex nx ny nz
local notation "nc" => stokesBrickFineTensorCount nx ny nz
local notation "ix[" i "," k "]" => stokesBrickFineTensorCoord i k

/-- The physical domain lies between the first and last knots. -/
def domain (nx ny nz : ℕ) : Opens V :=
  axisBox (fun k => knot k 0) (fun k => knot k (stokesBrickFineTensorCount nx ny nz k))

/-- A physical brick's lower knot in each coordinate. -/
def lower (i : J) (k : Fin 3) : ℝ := knot k (ix[i, k])

/-- A physical brick's upper knot in each coordinate. -/
def upper (i : J) (k : Fin 3) : ℝ := knot k (ix[i, k] + 1)

/-- The length of the physical knot interval. -/
def width (i : J) (k : Fin 3) : ℝ := upper knot i k - lower knot i k

variable (h : ∀ k, StrictMonoOn (knot k) (Iic (stokesBrickFineTensorCount nx ny nz k)))

include h in
/-- A cell between consecutive strictly ordered knots has positive width. -/
theorem width_pos (i : J) (k : Fin 3) : 0 < width knot i k :=
  sub_pos.2 (h k (Nat.le_of_lt (stokesBrickFineTensorCoord_lt i k))
    (stokesBrickFineTensorCoord_lt i k) (Nat.lt_succ_self _))

/-- The linear chart scales each reference axis by one half of the physical width. -/
def linear (i : J) : V ≃L[ℝ] V :=
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  (e.trans ((LinearEquiv.piCongrRight fun k =>
    LinearEquiv.smulOfNeZero ℝ ℝ (width knot i k / 2)
      (div_pos (width_pos knot h i k) (by norm_num)).ne').trans e.symm)).toContinuousLinearEquiv

/-- The chart translates by the physical midpoint in each coordinate. -/
def origin (i : J) : V := WithLp.toLp 2 fun k => (lower knot i k + upper knot i k) / 2

/-- The inverse chart is the fitted Cartesian coordinate map. -/
theorem coords_eq (i : J) (x : V) (k : Fin 3) :
    poissonBrickCoords (linear knot h i) (origin knot i) x k =
      2 * ((x k - lower knot i k) / width knot i k) - 1 := by
  let w := width knot i k
  let z := poissonBrickCoords (linear knot h i) (origin knot i) x k
  have hw : 0 < w := width_pos knot h i k
  have he := congrArg (fun y : V => y k)
    ((linear knot h i).apply_symm_apply (x - origin knot i))
  change w / 2 * z = x k - (lower knot i k + upper knot i k) / 2 at he
  have hw' : w = upper knot i k - lower knot i k := rfl
  have ht : (x k - lower knot i k) / w = (z + 1) / 2 := by
    apply (div_eq_iff hw.ne').2
    nlinarith only [he, hw']
  change z = 2 * ((x k - lower knot i k) / w) - 1
  rw [ht]
  ring

/-- A reference side is exactly its physical endpoint plane. -/
theorem coord_endpoint_iff (i : J) (x : V) (k : Fin 3) (b : Bool) :
    poissonBrickCoords (linear knot h i) (origin knot i) x k = poissonBrickEndpoint b ↔
      x k = if b then upper knot i k else lower knot i k := by
  have hw := (width_pos knot h i k).ne'
  rw [coords_eq, poissonBrickEndpoint]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    constructor
    · intro he
      have hz : (x k - lower knot i k) / width knot i k = 0 := by linarith only [he]
      have hs := (div_eq_iff hw).1 hz
      linarith only [hs]
    · intro he
      rw [he, sub_self, zero_div]
      norm_num
  · simp only [ite_true]
    constructor
    · intro he
      have ho : (x k - lower knot i k) / width knot i k = 1 := by linarith only [he]
      have hs := (div_eq_iff hw).1 ho
      dsimp only [width] at hs
      linarith only [hs]
    · intro he
      rw [he, ← show width knot i k = upper knot i k - lower knot i k from rfl, div_self hw]
      norm_num

/-- The actual affine cell has the prescribed open coordinate intervals. -/
theorem affine_eq_axisBox (i : J) :
    poissonAffineBrick (linear knot h i) (origin knot i) =
      axisBox (lower knot i) (upper knot i) := by
  ext x
  rw [poissonAffineBrick]
  change (linear knot h i).symm x + -(linear knot h i).symm (origin knot i) ∈
    (poissonReferenceBrick : Set V) ↔ x ∈ (axisBox (lower knot i) (upper knot i) : Set V)
  rw [← map_neg, ← map_add, ← sub_eq_add_neg, poissonReferenceBrick]
  have hbox {a b : Fin 3 → ℝ} {y : V} :
      y ∈ (axisBox a b : Set V) ↔ ∀ k, a k < y k ∧ y k < b k := mem_axisBox
  simp only [hbox]
  change (∀ k, -1 < poissonBrickCoords (linear knot h i) (origin knot i) x k ∧
      poissonBrickCoords (linear knot h i) (origin knot i) x k < 1) ↔
    ∀ k, lower knot i k < x k ∧ x k < upper knot i k
  simp_rw [coords_eq]
  constructor
  · intro hx k
    have he := hx k
    have h₀ : 0 < (x k - lower knot i k) / width knot i k := by linarith only [he.1]
    have h₁ : (x k - lower knot i k) / width knot i k < 1 := by linarith only [he.2]
    refine ⟨sub_pos.1 ((div_pos_iff_of_pos_right (width_pos knot h i k)).1 h₀), ?_⟩
    have hh := (div_lt_iff₀ (width_pos knot h i k)).1 h₁
    dsimp only [width] at hh
    linarith only [hh]
  · intro hx k
    have h₀ := div_pos (sub_pos.2 (hx k).1) (width_pos knot h i k)
    have h₁ : (x k - lower knot i k) / width knot i k < 1 :=
      (div_lt_iff₀ (width_pos knot h i k)).2 (by
        dsimp only [width]; linarith only [(hx k).2])
    exact ⟨by linarith only [h₀], by linarith only [h₁]⟩

/-- The closed physical brick is exactly the product of its closed knot intervals. -/
theorem mem_closed_cell_iff (i : J) (x : V) :
    x ∈ closure (poissonAffineBrick (linear knot h i) (origin knot i) : Set V) ↔
      ∀ k, x k ∈ Icc (lower knot i k) (upper knot i k) := by
  rw [affine_eq_axisBox]
  exact mem_closure_axisBox_iff _ _ (fun k => sub_pos.1 (width_pos knot h i k))

private theorem successive_interval {f : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    (hf : StrictMonoOn f (Iic n)) {x : ℝ} (hx : x ∈ Icc (f 0) (f n)) :
    ∃ i : Fin n, x ∈ Icc (f i.val) (f (i.val + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hx' : f n ≤ x
    · exact ⟨⟨n, Nat.lt_succ_self _⟩, hx', hx.2⟩
    · have hpos : 0 < n := by
        by_contra hn₀
        have he : n = 0 := by omega
        exact hx' (he.symm ▸ hx.1)
      have hs : StrictMonoOn f (Iic n) := hf.mono (Iic_subset_Iic.2 (Nat.le_succ n))
      obtain ⟨i, hi⟩ := ih hpos hs ⟨hx.1, le_of_lt (lt_of_not_ge hx')⟩
      exact ⟨i.castSucc, hi⟩

/-- Every point of the closed domain lies in an actual closed Cartesian brick. -/
theorem exists_mem_closed_cell (hcount : ∀ k, 0 < nc k) {x : V}
    (hx : x ∈ closure (domain knot nx ny nz : Set V)) :
    ∃ i : J, x ∈ closure (poissonAffineBrick (linear knot h i) (origin knot i) : Set V) := by
  have hbound : ∀ k, knot k 0 < knot k (nc k) :=
    fun k => h k (Nat.zero_le _) (Set.mem_Iic.2 le_rfl) (hcount k)
  have hx' := (mem_closure_axisBox_iff _ _ hbound).1 hx
  choose a ha using fun k => successive_interval (hcount k) (h k) (hx' k)
  let i : J := (a 0, a 1, a 2)
  refine ⟨i, (mem_closed_cell_iff knot h i x).2 fun k => ?_⟩
  have he : ix[i, k] = (a k).val := by fin_cases k <;> rfl
  simpa only [lower, upper, he] using ha k

end
end ElmanSilvesterWathen.Chapter03.StokesBrickKnotGeometry
