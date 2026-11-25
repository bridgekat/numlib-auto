/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.CubicalStokesPressure

/-! # Exact pressure nullity on a congruent cubical Stokes grid -/

namespace ElmanSilvesterWathen.Chapter03

open Matrix
open scoped Matrix

noncomputable section

variable {n : ℕ}

local notation "C" => Fin (n + 2)
local notation "N" => Fin (n + 1)
local notation "P" => C × C × C → ℝ

private def yzSlice (p : P) (i : C) (j k : N) : ℝ :=
  p (i, j.castSucc, k.castSucc) + p (i, j.succ, k.castSucc) +
    p (i, j.castSucc, k.succ) + p (i, j.succ, k.succ)

private def xzSlice (p : P) (j : C) (i k : N) : ℝ :=
  p (i.castSucc, j, k.castSucc) + p (i.succ, j, k.castSucc) +
    p (i.castSucc, j, k.succ) + p (i.succ, j, k.succ)

private def xySlice (p : P) (k : C) (i j : N) : ℝ :=
  p (i.castSucc, j.castSucc, k) + p (i.succ, j.castSucc, k) +
    p (i.castSucc, j.succ, k) + p (i.succ, j.succ, k)

private theorem equalAdjacentSlices {h : ℝ} (hh : 0 < h) (p : P)
    (hp : stokesCubicalPressureOperator n h p = 0) (i j k : N) :
    yzSlice p i.succ j k = yzSlice p i.castSucc j k ∧
    xzSlice p j.succ i k = xzSlice p j.castSucc i k ∧
    xySlice p k.succ i j = xySlice p k.castSucc i j := by
  have hrow (a : Fin 3) :
      stokesBrickPressureModes (Fin.castLE (by decide : 4 ≤ 8) a.succ) ⬝ᵥ
        (p ∘ stokesCubicalAdjacentCells (i, j, k)) = 0 := by
    have hz := congrFun (congrFun hp (i, j, k)) a
    change stokesBrickMacroelementPressureRows (fun _ => h) _ a = 0 at hz
    rw [stokesBrickMacroelementPressureRows_eq _ (fun _ => hh)] at hz
    refine (mul_eq_zero.mp hz).resolve_left (ne_of_gt ?_)
    exact div_pos (Finset.prod_pos fun _ _ => hh) (by norm_num)
  have h₁ := hrow 0
  have h₂ := hrow 1
  have h₃ := hrow 2
  norm_num [dotProduct, stokesBrickPressureModes, stokesCubicalAdjacentCells,
    Fin.sum_univ_succ, Function.comp_apply] at h₁ h₂ h₃
  exact ⟨by unfold yzSlice; linarith only [h₁], by unfold xzSlice; linarith only [h₂],
    by unfold xySlice; linarith only [h₃]⟩

private theorem const_of_adjacent_const {m : ℕ} (q : Fin (m + 1) → ℝ)
    (hq : ∀ i : Fin m, q i.succ = q i.castSucc) (i : Fin (m + 1)) : q i = q 0 :=
  Fin.induction rfl (fun i hi => (hq i).trans hi) i

private def cubeSum (p : P) (i j k : N) : ℝ :=
  yzSlice p i.castSucc j k + yzSlice p i.succ j k

private theorem cubeSum_eq_xz (p : P) (i j k : N) :
    cubeSum p i j k = xzSlice p j.castSucc i k + xzSlice p j.succ i k := by
  unfold cubeSum yzSlice xzSlice
  ring

private theorem cubeSum_eq_xy (p : P) (i j k : N) :
    cubeSum p i j k = xySlice p k.castSucc i j + xySlice p k.succ i j := by
  unfold cubeSum yzSlice xySlice
  ring

private theorem slice_sum_eq {h : ℝ} (hh : 0 < h) (p : P)
    (hp : stokesCubicalPressureOperator n h p = 0) :
    ∃ s : ℝ, (∀ (i : C) (j k : N), yzSlice p i j k = s) ∧
      (∀ (j : C) (i k : N), xzSlice p j i k = s) ∧
      (∀ (k : C) (i j : N), xySlice p k i j = s) := by
  have hyz (i : C) (j k : N) : yzSlice p i j k = yzSlice p 0 j k :=
    const_of_adjacent_const (fun i => yzSlice p i j k)
      (fun i => (equalAdjacentSlices hh p hp i j k).1) i
  have hxz (j : C) (i k : N) : xzSlice p j i k = xzSlice p 0 i k :=
    const_of_adjacent_const (fun j => xzSlice p j i k)
      (fun j => (equalAdjacentSlices hh p hp i j k).2.1) j
  have hxy (k : C) (i j : N) : xySlice p k i j = xySlice p 0 i j :=
    const_of_adjacent_const (fun k => xySlice p k i j)
      (fun k => (equalAdjacentSlices hh p hp i j k).2.2) k
  have h₁ (i j k : N) : cubeSum p i j k = 2 * yzSlice p 0 j k := by
    rw [cubeSum, hyz i.castSucc j k, hyz i.succ j k]
    ring
  have h₂ (i j k : N) : cubeSum p i j k = 2 * xzSlice p 0 i k := by
    rw [cubeSum_eq_xz, hxz j.castSucc i k, hxz j.succ i k]
    ring
  have h₃ (i j k : N) : cubeSum p i j k = 2 * xySlice p 0 i j := by
    rw [cubeSum_eq_xy, hxy k.castSucc i j, hxy k.succ i j]
    ring
  have hmean (i j k : N) : cubeSum p i j k = cubeSum p 0 0 0 :=
    (h₁ i j k).trans ((h₁ 0 j k).symm.trans
      ((h₂ 0 j k).trans ((h₂ 0 0 k).symm.trans
        ((h₃ 0 0 k).trans (h₃ 0 0 0).symm))))
  refine ⟨cubeSum p 0 0 0 / 2, ?_, ?_, ?_⟩
  · intro i j k
    rw [hyz]
    linarith only [h₁ 0 j k, hmean 0 j k]
  · intro j i k
    rw [hxz]
    linarith only [h₂ i 0 k, hmean i 0 k]
  · intro k i j
    rw [hxy]
    linarith only [h₃ i j 0, hmean i j 0]

private def mixedDifference (f : C → C → ℝ) (i j : N) : ℝ :=
  f i.castSucc j.castSucc - f i.succ j.castSucc -
    f i.castSucc j.succ + f i.succ j.succ

private theorem mixedDifference_eq_zero_separated (f : C → C → ℝ)
    (hf : ∀ i j, mixedDifference f i j = 0) (i j : C) :
    f i j = f i 0 + f 0 j - f 0 0 := by
  have h₁ (a : N) : f a.castSucc j - f a.succ j = f a.castSucc 0 - f a.succ 0 := by
    apply const_of_adjacent_const (fun b => f a.castSucc b - f a.succ b) (i := j)
    intro b
    have h := hf a b
    unfold mixedDifference at h
    linarith only [h]
  have h₂ : f i j - f i 0 = f 0 j - f 0 0 := by
    apply const_of_adjacent_const (fun a => f a j - f a 0) (i := i)
    intro a
    linarith only [h₁ a]
  linarith only [h₂]

private theorem stokesCubicalAlternatingSign_succ {k : ℕ} (i : Fin k) :
    stokesCubicalAlternatingSign i.succ = -stokesCubicalAlternatingSign i.castSucc := by
  simp [stokesCubicalAlternatingSign, Fin.val_succ, pow_succ]

private theorem stokesCubicalAlternatingSign_sq {k : ℕ} (i : Fin k) :
    stokesCubicalAlternatingSign i * stokesCubicalAlternatingSign i = 1 := by
  rw [stokesCubicalAlternatingSign, ← mul_pow]
  norm_num

/-- Every pressure in the cubical interior-node kernel has a constant term
and a sum of one-axis profiles multiplied by the three-axis alternating sign. -/
theorem stokesCubicalPressureOperator_ker_eq_range (h : ℝ) (hh : 0 < h) :
    LinearMap.ker (stokesCubicalPressureOperator n h) =
      LinearMap.range (stokesCubicalNullModes n) := by
  apply le_antisymm
  · intro p hp
    obtain ⟨s, hyz, hxz, hxy⟩ := slice_sum_eq hh p (LinearMap.mem_ker.mp hp)
    let c := s / 4
    let sign (i j k : C) := stokesCubicalAlternatingSign i * stokesCubicalAlternatingSign j *
      stokesCubicalAlternatingSign k
    let g (i j k : C) := sign i j k * (p (i, j, k) - c)
    have hdyz (i : C) (j k : N) : mixedDifference (g i) j k = 0 := by
      calc
        _ = sign i j.castSucc k.castSucc * (yzSlice p i j k - 4 * c) := by
          dsimp only [mixedDifference, g, sign, yzSlice]
          simp only [stokesCubicalAlternatingSign_succ]
          ring
        _ = 0 := by rw [hyz]; dsimp only [c]; ring
    have hdxz (j : C) (i k : N) : mixedDifference (fun i k => g i j k) i k = 0 := by
      calc
        _ = sign i.castSucc j k.castSucc * (xzSlice p j i k - 4 * c) := by
          dsimp only [mixedDifference, g, sign, xzSlice]
          simp only [stokesCubicalAlternatingSign_succ]
          ring
        _ = 0 := by rw [hxz]; dsimp only [c]; ring
    have hdxy (k : C) (i j : N) : mixedDifference (fun i j => g i j k) i j = 0 := by
      calc
        _ = sign i.castSucc j.castSucc k * (xySlice p k i j - 4 * c) := by
          dsimp only [mixedDifference, g, sign, xySlice]
          simp only [stokesCubicalAlternatingSign_succ]
          ring
        _ = 0 := by rw [hxy]; dsimp only [c]; ring
    have hsep (i j k : C) : g i j k = g i 0 0 + g 0 j 0 + g 0 0 k - 2 * g 0 0 0 := by
      have h₁ := mixedDifference_eq_zero_separated (fun i j => g i j k) (hdxy k) i j
      have h₂ := mixedDifference_eq_zero_separated (fun i k => g i 0 k) (hdxz 0) i k
      have h₃ := mixedDifference_eq_zero_separated (g 0) (hdyz 0) j k
      linarith only [h₁, h₂, h₃]
    let coeff : (Bool ⊕ (Fin 3 × N)) → ℝ
      | .inl false => c
      | .inl true => g 0 0 0
      | .inr (a, r) => (![g r.succ 0 0, g 0 r.succ 0, g 0 0 r.succ] : Fin 3 → ℝ) a - g 0 0 0
    refine ⟨coeff, ?_⟩
    have hprofile (f : C → ℝ) (i : C) :
        Fin.cases 0 (fun r => f r.succ - f 0) i = f i - f 0 := by
      refine Fin.cases ?_ (fun r => ?_) i
      · simp
      · rfl
    funext v
    rcases v with ⟨i, j, k⟩
    change c + sign i j k * (g 0 0 0 +
      Fin.cases 0 (fun r => g r.succ 0 0 - g 0 0 0) i +
      Fin.cases 0 (fun r => g 0 r.succ 0 - g 0 0 0) j +
      Fin.cases 0 (fun r => g 0 0 r.succ - g 0 0 0) k) = p (i, j, k)
    rw [hprofile (fun i => g i 0 0), hprofile (fun j => g 0 j 0), hprofile (g 0 0)]
    have hs : sign i j k * sign i j k = 1 := by
      calc
        _ = (stokesCubicalAlternatingSign i * stokesCubicalAlternatingSign i) *
            (stokesCubicalAlternatingSign j * stokesCubicalAlternatingSign j) *
            (stokesCubicalAlternatingSign k * stokesCubicalAlternatingSign k) := by
          dsimp only [sign]
          ring
        _ = 1 := by simp only [stokesCubicalAlternatingSign_sq, mul_one]
    calc
      _ = c + sign i j k * g i j k := by rw [hsep i j k]; ring
      _ = _ := by dsimp only [g]; rw [← mul_assoc, hs, one_mul]; ring
  · rintro p ⟨c, rfl⟩
    exact LinearMap.mem_ker.mpr (funext fun v => funext fun a =>
      stokesCubicalPressureRows_nullModes n h hh c v a)

/-- The exact unstabilized pressure nullity on an enclosed congruent cube grid
with `k = n + 2` cells in each direction is `3 * k - 1`. -/
theorem stokesCubicalPressureOperator_finrank_ker (n : ℕ) (h : ℝ) (hh : 0 < h) :
    Module.finrank ℝ (LinearMap.ker (stokesCubicalPressureOperator n h)) = 3 * (n + 2) - 1 := by
  apply le_antisymm _ (stokesCubicalPressureOperator_finrank_ker_lower n h hh)
  rw [stokesCubicalPressureOperator_ker_eq_range h hh]
  have hu := (stokesCubicalNullModes n).finrank_range_le
  rw [Module.finrank_fintype_fun_eq_card] at hu
  have hc : Fintype.card (Bool ⊕ (Fin 3 × Fin (n + 1))) = 3 * (n + 2) - 1 := by
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]
    omega
  rwa [hc] at hu

end
end ElmanSilvesterWathen.Chapter03
