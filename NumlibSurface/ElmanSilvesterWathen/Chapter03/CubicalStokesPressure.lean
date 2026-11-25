/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickMacroelementPressure

/-! # Alternating cell pressures on a uniform cubical Stokes grid -/

namespace ElmanSilvesterWathen.Chapter03

open Matrix
open scoped Matrix

noncomputable section

/-- The eight cells adjacent to an interior node, with the first coordinate
varying fastest. -/
def stokesCubicalAdjacentCells {n : ℕ} (v : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :
    Fin 8 → Fin (n + 2) × Fin (n + 2) × Fin (n + 2) :=
  ![(v.1.castSucc, v.2.1.castSucc, v.2.2.castSucc),
    (v.1.succ, v.2.1.castSucc, v.2.2.castSucc),
    (v.1.castSucc, v.2.1.succ, v.2.2.castSucc),
    (v.1.succ, v.2.1.succ, v.2.2.castSucc),
    (v.1.castSucc, v.2.1.castSucc, v.2.2.succ),
    (v.1.succ, v.2.1.castSucc, v.2.2.succ),
    (v.1.castSucc, v.2.1.succ, v.2.2.succ),
    (v.1.succ, v.2.1.succ, v.2.2.succ)]

/-- Each interior velocity node of the congruent cube grid has the physical
transpose-divergence row of its eight-brick patch. -/
def stokesCubicalPressureRows {n : ℕ} (h : ℝ)
    (p : Fin (n + 2) × Fin (n + 2) × Fin (n + 2) → ℝ)
    (v : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (a : Fin 3) : ℝ :=
  stokesBrickMacroelementPressureRows (fun _ => h) (p ∘ stokesCubicalAdjacentCells v) a

/-- The sign alternating over consecutive cell indices. -/
def stokesCubicalAlternatingSign {k : ℕ} (i : Fin k) : ℝ := (-1 : ℝ) ^ i.val

private theorem stokesCubicalAlternatingSign_ne_zero {k : ℕ} (i : Fin k) :
    stokesCubicalAlternatingSign i ≠ 0 :=
  pow_ne_zero _ (by norm_num)

/-- The constant and all separated modes alternating in at least two coordinates.
The additional profiles along individual coordinate axes have value zero at their first cells. -/
def stokesCubicalNullModes (n : ℕ) :
    ((Bool ⊕ (Fin 3 × Fin (n + 1))) → ℝ) →ₗ[ℝ]
      (Fin (n + 2) × Fin (n + 2) × Fin (n + 2) → ℝ) where
  toFun c := fun (i, j, k) => c (.inl false) +
    (stokesCubicalAlternatingSign i * stokesCubicalAlternatingSign j *
      stokesCubicalAlternatingSign k) *
      (c (.inl true) + Fin.cases 0 (fun r => c (.inr (0, r))) i +
        Fin.cases 0 (fun r => c (.inr (1, r))) j + Fin.cases 0 (fun r => c (.inr (2, r))) k)
  map_add' c d := by
    funext v
    rcases v with ⟨i, j, k⟩
    dsimp only [Pi.add_apply]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
      refine Fin.cases ?_ (fun k' => ?_) k <;>
      simp only [Fin.cases_zero, Fin.cases_succ] <;> ring
  map_smul' t c := by
    funext v
    rcases v with ⟨i, j, k⟩
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
      refine Fin.cases ?_ (fun k' => ?_) k <;>
      simp only [Fin.cases_zero, Fin.cases_succ] <;> ring

/-- The cell pressures in the separated family are invisible to all interior
velocity tests on the congruent cube grid. -/
theorem stokesCubicalPressureRows_nullModes (n : ℕ) (h : ℝ) (hh : 0 < h)
    (c : (Bool ⊕ (Fin 3 × Fin (n + 1))) → ℝ)
    (v : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (a : Fin 3) :
    stokesCubicalPressureRows h (stokesCubicalNullModes n c) v a = 0 := by
  rw [stokesCubicalPressureRows, stokesBrickMacroelementPressureRows_eq _ (fun _ => hh)]
  apply mul_eq_zero.mpr (Or.inr ?_)
  rcases v with ⟨i, j, k⟩
  fin_cases a <;>
    norm_num [dotProduct, stokesBrickPressureModes, stokesCubicalAdjacentCells,
      stokesCubicalNullModes, stokesCubicalAlternatingSign, Fin.sum_univ_succ, Fin.val_castSucc,
      Fin.val_succ, pow_succ] <;> ring

/-- The constant and all the separated alternating coefficients are uniquely
recoverable from the physical cell array. -/
theorem stokesCubicalNullModes_injective (n : ℕ) :
    Function.Injective (stokesCubicalNullModes n) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro c hz
  have h (i j k : Fin (n + 2)) : stokesCubicalNullModes n c (i, j, k) = 0 :=
    congrFun hz (i, j, k)
  have h000 := h 0 0 0
  have h100 := h ((0 : Fin (n + 1)).succ) 0 0
  have h010 := h 0 ((0 : Fin (n + 1)).succ) 0
  have h110 := h ((0 : Fin (n + 1)).succ) ((0 : Fin (n + 1)).succ) 0
  norm_num [stokesCubicalNullModes, stokesCubicalAlternatingSign, Fin.val_succ]
    at h000 h100 h010 h110
  have hc0 : c (.inl false) = 0 := by linarith only [h000, h100, h010, h110]
  have hc1 : c (.inl true) = 0 := by linarith only [h000, hc0]
  funext l
  change c l = 0
  rcases l with b | ⟨a, i⟩
  · cases b
    · exact hc0
    · exact hc1
  · fin_cases a
    · simpa [stokesCubicalNullModes, stokesCubicalAlternatingSign_ne_zero, hc0, hc1] using
        h i.succ 0 0
    · simpa [stokesCubicalNullModes, stokesCubicalAlternatingSign_ne_zero, hc0, hc1] using
        h 0 i.succ 0
    · simpa [stokesCubicalNullModes, stokesCubicalAlternatingSign_ne_zero, hc0, hc1] using
        h 0 0 i.succ

/-- The physical transpose-divergence map indexed by the interior nodes and
velocity components of a congruent cube grid. -/
def stokesCubicalPressureOperator (n : ℕ) (h : ℝ) :
    (Fin (n + 2) × Fin (n + 2) × Fin (n + 2) → ℝ) →ₗ[ℝ]
      (Fin (n + 1) × Fin (n + 1) × Fin (n + 1) → Fin 3 → ℝ) where
  toFun p := stokesCubicalPressureRows h p
  map_add' p q := by
    funext v a
    simp only [stokesCubicalPressureRows, stokesBrickMacroelementPressureRows, Pi.add_apply,
      Function.comp_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    funext v a
    simp only [stokesCubicalPressureRows, stokesBrickMacroelementPressureRows, Pi.smul_apply,
      RingHom.id_apply, Function.comp_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- On a uniform grid with `k = n + 2` cells along each direction, the
physical interior-node divergence transpose has at least `3 * k - 1`
independent pressure null modes. -/
theorem stokesCubicalPressureOperator_finrank_ker_lower (n : ℕ) (h : ℝ) (hh : 0 < h) :
    3 * (n + 2) - 1 ≤ Module.finrank ℝ (LinearMap.ker (stokesCubicalPressureOperator n h)) := by
  let F := (stokesCubicalNullModes n).codRestrict
    (LinearMap.ker (stokesCubicalPressureOperator n h))
    (fun c => LinearMap.mem_ker.mpr (funext fun v => funext fun a =>
      stokesCubicalPressureRows_nullModes n h hh c v a))
  have hF : Function.Injective F := fun c d he =>
    stokesCubicalNullModes_injective n (congrArg Subtype.val he)
  have hr := F.finrank_le_finrank_of_injective hF
  rw [Module.finrank_fintype_fun_eq_card] at hr
  have hc : Fintype.card (Bool ⊕ (Fin 3 × Fin (n + 1))) = 3 * (n + 2) - 1 := by
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]
    omega
  rwa [hc] at hr

end
end ElmanSilvesterWathen.Chapter03
