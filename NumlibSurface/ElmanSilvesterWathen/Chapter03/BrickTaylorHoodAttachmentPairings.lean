/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodAppend
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPhysicalRows
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPlateAssembly

/-! # Physical interpretation of the three-dimensional attachment pressure -/

namespace ElmanSilvesterWathen.Chapter03

open EuclideanSpace MeasureTheory Set TopologicalSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The physical interval velocity shapes interpolate the three quadratic nodes. -/
theorem stokesUnitP2Polynomial_eval_node (a i : Fin 3) :
    (stokesUnitP2Polynomial a).eval (stokesUnitIntervalQ2Node i) =
      if a = i then 1 else 0 := by
  fin_cases a <;> fin_cases i <;> norm_num [stokesUnitP2Polynomial, stokesUnitIntervalQ2Node]

/-- The normalized cell entry agrees with the actual weak derivative pairing
of the tensor basis, with the common factor `6³`. -/
theorem stokesUnitBrickQ2Q1PressureRow_eq_pairings (a : Fin 3 → Fin 3) (j : Fin 3)
    (p : (Fin 3 → Fin 2) → ℝ) :
    stokesUnitBrickQ2Q1PressureRow a j p = 216 * ∑ b, p b *
      (∫ x in (axisBox (d := 3) (fun _ => 0) (fun _ => 1) : Set V),
        fderiv ℝ (stokesUnitBrickQ2Shape a) x (EuclideanSpace.single j 1) *
          stokesUnitBrickQ1Shape b x) := by
  classical
  rw [stokesUnitBrickQ2Q1PressureRow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [stokesUnitBrickQ2Q1Pairing, Finset.prod_div_distrib, Finset.prod_const]
  have hcard : (Finset.univ.erase j).card = 2 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  rw [hcard, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [eq_self, ite_true]
  have ht : (∏ i ∈ Finset.univ.erase j,
      if i = j then stokesUnitP2P1Derivative (a i) (b i) else stokesUnitP2P1Mass (a i) (b i)) =
      ∏ i ∈ Finset.univ.erase j, stokesUnitP2P1Mass (a i) (b i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [ite_eq_right (Finset.mem_erase.mp hi).1]
  rw [ht]
  ring

/-- On the attached brick the continuous pressure is trilinear in the
physical translated coordinates. It vanishes on the attaching face. -/
theorem stokesBrickPlateAppendPressure_eq_on_attachedBrick (y : V) (hy : 0 ≤ y 0) :
    stokesBrickPlateAppendPressure (EuclideanSpace.single 0 1 + y) =
      y 0 * (1 - 2 * y 1) * (1 - 2 * y 2) := by
  simp [stokesBrickPlateAppendPressure, PiLp.add_apply, hy]

/-- The pressure is nonconstant on the actual patch interior. -/
theorem stokesBrickPlateAppendPressure_nonconstant :
    ¬ ∃ c : ℝ, ∀ x ∈ (stokesBrickPlateAppendDomain : Set V),
      stokesBrickPlateAppendPressure x = c := by
  let x : V := WithLp.toLp 2 (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ)
  let y : V := WithLp.toLp 2 (![3 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ)
  have hx : x ∈ axisBox (fun _ => 0) (![1, 2, 2] : Fin 3 → ℝ) := by
    apply mem_axisBox.2
    intro i
    fin_cases i <;> norm_num [x]
  have hy : y ∈ axisBox (fun _ => 0) (![2, 1, 1] : Fin 3 → ℝ) := by
    apply mem_axisBox.2
    intro i
    fin_cases i <;> norm_num [y]
  have hxd : x ∈ (stokesBrickPlateAppendDomain : Set V) := Or.inl hx
  have hyd : y ∈ (stokesBrickPlateAppendDomain : Set V) := Or.inr hy
  rintro ⟨c, hc⟩
  have hx' := hc x hxd
  have hy' := hc y hyd
  norm_num [x, y, stokesBrickPlateAppendPressure] at hx' hy'
  linarith only [hx', hy']

/-- **Problem 3.9** has a single-face attachment counterexample. The four-brick
plate has only the constant pressure mode, and the resulting five-brick patch
has the displayed nonconstant pressure in the entire free-node kernel. -/
theorem problem_3_9_single_face_append_counterexample :
    (∀ p : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ a i j, stokesBrickTaylorHoodPlateAssembledRow p a i j = 0) ↔
        ∃ c : ℝ, ∀ a i j, p a i j = c) ∧
    (¬ ∃ c : ℝ, ∀ x ∈ (stokesBrickPlateAppendDomain : Set V),
      stokesBrickPlateAppendPressure x = c) ∧
    (∀ x ∈ (stokesBrickPlateAppendDomain : Set V), ∀ j,
      stokesBrickPlateAppendPressureRow x j = 0) :=
  ⟨stokesBrickTaylorHoodPlateAssembled_kernel, stokesBrickPlateAppendPressure_nonconstant,
    stokesBrickPlateAppendPressureRow_eq_zero⟩

end
end ElmanSilvesterWathen.Chapter03
