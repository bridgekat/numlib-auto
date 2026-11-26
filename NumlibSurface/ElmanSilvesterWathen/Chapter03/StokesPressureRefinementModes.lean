/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedSquareSchurLower
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepSchurLower

/-! # Persistent low positive pressure modes under physical refinement -/

namespace ElmanSilvesterWathen.Chapter03

open Matrix

noncomputable section

local notation "Cells[" n "]" => Fin (n + 1) × Fin (n + 1)

set_option maxHeartbeats 1700000 in
-- The index counts omit the two exact null modes of the enclosed square.
/-- **Remark 3.31** of [elman2014finite]. Any fixed number of the lowest
positive pressure Schur eigenvalues become arbitrarily small on aligned
refinements of the enclosed square and on fitted refinements of the
backward-facing step. The enclosed indices follow the two exact zero
modes. The outflow step pencil has full positive pressure rank. -/
theorem remark_3_31 {k : ℕ} (hk : 0 < k) {τ : ℝ} (hτ : 0 < τ) (m₀ : ℕ) :
    (∃ r : ℕ, m₀ ≤ r ∧ 0 < r ∧
      let n := (k + 1) * (4 * r) - 1
      let h : ℝ := 1 / ((n : ℝ) + 1)
      let hS := stokesPressureSchur_posSemidef (stokesQ1P0SquareVelocity_posDef n)
        (stokesQ1P0SquareDivergence n h)
      let hQ : (stokesQ1P0SquareMass n h).PosDef :=
        Matrix.PosDef.one.smul (by dsimp only [h]; positivity)
      ∃ i : Fin (Fintype.card Cells[n]), i.val + (k + 2) = Fintype.card Cells[n] ∧
        ∀ j, i ≤ j → j.val + 2 < Fintype.card Cells[n] →
          h ^ 2 / 200 ≤ pencilEigenvalues hS.1 hQ j ∧ pencilEigenvalues hS.1 hQ j < τ) ∧
    (∃ m : ℕ, m₀ ≤ m ∧ ∃ hm : 2 ≤ m,
      let hS := stokesStepSchur_posDef hm
      let hQ : (stokesStepPressureMass m).PosDef :=
        Matrix.PosDef.one.smul (by unfold stokesStepWidth; positivity)
      ∃ i : Fin (Fintype.card (StokesStepCell m)),
        i.val + k = Fintype.card (StokesStepCell m) ∧
          ∀ j, i ≤ j → pencilEigenvalues hS.1 hQ j < τ) := by
  refine ⟨?_, remark_3_31_step_no_fixed_index_gap hk hτ m₀⟩
  let d := (3 / 2 : ℝ) / τ
  obtain ⟨r, hr⟩ := exists_nat_gt (max (m₀ : ℝ) (Real.sqrt d + 1))
  have hr₀ : m₀ ≤ r := by
    exact_mod_cast ((le_max_left _ _).trans hr.le : (m₀ : ℝ) ≤ (r : ℝ))
  have hrlarge : Real.sqrt d < (r : ℝ) := by
    linarith only [(le_max_right (m₀ : ℝ) (Real.sqrt d + 1)).trans_lt hr]
  have hrR : 0 < (r : ℝ) := (Real.sqrt_nonneg _).trans_lt hrlarge
  have hrN : 0 < r := by exact_mod_cast hrR
  refine ⟨r, hr₀, hrN, ?_⟩
  dsimp only
  let n := (k + 1) * (4 * r) - 1
  let h : ℝ := 1 / ((n : ℝ) + 1)
  have hgrid : n + 1 = (k + 1) * (4 * r) := by
    have hprod := Nat.mul_pos (Nat.succ_pos k) (Nat.mul_pos (by decide : 0 < 4) hrN)
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt hprod)
  obtain ⟨i, hi, hspec⟩ := remark_3_31_square_tentEnvelope_quadratic hgrid (by omega) hrN
  refine ⟨i, hi, fun j hj hn => ⟨(hspec j hj hn).1, (hspec j hj hn).2.trans_lt ?_⟩⟩
  have hsq : d < (r : ℝ) ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ d)]
    exact pow_lt_pow_left₀ hrlarge (Real.sqrt_nonneg _) (by decide)
  have hb : (3 / 2 : ℝ) / (r : ℝ) ^ 2 < τ := by
    apply (div_lt_iff₀ (pow_pos hrR 2)).2
    have h := (div_lt_iff₀ hτ).1 hsq
    linarith only [h]
  change 24 * ((k + 1 : ℕ) : ℝ) ^ 2 * h ^ 2 < τ
  have hreal : (n : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) * (4 * (r : ℝ)) := by exact_mod_cast hgrid
  have he : 24 * ((k + 1 : ℕ) : ℝ) ^ 2 * h ^ 2 = (3 / 2 : ℝ) / (r : ℝ) ^ 2 := by
    dsimp only [h]
    rw [hreal]
    field_simp [show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity, hrR.ne']
    ring
  exact he.trans_lt hb

end

end ElmanSilvesterWathen.Chapter03
