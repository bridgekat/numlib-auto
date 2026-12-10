/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.Section04

/-!
# Elman, Silvester and Wathen, Chapter 2: The local MINRES recurrence

Algorithm 2.4 advances with the current and previous Lanczos vectors, the two previous search
directions and Givens rotations, and one matrix-vector product per active column. This material
accompanies Chapter 2 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter02

open Krylov Matrix
open scoped RealInnerProductSpace

variable {n : ℕ}
local notation "Vec" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "L" => Matrix.toEuclideanLin

/-- The state of Algorithm 2.4, including the two Lanczos vectors,
two search directions, and two rotations needed for the next column. -/
structure MinresLocalState (n : ℕ) where
  result : MinresGivensState n
  previousVec : EuclideanSpace ℝ (Fin n)
  vec : EuclideanSpace ℝ (Fin n)
  gamma : ℝ
  olderDir : EuclideanSpace ℝ (Fin n)
  previousDir : EuclideanSpace ℝ (Fin n)
  olderCos : ℝ
  olderSin : ℝ
  previousCos : ℝ
  previousSin : ℝ

private noncomputable def MinresLocalState.advance (s : MinresLocalState n)
    (result : MinresGivensState n) (v : Vec) (γ : ℝ) (p : Vec) (c t : ℝ) :
    MinresLocalState n :=
  ⟨result, s.vec, v, γ, s.previousDir, p, s.previousCos, s.previousSin, c, t⟩

private noncomputable def MinresLocalState.unrotatedDiag (s : MinresLocalState n)
    (δ : ℝ) : ℝ :=
  s.previousCos * δ - s.olderCos * s.previousSin * s.gamma

private noncomputable def MinresLocalState.upperBand (s : MinresLocalState n) (δ : ℝ) : ℝ :=
  s.previousSin * δ + s.olderCos * s.previousCos * s.gamma

private noncomputable def MinresLocalState.secondUpperBand (s : MinresLocalState n) : ℝ :=
  s.olderSin * s.gamma

private noncomputable def MinresLocalState.directionNumerator (s : MinresLocalState n)
    (δ : ℝ) : Vec :=
  s.vec - s.secondUpperBand • s.olderDir - s.upperBand δ • s.previousDir

/-- One column of Algorithm 2.4 with a single application of the matrix.
A zero residual or a flagged QR failure preserves the state. A new zero QR
pivot preserves the iterate and sets the breakdown flag. -/
noncomputable def minresLocalStep (A : Mat) (s : MinresLocalState n) : MinresLocalState n :=
  if s.result.qrBreakdown = true ∨ s.result.eta = 0 then s
  else
    let av := L A s.vec
    let δ := ⟪av, s.vec⟫
    let remainder := av - δ • s.vec - s.gamma • s.previousVec
    let γ := ‖remainder‖
    let a := s.unrotatedDiag δ
    let ρ := Real.sqrt (a ^ 2 + γ ^ 2)
    if ρ = 0 then { s with result := { s.result with qrBreakdown := true } }
    else
      let c := a / ρ
      let t := γ / ρ
      let p := ρ⁻¹ • s.directionNumerator δ
      s.advance ⟨s.result.x + (c * s.result.eta) • p, -t * s.result.eta, false⟩
        (γ⁻¹ • remainder) γ p c t

/-- **Algorithm 2.4** of [elman2014finite], storing only the state used by the
next iteration. The first Lanczos vector is the normalized initial residual. -/
noncomputable def minresLocalState (A : Mat) (b x₀ : Vec) : ℕ → MinresLocalState n
  | 0 =>
    let r₀ := b - L A x₀
    ⟨⟨x₀, ‖r₀‖, false⟩, 0, ‖r₀‖⁻¹ • r₀, 0, 0, 0, 1, 0, 1, 0⟩
  | j + 1 => minresLocalStep A (minresLocalState A b x₀ j)

section Correctness

variable (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : EuclideanSpace ℝ (Fin n))
local notation "r₀" => b - L A x₀
local notation "H" => Arnoldi.coeff (L A) r₀
local notation "δ" => Lanczos.alpha (L A) r₀
local notation "γ" => Lanczos.beta (L A) r₀

private noncomputable def referenceState : ℕ → MinresLocalState n
  | 0 => ⟨algorithm_2_4 A b x₀ 0, 0, poissonLanczos A r₀ 0, 0, 0, 0, 1, 0, 1, 0⟩
  | j + 1 =>
    (referenceState j).advance (algorithm_2_4 A b x₀ (j + 1))
      (poissonLanczos A r₀ (j + 1)) (γ j) (minresGivensDirection A b x₀ j)
      (givensC H j) (givensS H j)

private theorem referenceState_result (j : ℕ) :
    (referenceState A b x₀ j).result = algorithm_2_4 A b x₀ j := by cases j <;> rfl

private theorem referenceState_vec (j : ℕ) :
    (referenceState A b x₀ j).vec = poissonLanczos A r₀ j := by cases j <;> rfl

private theorem local_initial_eq_reference :
    minresLocalState A b x₀ 0 = referenceState A b x₀ 0 := by
  have h : poissonLanczos A r₀ 0 = ‖r₀‖⁻¹ • r₀ := by
    by_cases h₀ : r₀ = 0
    · simp only [h₀, smul_zero]
      apply (Arnoldi.vec_eq_zero_iff (L A) (0 : Vec) 0).2
      rw [grade_zero]
    · exact Arnoldi.vec_zero (L A) r₀ h₀
  simp only [minresLocalState, referenceState, algorithm_2_4, h]

private theorem local_remainder_eq (hA : (L A).IsSymmetric) (j : ℕ) :
    let s := referenceState A b x₀ j
    L A s.vec - δ j • s.vec - s.gamma • s.previousVec = Arnoldi.w (L A) r₀ j := by
  dsimp only
  rw [Arnoldi.w_eq_norm_smul_vec]
  change _ = γ j • poissonLanczos A r₀ (j + 1)
  cases j with
  | zero =>
    change L A (poissonLanczos A r₀ 0) - δ 0 • poissonLanczos A r₀ 0 -
      (0 : ℝ) • (0 : Vec) = _
    rw [poissonLanczos_recurrence_zero A r₀ hA]
    simp
  | succ j =>
    change L A (poissonLanczos A r₀ (j + 1)) - δ (j + 1) • poissonLanczos A r₀ (j + 1) -
      γ j • (referenceState A b x₀ j).vec = _
    rw [referenceState_vec, poissonLanczos_recurrence_succ A r₀ hA]
    abel

private theorem local_diag_eq (hA : (L A).IsSymmetric) (j : ℕ) :
    (referenceState A b x₀ j).unrotatedDiag (δ j) = rotated H j j j := by
  match j with
  | 0 => simpa [referenceState, MinresLocalState.unrotatedDiag] using
      (minres_rotated_bands_initial A b x₀ hA).1.symm
  | 1 => simpa [referenceState, MinresLocalState.advance, MinresLocalState.unrotatedDiag] using
      (minres_rotated_bands_initial A b x₀ hA).2.2.symm
  | j + 2 => exact (minres_rotated_bands A b x₀ hA j).2.2.symm

private theorem local_direction_eq (hA : (L A).IsSymmetric) (j : ℕ) :
    (givensRho H j)⁻¹ • (referenceState A b x₀ j).directionNumerator (δ j) =
      minresGivensDirection A b x₀ j := by
  match j with
  | 0 => simp [referenceState, MinresLocalState.directionNumerator,
      MinresLocalState.secondUpperBand, MinresLocalState.upperBand, minresGivensDirection]
  | 1 =>
    have hb := (minres_rotated_bands_initial A b x₀ hA).2.1
    rw [minresGivensDirection, hb]
    simp [referenceState, MinresLocalState.advance, MinresLocalState.directionNumerator,
      MinresLocalState.secondUpperBand, MinresLocalState.upperBand]
  | j + 2 =>
    obtain ⟨hfar, hnear, _⟩ := minres_rotated_bands A b x₀ hA j
    rw [minresGivensDirection, hfar, hnear]
    rfl

private theorem local_step_reference (hA : (L A).IsSymmetric) (j : ℕ)
    (hactive : ¬ ((algorithm_2_4 A b x₀ j).qrBreakdown = true ∨
      (algorithm_2_4 A b x₀ j).eta = 0)) :
    minresLocalStep A (referenceState A b x₀ j) =
      if givensRho H j = 0 then
        { referenceState A b x₀ j with result := algorithm_2_4 A b x₀ (j + 1) }
      else referenceState A b x₀ (j + 1) := by
  have hn := local_remainder_eq A b x₀ hA j
  dsimp only at hn
  have hd : ⟪L A (referenceState A b x₀ j).vec, (referenceState A b x₀ j).vec⟫ = δ j := by
    rw [referenceState_vec, poissonLanczos_alpha]
  rw [minresLocalStep]
  dsimp only
  rw [ite_eq_right (by rwa [referenceState_result]), hd, hn, ← Lanczos.beta,
    local_diag_eq A b x₀ hA j, ← minres_rotated_pivot A b x₀ j]
  by_cases hp : givensRho H j = 0
  · rw [ite_eq_left hp, ite_eq_left hp]
    simp only [algorithm_2_4, ite_eq_right hactive, ite_eq_left hp, referenceState_result]
  · rw [ite_eq_right hp, ite_eq_right hp, local_direction_eq A b x₀ hA j]
    have hc : rotated H j j j / givensRho H j = givensC H j := rfl
    have hs : γ j / givensRho H j = givensS H j := (givensS_arnoldi_eq j).symm
    have hv : (γ j)⁻¹ • Arnoldi.w (L A) r₀ j = poissonLanczos A r₀ (j + 1) :=
      (Arnoldi.vec_succ_eq (L A) r₀ j).symm
    rw [hc, hs, hv]
    simp only [referenceState, algorithm_2_4, ite_eq_right hactive, ite_eq_right hp,
      referenceState_result]

/-- For symmetric input, the local implementation gives the same iterate,
signed residual estimate, and breakdown flag as Algorithm 2.4 in its banded
Givens form, for every requested iteration count. -/
theorem minres_localState_eq_algorithm_2_4 (hA : (L A).IsSymmetric) (j : ℕ) :
    (minresLocalState A b x₀ j).result = algorithm_2_4 A b x₀ j := by
  have h (j : ℕ) : (minresLocalState A b x₀ j).result = algorithm_2_4 A b x₀ j ∧
      (¬ ((algorithm_2_4 A b x₀ j).qrBreakdown = true ∨
        (algorithm_2_4 A b x₀ j).eta = 0) →
        minresLocalState A b x₀ j = referenceState A b x₀ j) := by
    induction j with
    | zero =>
      rw [local_initial_eq_reference, referenceState_result]
      exact ⟨rfl, fun _ => rfl⟩
    | succ j ih =>
      rcases ih with ⟨hout, hcache⟩
      by_cases hstop : (algorithm_2_4 A b x₀ j).qrBreakdown = true ∨
          (algorithm_2_4 A b x₀ j).eta = 0
      · have he : minresLocalState A b x₀ (j + 1) = minresLocalState A b x₀ j := by
          rw [minresLocalState, minresLocalStep, ite_eq_left (hout ▸ hstop)]
        have href : algorithm_2_4 A b x₀ (j + 1) = algorithm_2_4 A b x₀ j := by
          rw [algorithm_2_4, ite_eq_left hstop]
        exact ⟨he ▸ hout.trans href.symm, fun h => (h (href ▸ hstop)).elim⟩
      · rw [minresLocalState, hcache hstop, local_step_reference A b x₀ hA j hstop]
        split_ifs with hp
        · constructor
          · rfl
          · intro h
            have hbreak : (algorithm_2_4 A b x₀ (j + 1)).qrBreakdown = true := by
              rw [algorithm_2_4, ite_eq_right hstop, ite_eq_left hp]
            exact (h (Or.inl hbreak)).elim
        · exact ⟨referenceState_result A b x₀ _, fun _ => rfl⟩
  exact (h j).1

end Correctness

end ElmanSilvesterWathen.Chapter02
