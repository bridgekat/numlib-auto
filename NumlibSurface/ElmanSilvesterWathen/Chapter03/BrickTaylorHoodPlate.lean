/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodMoments

/-! # The Taylor–Hood pressure kernel on a four-brick plate -/

namespace ElmanSilvesterWathen.Chapter03

open Matrix
open scoped Matrix

noncomputable section

/-- The sixfold interval mass assembly for two consecutive unit cells.
Rows use the three interior quadratic nodes, and columns use the three pressure vertices. -/
def stokesTwoCellP2P1Mass : Matrix (Fin 3) (Fin 3) ℝ := !![2, 2, 0; 0, 2, 0; 0, 2, 2]

/-- The sixfold velocity derivative assembly on the same two cells. -/
def stokesTwoCellP2P1Derivative : Matrix (Fin 3) (Fin 3) ℝ := !![4, -4, 0; 1, 0, -1; 0, 4, -4]

/-- The restriction of a free quadratic node on the two-cell interval to one cell.
Absence means that the global hat vanishes on that whole cell. -/
def stokesTwoCellQ2LocalNode (i : Fin 3) (c : Fin 2) : Option (Fin 3) :=
  (![![some 1, none], ![some 2, some 0], ![none, some 1]] : Fin 3 → Fin 2 → Option (Fin 3)) i c

/-- The two pressure vertices of a cell are consecutive global vertices. -/
def stokesTwoCellQ1Vertex (c b : Fin 2) : Fin 3 := ⟨c.val + b.val, by omega⟩

/-- Contribution of a global interior quadratic test on a specific unit cell. -/
def stokesTwoCellP2P1LocalMoment (A : Matrix (Fin 3) (Fin 2) ℝ)
    (i : Fin 3) (c b : Fin 2) : ℝ :=
  (stokesTwoCellQ2LocalNode i c).elim 0 (fun a => A a b)

/-- Assemble one of the interval pairings from the two local matrices. -/
def stokesTwoCellP2P1Assemble (A : Matrix (Fin 3) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∑ c : Fin 2, ∑ b : Fin 2,
    if stokesTwoCellQ1Vertex c b = j then stokesTwoCellP2P1LocalMoment A i c b else 0

/-- An assembled one-axis row regroups the local contributions by physical vertex. -/
theorem stokesTwoCellP2P1Assemble_apply (A : Matrix (Fin 3) (Fin 2) ℝ)
    (i : Fin 3) (p : Fin 3 → ℝ) :
    (∑ j, stokesTwoCellP2P1Assemble A i j * p j) =
      ∑ c : Fin 2, ∑ b : Fin 2,
        stokesTwoCellP2P1LocalMoment A i c b * p (stokesTwoCellQ1Vertex c b) := by
  simp only [stokesTwoCellP2P1Assemble, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp

/-- The two-cell tangential and derivative matrices use exactly the physical
unit interval moments on their two incidences. -/
theorem stokesTwoCellP2P1Assemble_eq :
    stokesTwoCellP2P1Assemble stokesUnitP2P1Mass = stokesTwoCellP2P1Mass ∧
      stokesTwoCellP2P1Assemble stokesUnitP2P1Derivative = stokesTwoCellP2P1Derivative := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [stokesTwoCellP2P1Assemble, stokesTwoCellQ1Vertex, stokesTwoCellQ2LocalNode,
      stokesTwoCellP2P1LocalMoment,
      stokesUnitP2P1Mass, stokesUnitP2P1Derivative, stokesTwoCellP2P1Mass,
      stokesTwoCellP2P1Derivative, Fin.sum_univ_two]

private def twoCellMassInverse : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, -1 / 2, 0; 0, 1 / 2, 0; 0, -1 / 2, 1 / 2]

private theorem twoCellMassInverse_mul : twoCellMassInverse * stokesTwoCellP2P1Mass = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [twoCellMassInverse, stokesTwoCellP2P1Mass, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem twoCellMass_mul_eq_zero {p : Matrix (Fin 3) (Fin 3) ℝ}
    (hp : stokesTwoCellP2P1Mass * p = 0) : p = 0 := by
  rw [← one_mul p, ← twoCellMassInverse_mul, mul_assoc, hp, mul_zero]

private theorem mul_twoCellMass_transpose_eq_zero {p : Matrix (Fin 3) (Fin 3) ℝ}
    (hp : p * stokesTwoCellP2P1Massᵀ = 0) : p = 0 := by
  have hh : stokesTwoCellP2P1Mass * pᵀ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hp
  simpa only [Matrix.transpose_transpose, Matrix.transpose_zero] using
    congrArg Matrix.transpose (twoCellMass_mul_eq_zero hh)

private theorem twoCellDerivative_mul_eq_zero_iff (p : Matrix (Fin 3) (Fin 3) ℝ) :
    stokesTwoCellP2P1Derivative * p = 0 ↔ ∀ i j, p i j = p 0 j := by
  constructor
  · intro hp i j
    have h0 := congrFun (congrFun hp (0 : Fin 3)) j
    have h2 := congrFun (congrFun hp (2 : Fin 3)) j
    norm_num [stokesTwoCellP2P1Derivative, Matrix.mul_apply, Fin.sum_univ_succ] at h0 h2
    fin_cases i
    · rfl
    · change p 1 j = p 0 j
      linarith only [h0]
    · change p 2 j = p 0 j
      linarith only [h0, h2]
  · intro hp
    ext i j
    fin_cases i <;>
      norm_num [stokesTwoCellP2P1Derivative, Matrix.mul_apply, Fin.sum_univ_succ, hp]

/-- The tensor pressure rows on a one-by-two-by-two plate. The three
matrices represent tests in the thin, first long, and second long directions.
A common nonzero multiplier absorbs the interval normalization. -/
def stokesBrickTaylorHoodPlatePressureRows (p : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) :
    Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![(4 : ℝ) • (stokesTwoCellP2P1Mass * (p 0 - p 1) * stokesTwoCellP2P1Massᵀ),
    (2 : ℝ) • (stokesTwoCellP2P1Derivative * (p 0 + p 1) * stokesTwoCellP2P1Massᵀ),
    (2 : ℝ) • (stokesTwoCellP2P1Mass * (p 0 + p 1) * stokesTwoCellP2P1Derivativeᵀ)]

/-- The tensor rows of the four-brick plate have precisely the constant pressure kernel. -/
theorem stokesBrickTaylorHoodPlatePressureRows_kernel
    (p : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) :
    stokesBrickTaylorHoodPlatePressureRows p = 0 ↔ ∃ c : ℝ, ∀ a i j, p a i j = c := by
  constructor
  · intro h
    have h₀ : stokesTwoCellP2P1Mass * (p 0 - p 1) * stokesTwoCellP2P1Massᵀ = 0 := by
      have hh : (4 : ℝ) • (stokesTwoCellP2P1Mass * (p 0 - p 1) * stokesTwoCellP2P1Massᵀ) = 0 :=
        congrFun h (0 : Fin 3)
      exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
    have h₁ : stokesTwoCellP2P1Derivative * (p 0 + p 1) * stokesTwoCellP2P1Massᵀ = 0 := by
      have hh : (2 : ℝ) •
          (stokesTwoCellP2P1Derivative * (p 0 + p 1) * stokesTwoCellP2P1Massᵀ) = 0 :=
        congrFun h (1 : Fin 3)
      exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
    have h₂ : stokesTwoCellP2P1Mass * (p 0 + p 1) * stokesTwoCellP2P1Derivativeᵀ = 0 := by
      have hh : (2 : ℝ) •
          (stokesTwoCellP2P1Mass * (p 0 + p 1) * stokesTwoCellP2P1Derivativeᵀ) = 0 :=
        congrFun h (2 : Fin 3)
      exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
    have hplanes : p 0 = p 1 := sub_eq_zero.mp
      (twoCellMass_mul_eq_zero (mul_twoCellMass_transpose_eq_zero h₀))
    have hlong₁ := (twoCellDerivative_mul_eq_zero_iff _).1 (mul_twoCellMass_transpose_eq_zero h₁)
    rw [mul_assoc] at h₂
    have hlong₂ := twoCellMass_mul_eq_zero h₂
    have hlong₂' : stokesTwoCellP2P1Derivative * (p 0 + p 1)ᵀ = 0 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
        congrArg Matrix.transpose hlong₂
    have hlong₂'' := (twoCellDerivative_mul_eq_zero_iff _).1 hlong₂'
    refine ⟨p 0 0 0, fun a i j => ?_⟩
    have hi := hlong₁ i j
    have hj := hlong₂'' j 0
    simp only [← hplanes, Matrix.add_apply, Matrix.transpose_apply] at hi hj
    have he : p 0 i j = p 0 0 0 := by linarith only [hi, hj]
    fin_cases a
    · exact he
    · exact congrFun (congrFun hplanes.symm i) j |>.trans he
  · rintro ⟨c, hc⟩
    have hplanes : p 0 = p 1 := by ext i j; rw [hc, hc]
    have hlong₁ : stokesTwoCellP2P1Derivative * (p 0 + p 1) = 0 := by
      apply (twoCellDerivative_mul_eq_zero_iff _).2
      intro i j
      simp [hc]
    have hlong₂ : (p 0 + p 1) * stokesTwoCellP2P1Derivativeᵀ = 0 := by
      have ht : stokesTwoCellP2P1Derivative * (p 0 + p 1)ᵀ = 0 := by
        apply (twoCellDerivative_mul_eq_zero_iff _).2
        intro i j
        simp [hc]
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
        congrArg Matrix.transpose ht
    funext a
    fin_cases a
    · simp [stokesBrickTaylorHoodPlatePressureRows, hplanes]
    · simp [stokesBrickTaylorHoodPlatePressureRows, hlong₁]
    · simp [stokesBrickTaylorHoodPlatePressureRows, mul_assoc, hlong₂]

end
end ElmanSilvesterWathen.Chapter03
