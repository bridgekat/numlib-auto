/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Numlib.Analysis.Variational.Inequality.Complementarity

/-!
# Discrete planar frictional contact

The normal forces satisfy Signorini complementarity. The tangential force has
one Coulomb bound for each direction of slip. Eliminating the two nonnegative
slip variables gives the usual signed tangential-force law.
-/

namespace FrictionalContact

variable {ι : Type*}
local notation "X" => EuclideanSpace ℝ ι

/-- The nonnegative normal force and remaining gap are complementary at each contact. -/
def normalContact (p gap : X) : Prop :=
  ∀ i, 0 ≤ p i ∧ 0 ≤ gap i ∧ p i * gap i = 0

/-- The nonnegative zero-product relation is symmetric. -/
theorem normalContact_comm {p gap : X} : normalContact p gap ↔ normalContact gap p := by
  constructor <;> intro h i
  · exact ⟨(h i).2.1, (h i).1, (mul_comm _ _).trans (h i).2.2⟩
  · exact ⟨(h i).2.1, (h i).1, (mul_comm _ _).trans (h i).2.2⟩

/-- Each nonnegative slip variable is complementary to its Coulomb slack. -/
def coulombContact (μ : ℝ) (p v lPlus lMinus : X) : Prop :=
  normalContact lPlus (μ • p - v) ∧ normalContact lMinus (μ • p + v)

/-- The tangential force is between the Coulomb bounds. It reaches the upper
bound under positive slip and the lower bound under negative slip. -/
def tangentialLaw (μ : ℝ) (p v s : X) : Prop :=
  ∀ i, (0 < s i → v i = μ * p i) ∧
    (s i = 0 → -(μ * p i) ≤ v i ∧ v i ≤ μ * p i) ∧
    (s i < 0 → v i = -(μ * p i))

/-- The tangential slip balance and Coulomb slack equations are equivalent to
the signed tangential-force law whenever the friction bounds are nonnegative. -/
theorem exists_coulombContact_iff_tangentialLaw {μ : ℝ} {p v s : X}
    (hμp : ∀ i, 0 ≤ μ * p i) :
    (∃ lPlus lMinus : X, s = lPlus - lMinus ∧ coulombContact μ p v lPlus lMinus) ↔
      tangentialLaw μ p v s := by
  constructor
  · rintro ⟨lPlus, lMinus, hs, h⟩ i
    obtain ⟨hnPlus, hbPlus, hzPlus⟩ := h.1 i
    obtain ⟨hnMinus, hbMinus, hzMinus⟩ := h.2 i
    have hi : s i = lPlus i - lMinus i := by
      rw [hs, PiLp.sub_apply]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      at hbPlus hbMinus hzPlus hzMinus
    refine ⟨?_, fun _ => ⟨by linarith only [hbMinus], by linarith only [hbPlus]⟩, ?_⟩
    · intro hpos
      have hp : 0 < lPlus i := by linarith only [hi, hpos, hnMinus]
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hzPlus).resolve_left hp.ne')).symm
    · intro hneg
      have hp : 0 < lMinus i := by linarith only [hi, hneg, hnPlus]
      have hz := (mul_eq_zero.mp hzMinus).resolve_left hp.ne'
      linarith only [hz]
  · intro h
    let lPlus : X := WithLp.toLp 2 fun i => max 0 (s i)
    let lMinus : X := WithLp.toLp 2 fun i => max 0 (-s i)
    have hBounds (i : ι) : -(μ * p i) ≤ v i ∧ v i ≤ μ * p i := by
      rcases lt_trichotomy 0 (s i) with hi | hi | hi
      · rw [(h i).1 hi]
        exact ⟨by linarith only [hμp i], le_rfl⟩
      · exact (h i).2.1 hi.symm
      · rw [(h i).2.2 hi]
        exact ⟨le_rfl, by linarith only [hμp i]⟩
    refine ⟨lPlus, lMinus, ?_, ?_⟩
    · ext i
      change s i = max 0 (s i) - max 0 (-s i)
      rcases le_total 0 (s i) with hi | hi
      · simp only [max_eq_right hi, max_eq_left (neg_nonpos.mpr hi), sub_zero]
      · simp only [max_eq_left hi, max_eq_right (neg_nonneg.mpr hi), zero_sub, neg_neg]
    · constructor
      · intro i
        have hb := (hBounds i).2
        have hpos := (h i).1
        change 0 ≤ max 0 (s i) ∧ 0 ≤ μ * p i - v i ∧
          max 0 (s i) * (μ * p i - v i) = 0
        refine ⟨le_max_left _ _, sub_nonneg.mpr hb, ?_⟩
        rcases le_or_gt (s i) 0 with hi | hi
        · rw [max_eq_left hi, zero_mul]
        · rw [hpos hi, sub_self, mul_zero]
      · intro i
        have hb := (hBounds i).1
        have hneg := (h i).2.2
        change 0 ≤ max 0 (-s i) ∧ 0 ≤ μ * p i + v i ∧
          max 0 (-s i) * (μ * p i + v i) = 0
        refine ⟨le_max_left _ _, by linarith only [hb], ?_⟩
        rcases le_or_gt 0 (s i) with hi | hi
        · rw [max_eq_left (neg_nonpos.mpr hi), zero_mul]
        · rw [hneg hi, add_neg_cancel, mul_zero]

variable [Fintype ι] {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]

/-- Discrete contact consists of force equilibrium, Signorini contact, tangential slip
balance, and Coulomb complementarity. The displacement and contact spaces may differ. -/
def IsSolution (M : U →ₗ[ℝ] U) (N T : U →ₗ[ℝ] X) (f : U) (g : X) (uRef : U)
    (μ : ℝ) (u : U) (p v lPlus lMinus : X) : Prop :=
  M u + N.adjoint p + T.adjoint v = f ∧
    normalContact p (g - N u) ∧ T (u - uRef) = lPlus - lMinus ∧
    coulombContact μ p v lPlus lMinus

/-- The combined normal and tangential force map has independent columns. -/
def fullRowRank (N T : U →ₗ[ℝ] X) : Prop :=
  Function.Injective (fun p : X × X => N.adjoint p.1 + T.adjoint p.2)

end FrictionalContact
