/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Numlib.Approximation.Polynomial.FiniteMinimaxPolynomial
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section01

/-!
# Elman, Silvester and Wathen, Chapter 2: The conjugate gradient spectral minimax bound

Equations (2.11)–(2.12) of [elman2014finite] bound the error by a normalized polynomial minimax
value on the spectrum, or on a real interval containing it.
-/

namespace ElmanSilvesterWathen.Chapter02

open Matrix Polynomial Set

variable {n : ℕ} [NeZero n]
local notation "Vec" => EuclideanSpace ℝ (Fin n)

/-- **Equation (2.11)** of [elman2014finite]. The finite-spectrum minimum
is attained by a real normalized polynomial. The unnormalized error bound
also covers a vanishing initial error. -/
theorem cg_errorPolynomial_spectralMinimax {A : Matrix (Fin n) (Fin n) ℝ}
    {f u₀ u : Vec} (hA : A.PosDef) (hu : Matrix.toEuclideanLin A u = f) (k : ℕ) :
    let hs := ((Matrix.posDef_iff_isSymmetricCoercive A).1 hA).isSymmetric
    let hn : Module.finrank ℝ Vec = n := by simp
    let obj (p : poissonIterationPolynomials k) :=
      ⨆ i, |p.val.eval (hs.eigenvalues hn i)|
    ∃ p : poissonIterationPolynomials k, (∀ q, obj p ≤ obj q) ∧
      poissonEnergyNorm A (u - (algorithm_2_1 A f u₀ k).x) ≤
        obj p * poissonEnergyNorm A (u - u₀) := by
  intro hs hn obj
  obtain ⟨p, hp⟩ := Polynomial.exists_eval_minimax_of_finite (hs.eigenvalues hn) k
  refine ⟨p, hp, ?_⟩
  obtain ⟨_, _, hmin⟩ := cg_errorPolynomial_minimax (u₀ := u₀) hA hu k
  have ha := (Matrix.posDef_iff_isSymmetricCoercive A).1 hA
  refine (hmin p).trans (hs.energyNorm_aeval_apply_le ha p.val ?_ _)
  intro t ht
  obtain ⟨i, hi⟩ := hs.exists_eigenvalues_eq hn ht
  rw [← hi, Real.norm_eq_abs]
  change |p.val.eval (hs.eigenvalues hn i)| ≤ _
  exact le_ciSup (f := fun j => |p.val.eval (hs.eigenvalues hn j)|) (Finite.bddAbove_range _) i

/-- **Equation (2.12)** of [elman2014finite]. Enclosing the spectrum in a real
interval bounds the relative CG energy error by the interval minimax value.
The relative ratio is assigned zero when the initial error vanishes. -/
theorem cg_errorPolynomial_intervalInfBound {A : Matrix (Fin n) (Fin n) ℝ}
    {f u₀ u : Vec} (hA : A.PosDef) (hu : Matrix.toEuclideanLin A u = f) (k : ℕ)
    {a b : ℝ} :
    let hs := ((Matrix.posDef_iff_isSymmetricCoercive A).1 hA).isSymmetric
    let hn : Module.finrank ℝ Vec = n := by simp
    (∀ i, hs.eigenvalues hn i ∈ Icc a b) →
    poissonEnergyNorm A (u - (algorithm_2_1 A f u₀ k).x) /
        poissonEnergyNorm A (u - u₀) ≤
      ⨅ p : poissonIterationPolynomials k, ⨆ x : Icc a b, |p.val.eval x.val| := by
  intro hs hn hinterval
  haveI : Nonempty (poissonIterationPolynomials k) := ⟨⟨1, by simp, by simp⟩⟩
  haveI : Nonempty (Icc a b) := ⟨⟨_, hinterval 0⟩⟩
  have hcg := cg_errorPolynomial_spectralInfBound (u₀ := u₀) hA hu k
  refine hcg.trans (le_ciInf fun p => ?_)
  have hbelow : BddBelow (range (fun q : poissonIterationPolynomials k =>
      ⨆ i, |q.val.eval (hs.eigenvalues hn i)|)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact (abs_nonneg _).trans (le_ciSup (f := fun i => |q.val.eval (hs.eigenvalues hn i)|)
      (Finite.bddAbove_range _) (0 : Fin n))
  refine (ciInf_le hbelow p).trans (ciSup_le fun i => ?_)
  have hbdd : BddAbove (range (fun v : Icc a b => |p.val.eval v.val|)) := by
    have hc : Continuous (fun t : ℝ => |p.val.eval t|) := p.val.continuous.abs
    have hb : BddAbove ((fun t : ℝ => |p.val.eval t|) '' Icc a b) :=
      (isCompact_Icc.image hc).bddAbove
    refine hb.mono ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨v.val, v.property, rfl⟩
  exact le_ciSup hbdd ⟨_, hinterval i⟩

end ElmanSilvesterWathen.Chapter02
