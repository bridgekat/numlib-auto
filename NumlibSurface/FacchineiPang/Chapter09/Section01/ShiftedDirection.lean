/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Basic
import Numlib.Optimization.LineSearch.ShiftedLinearDirection

/-!
# The modified Fischer–Burmeister line search direction

Source: [facchinei2003finite], Volume II, §9.1.6, pp. 835–836.
-/

open Complementarity InnerProductSpace Optimization.LineSearch Set

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Lemma 9.1.32. Sufficiently large identity shifts in (9.1.40) give a direction
that passes both descent tests (9.1.41) and (9.1.42). Matrices are identified with
Euclidean continuous linear operators. -/
theorem lemma_9_1_32 {F : E → E} {x : E} {T : Set (E →L[ℝ] E)}
    (hT : IsCompact T) {lam c₁ c₂ : ℝ} (hlam : 0 < lam)
    (hc₁ : c₁ ∈ Ioo 0 1) (hc₂ : c₂ ∈ Ioo 0 1)
    (hx : gradient (fischerBurmeisterMerit F) x ≠ 0) :
    let g := gradient (fischerBurmeisterMerit F) x
    let r := fischerBurmeisterResidual F x
    ∃ M : ℕ, 0 < M ∧ ∀ m ≥ M, ∀ H ∈ T, ∃ d : E,
      ((m : ℝ) * lam) • g + r + (((m : ℝ) * lam) • d + H d) = 0 ∧
      inner ℝ g d ≤ -c₁ * min (‖g‖ ^ 2) (‖g‖ ^ 3) ∧
      inner ℝ g d ≤ -c₂ * min (‖d‖ ^ 2) (‖d‖ ^ 3) := by
  dsimp
  obtain ⟨M, hM, h⟩ := eventually_exists_shiftedLinearDirection
    hT.isBounded (r := fischerBurmeisterResidual F x) hx hlam hc₁.2 hc₂.2
  refine ⟨M, hM, fun m hm H hH ↦ ?_⟩
  obtain ⟨d, he, hd₁, hd₂⟩ := h m hm H hH
  exact ⟨d, he, hd₁.trans (mul_le_mul_of_nonpos_left (min_le_left _ _) (neg_nonpos.mpr hc₁.1.le)),
    hd₂.trans (mul_le_mul_of_nonpos_left (min_le_left _ _) (neg_nonpos.mpr hc₂.1.le))⟩

end FacchineiPang.Chapter09
