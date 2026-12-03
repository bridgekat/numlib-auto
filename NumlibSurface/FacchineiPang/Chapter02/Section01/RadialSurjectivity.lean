/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Variational.Inequality.Coercivity

/-!
# Surjectivity from radial growth
-/

open Bornology Filter Metric Set

namespace FacchineiPang.Chapter02

/-- **Proposition 2.1.8** of [facchinei2003finite]. A continuous map of Euclidean
space onto itself is surjective if its normalized radial component tends to
positive infinity at infinity. -/
theorem proposition_2_1_8 {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : Continuous F)
    (h : Tendsto (fun x => inner ℝ x (F x) / ‖x‖) (cobounded _) atTop) :
    Function.Surjective F := by
  intro y
  obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp
    (h.eventually_ge_atTop ‖y‖)
  let r := max R 0 + 1
  have hr : 0 < r := by dsimp only [r]; positivity
  have hb (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ frontier (ball 0 r)) :
      0 ≤ inner ℝ (F z - y) (z - 0) := by
    have hzr := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hz)
    have hzR : R ≤ ‖z‖ := by rw [hzr]; dsimp only [r]; linarith [le_max_left R 0]
    have hzpos : 0 < ‖z‖ := hzr.symm ▸ hr
    have hrad := (le_div_iff₀ hzpos).mp (hR hzR)
    rw [inner_sub_left, sub_zero, sub_nonneg]
    calc
      inner ℝ y z ≤ ‖y‖ * ‖z‖ := real_inner_le_norm y z
      _ ≤ inner ℝ z (F z) := hrad
      _ = inner ℝ (F z) z := real_inner_comm _ _
  obtain ⟨x, -, hx⟩ := exists_isVariationalInequalitySolution_of_frontier
    (K := univ) (F := fun x => F x - y) (u := 0) isClosed_univ convex_univ
    (hF.sub continuous_const).continuousOn isOpen_ball isBounded_ball
    (mem_univ _) (mem_ball_self hr) (fun z _ hz => hb z hz)
  have he : (fun z => F z - y) x = 0 :=
    (isVariationalInequalitySolution_zero_zero_univ_iff (F := fun z => F z - y) (x := x)).mp hx
  exact ⟨x, sub_eq_zero.mp he⟩

end FacchineiPang.Chapter02
