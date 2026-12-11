/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.ErrorBound
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section02

/-!
# Hoffman's error bound

Section 3.2 of [facchinei2003finite] uses the Hoffman bound to estimate the distance
to a polyhedron in terms of its constraint residuals, with a constant uniform in
the right hand sides.
-/

open ConvexAnalysis FacchineiPang.Chapter01 Matrix Set

namespace FacchineiPang.Chapter03

variable {n m p : ℕ}

local notation "Rⁿ" => EuclideanSpace ℝ (Fin n)

/-- **Lemma 3.2.3** of [facchinei2003finite]. For fixed matrices of the equality and
inequality constraints, a single Hoffman constant bounds the distance to any nonempty
feasible polyhedron by the sum of the Euclidean norms of the equality residual and the
positive part of the inequality residual. -/
theorem lemma_3_2_3 (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (d : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin m)),
      (equation_1_2_2 A b C d).Nonempty → ∀ x : Rⁿ,
        Metric.infDist x (equation_1_2_2 A b C d) ≤
          L * (‖C.toEuclideanLin x - d‖ +
            ‖(WithLp.toLp 2 fun i => max 0 ((A.toEuclideanLin x) i - b i) :
              EuclideanSpace ℝ (Fin m))‖) := by
  have hrow {k : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) (x : Rⁿ) (i : Fin k) :
      inner ℝ x (WithLp.toLp 2 (M i) : Rⁿ) = (M.toEuclideanLin x) i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial,
      Matrix.toEuclideanLin_apply]
    rfl
  obtain ⟨L, hL, hbound⟩ := exists_pos_infDist_linearConstraints_le
    (fun i => (WithLp.toLp 2 (A i) : Rⁿ)) (fun j => (WithLp.toLp 2 (C j) : Rⁿ))
  refine ⟨L, hL, fun d b hne x => ?_⟩
  have hset : equation_1_2_2 A b C d =
      {y : Rⁿ | (∀ i, inner ℝ y (WithLp.toLp 2 (A i) : Rⁿ) ≤ b i) ∧
        ∀ j, inner ℝ y (WithLp.toLp 2 (C j) : Rⁿ) = d j} := by
    ext y
    simp only [equation_1_2_2, mem_ofPred_eq, hrow]
    exact and_congr_right fun _ =>
      ⟨fun h j => congrArg (fun v => v j) h, fun h => by ext j; exact h j⟩
  rw [hset] at hne ⊢
  let r := (WithLp.toLp 2 fun i => max 0 ((A.toEuclideanLin x) i - b i) :
    EuclideanSpace ℝ (Fin m))
  change _ ≤ L * (‖C.toEuclideanLin x - d‖ + ‖r‖)
  refine hbound (fun i => b i) (fun j => d j) hne x _ (by positivity) (fun i => ?_) (fun j => ?_)
  · rw [hrow]
    have hri : r i = max 0 ((A.toEuclideanLin x) i - b i) := rfl
    calc
      (A.toEuclideanLin x) i - b i ≤ r i := hri.symm ▸ le_max_right _ _
      _ ≤ ‖r‖ := (le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le r i)
      _ ≤ ‖C.toEuclideanLin x - d‖ + ‖r‖ := le_add_of_nonneg_left (norm_nonneg _)
  · rw [hrow]
    have hle := PiLp.norm_apply_le (C.toEuclideanLin x - d) j
    exact (by simpa only [Real.norm_eq_abs, PiLp.sub_apply] using hle :
      |(C.toEuclideanLin x) j - d j| ≤ ‖C.toEuclideanLin x - d‖).trans
      (le_add_of_nonneg_right (norm_nonneg _))

end FacchineiPang.Chapter03
