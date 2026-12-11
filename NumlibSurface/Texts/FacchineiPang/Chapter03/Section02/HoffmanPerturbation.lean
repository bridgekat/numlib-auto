/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.ErrorBound
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section02

/-!
# Perturbations of polyhedral inequality systems

Section 3.2 of [facchinei2003finite] uses the uniform Hoffman bound to control the
distance from a feasible point of a perturbed linear system to the base polyhedron.
-/

open ConvexAnalysis Matrix Set

namespace FacchineiPang.Chapter03

variable {n m : ℕ}

local notation "Rⁿ" => EuclideanSpace ℝ (Fin n)
local notation "Rᵐ" => EuclideanSpace ℝ (Fin m)

/-- The inequality polyhedron $P(A,b)$ in §3.2 of [facchinei2003finite]. -/
def inequalityPolyhedron (A : Matrix (Fin m) (Fin n) ℝ) (b : Rᵐ) : Set Rⁿ :=
  {x | ∀ i, (A.toEuclideanLin x) i ≤ b i}

private theorem exists_pos_infDist_inequalityPolyhedron_le (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ b : Rᵐ, (inequalityPolyhedron A b).Nonempty →
      ∀ (x : Rⁿ) (r : ℝ), 0 ≤ r → (∀ i, (A.toEuclideanLin x) i - b i ≤ r) →
        Metric.infDist x (inequalityPolyhedron A b) ≤ L * r := by
  have hrow (x : Rⁿ) (i : Fin m) :
      inner ℝ x (WithLp.toLp 2 (A i) : Rⁿ) = (A.toEuclideanLin x) i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial,
      Matrix.toEuclideanLin_apply]
    rfl
  obtain ⟨L, hL, hbound⟩ :=
    exists_pos_infDist_halfspaces_le (fun i => (WithLp.toLp 2 (A i) : Rⁿ))
  refine ⟨L, hL, fun b hne x r hr hres => ?_⟩
  simpa only [hrow, inequalityPolyhedron] using
    (hbound (fun i => b i) (by simpa only [hrow, inequalityPolyhedron] using hne) x r hr
      (by simpa only [hrow] using hres))

/-- **Corollary 3.2.5(a)** of [facchinei2003finite]. With fixed matrix, the distance
from a point feasible for the perturbed system to the base polyhedron is bounded by a
constant times the Euclidean distance between the two right hand sides. -/
theorem corollary_3_2_5_a (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (b b' : Rᵐ), (inequalityPolyhedron A b).Nonempty →
      ∀ x ∈ inequalityPolyhedron A b',
        Metric.infDist x (inequalityPolyhedron A b) ≤ L * ‖b - b'‖ := by
  obtain ⟨L, hL, hbound⟩ := exists_pos_infDist_inequalityPolyhedron_le A
  refine ⟨L, hL, fun b b' hne x hx => hbound b hne x _ (norm_nonneg _) fun i => ?_⟩
  have h := PiLp.norm_apply_le (b - b') i
  refine (sub_le_sub_right (hx i) (b i)).trans ?_
  calc
    b' i - b i = -(b i - b' i) := by ring
    _ ≤ |b i - b' i| := neg_le_abs _
    _ ≤ ‖b - b'‖ := by simpa only [Real.norm_eq_abs, PiLp.sub_apply] using h

/-- **Corollary 3.2.5(b)** of [facchinei2003finite]. On a bounded set of candidate
points, the distance to the base polyhedron for a point feasible in the perturbed
system is bounded by a constant times the sum of the matrix and right-hand-side
perturbations, measured in Euclidean operator norm and Euclidean norm. -/
theorem corollary_3_2_5_b (A : Matrix (Fin m) (Fin n) ℝ) {S : Set Rⁿ}
    (hS : Bornology.IsBounded S) :
    ∃ L : ℝ, 0 < L ∧ ∀ (b : Rᵐ) (A' : Matrix (Fin m) (Fin n) ℝ) (b' : Rᵐ),
      (inequalityPolyhedron A b).Nonempty → ∀ x ∈ S ∩ inequalityPolyhedron A' b',
        Metric.infDist x (inequalityPolyhedron A b) ≤
          L * (‖(A - A').toEuclideanLin.toContinuousLinearMap‖ + ‖b - b'‖) := by
  obtain ⟨R, hR, hRbound⟩ := hS.exists_pos_norm_le
  obtain ⟨c, hc, hbound⟩ := exists_pos_infDist_inequalityPolyhedron_le A
  refine ⟨c * (R + 1), by positivity, fun b A' b' hne x hx => ?_⟩
  let T := (A - A').toEuclideanLin.toContinuousLinearMap
  have hTx (i : Fin m) : (T x) i ≤ ‖T‖ * R := by
    calc
      (T x) i ≤ ‖T x‖ := (le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (T x) i)
      _ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ ≤ ‖T‖ * R := mul_le_mul_of_nonneg_left (hRbound x hx.1) (norm_nonneg _)
  have hb (i : Fin m) : b' i - b i ≤ ‖b - b'‖ := by
    calc
      b' i - b i = -(b i - b' i) := by ring
      _ ≤ |b i - b' i| := neg_le_abs _
      _ ≤ ‖b - b'‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (b - b') i
  have hres (i : Fin m) : (A.toEuclideanLin x) i - b i ≤ ‖T‖ * R + ‖b - b'‖ := by
    have hpert : (A'.toEuclideanLin x) i ≤ b' i := hx.2 i
    have hstep : (T x) i = (A.toEuclideanLin x) i - (A'.toEuclideanLin x) i := by
      change ((A - A').toEuclideanLin x) i = _
      rw [map_sub, LinearMap.sub_apply, PiLp.sub_apply]
    linarith [hTx i, hb i]
  have hr : 0 ≤ ‖T‖ * R + ‖b - b'‖ := by positivity
  refine (hbound b hne x _ hr hres).trans ?_
  change c * (‖T‖ * R + ‖b - b'‖) ≤ c * (R + 1) * (‖T‖ + ‖b - b'‖)
  rw [mul_assoc c]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [mul_add, mul_comm ‖T‖ R]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    (le_mul_of_one_le_left (norm_nonneg _) (by linarith))

end FacchineiPang.Chapter03
