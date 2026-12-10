/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.LineSearch.QuadraticDirections
import NumlibSurface.Texts.FacchineiPang.Chapter08.Section03

/-!
# Section 8.3. B-differentiable line search directions
-/

open Filter Set Topology Optimization LineSearch
open scoped InnerProductSpace Pointwise

namespace FacchineiPang.Chapter08

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
private noncomputable abbrev quadraticOperator (H : Matrix (Fin n) (Fin n) ℝ) : E →L[ℝ] E :=
  (Matrix.toEuclideanLin H).toContinuousLinearMap

/-- The objective of the quadratic directional subproblem **(8.3.9)**
of [facchinei2003finite]. -/
noncomputable def objective_8_3_9 (θ : E → ℝ) (x : E) (H : Matrix (Fin n) (Fin n) ℝ)
    (d : E) : ℝ :=
  directionalQuadratic (bouligandDerivative θ x) (quadraticOperator H) d

/-- The minimizing feasible displacements for subproblem **(8.3.9)**
of [facchinei2003finite]. -/
def subproblem_8_3_9 (θ : E → ℝ) (X : Set E) (x : E) (H : Matrix (Fin n) (Fin n) ℝ) :
    Set E :=
  {d | DirectionalQuadraticMinimizer (bouligandDerivative θ x) (quadraticOperator H) X x d}

/-- **Proposition 8.3.4** of [facchinei2003finite]. The quadratic directional
subproblem attains its minimum, and the value is nonpositive with equality
exactly at a stationary base point. -/
theorem proposition_8_3_4 {X : Set E} {θ : E → ℝ} {x : E}
    {H : Matrix (Fin n) (Fin n) ℝ} (hX : IsClosed X) (hXc : Convex ℝ X) (hx : x ∈ X)
    (hH : H.PosDef) (hθ : BouligandDifferentiableAt θ x) :
    (subproblem_8_3_9 θ X x H).Nonempty ∧
      ∀ d ∈ subproblem_8_3_9 θ X x H, objective_8_3_9 θ x H d ≤ 0 ∧
        (objective_8_3_9 θ x H d = 0 ↔ equation_8_2_2 X θ x) := by
  obtain ⟨c, hc, hcH⟩ := hH.isSymmetricCoercive_toEuclideanLin.isCoercive
  have hc' (v : E) : c * ‖v‖ ^ 2 ≤ ⟪quadraticOperator H v, v⟫_ℝ := by simpa using hcH v
  have hD := hθ.hasBouligandDerivativeAt
  refine ⟨exists_directionalQuadraticMinimizer hX hx hD hc hc', ?_⟩
  intro d hd
  have hd' : DirectionalQuadraticMinimizer (bouligandDerivative θ x) (quadraticOperator H) X x d :=
    hd
  obtain ⟨hle, hzero⟩ := hd'.value_nonpos_and_eq_zero_iff hXc hx hD
    (fun v ↦ (mul_nonneg hc.le (sq_nonneg _)).trans (hc' v))
  refine ⟨hle, hzero.trans ?_⟩
  obtain ⟨L, U, hU, hL⟩ := hD.1
  have hdir (v : E) : upperDiniDerivative θ x v = (bouligandDerivative θ x v : ℝ) :=
    upperDiniDerivative_eq_of_hasRightLineDerivAt (hD.2 v)
  have hequiv : IsDiniStationary θ X x ↔ equation_8_2_2 X θ x := by
    simp only [equation_8_2_2, FacchineiPang.Chapter01.IsDirectionallyStationary,
      IsDiniStationary, hdir, EReal.coe_nonneg]
    rfl
  rw [← hequiv, isDiniStationary_iff_nonneg_feasibleDisplacement hXc hx hU hL]
  simp only [hdir, EReal.coe_nonneg, mem_feasibleSteps]

/-- **Lemma 8.3.5** of [facchinei2003finite]. Along convergent feasible base
points with a uniform positive lower bound on the quadratic forms, the
union of the sets of minimizing displacements is bounded. -/
theorem lemma_8_3_5 {X : Set E} {θ : E → ℝ} {x : ℕ → E} {a : E}
    {H : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (_hX : IsClosed X) (_hXc : Convex ℝ X) (hx : ∀ k, x k ∈ X)
    (hl : Tendsto x atTop (𝓝 a)) (hθ : ∀ z, BouligandDifferentiableAt θ z)
    {c : ℝ} (hc : 0 < c) (hH : ∀ k (v : E), c * ‖v‖ ^ 2 ≤ ⟪quadraticOperator (H k) v, v⟫_ℝ) :
    Bornology.IsBounded (⋃ k, subproblem_8_3_9 θ X (x k) (H k)) := by
  have hD k := (hθ (x k)).hasBouligandDerivativeAt
  obtain ⟨L, hL⟩ := exists_uniform_lipschitzWith_bouligand_of_tendsto hl
    (hθ a).hasBouligandDerivativeAt.1 hD
  refine Metric.isBounded_iff_subset_closedBall (0 : E) |>.mpr ⟨2 * (L : ℝ) / c, ?_⟩
  rintro v hv
  obtain ⟨k, hk⟩ := mem_iUnion.mp hv
  have hk' : DirectionalQuadraticMinimizer (bouligandDerivative θ (x k)) (quadraticOperator (H k))
      X (x k) v := hk
  simpa using hk'.norm_le (hx k) (hD k) (hL k) hc (hH k)

end FacchineiPang.Chapter08
