/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.Nondegeneracy
import NumlibSurface.FacchineiPang.Chapter03.Section03

/-!
# Nondegenerate solutions

Section 3.4 of [facchinei2003finite] characterizes nondegenerate solutions in terms
of the relative interior of the normal cone and the geometry of the critical cone.
-/

open Set ConvexAnalysis FacchineiPang.Chapter01

namespace FacchineiPang.Chapter03

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Definition 3.4.1** of [facchinei2003finite]. A nondegenerate solution has its
negative field value in the relative interior of the normal cone. -/
abbrev definition_3_4_1 (K : Set E) (F : E → E) (x : E) : Prop :=
  IsNondegenerateVISolution K F x

/-- **Definition 3.4.1** of [facchinei2003finite]. A degenerate solution is a
solution that fails the relative-interior condition. -/
def definition_3_4_1_degenerate (K : Set E) (F : E → E) (x : E) : Prop :=
  definition_1_1_1 K F x ∧ ¬ definition_3_4_1 K F x

/-- **Proposition 3.4.2** of [facchinei2003finite]. Nondegeneracy is equivalent to
the critical cone being a subspace. In that case the critical cone equals the
lineality space of the positive tangent cone. -/
theorem proposition_3_4_2 {K : Set E} {F : E → E} {x : E} (hK : Convex ℝ K)
    (hx : definition_1_1_1 K F x) :
    (definition_3_4_1 K F x ↔ ∃ S : Submodule ℝ E, viCriticalCone K F x = (S : Set E)) ∧
    (definition_3_4_1 K F x → viCriticalCone K F x = linealitySpace (tangentCone K x)) :=
  isNondegenerateVISolution_iff_criticalConeAt_submodule hK hx

/-- Equation (3.4.1) of [facchinei2003finite] gives the feasible region specified by
inequality constraints alone. -/
abbrev equation_3_4_1 (g : Fin m → E → ℝ) : Set E :=
  equation_1_3_4 (fun (_ : Fin 0) _ => 0) g

/-- **Corollary 3.4.3** of [facchinei2003finite]. A solution of a VI with convex
inequality constraints is nondegenerate exactly when some KKT multiplier is
strictly complementary, provided Abadie's constraint qualification holds. -/
theorem corollary_3_4_3 {g : Fin m → E → ℝ} {F : E → E} {x : E}
    (hg : ∀ j, ConvexOn ℝ univ (g j)) (hA : SatisfiesAbadieCQ (fun (_ : Fin 0) _ => 0) g x)
    (hx : definition_1_1_1 (equation_3_4_1 g) F x) :
    definition_3_4_1 (equation_3_4_1 g) F x ↔
      ∃ l : Fin m → ℝ, equation_1_3_5 (fun (_ : Fin 0) _ => 0) g F x (fun _ => 0) l ∧
        ∀ j, 0 < l j - g j x := by
  have hrep : equation_3_4_1 g = ⋂ j, {x | g j x ≤ 0} := by
    ext v
    simp [equation_3_4_1, equation_1_3_4, Constrained.mem_feasible]
  have hconv : Convex ℝ (equation_3_4_1 g) := by
    rw [hrep]
    exact convex_iInter fun j => by simpa using (hg j).convex_le 0
  have he : (fun _ : Fin 0 => fderiv ℝ (fun _ : E => (0 : ℝ))) = (fun _ _ => 0) :=
    funext fun i => i.elim0
  change Constrained.IsAbadiePoint (fun _ : Fin 0 => fun _ : E => 0)
    (fun _ => fderiv ℝ (fun _ : E => (0 : ℝ))) g (fun j => fderiv ℝ (g j)) x at hA
  rw [he] at hA
  exact Constrained.isNondegenerateVISolution_iff_exists_strictComplementarity hA hconv hx

end FacchineiPang.Chapter03
