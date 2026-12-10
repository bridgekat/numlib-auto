/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.Box
import Numlib.Analysis.Variational.Inequality.Complementarity

/-!
# Variational inequalities and complementarity problems

Section 1.1 of [facchinei2003finite] defines the variational inequality on a subset of Euclidean
space, its conic and orthant specializations, and mixed complementarity. A mapping specified on
the feasible set is represented by an ambient map. Each solution predicate constrains the
candidate to the corresponding feasible domain and evaluates the map only at that candidate.
-/

namespace FacchineiPang.Chapter01

variable {n n₁ n₂ : ℕ}

/-- **Definition 1.1.1** of [facchinei2003finite]. A point $x$ solves $\mathrm{VI}(K,F)$ if
$x \in K$ and $(y-x)^\mathsf{T}F(x) \ge 0$ for every $y \in K$. -/
abbrev definition_1_1_1 (K : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    Prop :=
  IsVariationalInequalitySolution F 0 0 K x

/-- The solution set $\operatorname{SOL}(K,F)$ of Definition 1.1.1. -/
def solutionSet (K : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | definition_1_1_1 K F x}

/-- The standard variational inequality as a normal-cone inclusion, Equation (1.1.3)
of [facchinei2003finite]. -/
theorem equation_1_1_3 {K : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    definition_1_1_1 K F x ↔
      x ∈ K ∧ 0 ∈ (fun d => F x + d) '' ConvexAnalysis.normalCone (innerₗ _) K x := by
  rw [definition_1_1_1, isVariationalInequalitySolution_zero_zero_iff_neg_mem_normalCone]
  refine and_congr_right fun _ => ⟨fun h => ⟨-F x, h, add_neg_cancel _⟩, ?_⟩
  rintro ⟨d, hd, heq⟩
  have heq' : -F x = d := neg_eq_iff_add_eq_zero.mpr (by simpa only [add_comm] using heq)
  rwa [heq']

/-- **Definition 1.1.2** of [facchinei2003finite]. Conic complementarity on $K$ requires
$x \in K$, $F(x) \in K^*$ and $x^\mathsf{T}F(x)=0$. -/
abbrev definition_1_1_2 (K : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    Prop :=
  Complementarity.IsSolution K F x

/-- **Proposition 1.1.3** of [facchinei2003finite]. On a cone $K$, the variational inequality
and complementarity problem have the same solutions. The source's cone contains zero. -/
theorem proposition_1_1_3 {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : ConvexAnalysis.IsCone K) (h₀ : 0 ∈ K)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    definition_1_1_1 K F x ↔ definition_1_1_2 K F x :=
  Complementarity.isVariationalInequalitySolution_iff hK h₀

/-- The feasible region $\operatorname{FEA}(K,F)$ of conic complementarity, Equation (1.1.4)
of [facchinei2003finite]. -/
noncomputable abbrev equation_1_1_4 (K : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Complementarity.feasibleSet K F

/-- A strictly feasible point of conic complementarity lies in $K$ and maps into the interior of
the dual cone. -/
def IsStrictlyFeasible (K : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    Prop :=
  x ∈ K ∧ F x ∈ interior (PointedCone.dual (innerₗ _) K : Set _)

/-- **Definition 1.1.5** of [facchinei2003finite]. The nonlinear complementarity problem
requires $0 \le x \perp F(x) \ge 0$. -/
abbrev definition_1_1_5 (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  Complementarity.IsNonlinearSolution F x

/-- Equation (1.1.5) of [facchinei2003finite]. Each pair of coordinates $x_i$, $F_i(x)$ is
nonnegative and has zero product. -/
theorem equation_1_1_5 {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    definition_1_1_5 F x ↔ ∀ i, 0 ≤ x i ∧ 0 ≤ F x i ∧ x i * F x i = 0 :=
  Complementarity.isNonlinearSolution_iff

/-- **Definition 1.1.6** of [facchinei2003finite]. In mixed complementarity the free variables
satisfy $G(u,v)=0$, and the remaining variables satisfy $0 \le v \perp H(u,v) \ge 0$. -/
abbrev definition_1_1_6
    (G : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₁))
    (H : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₂))
    (x : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) : Prop :=
  Complementarity.IsMixedSolution G H x

/-- The affine map $x \mapsto q + Mx$, Equation (1.1.6) of [facchinei2003finite]. -/
noncomputable def equation_1_1_6 (q : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  q + M.toEuclideanLin x

/-- The box in Equation (1.1.7) of [facchinei2003finite] allows infinite upper and lower bounds.
The book uses this set with $a_i < b_i$ in every coordinate. -/
abbrev equation_1_1_7 (a b : Fin n → EReal) : Set (EuclideanSpace ℝ (Fin n)) :=
  euclideanBox a b

/-- The linear complementarity problem $\mathrm{LCP}(q,M)$ of §1.1.1 of [facchinei2003finite]. -/
noncomputable def linearComplementarity (q : EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  definition_1_1_5 (equation_1_1_6 q M) x

end FacchineiPang.Chapter01
