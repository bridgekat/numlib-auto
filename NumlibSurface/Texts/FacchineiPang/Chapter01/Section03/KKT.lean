/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Quasi
import Numlib.Optimization.Constrained.VariationalInequality
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# Tangent cones and the KKT system of a variational inequality

Section 1.3 of [facchinei2003finite] relates the Euclidean tangent and normal cones, defines
the quasi-variational inequality and Abadie's constraint qualification, and describes the
Karush–Kuhn–Tucker system of the variational inequality using a vector Lagrangian.
-/

open Set
open scoped Pointwise

namespace FacchineiPang.Chapter01

variable {n p m : ℕ}

local notation "Rⁿ" => EuclideanSpace ℝ (Fin n)

/-- The tangent cone $\mathcal{T}(x;K)$ in §1.3.1 of [facchinei2003finite] is the positive
tangent cone of $K$ at $x$. -/
abbrev tangentCone (K : Set Rⁿ) (x : Rⁿ) : Set Rⁿ := posTangentConeAt K x

/-- In §1.3.1 of [facchinei2003finite], the quasi-variational inequality requires $x \in K(x)$
and nonnegative pairing of $F(x)$ with every feasible displacement from $x$. -/
abbrev IsQVISolution (K : Rⁿ → Set Rⁿ) (F : Rⁿ → Rⁿ) (x : Rⁿ) : Prop :=
  IsQuasiVariationalInequalitySolution K F x

/-- Equation (1.3.3) of [facchinei2003finite] characterizes primal stationary points of
a constrained optimization problem using the positive tangent cone. -/
noncomputable def equation_1_3_3 (K : Set Rⁿ) (f : Rⁿ → ℝ) (x : Rⁿ) : Prop :=
  x ∈ K ∧ ∀ y ∈ (x + ·) '' tangentCone K x, 0 ≤ inner ℝ (gradient f x) (y - x)

/-- A differentiable objective at a feasible local minimum satisfies the primal stationarity
condition (1.3.3) of [facchinei2003finite]. -/
theorem equation_1_3_3_of_isLocalMinOn {K : Set Rⁿ} {f : Rⁿ → ℝ} {x : Rⁿ} (hx : x ∈ K)
    (hmin : IsLocalMinOn f K x) (hdf : DifferentiableAt ℝ f x) : equation_1_3_3 K f x := by
  refine ⟨hx, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  have h := hmin.hasFDerivWithinAt_nonneg hdf.hasFDerivAt.hasFDerivWithinAt hd
  simpa only [add_sub_cancel_left, ← toDual_gradient, InnerProductSpace.toDual_apply_apply] using h

/-- At a feasible point, condition (1.3.3) is a quasi-variational inequality with the translated
tangent cone as its candidate-dependent feasible set. -/
theorem equation_1_3_3_iff_isQVISolution {K : Set Rⁿ} {f : Rⁿ → ℝ} {x : Rⁿ} (hx : x ∈ K) :
    equation_1_3_3 K f x ↔ IsQVISolution (fun z => (z + ·) '' tangentCone K z) (gradient f) x := by
  rw [equation_1_3_3, IsQVISolution, isQuasiVariationalInequalitySolution_iff]
  have hmem : x ∈ (x + ·) '' tangentCone K x :=
    ⟨0, zero_mem_tangentConeAt (subset_closure hx), add_zero x⟩
  simp only [hx, hmem, true_and]

/-- **Proposition 1.3.2** of [facchinei2003finite]. At a point of a convex set, the dual cone
of the tangent cone is the negative of the normal cone. -/
theorem proposition_1_3_2 {K : Set Rⁿ} (hK : Convex ℝ K) {x : Rⁿ} (hx : x ∈ K) :
    (PointedCone.dual (innerₗ Rⁿ) (tangentCone K x) : Set Rⁿ) =
      -ConvexAnalysis.normalCone (innerₗ Rⁿ) K x :=
  dual_posTangentConeAt_eq_neg_normalCone hK hx

/-- Equation (1.3.4) of [facchinei2003finite] specifies a feasible set by a finite family of
equalities $h_j = 0$ and inequalities $g_i \le 0$. -/
abbrev equation_1_3_4 (h : Fin p → Rⁿ → ℝ) (g : Fin m → Rⁿ → ℝ) : Set Rⁿ := Constrained.feasible h g

/-- In §1.3.1 of [facchinei2003finite], Abadie's constraint qualification requires that a
feasible point's tangent cone equal the cone of directions satisfying the linearized constraints. -/
abbrev SatisfiesAbadieCQ (h : Fin p → Rⁿ → ℝ) (g : Fin m → Rⁿ → ℝ)
    (x : Rⁿ) : Prop :=
  Constrained.IsAbadiePoint h (fun j => fderiv ℝ (h j)) g (fun i => fderiv ℝ (g i)) x

/-- The vector Lagrangian in §1.3.2 of [facchinei2003finite] adds to $F(x)$ the gradients of
the equality and inequality constraints weighted by their multipliers. -/
noncomputable abbrev viVectorLagrangian (h : Fin p → Rⁿ → ℝ) (g : Fin m → Rⁿ → ℝ)
    (F : Rⁿ → Rⁿ) (x : Rⁿ) (μ : Fin p → ℝ) (lam : Fin m → ℝ) :
    Rⁿ :=
  Constrained.vectorLagrangian F h g x μ lam

/-- Equation (1.3.5) of [facchinei2003finite] is the vector KKT system of the variational
inequality, consisting of stationarity, feasibility and complementary slackness. -/
abbrev equation_1_3_5 (h : Fin p → Rⁿ → ℝ) (g : Fin m → Rⁿ → ℝ)
    (F : Rⁿ → Rⁿ) (x : Rⁿ) (μ : Fin p → ℝ) (lam : Fin m → ℝ) : Prop :=
  Constrained.IsVIKKTPoint F h g x μ lam

/-- Equation (1.3.7) of [facchinei2003finite] is the scalar Lagrangian with equality and
inequality constraints. -/
noncomputable abbrev equation_1_3_7 (h : Fin p → Rⁿ → ℝ) (g : Fin m → Rⁿ → ℝ)
    (f : Rⁿ → ℝ) (x : Rⁿ) (μ : Fin p → ℝ) (lam : Fin m → ℝ) : ℝ :=
  Constrained.lagrangian f h x μ + ∑ i, lam i * g i x

/-- Equation (1.3.8) of [facchinei2003finite] gives the free equation block and the
nonnegative block of the mixed complementarity formulation of the KKT system. -/
noncomputable def equation_1_3_8 (h : Fin p → Rⁿ → ℝ) (g : Fin m → Rⁿ → ℝ)
    (F : Rⁿ → Rⁿ)
    (z : (Rⁿ × (Fin p → ℝ)) × EuclideanSpace ℝ (Fin m)) :
    (Rⁿ × (Fin p → ℝ)) × EuclideanSpace ℝ (Fin m) :=
  ((viVectorLagrangian h g F z.1.1 z.1.2 (fun i => z.2 i), fun j => h j z.1.1),
    WithLp.toLp 2 fun i => -g i z.1.1)

/-- The vector KKT system is the mixed complementarity problem for Equation (1.3.8). -/
theorem equation_1_3_5_iff_isMixedSolution (h : Fin p → Rⁿ → ℝ) (g : Fin m → Rⁿ → ℝ)
    (F : Rⁿ → Rⁿ) (x : Rⁿ) (μ : Fin p → ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) :
    equation_1_3_5 h g F x μ (fun i => lam i) ↔
      Complementarity.IsMixedSolution (fun z => (equation_1_3_8 h g F z).1)
        (fun z => (equation_1_3_8 h g F z).2) ((x, μ), lam) := by
  rw [equation_1_3_5, Constrained.isVIKKTPoint_iff, Complementarity.isMixedSolution_iff]
  constructor
  · rintro ⟨hx, hs, hn, hc⟩
    have ⟨heq, hineq⟩ := Constrained.mem_feasible.mp hx
    refine ⟨Prod.ext hs (funext heq), fun i => ⟨hn i, neg_nonneg.mpr (hineq i), ?_⟩⟩
    change lam i * -g i x = 0
    rw [mul_neg, hc i, neg_zero]
  · rintro ⟨hs, hcomp⟩
    have heq : ∀ j, h j x = 0 := fun j => congrFun (congrArg Prod.snd hs) j
    refine ⟨Constrained.mem_feasible.mpr ⟨heq, fun i => neg_nonneg.mp (hcomp i).2.1⟩,
      congrArg Prod.fst hs, fun i => (hcomp i).1, fun i => ?_⟩
    have hi : lam i * -g i x = 0 := (hcomp i).2.2
    simpa only [mul_neg, neg_eq_zero] using hi

/-- The KKT multiplier set in §1.3.2 of [facchinei2003finite], at the given primal vector. -/
def viKKTMultiplierSet (h : Fin p → Rⁿ → ℝ) (g : Fin m → Rⁿ → ℝ)
    (F : Rⁿ → Rⁿ) (x : Rⁿ) : Set ((Fin p → ℝ) × (Fin m → ℝ)) :=
  {u | equation_1_3_5 h g F x u.1 u.2}

/-- **Proposition 1.3.4(a)** of [facchinei2003finite]. A solution of the variational inequality
with continuously differentiable constraints admits KKT multipliers if Abadie's constraint
qualification holds. -/
theorem proposition_1_3_4_a (h : Fin p → Rⁿ → ℝ) (g : Fin m → Rⁿ → ℝ)
    {F : Rⁿ → Rⁿ} {x : Rⁿ}
    (_hh : ∀ j, ContDiff ℝ 1 (h j)) (_hg : ∀ i, ContDiff ℝ 1 (g i))
    (hx : definition_1_1_1 (equation_1_3_4 h g) F x) (hq : SatisfiesAbadieCQ h g x) :
    ∃ (μ : Fin p → ℝ) (lam : Fin m → ℝ), equation_1_3_5 h g F x μ lam :=
  Constrained.exists_viKKTPoint_of_isAbadiePoint hx hq

/-- **Proposition 1.3.4(b)** of [facchinei2003finite]. For affine equality constraints and
convex continuously differentiable inequality constraints, the KKT system is sufficient for
solving the variational inequality. -/
theorem proposition_1_3_4_b (g : Fin m → Rⁿ → ℝ) {a : Fin p → Rⁿ →ᵃ[ℝ] ℝ} {F : Rⁿ → Rⁿ} {x : Rⁿ}
    {μ : Fin p → ℝ} {lam : Fin m → ℝ} (hc : ∀ i, ConvexOn ℝ univ (g i))
    (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hx : equation_1_3_5 (fun j => a j) g F x μ lam) :
    definition_1_1_1 (equation_1_3_4 (fun j => a j) g) F x :=
  hx.isVariationalInequalitySolution_of_affine hc
    (fun i => (hg i).differentiable one_ne_zero x)

end FacchineiPang.Chapter01
