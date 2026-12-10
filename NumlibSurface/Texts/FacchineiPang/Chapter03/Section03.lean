/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand.Isolation
import Numlib.Analysis.Convex.Polyhedral.Tangent
import Numlib.Analysis.Variational.Inequality.CriticalCone
import Numlib.Analysis.Variational.Inequality.Isolation
import Numlib.Optimization.Constrained.VICriticalCone
import Numlib.Optimization.Optimality.Unconstrained
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section03.KKT

/-!
# Local uniqueness of solutions

Section 3.3 of [facchinei2003finite] defines isolated solutions and applies the
Bouligand derivative to show that an equation has an isolated zero.
-/

open Filter Set FacchineiPang.Chapter01
open scoped Topology

namespace FacchineiPang.Chapter03

variable {n m p : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "H" => EuclideanSpace ℝ (Fin m)

/-- **Definition 3.3.1** of [facchinei2003finite]. A solution is isolated if it is the only
solution in some neighborhood. -/
def definition_3_3_1 (K : Set E) (F : E → E) (x : E) : Prop :=
  ∃ U ∈ 𝓝 x, solutionSet K F ∩ U = {x}

/-- The critical cone in §3.3.1 of [facchinei2003finite] consists of the positive tangent
directions perpendicular to the field at the base point. -/
noncomputable abbrev viCriticalCone (K : Set E) (F : E → E) (x : E) : Set E :=
  ConvexAnalysis.criticalConeAt K x (-F x)

/-- The strongly active indices in §3.3.1 are binding inequalities with positive multipliers. -/
def stronglyActive (g : Fin m → E → ℝ) (x : E) (l : Fin m → ℝ) : Set (Fin m) :=
  {j | j ∈ Constrained.activeSet g x ∧ 0 < l j}

/-- The degenerate indices in §3.3.1 are binding inequalities with zero multipliers. -/
def degenerateIndices (g : Fin m → E → ℝ) (x : E) (l : Fin m → ℝ) : Set (Fin m) :=
  {j | j ∈ Constrained.activeSet g x ∧ l j = 0}

/-- The inactive indices in §3.3.1 have strict slack and zero multipliers. -/
def inactiveIndices (g : Fin m → E → ℝ) (x : E) (l : Fin m → ℝ) : Set (Fin m) :=
  {j | g j x < 0 ∧ l j = 0}

/-- **Lemma 3.3.2** of [facchinei2003finite]. Under Abadie's constraint qualification,
the critical directions annihilate equality and strongly active gradients and have
nonpositive pairing with the gradients of the degenerate inequalities. -/
theorem lemma_3_3_2 {h : Fin p → E → ℝ} {g : Fin m → E → ℝ} {F : E → E}
    {x : E} {μ : Fin p → ℝ} {l : Fin m → ℝ} (hA : SatisfiesAbadieCQ h g x)
    (hK : equation_1_3_5 h g F x μ l) :
    viCriticalCone (equation_1_3_4 h g) F x =
      Constrained.criticalCone (fun i => fderiv ℝ (h i)) g (fun j => fderiv ℝ (g j)) x l :=
  Constrained.criticalConeAt_eq_criticalCone_of_isVIKKTPoint hA hK

open Classical in
/-- The dual cone clause of **Lemma 3.3.2** of [facchinei2003finite]. The equality
and strongly active gradients have free coefficients, and the degenerate gradients
have nonnegative coefficients. -/
theorem lemma_3_3_2_dual {h : Fin p → E → ℝ} {g : Fin m → E → ℝ} {F : E → E}
    {x : E} {μ : Fin p → ℝ} {l : Fin m → ℝ} (hA : SatisfiesAbadieCQ h g x)
    (hK : equation_1_3_5 h g F x μ l) (u : E) :
    u ∈ PointedCone.dual (innerₗ E) (viCriticalCone (equation_1_3_4 h g) F x) ↔
      ∃ (ν : Fin p → ℝ)
        (a : {j : Fin m // j ∈ Constrained.activeSet g x ∧ 0 < l j} → ℝ)
        (b : {j : Fin m // j ∈ Constrained.activeSet g x ∧ l j = 0} → ℝ),
        (∀ j, 0 ≤ b j) ∧ 0 = u + (∑ i, ν i • gradient (h i) x) +
          (∑ j, a j • gradient (g j) x) + ∑ j, b j • gradient (g j) x := by
  rw [lemma_3_3_2 hA hK]
  exact Constrained.mem_innerDual_criticalCone_iff (h := h) (g := g) (x := x) (l := l) u

/-- **Proposition 3.3.4** of [facchinei2003finite]. Strict positivity of the directional
pairing on nonzero critical directions makes the variational inequality solution isolated. -/
theorem proposition_3_3_4 {K : Set E} {F D : E → E} {x : E} (hx : definition_1_1_1 K F x)
    (hF : HasBouligandDerivativeAt F D x)
    (hpos : ∀ d ∈ viCriticalCone K F x, d ≠ 0 → 0 < inner ℝ (D d) d) :
    definition_3_3_1 K F x :=
  exists_nhds_inter_setOf_isVariationalInequalitySolution_eq_singleton hx hF hpos

/-- **Lemma 3.3.6(a)** of [facchinei2003finite]. A tangent direction at a point of a
polyhedron gives a short feasible ray, and conversely. -/
theorem lemma_3_3_6_a {K : Set E} (hK : ConvexAnalysis.Polyhedral K) {x d : E} (hx : x ∈ K) :
    d ∈ tangentCone K x ↔ ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ K :=
  hK.mem_posTangentConeAt_iff_eventually_ray hx

/-- **Lemma 3.3.6(b)** of [facchinei2003finite]. All nearby feasible points of a polyhedron
have tangent cones containing the tangent cone at the base point. -/
theorem lemma_3_3_6_b {K : Set E} (hK : ConvexAnalysis.Polyhedral K) {x : E} (hx : x ∈ K) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ K ∩ U, tangentCone K x ⊆ tangentCone K y := by
  have h := hK.eventually_posTangentConeAt_subset hx
  rw [eventually_nhdsWithin_iff] at h
  exact ⟨_, h, fun _ hy => hy.2 hy.1⟩

/-- **Definition 3.3.16** of [facchinei2003finite]. An isolated stationary point has a
neighborhood where it is the only primal stationary point. -/
def definition_3_3_16 (K : Set E) (f : E → ℝ) (x : E) : Prop :=
  ∃ U ∈ 𝓝 x, {y | equation_1_3_3 K f y} ∩ U = {x}

/-- **Definition 3.3.17(a)** of [facchinei2003finite]. An isolated local minimizer is the
only feasible local minimizer in some neighborhood. -/
def definition_3_3_17_a (K : Set E) (f : E → ℝ) (x : E) : Prop :=
  ∃ U ∈ 𝓝 x, {y ∈ K | IsLocalMinOn f K y} ∩ U = {x}

/-- **Definition 3.3.17(b)** of [facchinei2003finite]. A strict local minimizer has
strictly smaller objective value than every distinct feasible point sufficiently nearby. -/
def definition_3_3_17_b (K : Set E) (f : E → ℝ) (x : E) : Prop :=
  x ∈ K ∧ Optimization.IsStrictLocalMinOn f K x

/-- **Definition 3.3.17(c)** of [facchinei2003finite]. At a strong local minimizer,
the objective grows at least quadratically along nearby feasible displacements. -/
def definition_3_3_17_c (K : Set E) (f : E → ℝ) (x : E) : Prop :=
  x ∈ K ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝[K] x, f x + c * ‖y - x‖ ^ 2 ≤ f y

/-- **Proposition 3.3.21** of [facchinei2003finite]. A zero whose Bouligand derivative
vanishes only at the zero direction is isolated. -/
theorem proposition_3_3_21 {F : E → H} {D : E → H} {x : E}
    (hx : F x = 0) (h : HasBouligandDerivativeAt F D x) (hD : ∀ d, D d = 0 → d = 0) :
    ∃ U ∈ 𝓝 x, {y | F y = 0} ∩ U = {x} := by
  have hn := h.eventually_ne_of_eq_zero_imp hD
  rw [eventually_nhdsWithin_iff] at hn
  refine ⟨_, hn, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, mem_compl_iff]
  exact ⟨fun hy => not_not.mp (fun hne => hy.2 hne (hy.1.trans hx.symm)),
    fun hy => ⟨hy ▸ hx, fun hne => (hne hy).elim⟩⟩

/-- **Definition 3.3.23** of [facchinei2003finite]. Every row of a row representative
is the corresponding row of one of the two original matrices. -/
def definition_3_3_23_row (A B C : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i, C i = A i ∨ C i = B i

/-- **Definition 3.3.23** of [facchinei2003finite]. Every column of a column representative
is the corresponding column of one of the two original matrices. -/
def definition_3_3_23_column (A B C : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  definition_3_3_23_row A.transpose B.transpose C.transpose

end FacchineiPang.Chapter03
