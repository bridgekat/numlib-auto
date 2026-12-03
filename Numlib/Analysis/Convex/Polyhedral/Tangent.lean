/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.TangentCone.Real
import Numlib.Analysis.Convex.Polyhedral.Defs
import Numlib.Analysis.Variational.Inequality.Tangent

/-!
# Tangent cones of polyhedra

For a finite intersection of halfspaces, the positive tangent cone at a feasible point
is the intersection of the homogeneous halfspaces indexed by the active inequalities.
Every direction satisfying those inequalities gives a feasible ray near its base point.
-/

namespace ConvexAnalysis

open Filter Set
open scoped Topology

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cone of directions $d$ satisfying $\langle d,a_i\rangle\le 0$ whenever
$\langle x,a_i\rangle=b_i$. -/
def activeHalfspaceCone (a : ι → E) (b : ι → ℝ) (x : E) : PointedCone ℝ E where
  carrier := {d | ∀ i, inner ℝ x (a i) = b i → inner ℝ d (a i) ≤ 0}
  add_mem' {u v} hu hv i hi := by
    rw [inner_add_left]
    exact add_nonpos (hu i hi) (hv i hi)
  zero_mem' i hi := by rw [inner_zero_left]
  smul_mem' t {u} hu i hi := by
    change inner ℝ ((t : ℝ) • u) (a i) ≤ 0
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos t.2 (hu i hi)

/-- Membership in the active halfspace cone is the system of its homogeneous inequalities. -/
@[simp]
theorem mem_activeHalfspaceCone {a : ι → E} {b : ι → ℝ} {x d : E} :
    d ∈ activeHalfspaceCone a b x ↔ ∀ i, inner ℝ x (a i) = b i → inner ℝ d (a i) ≤ 0 :=
  Iff.rfl

/-- The active halfspace cone is closed. -/
theorem isClosed_activeHalfspaceCone (a : ι → E) (b : ι → ℝ) (x : E) :
    IsClosed (activeHalfspaceCone a b x : Set E) := by
  simp only [show (activeHalfspaceCone a b x : Set E) =
      ⋂ i, ⋂ (_ : inner ℝ x (a i) = b i), {d | inner ℝ d (a i) ≤ 0} by ext; simp]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const

/-- At a feasible point of a finite intersection of halfspaces, its positive tangent cone
is described by the homogeneous inequalities corresponding to the active constraints. -/
theorem posTangentConeAt_halfspaces [Finite ι] {a : ι → E} {b : ι → ℝ} {x : E}
    (hx : ∀ i, inner ℝ x (a i) ≤ b i) :
    posTangentConeAt {y | ∀ i, inner ℝ y (a i) ≤ b i} x =
      (activeHalfspaceCone a b x : Set E) := by
  ext d
  simp only [SetLike.mem_coe, mem_activeHalfspaceCone]
  constructor
  · intro hd i hi
    have hn := inner_nonneg_on_posTangentConeAt (v := -a i) (fun y hy ↦ ?_) hd
    · rwa [inner_neg_left, neg_nonneg, real_inner_comm] at hn
    · rw [inner_neg_left, neg_nonneg, real_inner_comm, inner_sub_left, sub_nonpos, hi]
      exact hy i
  · intro hd
    have hid : Tendsto (fun t : NNReal ↦ t) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_id
    apply mem_tangentConeAt_of_add_smul_mem hid
    change ∀ᶠ t : NNReal in 𝓝[≠] (0 : NNReal), ∀ i, inner ℝ (x + t • d) (a i) ≤ b i
    rw [eventually_all]
    intro i
    by_cases hi : inner ℝ x (a i) = b i
    · filter_upwards with t
      have h : inner ℝ (x + t • d) (a i) ≤ b i := by
        change inner ℝ (x + (t : ℝ) • d) (a i) ≤ b i
        rw [inner_add_left, real_inner_smul_left, hi]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos t.coe_nonneg (hd i hi))
      exact h
    · have hlt := lt_of_le_of_ne (hx i) hi
      have hct : ContinuousAt (fun t : NNReal ↦ inner ℝ (x + t • d) (a i)) 0 := by fun_prop
      have ht : ∀ᶠ t in 𝓝 (0 : NNReal), inner ℝ (x + t • d) (a i) < b i :=
        hct.eventually_lt continuousAt_const (by simpa only [zero_smul, add_zero] using hlt)
      exact (ht.filter_mono nhdsWithin_le_nhds).mono fun _ hu ↦ hu.le

/-- A polyhedron in a finite-dimensional real inner product space admits a representation
by finitely many inner product inequalities. -/
theorem Polyhedral.exists_inner_halfspaces [FiniteDimensional ℝ E] {K : Set E}
    (hK : Polyhedral K) :
    ∃ (m : ℕ) (a : Fin m → E) (b : Fin m → ℝ), K = {x | ∀ i, inner ℝ x (a i) ≤ b i} := by
  classical
  obtain ⟨s, rfl⟩ := hK
  let e := Fintype.equivFin ↥s
  let q (i : Fin (Fintype.card ↥s)) := (e.symm i : (E →ₗ[ℝ] ℝ) × ℝ)
  let a (i : Fin (Fintype.card ↥s)) :=
    (InnerProductSpace.toDual ℝ E).symm (q i).1.toContinuousLinearMap
  refine ⟨_, a, fun i ↦ (q i).2, ?_⟩
  have ha (x : E) (i : Fin (Fintype.card ↥s)) : inner ℝ x (a i) = (q i).1 x := by
    change inner ℝ x ((InnerProductSpace.toDual ℝ E).symm
      (q i).1.toContinuousLinearMap) = (q i).1 x
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rfl
  ext x
  simp only [Set.mem_ofPred, ha]
  constructor
  · exact fun h i ↦ h (q i) (e.symm i).property
  · intro h v hv
    simpa only [q, Equiv.symm_apply_apply] using h (e ⟨v, hv⟩)

end ConvexAnalysis
