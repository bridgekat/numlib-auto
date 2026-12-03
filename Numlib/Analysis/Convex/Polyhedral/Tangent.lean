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
open scoped NNReal Topology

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

private theorem eventually_ray_mem_halfspaces [Finite ι] {a : ι → E} {b : ι → ℝ} {x d : E}
    (hx : ∀ i, inner ℝ x (a i) ≤ b i)
    (hd : ∀ i, inner ℝ x (a i) = b i → inner ℝ d (a i) ≤ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, inner ℝ (x + t • d) (a i) ≤ b i := by
  rw [eventually_all]
  intro i
  by_cases hi : inner ℝ x (a i) = b i
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    rw [inner_add_left, real_inner_smul_left, hi]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) (hd i hi))
  · have hlt := lt_of_le_of_ne (hx i) hi
    have hcont : ContinuousAt (fun t : ℝ => inner ℝ (x + t • d) (a i)) 0 := by fun_prop
    have h := hcont.eventually_lt continuousAt_const (by simpa only [zero_smul, add_zero] using hlt)
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.le

private theorem mem_posTangentConeAt_of_eventually_ray {K : Set E} {x d : E}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ K) : d ∈ posTangentConeAt K x := by
  have hc : Tendsto ((↑) : ℝ≥0 → ℝ) (𝓝[≠] (0 : ℝ≥0)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ≥0)) (s := {0}ᶜ)] with t ht
      exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  have hid : Tendsto (fun t : ℝ≥0 => t) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_id
  exact mem_tangentConeAt_of_add_smul_mem hid (hc.eventually h)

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
    exact mem_posTangentConeAt_of_eventually_ray (eventually_ray_mem_halfspaces hx hd)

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

/-- At a feasible point of a polyhedron, a direction is tangent exactly when a
sufficiently short positive ray in that direction is feasible. -/
theorem Polyhedral.mem_posTangentConeAt_iff_eventually_ray [FiniteDimensional ℝ E]
    {K : Set E} (hK : Polyhedral K) {x d : E} (hx : x ∈ K) :
    d ∈ posTangentConeAt K x ↔ ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ K := by
  obtain ⟨m, a, b, hrep⟩ := hK.exists_inner_halfspaces
  rw [hrep] at hx ⊢
  rw [posTangentConeAt_halfspaces hx]
  exact ⟨eventually_ray_mem_halfspaces hx, fun h =>
    posTangentConeAt_halfspaces hx ▸ mem_posTangentConeAt_of_eventually_ray h⟩

/-- Near a feasible point of a polyhedron, every nearby feasible point has a
tangent cone that contains the tangent cone at the original point. -/
theorem Polyhedral.eventually_posTangentConeAt_subset [FiniteDimensional ℝ E]
    {K : Set E} (hK : Polyhedral K) {x : E} (hx : x ∈ K) :
    ∀ᶠ y in 𝓝[K] x, posTangentConeAt K x ⊆ posTangentConeAt K y := by
  obtain ⟨m, a, b, hrep⟩ := hK.exists_inner_halfspaces
  have hx' : ∀ i, inner ℝ x (a i) ≤ b i := by simpa only [hrep, mem_ofPred_eq] using hx
  have hstable : ∀ᶠ y in 𝓝 x, ∀ i, inner ℝ y (a i) = b i → inner ℝ x (a i) = b i := by
    rw [eventually_all]
    intro i
    by_cases hi : inner ℝ x (a i) = b i
    · exact Eventually.of_forall fun _ _ => hi
    · have hf : ContinuousAt (fun y : E => inner ℝ y (a i)) x := by fun_prop
      filter_upwards [hf.eventually_lt continuousAt_const (lt_of_le_of_ne (hx' i) hi)] with y hy h
      exact (hy.ne h).elim
  filter_upwards [hstable.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin]
    with y hs hy
  have hy' : ∀ i, inner ℝ y (a i) ≤ b i := by simpa only [hrep, mem_ofPred_eq] using hy
  rw [hrep, posTangentConeAt_halfspaces hx', posTangentConeAt_halfspaces hy']
  intro d hd i hi
  exact hd i (hs i hi)

end ConvexAnalysis
