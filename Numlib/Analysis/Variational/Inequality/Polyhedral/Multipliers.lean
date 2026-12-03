/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Numlib.Analysis.Convex.Polyhedral.Calculus

/-!
# Optimal multipliers of linear constraints

For a linear objective with coefficient $w$ and constraints $Axle b$, the multipliers
are nonnegative vectors satisfying $w+A^*lambda=0$. At a feasible point $x$, the gap
$langle b,lambda
angle+langle w,x
angle=langlelambda,b-Ax
angle$ is nonnegative.
If some multiplier makes it zero, the multipliers that do so form a polyhedron. They
are exactly the minimizers of $langle b,lambda
angle$ on the dual feasible set.
-/

open Set ConvexAnalysis

noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]

/-- The polyhedron given by the inequalities $Axle b$ in each coordinate. -/
def polyhedralInequalitySet (A : V →ₗ[ℝ] EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι) : Set V :=
  {x | ∀ i, A x i ≤ b i}

variable [FiniteDimensional ℝ V]

/-- The dual feasible multipliers are nonnegative and satisfy $w+A^*lambda=0$. -/
def linearVIDualFeasibleSet (A : V →ₗ[ℝ] EuclideanSpace ℝ ι) (w : V) :
    Set (EuclideanSpace ℝ ι) :=
  A.adjoint ⁻¹' {-w} ∩ {l | ∀ i, 0 ≤ l i}

/-- Membership in the dual feasible set is adjoint stationarity and componentwise
nonnegativity. -/
theorem mem_linearVIDualFeasibleSet {A : V →ₗ[ℝ] EuclideanSpace ℝ ι}
    {w : V} {l : EuclideanSpace ℝ ι} :
    l ∈ linearVIDualFeasibleSet A w ↔ w + A.adjoint l = 0 ∧ ∀ i, 0 ≤ l i := by
  simp only [linearVIDualFeasibleSet, mem_inter_iff, mem_preimage, mem_singleton_iff,
    mem_ofPred_eq, eq_neg_iff_add_eq_zero]
  rw [add_comm (A.adjoint l) w]

/-- The dual feasible multipliers form a polyhedron. -/
theorem polyhedral_linearVIDualFeasibleSet (A : V →ₗ[ℝ] EuclideanSpace ℝ ι) (w : V) :
    Polyhedral (linearVIDualFeasibleSet A w) := by
  refine ((polyhedral_singleton (-w)).comap A.adjoint).inter ?_
  let S (i : ι) := {l : EuclideanSpace ℝ ι | (-(EuclideanSpace.projₗ (𝕜 := ℝ) i)) l ≤ 0}
  have hS : {l : EuclideanSpace ℝ ι | ∀ i, 0 ≤ l i} = ⋂ i, S i := by
    ext l
    simp only [S, mem_ofPred_eq, mem_iInter, LinearMap.neg_apply, neg_nonpos, EuclideanSpace.projₗ,
      PiLp.projₗ_apply]
  rw [hS]
  exact polyhedral_iInter fun i => polyhedral_halfSpace (-(EuclideanSpace.projₗ (𝕜 := ℝ) i)) 0

/-- The KKT multipliers at $x$ for the field value $w$ satisfy primal and dual feasibility
and complementary slackness. -/
def polyhedralVIMultiplierSet (A : V →ₗ[ℝ] EuclideanSpace ℝ ι)
    (b : EuclideanSpace ℝ ι) (w x : V) : Set (EuclideanSpace ℝ ι) :=
  {l ∈ linearVIDualFeasibleSet A w | x ∈ polyhedralInequalitySet A b ∧
    inner ℝ l (b - A x) = 0}

/-- The optimal set of the dual minimization problem with objective
$langle b,lambda
angle$. -/
def linearVIDualOptimalSet (A : V →ₗ[ℝ] EuclideanSpace ℝ ι)
    (b : EuclideanSpace ℝ ι) (w : V) : Set (EuclideanSpace ℝ ι) :=
  {l ∈ linearVIDualFeasibleSet A w | IsMinOn (inner ℝ b) (linearVIDualFeasibleSet A w) l}

/-- The gap between the primal linear objective and the negative of the dual objective is
the pairing of the dual multiplier with the primal slack. -/
theorem inner_dual_add_primal_eq_inner_slack
    {A : V →ₗ[ℝ] EuclideanSpace ℝ ι} {b l : EuclideanSpace ℝ ι} {w : V}
    (hl : l ∈ linearVIDualFeasibleSet A w) (x : V) :
    inner ℝ b l + inner ℝ w x = inner ℝ l (b - A x) := by
  have h := congrArg (fun z => inner ℝ z x) (mem_linearVIDualFeasibleSet.mp hl).1
  rw [inner_add_left, A.adjoint_inner_left, inner_zero_left] at h
  rw [inner_sub_right, real_inner_comm b l]
  linarith only [h]

private theorem inner_slack_nonneg
    {A : V →ₗ[ℝ] EuclideanSpace ℝ ι} {b l : EuclideanSpace ℝ ι} {x w : V}
    (hx : x ∈ polyhedralInequalitySet A b) (hl : l ∈ linearVIDualFeasibleSet A w) :
    0 ≤ inner ℝ l (b - A x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (hx i)) ((mem_linearVIDualFeasibleSet.mp hl).2 i)

/-- At a point that admits a KKT multiplier, the multiplier set is the optimal set of the
dual linear program. In either direction, complementary slackness is the assertion that
the dual objective attains the lower bound $-langle w,x
angle$. -/
theorem polyhedralVIMultiplierSet_eq_dualOptimalSet
    {A : V →ₗ[ℝ] EuclideanSpace ℝ ι} {b : EuclideanSpace ℝ ι} {w x : V}
    (hne : (polyhedralVIMultiplierSet A b w x).Nonempty) :
    polyhedralVIMultiplierSet A b w x = linearVIDualOptimalSet A b w := by
  obtain ⟨l₀, hl₀, hx, hcomp₀⟩ := hne
  have hlower (l : EuclideanSpace ℝ ι) (hl : l ∈ linearVIDualFeasibleSet A w) :
      -inner ℝ w x ≤ inner ℝ b l := by
    linarith only [inner_dual_add_primal_eq_inner_slack (b := b) hl x, inner_slack_nonneg hx hl]
  have hopt₀ : inner ℝ b l₀ = -inner ℝ w x := by
    linarith only [inner_dual_add_primal_eq_inner_slack (b := b) hl₀ x, hcomp₀]
  ext l
  constructor
  · rintro ⟨hl, _, hcomp⟩
    refine ⟨hl, fun k hk => ?_⟩
    have heq : inner ℝ b l = -inner ℝ w x := by
      linarith only [inner_dual_add_primal_eq_inner_slack (b := b) hl x, hcomp]
    exact heq.le.trans (hlower k hk)
  · rintro ⟨hl, hmin⟩
    refine ⟨hl, hx, ?_⟩
    have hupper : inner ℝ b l ≤ inner ℝ b l₀ := hmin hl₀
    linarith only [inner_dual_add_primal_eq_inner_slack (b := b) hl x, hlower l hl, hopt₀, hupper]

/-- If one complementary pair exists, the dual optimal set is a polyhedron. It is the
intersection of the dual feasible polyhedron and the level hyperplane of the dual objective. -/
theorem polyhedral_linearVIDualOptimalSet
    {A : V →ₗ[ℝ] EuclideanSpace ℝ ι} {b : EuclideanSpace ℝ ι} {w x : V}
    (hne : (polyhedralVIMultiplierSet A b w x).Nonempty) :
    Polyhedral (linearVIDualOptimalSet A b w) := by
  have hx : x ∈ polyhedralInequalitySet A b := by
    obtain ⟨l, hl⟩ := hne
    exact hl.2.1
  rw [← polyhedralVIMultiplierSet_eq_dualOptimalSet hne]
  have hset : polyhedralVIMultiplierSet A b w x =
      linearVIDualFeasibleSet A w ∩ (innerₗ (EuclideanSpace ℝ ι) b) ⁻¹' {-inner ℝ w x} := by
    ext l
    refine ⟨fun ⟨hl, _, hcomp⟩ => ⟨hl, ?_⟩, fun ⟨hl, h⟩ => ⟨hl, hx, ?_⟩⟩
    · rw [mem_preimage, mem_singleton_iff, innerₗ_apply_apply]
      linarith only [inner_dual_add_primal_eq_inner_slack (b := b) hl x, hcomp]
    · rw [mem_preimage, mem_singleton_iff, innerₗ_apply_apply] at h
      linarith only [inner_dual_add_primal_eq_inner_slack (b := b) hl x, h]
  rw [hset]
  exact (polyhedral_linearVIDualFeasibleSet A w).inter
    ((polyhedral_singleton (-inner ℝ w x)).comap (innerₗ (EuclideanSpace ℝ ι) b))
