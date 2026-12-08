import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Projection
import Numlib.Analysis.Convex.Duality.FiniteProduct
import Numlib.Analysis.Convex.Polyhedral.NormalCone
import Numlib.Analysis.Convex.Polyhedral.Vertex
import Numlib.Analysis.Matrix.PosDef
import Numlib.LinearAlgebra.Matrix.LeastSquares
import NumlibSurface.Ye.Chapter01.Section02

/-!
# Ye, §1.3: Decision and optimization problems

Standard-form linear programs share a matrix and two vectors between the primal and dual.
The primal vector and dual slack both lie in the nonnegative orthant. Their dot product
is the primal-dual objective gap. This section also sets up affine complementarity.
-/

namespace Ye

open Matrix Set

section Alternatives

variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
private theorem sum_smul_columns (A : Matrix m n ℝ) (x : n → ℝ) :
    ∑ j, x j • Aᵀ j = A *ᵥ x := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- **Theorem 1.7** of [ye1997interior]. Every coordinate subspace is the
kernel of one matrix and the range of another. The matrices can be taken square. -/
theorem subspace_kernel_range_theorem_1_7 (L : Submodule ℝ (n → ℝ)) :
    ∃ A C : Matrix n n ℝ, LinearMap.ker A.mulVecLin = L ∧ LinearMap.range C.mulVecLin = L := by
  classical
  obtain ⟨K, h⟩ := L.exists_isCompl
  obtain ⟨A, hA⟩ := Matrix.toLin'.surjective (K.projection L h.symm)
  obtain ⟨C, hC⟩ := Matrix.toLin'.surjective (L.projection K h)
  simp only [Matrix.toLin'_apply'] at hA hC
  exact ⟨A, C, hA ▸ Submodule.ker_projection h.symm, hC ▸ Submodule.range_projection h⟩

/-- **§1.3.3** of [ye1997interior]. The least-squares objective $\|A^T y-c\|^2$. -/
noncomputable def linearLeastSquaresObjective [DecidableEq m] (A : Matrix m n ℝ)
    (c : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) : ℝ :=
  ‖toEuclideanLin Aᵀ y - c‖ ^ 2

/-- **§1.3.3** of [ye1997interior]. Minimizing the least-squares objective
is equivalent to solving the normal equations, and a minimizer exists. -/
theorem linearLeastSquares_normal_equations (A : Matrix m n ℝ) [DecidableEq m] [DecidableEq n]
    (c : EuclideanSpace ℝ n) :
    (∀ y, IsMinOn (linearLeastSquaresObjective A c) univ y ↔
      toEuclideanLin (A * Aᵀ) y = toEuclideanLin A c) ∧
    ∃ y, IsMinOn (linearLeastSquaresObjective A c) univ y := by
  have hiff (y : EuclideanSpace ℝ m) : IsMinOn (linearLeastSquaresObjective A c) univ y ↔
      Aᵀ.IsLeastSquaresSolution c y := by
    rw [isMinOn_iff, Matrix.isLeastSquaresSolution_iff]
    simp only [mem_univ, forall_const, linearLeastSquaresObjective]
    exact forall_congr' fun z : EuclideanSpace ℝ m ↦
      sq_le_sq₀ (norm_nonneg (toEuclideanLin Aᵀ y - c)) (norm_nonneg (toEuclideanLin Aᵀ z - c))
  refine ⟨fun y ↦ (hiff y).trans ?_, ⟨_, (hiff _).mpr (Matrix.isLeastSquaresSolution_pinv Aᵀ c)⟩⟩
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    (Matrix.isLeastSquaresSolution_iff_normalEquations (A := Aᵀ) (b := c) (x := y))

/-- **Theorem 1.9** of [ye1997interior], Farkas' lemma for nonnegative
feasibility of $Ax=b$. -/
theorem farkas_nonnegative_theorem_1_9 (A : Matrix m n ℝ) (b : m → ℝ) :
    (∃ x : n → ℝ, A *ᵥ x = b ∧ 0 ≤ x) ↔
      ∀ y : m → ℝ, Aᵀ *ᵥ y ≤ 0 → b ⬝ᵥ y ≤ 0 := by
  let := ConvexAnalysis.isCompatiblePairing_dotProductBilin m
  simpa only [dotProductBilin_apply_apply, Matrix.mulVec, sum_smul_columns,
    Pi.le_def, Pi.zero_apply, and_comm] using
    (ConvexAnalysis.farkas_of_pairing (dotProductBilin (A := ℝ) ℝ ℝ) Aᵀ b).symm

/-- **Theorem 1.8** of [ye1997interior]. The system $Ax=b$ is solvable
exactly when $b$ annihilates the null space of $A^T$. -/
theorem linear_system_iff_theorem_1_8 (A : Matrix m n ℝ) (b : m → ℝ) :
    (∃ x, A *ᵥ x = b) ↔ ∀ y, Aᵀ *ᵥ y = 0 → b ⬝ᵥ y = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ y hy
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, hy, dotProduct_zero]
  · intro h
    have hc : ∀ y : m → ℝ, (fromCols A (-A))ᵀ *ᵥ y ≤ 0 → b ⬝ᵥ y ≤ 0 := by
      intro y hy
      have hy' (i : n) : (Aᵀ *ᵥ y) i = 0 := by
        have h₁ := hy (Sum.inl i)
        have h₂ := hy (Sum.inr i)
        simp only [transpose_fromCols, transpose_neg, fromRows_mulVec, neg_mulVec,
          Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply] at h₁ h₂
        exact le_antisymm h₁ (neg_nonpos.mp h₂)
      exact (h y (funext hy')).le
    obtain ⟨z, hz, _⟩ := (farkas_nonnegative_theorem_1_9 (fromCols A (-A)) b).mpr hc
    refine ⟨z ∘ Sum.inl - z ∘ Sum.inr, ?_⟩
    rw [mulVec_sub]
    simpa only [fromCols_mulVec, neg_mulVec, ← sub_eq_add_neg] using hz

/-- **Theorem 1.10** of [ye1997interior]. The system $A^T y \le c$ is feasible if
and only if $c^Tx\ge 0$ on the nonnegative kernel of $A$. -/
theorem farkas_inequality_theorem_1_10 (A : Matrix m n ℝ) (c : n → ℝ) :
    (∃ y : m → ℝ, Aᵀ *ᵥ y ≤ c) ↔
      ∀ x : n → ℝ, A *ᵥ x = 0 → 0 ≤ x → 0 ≤ c ⬝ᵥ x := by
  let := ConvexAnalysis.isCompatiblePairing_dotProductBilin_flip m
  have h := ConvexAnalysis.alternative_linear_system (B := dotProductBilin (A := ℝ) ℝ ℝ) Aᵀ c
  simp only [dotProductBilin_apply_apply, sum_smul_columns, not_exists, not_and,
    not_lt] at h
  rw [show (∃ y : m → ℝ, Aᵀ *ᵥ y ≤ c) ↔ ∃ y : m → ℝ, ∀ i, y ⬝ᵥ Aᵀ i ≤ c i by
    simp only [Pi.le_def, mulVec, dotProduct_comm]]
  rw [h]
  simp only [Pi.le_def, Pi.zero_apply, dotProduct, mul_comm (c _)]
  exact forall_congr' fun x ↦ by tauto

end Alternatives

/-- **§1.3.5** of [ye1997interior]. Standard-form linear program data $(A,b,c)$. -/
structure LinearProgram (m n : Type*) where
  /-- Equality constraint matrix. -/
  A : Matrix m n ℝ
  /-- Equality constraint right-hand side. -/
  b : m → ℝ
  /-- Linear objective coefficients. -/
  c : n → ℝ

namespace LinearProgram

variable {m n : Type*} (P : LinearProgram m n)

/-- **§1.3.5** of [ye1997interior]. Primal feasibility is $Ax=b$ and $x\ge 0$. -/
def primalFeasible [Fintype n] : Set (n → ℝ) :=
  {x | P.A *ᵥ x = P.b ∧ 0 ≤ x}

/-- **§1.3.5** of [ye1997interior]. Dual feasibility is $A^Ty+s=c$ and $s\ge 0$. -/
def dualFeasible [Fintype m] : Set ((m → ℝ) × (n → ℝ)) :=
  {ys | P.Aᵀ *ᵥ ys.1 + ys.2 = P.c ∧ 0 ≤ ys.2}

@[simp]
theorem mem_primalFeasible [Fintype n] {x : n → ℝ} :
    x ∈ P.primalFeasible ↔ P.A *ᵥ x = P.b ∧ 0 ≤ x :=
  Iff.rfl

@[simp]
theorem mem_dualFeasible [Fintype m] {ys : (m → ℝ) × (n → ℝ)} :
    ys ∈ P.dualFeasible ↔ P.Aᵀ *ᵥ ys.1 + ys.2 = P.c ∧ 0 ≤ ys.2 :=
  Iff.rfl

/-- **§1.3.5** of [ye1997interior]. Primal feasible points with strictly positive coordinates. -/
def primalInterior [Fintype n] : Set (n → ℝ) :=
  P.primalFeasible ∩ positiveOrthant n

/-- **§1.3.5** of [ye1997interior]. Dual feasible pairs with strictly positive slacks. -/
def dualInterior [Fintype m] : Set ((m → ℝ) × (n → ℝ)) :=
  P.dualFeasible ∩ Prod.snd ⁻¹' positiveOrthant n

@[simp]
theorem mem_primalInterior [Fintype n] {x : n → ℝ} :
    x ∈ P.primalInterior ↔ P.A *ᵥ x = P.b ∧ ∀ i, 0 < x i := by
  constructor
  · rintro ⟨⟨hAx, _⟩, hx⟩
    exact ⟨hAx, hx⟩
  · rintro ⟨hAx, hx⟩
    exact ⟨⟨hAx, fun i ↦ (hx i).le⟩, hx⟩

@[simp]
theorem mem_dualInterior [Fintype m] {ys : (m → ℝ) × (n → ℝ)} :
    ys ∈ P.dualInterior ↔ P.Aᵀ *ᵥ ys.1 + ys.2 = P.c ∧ ∀ i, 0 < ys.2 i := by
  constructor
  · rintro ⟨⟨hAy, _⟩, hs⟩
    exact ⟨hAy, hs⟩
  · rintro ⟨hAy, hs⟩
    exact ⟨⟨hAy, fun i ↦ (hs i).le⟩, hs⟩

/-- **§1.3.5** of [ye1997interior]. The primal objective $c^T x$. -/
def primalObjective [Fintype n] (x : n → ℝ) : ℝ :=
  P.c ⬝ᵥ x

/-- **§1.3.5** of [ye1997interior]. The dual objective $b^T y$. -/
def dualObjective [Fintype m] (ys : (m → ℝ) × (n → ℝ)) : ℝ :=
  P.b ⬝ᵥ ys.1

/-- **§1.3.5** of [ye1997interior]. The set of primal minimizers. -/
def primalOptimal [Fintype n] : Set (n → ℝ) :=
  {x ∈ P.primalFeasible | IsMinOn P.primalObjective P.primalFeasible x}

/-- **§1.3.5** of [ye1997interior]. The set of dual maximizers. -/
def dualOptimal [Fintype m] : Set ((m → ℝ) × (n → ℝ)) :=
  {ys ∈ P.dualFeasible | IsMaxOn P.dualObjective P.dualFeasible ys}

/-- **§1.3.5** of [ye1997interior]. The difference of primal and dual objectives. -/
def dualityGap [Fintype m] [Fintype n] (x : n → ℝ) (ys : (m → ℝ) × (n → ℝ)) : ℝ :=
  P.primalObjective x - P.dualObjective ys

variable [Fintype m] [Fintype n] {P}

/-- **Equation (1.1)** of [ye1997interior]. At a feasible pair, the duality gap
equals the complementarity gap $x^Ts$. -/
theorem dualityGap_eq_dotProduct {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (hx : x ∈ P.primalFeasible) (hy : ys ∈ P.dualFeasible) :
    P.dualityGap x ys = x ⬝ᵥ ys.2 := by
  obtain ⟨hAx, _⟩ := P.mem_primalFeasible.mp hx
  obtain ⟨hAy, _⟩ := P.mem_dualFeasible.mp hy
  simp only [dualityGap, primalObjective, dualObjective]
  rw [dotProduct_comm P.c x, ← hAy, dotProduct_add, dotProduct_transpose_mulVec, hAx,
    dotProduct_comm ys.1 P.b]
  ring

/-- **Theorem 1.11** of [ye1997interior], weak duality. The primal objective at
a feasible vector is at least the objective of every feasible dual pair. -/
theorem weak_duality_theorem_1_11 {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (hx : x ∈ P.primalFeasible) (hy : ys ∈ P.dualFeasible) :
    P.dualObjective ys ≤ P.primalObjective x := by
  apply sub_nonneg.mp
  rw [← dualityGap, dualityGap_eq_dotProduct hx hy]
  exact dotProduct_nonneg_of_nonneg (P.mem_primalFeasible.mp hx).2 (P.mem_dualFeasible.mp hy).2

/-- **Equation (1.2)** of [ye1997interior]. Among feasible pairs, equality of the
objectives is equivalent to coordinatewise complementary slackness. -/
theorem objective_eq_iff_complementary {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (hx : x ∈ P.primalFeasible) (hy : ys ∈ P.dualFeasible) :
    P.primalObjective x = P.dualObjective ys ↔ ∀ j, x j * ys.2 j = 0 := by
  rw [← sub_eq_zero, ← dualityGap, dualityGap_eq_dotProduct hx hy]
  unfold dotProduct
  rw [Finset.sum_eq_zero_iff_of_nonneg]
  · simp
  · exact fun j _ ↦ mul_nonneg ((P.mem_primalFeasible.mp hx).2 j) ((P.mem_dualFeasible.mp hy).2 j)

private theorem exists_dual_of_primalOptimal {x : n → ℝ} (hx : x ∈ P.primalOptimal) :
    ∃ ys ∈ P.dualFeasible, P.primalObjective x = P.dualObjective ys := by
  classical
  let B := dotProductBilin (A := ℝ) (m := n) ℝ ℝ
  let := ConvexAnalysis.isCompatiblePairing_dotProductBilin_flip n
  let a : n → n → ℝ := fun j ↦ -Pi.single j 1
  have hBi (z : n → ℝ) (j : n) : B z (a j) = -z j := by
    simp [B, a]
  have hBe (z : n → ℝ) (i : m) : B z (P.A i) = (P.A *ᵥ z) i := dotProduct_comm _ _
  have hset : {z | (∀ j, B z (a j) ≤ 0) ∧ (∀ i, B z (P.A i) = P.b i)} =
      P.primalFeasible := by
    ext z
    simp only [mem_ofPred_eq, hBi, hBe, neg_nonpos, mem_primalFeasible, funext_iff, Pi.le_def,
      Pi.zero_apply, and_comm]
  have hx' := P.mem_primalFeasible.mp hx.1
  have hnormal : -P.c ∈ ConvexAnalysis.normalCone B P.primalFeasible x := by
    rw [ConvexAnalysis.mem_normalCone]
    intro z hz
    change (z - x) ⬝ᵥ (-P.c) ≤ 0
    rw [dotProduct_neg, sub_dotProduct, neg_nonpos, sub_nonneg,
      dotProduct_comm z, dotProduct_comm x]
    exact isMinOn_iff.mp hx.2 z hz
  rw [← hset] at hnormal
  obtain ⟨s, μ, hs, hsum, hcomp⟩ :=
    (ConvexAnalysis.mem_normalCone_linearConstraints_iff (B := B)
      (a := a) (α := 0) (c := P.A) (γ := P.b)
      (fun j ↦ by simpa [hBi] using hx'.2 j) (fun i ↦ by simp [hBe, hx'.1])).mp hnormal
  have hsum' : P.Aᵀ *ᵥ μ - s = -P.c := by
    rw [← sum_smul_columns, transpose_transpose]
    convert hsum using 1
    ext j
    simp [a, Finset.sum_apply, Pi.single_apply, mul_ite, sub_eq_add_neg]
  have hdual : (-μ, s) ∈ P.dualFeasible := by
    refine ⟨?_, hs⟩
    rw [mulVec_neg]
    exact (neg_add_eq_sub _ _).trans ((neg_sub _ _).symm.trans (by rw [hsum', neg_neg]))
  refine ⟨(-μ, s), hdual, (objective_eq_iff_complementary hx.1 hdual).mpr ?_⟩
  intro j
  simpa [hBi, mul_comm] using hcomp j

/-- **Theorem 1.12** of [ye1997interior], strong duality in optimality form.
A feasible point is primal optimal exactly when some feasible dual pair has the same value.
The two nonemptiness hypotheses in the text follow locally in the forward direction
from primal optimality and the multiplier conclusion. -/
theorem strong_duality_theorem_1_12 (x : n → ℝ) :
    x ∈ P.primalOptimal ↔
      x ∈ P.primalFeasible ∧ ∃ ys ∈ P.dualFeasible, P.primalObjective x = P.dualObjective ys := by
  constructor
  · exact fun hx ↦ ⟨hx.1, exists_dual_of_primalOptimal hx⟩
  · rintro ⟨hx, ys, hy, hxy⟩
    refine ⟨hx, isMinOn_iff.mpr fun z hz ↦ ?_⟩
    rw [hxy]
    exact weak_duality_theorem_1_11 hz hy

omit [Fintype m] in
private theorem polyhedral_primalFeasible [Finite m] :
    ConvexAnalysis.Polyhedral P.primalFeasible := by
  let f : m → (n → ℝ) →ₗ[ℝ] ℝ := fun i ↦ dotProductBilin ℝ ℝ (P.A i)
  let g : n → (n → ℝ) →ₗ[ℝ] ℝ := fun j ↦ LinearMap.proj j
  have hset : P.primalFeasible =
      (⋂ i, {x | f i x ≤ P.b i}) ∩ (⋂ i, {x | (-f i) x ≤ -P.b i}) ∩
        ⋂ j, {x | (-g j) x ≤ 0} := by
    ext x
    simp only [mem_primalFeasible, mem_inter_iff, mem_iInter, mem_ofPred_eq, LinearMap.neg_apply,
      neg_le_neg_iff, neg_nonpos]
    have he : (∀ i, f i x ≤ P.b i) ∧ (∀ i, P.b i ≤ f i x) ↔ P.A *ᵥ x = P.b := by
      rw [funext_iff]
      exact ⟨fun h i ↦ le_antisymm (h.1 i) (h.2 i),
        fun h ↦ ⟨fun i ↦ (h i).le, fun i ↦ (h i).ge⟩⟩
    rw [he]
    rfl
  rw [hset]
  have hp := ConvexAnalysis.polyhedral_iInter fun i ↦
    ConvexAnalysis.polyhedral_halfSpace (f i) (P.b i)
  have hn := ConvexAnalysis.polyhedral_iInter fun i ↦
    ConvexAnalysis.polyhedral_halfSpace (-f i) (-P.b i)
  exact (hp.inter hn).inter
    (ConvexAnalysis.polyhedral_iInter fun j ↦ ConvexAnalysis.polyhedral_halfSpace (-g j) _)

/-- **Theorem 1.13** of [ye1997interior]. If both problems are feasible, then
both attain their optima and the optimal objectives agree. -/
theorem lp_duality_theorem_1_13 (hp : P.primalFeasible.Nonempty) (hd : P.dualFeasible.Nonempty) :
    ∃ x ∈ P.primalOptimal, ∃ ys ∈ P.dualOptimal, P.primalObjective x = P.dualObjective ys := by
  let f : (n → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ P.c
  have hclosed : IsClosed (f '' P.primalFeasible) :=
    (polyhedral_primalFeasible.image f).isClosed
  obtain ⟨ys₀, hy₀⟩ := hd
  have hlower : BddBelow (f '' P.primalFeasible) := by
    refine ⟨P.dualObjective ys₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact weak_duality_theorem_1_11 hx hy₀
  obtain ⟨x, hx, hxval⟩ := hclosed.csInf_mem (hp.image f) hlower
  have hxopt : x ∈ P.primalOptimal := by
    refine ⟨hx, isMinOn_iff.mpr fun z hz ↦ ?_⟩
    change f x ≤ f z
    rw [hxval]
    exact csInf_le hlower ⟨z, hz, rfl⟩
  obtain ⟨ys, hys, hval⟩ := exists_dual_of_primalOptimal hxopt
  refine ⟨x, hxopt, ys, ⟨hys, isMaxOn_iff.mpr fun ws hws ↦ ?_⟩, hval⟩
  rw [← hval]
  exact weak_duality_theorem_1_11 hx hws

/-- **§1.3.5** of [ye1997interior]. Strictly complementary pairs are feasible
pairs with zero coordinate products and positive coordinate sums. -/
def strictlyComplementary (P : LinearProgram m n) (x : n → ℝ) (ys : (m → ℝ) × (n → ℝ)) : Prop :=
  x ∈ P.primalFeasible ∧ ys ∈ P.dualFeasible ∧
    (∀ j, x j * ys.2 j = 0) ∧ ∀ j, 0 < x j + ys.2 j

/-- A coordinate missing from the entire primal optimal face can be made positive
in the dual slack. The multiplier for maximizing that coordinate over the optimal
face gives a direction along which to adjust the original dual optimum. -/
private theorem slack_pos_of_all_optimal_coordinate_eq_zero
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (hx : x ∈ P.primalFeasible)
    (hy : ys ∈ P.dualFeasible) (hval : P.primalObjective x = P.dualObjective ys)
    (j : n) (hz : ∀ z ∈ P.primalOptimal, z j = 0) :
    ∃ qs ∈ P.dualFeasible, P.primalObjective x = P.dualObjective qs ∧ 0 < qs.2 j := by
  classical
  let e : n → ℝ := Pi.single j 1
  let R : Matrix Unit n ℝ := Matrix.of (fun _ ↦ P.c)
  let P' : LinearProgram (m ⊕ Unit) n :=
    ⟨fromRows P.A R, Sum.elim P.b (fun _ ↦ P.primalObjective x), -e⟩
  have hpf (z : n → ℝ) :
      z ∈ P'.primalFeasible ↔ z ∈ P.primalFeasible ∧
        P.primalObjective z = P.primalObjective x := by
    simp only [mem_primalFeasible, P', fromRows_mulVec, Sum.elim_eq_iff]
    change (P.A *ᵥ z = P.b ∧ (fun _ : Unit ↦ P.primalObjective z) =
      (fun _ ↦ P.primalObjective x)) ∧ 0 ≤ z ↔ _
    simp [funext_iff]; tauto
  have hobj (z : n → ℝ) : P'.primalObjective z = -z j := by
    simp [P', primalObjective, e]
  have heqx : x j = 0 := hz x ((strong_duality_theorem_1_12 x).mpr ⟨hx, ys, hy, hval⟩)
  have hmin : x ∈ P'.primalOptimal := by
    refine ⟨(hpf x).mpr ⟨hx, rfl⟩, isMinOn_iff.mpr fun z hz' ↦ ?_⟩
    obtain ⟨hzf, hsame⟩ := (hpf z).mp hz'
    have heqz := hz z ((strong_duality_theorem_1_12 z).mpr ⟨hzf, ys, hy, hsame.trans hval⟩)
    simp [hobj, heqx, heqz]
  obtain ⟨⟨u, q⟩, hu, huval⟩ := ((strong_duality_theorem_1_12 x).mp hmin).2
  let v : m → ℝ := u ∘ Sum.inl
  let t : ℝ := u (Sum.inr ())
  have heq : P.Aᵀ *ᵥ v + t • P.c + q = -e := by
    have hh := (P'.mem_dualFeasible.mp hu).1
    change (fromRows P.A R)ᵀ *ᵥ u + q = -e at hh
    rw [transpose_fromRows, fromCols_mulVec] at hh
    have hc : Rᵀ *ᵥ (u ∘ Sum.inr) = t • P.c := by
      ext i
      simp [R, t, Matrix.mulVec, dotProduct, mul_comm]
    rwa [hc] at hh
  have hb : P.b ⬝ᵥ v + t * P.primalObjective x = 0 := by
    rw [hobj, heqx, neg_zero] at huval
    change 0 = Sum.elim P.b (fun _ : Unit ↦ P.primalObjective x) ⬝ᵥ u at huval
    have hU : u = Sum.elim v (fun _ : Unit ↦ t) := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => cases i; rfl
    rw [hU, sumElim_dotProduct_sumElim] at huval
    simpa [dotProduct, mul_comm] using huval.symm
  let r := |t| + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hrt : 0 ≤ r + t := by dsimp [r]; linarith [neg_abs_le t]
  let y₁ : m → ℝ := r⁻¹ • ((r + t) • ys.1 + v)
  let s₁ : n → ℝ := r⁻¹ • ((r + t) • ys.2 + q + e)
  have hq : 0 ≤ q := (P'.mem_dualFeasible.mp hu).2
  have hys : 0 ≤ ys.2 := (P.mem_dualFeasible.mp hy).2
  have he : 0 ≤ e := by intro i; simp [e, Pi.single_apply]; split <;> norm_num
  have hfeas : (y₁, s₁) ∈ P.dualFeasible := by
    refine ⟨?_, ?_⟩
    · change P.Aᵀ *ᵥ y₁ + s₁ = P.c
      rw [show P.Aᵀ *ᵥ y₁ = r⁻¹ • ((r + t) • (P.Aᵀ *ᵥ ys.1) + P.Aᵀ *ᵥ v) by
        simp only [y₁, mulVec_smul, mulVec_add]]
      change r⁻¹ • ((r + t) • (P.Aᵀ *ᵥ ys.1) + P.Aᵀ *ᵥ v) +
        r⁻¹ • ((r + t) • ys.2 + q + e) = P.c
      rw [← smul_add]
      have hmain : (r + t) • (P.Aᵀ *ᵥ ys.1) + P.Aᵀ *ᵥ v + ((r + t) • ys.2 + q + e) =
          r • P.c := by
        calc
          _ = (r + t) • (P.Aᵀ *ᵥ ys.1 + ys.2) + (P.Aᵀ *ᵥ v + q + e) := by module
          _ = (r + t) • P.c + (P.Aᵀ *ᵥ v + q + e) := by rw [(P.mem_dualFeasible.mp hy).1]
          _ = r • P.c + (P.Aᵀ *ᵥ v + t • P.c + q + e) := by module
          _ = r • P.c := by rw [heq, neg_add_cancel, add_zero]
      rw [hmain, inv_smul_smul₀ hr.ne']
    · exact smul_nonneg (inv_nonneg.mpr hr.le) (add_nonneg (add_nonneg
        (smul_nonneg hrt hys) hq) he)
  refine ⟨(y₁, s₁), hfeas, ?_, ?_⟩
  · change P.primalObjective x = P.b ⬝ᵥ y₁
    dsimp only [y₁]
    rw [dotProduct_smul, smul_eq_mul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    change P.primalObjective x = r⁻¹ * ((r + t) * P.dualObjective ys + P.b ⬝ᵥ v)
    rw [← hval]
    have hmul : (r + t) * P.primalObjective x + P.b ⬝ᵥ v =
        r * P.primalObjective x := by linarith only [hb]
    rw [hmul, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  · change 0 < s₁ j
    have hn : 0 ≤ (r + t) * ys.2 j + q j := add_nonneg (mul_nonneg hrt (hys j)) (hq j)
    have hej : e j = 1 := by simp [e]
    change 0 < r⁻¹ * ((r + t) * ys.2 j + q j + e j)
    rw [hej]
    exact mul_pos (inv_pos.mpr hr) (by linarith only [hn])

private def IsEqualValuePair (P : LinearProgram m n) (x : n → ℝ)
    (ys : (m → ℝ) × (n → ℝ)) : Prop :=
  x ∈ P.primalFeasible ∧ ys ∈ P.dualFeasible ∧ P.primalObjective x = P.dualObjective ys

private theorem equalValue_midpoint
    {x z : n → ℝ} {ys ws : (m → ℝ) × (n → ℝ)}
    (hx : P.IsEqualValuePair x ys) (hz : P.IsEqualValuePair z ws) :
    P.IsEqualValuePair ((1 / 2 : ℝ) • (x + z)) ((1 / 2 : ℝ) • (ys + ws)) := by
  obtain ⟨⟨hxA, hx₀⟩, ⟨hyA, hy₀⟩, hxy⟩ := hx
  obtain ⟨⟨hzA, hz₀⟩, ⟨hwA, hw₀⟩, hzw⟩ := hz
  refine ⟨⟨?_, smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (add_nonneg hx₀ hz₀)⟩,
    ⟨?_, smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (add_nonneg hy₀ hw₀)⟩, ?_⟩
  · rw [mulVec_smul, mulVec_add, hxA, hzA]
    ext i
    change 1 / 2 * (P.b i + P.b i) = P.b i
    ring
  · change P.Aᵀ *ᵥ ((1 / 2 : ℝ) • (ys.1 + ws.1)) +
      (1 / 2 : ℝ) • (ys.2 + ws.2) = P.c
    rw [mulVec_smul, mulVec_add, ← smul_add,
      add_add_add_comm, hyA, hwA]
    ext i
    change 1 / 2 * (P.c i + P.c i) = P.c i
    ring
  · change P.c ⬝ᵥ ((1 / 2 : ℝ) • (x + z)) = P.b ⬝ᵥ ((1 / 2 : ℝ) • (ys.1 + ws.1))
    simp only [dotProduct_smul, dotProduct_add]
    rw [show P.c ⬝ᵥ x = P.b ⬝ᵥ ys.1 from hxy,
      show P.c ⬝ᵥ z = P.b ⬝ᵥ ws.1 from hzw]

private theorem exists_strict_of_equalValuePair {x₀ : n → ℝ}
    {ys₀ : (m → ℝ) × (n → ℝ)} (h₀ : P.IsEqualValuePair x₀ ys₀) :
    ∃ x ys, P.strictlyComplementary x ys := by
  classical
  have hlocal (j : n) :
      ∃ x ys, P.IsEqualValuePair x ys ∧ 0 < x j + ys.2 j := by
    by_cases hj : ∃ x ∈ P.primalOptimal, 0 < x j
    · obtain ⟨x, hx, hxj⟩ := hj
      have hval : P.primalObjective x = P.dualObjective ys₀ := by
        refine le_antisymm ((isMinOn_iff.mp hx.2 x₀ h₀.1).trans_eq h₀.2.2) ?_
        exact weak_duality_theorem_1_11 hx.1 h₀.2.1
      exact ⟨x, ys₀, ⟨hx.1, h₀.2.1, hval⟩,
        add_pos_of_pos_of_nonneg hxj ((P.mem_dualFeasible.mp h₀.2.1).2 j)⟩
    · have hz (z : n → ℝ) (hz : z ∈ P.primalOptimal) : z j = 0 :=
        le_antisymm (le_of_not_gt fun h ↦ hj ⟨z, hz, h⟩) ((P.mem_primalFeasible.mp hz.1).2 j)
      obtain ⟨ys, hy, hval, hpos⟩ :=
        slack_pos_of_all_optimal_coordinate_eq_zero h₀.1 h₀.2.1 h₀.2.2 j hz
      exact ⟨x₀, ys, ⟨h₀.1, hy, hval⟩,
        add_pos_of_nonneg_of_pos ((P.mem_primalFeasible.mp h₀.1).2 j) hpos⟩
  have hcover (S : Finset n) :
      ∃ x ys, P.IsEqualValuePair x ys ∧ ∀ j ∈ S, 0 < x j + ys.2 j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨x₀, ys₀, h₀, by simp⟩
    | insert i S _ ih =>
      obtain ⟨x, ys, hx, hS⟩ := ih
      obtain ⟨z, ws, hz, hi⟩ := hlocal i
      refine ⟨_, _, equalValue_midpoint hx hz, ?_⟩
      intro j hj
      change 0 < (1 / 2 : ℝ) * (x j + z j) + (1 / 2 : ℝ) * (ys.2 j + ws.2 j)
      have hx₀ := add_nonneg ((P.mem_primalFeasible.mp hx.1).2 j)
        ((P.mem_dualFeasible.mp hx.2.1).2 j)
      have hz₀ := add_nonneg ((P.mem_primalFeasible.mp hz.1).2 j)
        ((P.mem_dualFeasible.mp hz.2.1).2 j)
      rcases Finset.mem_insert.mp hj with rfl | hj
      · linarith only [hx₀, hi]
      · linarith only [hz₀, hS j hj]
  obtain ⟨x, ys, h, hp⟩ := hcover Finset.univ
  exact ⟨x, ys, h.1, h.2.1, (objective_eq_iff_complementary h.1 h.2.1).mp h.2.2,
    fun j ↦ hp j (Finset.mem_univ j)⟩

private theorem strictCrossProducts
    {x₁ x₂ : n → ℝ} {ys₁ ys₂ : (m → ℝ) × (n → ℝ)}
    (h₁ : P.strictlyComplementary x₁ ys₁) (h₂ : P.strictlyComplementary x₂ ys₂) :
    ∀ j, x₁ j * ys₂.2 j = 0 := by
  apply (objective_eq_iff_complementary h₁.1 h₂.2.1).mp
  apply le_antisymm _ (weak_duality_theorem_1_11 h₁.1 h₂.2.1)
  rw [(objective_eq_iff_complementary h₁.1 h₁.2.1).mpr h₁.2.2.1,
    ← (objective_eq_iff_complementary h₂.1 h₂.2.1).mpr h₂.2.2.1]
  exact weak_duality_theorem_1_11 h₂.1 h₁.2.1

private theorem strictlyComplementary_supports_eq
    {x₁ x₂ : n → ℝ} {ys₁ ys₂ : (m → ℝ) × (n → ℝ)}
    (h₁ : P.strictlyComplementary x₁ ys₁) (h₂ : P.strictlyComplementary x₂ ys₂) :
    {j | 0 < x₁ j} = {j | 0 < x₂ j} ∧ {j | 0 < ys₁.2 j} = {j | 0 < ys₂.2 j} := by
  have hx {x₁ x₂ : n → ℝ} {ys₁ ys₂ : (m → ℝ) × (n → ℝ)}
      (h₁ : P.strictlyComplementary x₁ ys₁) (h₂ : P.strictlyComplementary x₂ ys₂)
      {j : n} (h : 0 < x₁ j) : 0 < x₂ j := by
    have hs : ys₂.2 j = 0 := (mul_eq_zero.mp (strictCrossProducts h₁ h₂ j)).resolve_left h.ne'
    simpa [hs] using h₂.2.2.2 j
  have hs {x₁ x₂ : n → ℝ} {ys₁ ys₂ : (m → ℝ) × (n → ℝ)}
      (h₁ : P.strictlyComplementary x₁ ys₁) (h₂ : P.strictlyComplementary x₂ ys₂)
      {j : n} (h : 0 < ys₁.2 j) : 0 < ys₂.2 j := by
    have hx : x₂ j = 0 := (mul_eq_zero.mp (strictCrossProducts h₂ h₁ j)).resolve_right h.ne'
    simpa [hx] using h₂.2.2.2 j
  exact ⟨Set.ext fun j ↦ ⟨hx h₁ h₂, hx h₂ h₁⟩, Set.ext fun j ↦ ⟨hs h₁ h₂, hs h₂ h₁⟩⟩

/-- **Theorem 1.14** of [ye1997interior]. When both sides of the LP are feasible,
there is a strictly complementary pair, and its primal and slack supports are
independent of the choice of strictly complementary pair. -/
theorem strict_complementarity_theorem_1_14 (hp : P.primalFeasible.Nonempty)
    (hd : P.dualFeasible.Nonempty) :
    (∃ x ys, P.strictlyComplementary x ys) ∧
    ∀ {x₁ x₂ : n → ℝ} {ys₁ ys₂ : (m → ℝ) × (n → ℝ)},
      P.strictlyComplementary x₁ ys₁ → P.strictlyComplementary x₂ ys₂ →
      {j | 0 < x₁ j} = {j | 0 < x₂ j} ∧ {j | 0 < ys₁.2 j} = {j | 0 < ys₂.2 j} := by
  obtain ⟨x, hx, ys, hy, hobj⟩ := lp_duality_theorem_1_13 hp hd
  exact ⟨exists_strict_of_equalValuePair ⟨hx.1, hy.1, hobj⟩,
    strictlyComplementary_supports_eq⟩

open scoped RealInnerProductSpace

/-- **§1.3.5** of [ye1997interior]. A column basis consists of independent columns
that span the row-coordinate space. -/
def IsColumnBasis (P : LinearProgram m n) (B : Set n) : Prop :=
  LinearIndepOn ℝ P.Aᵀ B ∧ Submodule.span ℝ (P.Aᵀ '' B) = ⊤

/-- **§1.3.5** of [ye1997interior]. A basic feasible solution is primal feasible and
vanishes outside a column basis. -/
def IsBasicFeasible (P : LinearProgram m n) (B : Set n) (x : n → ℝ) : Prop :=
  P.IsColumnBasis B ∧ x ∈ P.primalFeasible ∧ ∀ j ∉ B, x j = 0

/-- **§1.3.5** of [ye1997interior]. A basic feasible solution is optimal basic if
the corresponding dual basic point is feasible. -/
def IsOptimalBasic (P : LinearProgram m n) (B : Set n) (x : n → ℝ) : Prop :=
  P.IsBasicFeasible B x ∧ ∃ ys ∈ P.dualFeasible, ∀ j ∈ B, ys.2 j = 0

omit [Fintype m] in
private theorem exists_basicFeasible_subset {I : Set n} {x : n → ℝ}
    (hx : x ∈ P.primalFeasible) (hxI : ∀ j ∉ I, x j = 0)
    (hspan : Submodule.span ℝ (P.Aᵀ '' I) = ⊤) :
    ∃ B ⊆ I, ∃ z, P.IsBasicFeasible B z := by
  classical
  let S := I.toFinite.toFinset
  have hS : (S : Set n) = I := I.toFinite.coe_toFinset
  have hsum : ∑ i ∈ S, x i • P.Aᵀ i = P.b := by
    rw [Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by
      rw [hxI i (by rw [← hS]; exact hi), zero_smul]), sum_smul_columns]
    exact (P.mem_primalFeasible.mp hx).1
  obtain ⟨T, hTS, hind, w, hw, hwa⟩ :=
    ConvexAnalysis.exists_linearIndependent_nonnegative_sum P.Aᵀ P.b
      ⟨x, fun j _ ↦ (P.mem_primalFeasible.mp hx).2 j, hsum⟩
  have hTI : (T : Set n) ⊆ I := hS ▸ hTS
  let hL : LinearIndepOn ℝ P.Aᵀ (T : Set n) := hind
  let B := hL.extend hTI
  have hTB : (T : Set n) ⊆ B := hL.subset_extend hTI
  let z (j : n) := if j ∈ T then w j else 0
  have hz (j : n) (hj : j ∉ (T : Set n)) : z j = 0 := by
    have hj' : j ∉ T := hj
    simp [z, hj']
  refine ⟨B, hL.extend_subset hTI, z, ⟨hL.linearIndepOn_extend hTI,
    (hL.span_image_extend_eq_span_image hTI).trans hspan⟩, ⟨?_, ?_⟩,
    fun j hj ↦ hz j (fun ht ↦ hj (hTB ht))⟩
  · rw [← sum_smul_columns, ← Finset.sum_subset (Finset.subset_univ T) (fun i _ hi ↦ by
      simp [z, hi])]
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans hwa
    simp [z, hi]
  · intro j
    by_cases hj : j ∈ T <;> simp [z, hj, hw j]

omit [Fintype m] in
private theorem span_columns_eq_top (hA : Function.Surjective P.A.mulVecLin) :
    Submodule.span ℝ (P.Aᵀ '' (univ : Set n)) = ⊤ := by
  apply top_unique
  intro b _
  obtain ⟨x, rfl⟩ := hA b
  change P.A *ᵥ x ∈ _
  rw [← sum_smul_columns]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨j, mem_univ j, rfl⟩)

private theorem exists_optimalBasic_of_primalOptimal
    (hA : Function.Surjective P.A.mulVecLin) {x : n → ℝ} (hx : x ∈ P.primalOptimal) :
    ∃ B x', P.IsOptimalBasic B x' := by
  obtain ⟨_, ⟨y, s⟩, hys, hxval⟩ := (strong_duality_theorem_1_12 x).mp hx
  let e := (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm
  let a (j : n) := e (P.Aᵀ j)
  let g : EuclideanSpace ℝ m →ₗ[ℝ] ℝ := (innerₗ (EuclideanSpace ℝ m)).flip (e P.b)
  have hc (w : EuclideanSpace ℝ m) (j : n) : ⟪w, a j⟫ = (P.Aᵀ *ᵥ e.symm w) j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [a, e, WithLp.linearEquiv_symm_apply, star_trivial]
    rfl
  have hg (w : EuclideanSpace ℝ m) : g w = P.b ⬝ᵥ e.symm w := by
    simp only [g, LinearMap.flip_apply, innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      e, WithLp.linearEquiv_symm_apply, star_trivial]
    rfl
  have ha : Submodule.span ℝ (Set.range a) = ⊤ := by
    have hh := congrArg (Submodule.map e.toLinearMap) (span_columns_eq_top hA)
    rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective] at hh
    change Submodule.span ℝ ((fun v ↦ e v) '' ((fun j : n ↦ P.Aᵀ j) '' univ)) = ⊤ at hh
    rwa [← image_comp, image_univ] at hh
  have hyall : ∀ j, ⟪e y, a j⟫ ≤ P.c j := by
    intro i
    rw [hc, LinearEquiv.symm_apply_apply]
    obtain ⟨hA, hs⟩ := P.mem_dualFeasible.mp hys
    have hAi := congrFun hA i
    change (P.Aᵀ *ᵥ y) i + s i = P.c i at hAi
    have hsi : 0 ≤ s i := hs i
    linarith only [hAi, hsi]
  have hdual (w : EuclideanSpace ℝ m) (hw : ∀ i, ⟪w, a i⟫ ≤ P.c i) :
      (e.symm w, P.c - P.Aᵀ *ᵥ e.symm w) ∈ P.dualFeasible := by
    refine ⟨add_sub_cancel _ _, ?_⟩
    intro i
    exact sub_nonneg.mpr (hc w i ▸ hw i)
  have hmax (w : EuclideanSpace ℝ m) (hw : ∀ i, ⟪w, a i⟫ ≤ P.c i) :
      g w ≤ g (e y) := by
    rw [hg, hg, LinearEquiv.symm_apply_apply]
    change P.dualObjective (e.symm w, P.c - P.Aᵀ *ᵥ e.symm w) ≤ P.dualObjective (y, s)
    rw [← hxval]
    exact weak_duality_theorem_1_11 hx.1 (hdual w hw)
  obtain ⟨w, hw, hwy, hspan⟩ :=
    ConvexAnalysis.exists_maximizer_with_spanning_activeNormals ha g hyall hmax
  let I := {i | ⟪w, a i⟫ = P.c i}
  let ws := (e.symm w, P.c - P.Aᵀ *ᵥ e.symm w)
  have hws : ws ∈ P.dualFeasible := hdual w hw
  have hvalue : P.primalObjective x = P.dualObjective ws := by
    rw [hxval]
    change P.b ⬝ᵥ y = P.b ⬝ᵥ e.symm w
    rw [hg, hg, LinearEquiv.symm_apply_apply] at hwy
    exact hwy.symm
  have hsupp (i : n) (hi : i ∉ I) : x i = 0 := by
    have hsi : 0 < ws.2 i := by
      change 0 < P.c i - (P.Aᵀ *ᵥ e.symm w) i
      rw [← hc]
      exact sub_pos.mpr (lt_of_le_of_ne (hw i) hi)
    exact (mul_eq_zero.mp ((objective_eq_iff_complementary hx.1 hws).mp hvalue i)).resolve_right
      hsi.ne'
  have hspan' : Submodule.span ℝ (P.Aᵀ '' I) = ⊤ := by
    have hh := congrArg (Submodule.map e.symm.toLinearMap) hspan
    rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr e.symm.surjective] at hh
    simpa only [LinearEquiv.coe_coe, ← image_comp, a, Function.comp_def,
      LinearEquiv.symm_apply_apply] using hh
  obtain ⟨B, hB, x', hx'⟩ := exists_basicFeasible_subset hx.1 hsupp hspan'
  exact ⟨B, x', hx', ws, hws, fun i hi ↦ sub_eq_zero.mpr ((hc w i).symm.trans (hB hi)).symm⟩

/-- **Theorem 1.15** of [ye1997interior]. At full row rank, primal feasibility
implies basic feasibility, and a primal optimum implies a basic solution whose
associated dual basic point is feasible. -/
theorem fundamental_theorem_1_15 (hA : Function.Surjective P.A.mulVecLin) :
    (P.primalFeasible.Nonempty → ∃ B x, P.IsBasicFeasible B x) ∧
    (P.primalOptimal.Nonempty → ∃ B x, P.IsOptimalBasic B x) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨B, _, z, hz⟩ := exists_basicFeasible_subset hx (I := univ)
      (by simp) (span_columns_eq_top hA)
    exact ⟨B, z, hz⟩
  · rintro ⟨x, hx⟩
    exact exists_optimalBasic_of_primalOptimal hA hx

end LinearProgram

/-- **§1.3.6** of [ye1997interior]. The quadratic programming objective. -/
noncomputable def quadraticProgramObjective {n : Type*} [Fintype n]
    (Q : Matrix n n ℝ) (c x : n → ℝ) : ℝ :=
  (1 / 2) * (x ⬝ᵥ (Q *ᵥ x)) + c ⬝ᵥ x

/-- **§1.3.7** of [ye1997interior]. Feasibility for the affine complementarity
problem $s=Mx+q$. -/
def LinearComplementarityFeasible {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    (q x s : n → ℝ) : Prop :=
  s = M *ᵥ x + q ∧ 0 ≤ x ∧ 0 ≤ s

/-- **§1.3.7** of [ye1997interior]. A feasible pair is a solution of the linear
complementarity problem when all coordinate products vanish. -/
def LinearComplementaritySolution {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    (q x s : n → ℝ) : Prop :=
  LinearComplementarityFeasible M q x s ∧ ∀ j, x j * s j = 0

/-- **§1.3.8** of [ye1997interior]. A semidefinite program has symmetric
constraint coefficient matrices and a symmetric cost matrix. -/
structure SemidefiniteProgram (m n : Type*) where
  /-- Matrix coefficients of the primal equality constraints. -/
  A : m → Matrix n n ℝ
  /-- Right-hand side of the primal equality constraints. -/
  b : m → ℝ
  /-- Cost matrix of the primal problem. -/
  C : Matrix n n ℝ
  /-- Symmetry of each coefficient matrix. -/
  symm_A : ∀ i, (A i).IsSymm
  /-- Symmetry of the cost matrix. -/
  symm_C : C.IsSymm

namespace SemidefiniteProgram

variable {m n : Type*} (P : SemidefiniteProgram m n)

/-- **§1.3.8** of [ye1997interior]. A primal feasible matrix is positive
semidefinite and satisfies every equality constraint. -/
def primalFeasible [Fintype n] : Set (Matrix n n ℝ) :=
  {X | X.PosSemidef ∧ ∀ i, matrixInner (P.A i) X = P.b i}

/-- **§1.3.8** of [ye1997interior]. A dual feasible pair has positive
semidefinite matrix slack and satisfies the dual matrix equation. -/
def dualFeasible [Fintype m] : Set ((m → ℝ) × Matrix n n ℝ) :=
  {ys | ys.2.PosSemidef ∧ (∑ i, ys.1 i • P.A i) + ys.2 = P.C}

/-- **§1.3.8** of [ye1997interior]. A strictly feasible primal matrix
satisfies the equality constraints and is positive definite. -/
def primalInterior [Fintype n] : Set (Matrix n n ℝ) :=
  {X | X.PosDef ∧ ∀ i, matrixInner (P.A i) X = P.b i}

/-- **§1.3.8** of [ye1997interior]. Strict dual feasibility requires
positive definite slack in the dual matrix equation. -/
def dualInterior [Fintype m] : Set ((m → ℝ) × Matrix n n ℝ) :=
  {ys | ys.2.PosDef ∧ (∑ i, ys.1 i • P.A i) + ys.2 = P.C}

/-- **§1.3.8** of [ye1997interior]. The primal objective $C \bullet X$. -/
def primalObjective [Fintype n] (X : Matrix n n ℝ) : ℝ :=
  matrixInner P.C X

/-- **§1.3.8** of [ye1997interior]. The dual objective $b^T y$. -/
def dualObjective [Fintype m] (ys : (m → ℝ) × Matrix n n ℝ) : ℝ :=
  P.b ⬝ᵥ ys.1

variable [Fintype m] [Fintype n] {P}

/-- **§1.3.8** of [ye1997interior]. The objective gap at a feasible
semidefinite pair is the trace pairing of the primal matrix with the dual slack. -/
theorem dualityGap_eq_matrixInner {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (hX : X ∈ P.primalFeasible) (hy : ys ∈ P.dualFeasible) :
    P.primalObjective X - P.dualObjective ys = matrixInner ys.2 X := by
  obtain ⟨_, hX⟩ := hX
  obtain ⟨_, hy⟩ := hy
  simp only [primalObjective, dualObjective, ← hy, matrixInner, transpose_add, Matrix.add_mul,
    trace_add, transpose_sum, Matrix.sum_mul, trace_sum, transpose_smul, Matrix.smul_mul,
    trace_smul, smul_eq_mul]
  simp only [matrixInner] at hX
  simp only [hX, dotProduct, mul_comm (ys.1 _)]
  ring

end SemidefiniteProgram

/-- **Theorem 1.18** of [ye1997interior]. A feasible primal semidefinite
objective bounds every feasible dual objective from above. -/
theorem sdp_weak_duality_theorem_1_18 {m n : Type*} [Fintype m] [Fintype n]
    {P : SemidefiniteProgram m n} {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (hX : X ∈ P.primalFeasible) (hy : ys ∈ P.dualFeasible) :
    P.dualObjective ys ≤ P.primalObjective X := by
  apply sub_nonneg.mp
  rw [SemidefiniteProgram.dualityGap_eq_matrixInner hX hy]
  have hS : ys.2.PosSemidef := hy.1
  unfold matrixInner
  rw [← conjTranspose_eq_transpose_of_trivial, hS.1.eq]
  exact hS.trace_mul_nonneg hX.1

/-- **§1.3.10** of [ye1997interior]. A nonlinear complementarity solution
is a pair of nonnegative vectors on the graph of the field with zero
coordinate products. -/
def NonlinearComplementaritySolution {n : Type*} (f : (n → ℝ) → n → ℝ)
    (x s : n → ℝ) : Prop :=
  s = f x ∧ 0 ≤ x ∧ 0 ≤ s ∧ ∀ j, x j * s j = 0

end Ye
