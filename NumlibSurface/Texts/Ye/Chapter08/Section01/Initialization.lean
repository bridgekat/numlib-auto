/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter03.Section01.Proximity

/-!
# Ye, Section 8.1: Analytic centers of nested polytopes

Section 8.1 of [ye1997interior] studies the nested polytopes
$\Omega^k=\{y : b^k\le (P^k)^Ty\le a^k\}$, $m\le k\le n$, each a prefix of bilateral slabs.
Giving the two inequalities in each slab equal reciprocal half-width weights produces a positive
primal vector with zero matrix product and objective value $2k$. A common margin $\epsilon$ of
the final slabs bounds the primal potential from below (Lemma 8.1).

## Main definitions

* `Ye.NestedPolytopes`: the slab data, with a nonsingular initial square block.
* Equation (8.1), `Ye.NestedPolytopes.HasMargin`: a common positive margin in all final slabs.
* `Ye.NestedPolytopes.initialPrimal`: the reciprocal half-width starting vector.

## Main results

* Equation (8.2), `Ye.NestedPolytopes.initialPrimal_potential_le`: the initial potential bound.
* Lemma 8.1, `Ye.lemma_8_1`: the lower bound $2k\log\epsilon+2k\log(2k)$ on the potential.

## Deviations from the source

* **Equation (8.1)** (typo). The source writes $b^k$ and $a^k$ beside $P^n$; the margin is
  imposed on the final bounds $b^n$ and $a^n$. See `Ye.NestedPolytopes.HasMargin`.
* **Lemma 8.1** (typo). The source prints $\log 2k\log(\epsilon)$; the bound is
  $2k\log\epsilon$, as in its proof. See `Ye.lemma_8_1`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m : Type*} [Fintype m] {n : ℕ}

/-- **Section 8.1** of [ye1997interior]. The data for the nested polytopes
consist of the final slab bounds and normals. The initial square block of
normals is nonsingular, expressed by row independence. -/
structure NestedPolytopes (m : Type*) [Fintype m] (n : ℕ) where
  normals : Matrix m (Fin n) ℝ
  lower : Fin n → ℝ
  upper : Fin n → ℝ
  initial_le : Fintype.card m ≤ n
  initial_independent :
    LinearIndependent ℝ (fun i : m => fun j : Fin (Fintype.card m) =>
      normals i (Fin.castLE initial_le j))

namespace NestedPolytopes

variable (P : NestedPolytopes m n) {k : ℕ}

/-- The first $k$ slab normals. -/
def prefixNormals (hk : k ≤ n) : Matrix m (Fin k) ℝ :=
  P.normals.submatrix id (Fin.castLE hk)

/-- The $k$th polytope is defined by the first $k$ bilateral inequalities. -/
def polytope (hk : k ≤ n) : Set (m → ℝ) :=
  (P.prefixNormals hk)ᵀ.mulVec ⁻¹'
    Icc (fun j => P.lower (Fin.castLE hk j)) (fun j => P.upper (Fin.castLE hk j))

/-- Membership in a prefix polytope means satisfying each bilateral slab. -/
theorem mem_polytope {hk : k ≤ n} {y : m → ℝ} :
    y ∈ P.polytope hk ↔ ∀ j : Fin k,
      P.lower (Fin.castLE hk j) ≤ (P.normalsᵀ *ᵥ y) (Fin.castLE hk j) ∧
        (P.normalsᵀ *ᵥ y) (Fin.castLE hk j) ≤ P.upper (Fin.castLE hk j) := by
  exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

/-- Increasing the prefix length only adds constraints. -/
theorem polytope_subset {l : ℕ} (hkl : k ≤ l) {hk : k ≤ n} {hl : l ≤ n} :
    P.polytope hl ⊆ P.polytope hk := by
  intro y hy
  apply P.mem_polytope.mpr
  intro j
  simpa only [Fin.castLE_castLE] using P.mem_polytope.mp hy (Fin.castLE hkl j)

/-- **Equation (8.1)** of [ye1997interior]. A common positive margin $\epsilon$ is
attained by one point $y$ in all the final bilateral slabs:
$b_j+\epsilon\le(P^Ty)_j\le a_j-\epsilon$ for $j=1,\dots,n$.

**Typo.** The source prints $b^k+\epsilon e\le(P^n)^Ty\le a^k-\epsilon e$, whose sides have
different lengths. The bounds are those of the final polytope, $b^n$ and $a^n$. -/
def HasMargin (ε : ℝ) : Prop :=
  0 < ε ∧ ∃ y : m → ℝ, ∀ j : Fin n,
    P.lower j + ε ≤ (P.normalsᵀ *ᵥ y) j ∧ (P.normalsᵀ *ᵥ y) j ≤ P.upper j - ε

/-- Each slab contributes the positive normal in the upper inequality and
its negative in the lower inequality. -/
def slabMatrix (hk : k ≤ n) : Matrix m (Fin k × Bool) ℝ :=
  fun i j => if j.2 then P.normals i (Fin.castLE hk j.1) else -P.normals i (Fin.castLE hk j.1)

/-- The right-hand sides of the upper and lower inequalities are $a_j$ and
$-b_j$, respectively. -/
def slabRhs (hk : k ≤ n) : Fin k × Bool → ℝ :=
  fun j => if j.2 then P.upper (Fin.castLE hk j.1) else -P.lower (Fin.castLE hk j.1)

/-- The slack of the upper inequality of slab $j$ is $a_j-(P^Ty)_j$. -/
@[simp]
theorem slabSlack_upper (hk : k ≤ n) (y : m → ℝ) (j : Fin k) :
    polytopeSlack (P.slabMatrix hk) (P.slabRhs hk) y (j, true) =
      P.upper (Fin.castLE hk j) - (P.normalsᵀ *ᵥ y) (Fin.castLE hk j) :=
  rfl

/-- The slack of the lower inequality of slab $j$ is $(P^Ty)_j-b_j$. -/
@[simp]
theorem slabSlack_lower (hk : k ≤ n) (y : m → ℝ) (j : Fin k) :
    polytopeSlack (P.slabMatrix hk) (P.slabRhs hk) y (j, false) =
      (P.normalsᵀ *ᵥ y) (Fin.castLE hk j) - P.lower (Fin.castLE hk j) := by
  change -P.lower (Fin.castLE hk j) -
    (∑ i, -P.normals i (Fin.castLE hk j) * y i) = _
  simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  change -P.lower (Fin.castLE hk j) + (P.normalsᵀ *ᵥ y) (Fin.castLE hk j) = _
  ring

/-- The paired-column inequalities define the same polytope as the slabs. -/
theorem analyticPolytope_slabMatrix (hk : k ≤ n) :
    analyticPolytope (P.slabMatrix hk) (P.slabRhs hk) = P.polytope hk := by
  ext y
  rw [P.mem_polytope, mem_analyticPolytope]
  constructor
  · intro h j
    exact ⟨sub_nonneg.mp (P.slabSlack_lower hk y j ▸ h (j, false)),
      sub_nonneg.mp (P.slabSlack_upper hk y j ▸ h (j, true))⟩
  · rintro h ⟨j, b⟩
    cases b
    · rw [P.slabSlack_lower]
      exact sub_nonneg.mpr (h j).1
    · rw [P.slabSlack_upper]
      exact sub_nonneg.mpr (h j).2

variable {P} in
/-- The final common margin is a feasible margin for every prefix
inequality in the paired-column representation. -/
theorem HasMargin.exists_slack_ge {ε : ℝ} (hε : P.HasMargin ε) (hk : k ≤ n) :
    ∃ y, ∀ j : Fin k × Bool, ε ≤ polytopeSlack (P.slabMatrix hk) (P.slabRhs hk) y j := by
  obtain ⟨_, y, hy⟩ := hε
  refine ⟨y, ?_⟩
  rintro ⟨j, b⟩
  rcases hy (Fin.castLE hk j) with ⟨hl, hu⟩
  cases b
  · rw [P.slabSlack_lower]
    linarith only [hl]
  · rw [P.slabSlack_upper]
    linarith only [hu]

/-- The half-width parameter of one slab. -/
noncomputable def halfWidth (j : Fin n) : ℝ :=
  (P.upper j - P.lower j) / 2

variable {P} in
/-- A common margin is a lower bound on every slab half-width. -/
theorem HasMargin.le_halfWidth {ε : ℝ} (hε : P.HasMargin ε) (j : Fin n) :
    ε ≤ P.halfWidth j := by
  obtain ⟨_, y, hy⟩ := hε
  unfold halfWidth
  linarith only [(hy j).1, (hy j).2]

/-- The largest half-width among the first $k$ slabs. -/
noncomputable def maxHalfWidth (hk : k ≤ n) (hk₀ : 0 < k) : ℝ :=
  letI : Nonempty (Fin k) := ⟨⟨0, hk₀⟩⟩
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin k => P.halfWidth (Fin.castLE hk j))

/-- Every prefix half-width is bounded by the largest one. -/
theorem halfWidth_le_maxHalfWidth (hk : k ≤ n) (hk₀ : 0 < k) (j : Fin k) :
    P.halfWidth (Fin.castLE hk j) ≤ P.maxHalfWidth hk hk₀ := by
  exact Finset.le_sup' (fun i : Fin k => P.halfWidth (Fin.castLE hk i)) (Finset.mem_univ j)

/-- The primal starting vector assigns each inequality the reciprocal
half-width of its slab. -/
noncomputable def initialPrimal (hk : k ≤ n) : Fin k × Bool → ℝ :=
  fun j => (P.halfWidth (Fin.castLE hk j.1))⁻¹

/-- Equal weights on opposite columns cancel, and the initial primal
vector is strictly positive. -/
theorem initialPrimal_mem_primalCone {ε : ℝ} (hε : P.HasMargin ε) (hk : k ≤ n) :
    P.initialPrimal hk ∈ primalAnalyticCone (P.slabMatrix hk) := by
  refine ⟨?_, fun j => inv_pos.mpr (hε.1.trans_le (hε.le_halfWidth (Fin.castLE hk j.1)))⟩
  funext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
    slabMatrix, initialPrimal, ite_true, Bool.false_eq_true, ite_false, neg_mul, add_neg_cancel,
    Finset.sum_const_zero, Pi.zero_apply]

/-- The initial primal objective is exactly two per slab. -/
theorem initialPrimal_objective {ε : ℝ} (hε : P.HasMargin ε) (hk : k ≤ n) :
    P.slabRhs hk ⬝ᵥ P.initialPrimal hk = 2 * (k : ℝ) := by
  rw [dotProduct, Fintype.sum_prod_type]
  have hterm (j : Fin k) :
      (∑ b : Bool, P.slabRhs hk (j, b) * P.initialPrimal hk (j, b)) = 2 := by
    simp only [Fintype.sum_bool, slabRhs, initialPrimal, ite_true, Bool.false_eq_true, ite_false]
    let i := Fin.castLE hk j
    have hw : 0 < P.halfWidth i := hε.1.trans_le (hε.le_halfWidth i)
    change P.upper i * (P.halfWidth i)⁻¹ + -P.lower i * (P.halfWidth i)⁻¹ = 2
    rw [← add_mul, ← sub_eq_add_neg, show P.upper i - P.lower i = 2 * P.halfWidth i by
      unfold halfWidth; ring, mul_assoc, mul_inv_cancel₀ hw.ne', mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_comm _ _

/-- **Section 8.1.1** of [ye1997interior]. The potential of the $k$th slab
system is the homogeneous primal analytic potential for its right-hand sides. -/
noncomputable def potential (hk : k ≤ n) (x : Fin k × Bool → ℝ) : ℝ :=
  primalAnalyticPotential (P.slabRhs hk) x

/-- The exact starting potential in **Equation (8.2)** of [ye1997interior]. -/
theorem initialPrimal_potential {ε : ℝ} (hε : P.HasMargin ε) (hk : k ≤ n) :
    P.potential hk (P.initialPrimal hk) =
      (2 * (k : ℝ)) * Real.log (2 * k) +
        2 * ∑ j : Fin k, Real.log (P.halfWidth (Fin.castLE hk j)) := by
  unfold potential primalAnalyticPotential dualAnalyticPotential
  rw [P.initialPrimal_objective hε hk, Fintype.card_prod]
  simp only [Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, initialPrimal, Real.log_inv, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  ring

/-- **Equation (8.2)** of [ye1997interior]. The largest half-width bounds
the initial primal potential. -/
theorem initialPrimal_potential_le {ε : ℝ} (hε : P.HasMargin ε) (hk : k ≤ n)
    (hk₀ : 0 < k) :
    P.potential hk (P.initialPrimal hk) ≤
      2 * (k : ℝ) * Real.log (2 * k) + 2 * (k : ℝ) * Real.log (P.maxHalfWidth hk hk₀) := by
  rw [P.initialPrimal_potential hε hk]
  have hsum : (∑ j : Fin k, Real.log (P.halfWidth (Fin.castLE hk j))) ≤
      (k : ℝ) * Real.log (P.maxHalfWidth hk hk₀) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
        Real.log_le_log (hε.1.trans_le (hε.le_halfWidth (Fin.castLE hk j)))
          (P.halfWidth_le_maxHalfWidth hk hk₀ j))
  linarith only [hsum]


/-- Each prefix at or beyond the square initial block has full row rank. -/
theorem prefixNormals_linearIndependent (hk : k ≤ n) (hmk : Fintype.card m ≤ k) :
    LinearIndependent ℝ (P.prefixNormals hk) := by
  let r : (Fin k → ℝ) →ₗ[ℝ] (Fin (Fintype.card m) → ℝ) :=
    LinearMap.funLeft ℝ ℝ (Fin.castLE hmk)
  apply LinearIndependent.of_comp r
  have he : r ∘ P.prefixNormals hk = (fun i : m => fun j : Fin (Fintype.card m) =>
      P.normals i (Fin.castLE P.initial_le j)) := by
    funext i j
    change P.normals i (Fin.castLE hk (Fin.castLE hmk j)) = _
    rw [Fin.castLE_castLE]
  rw [he]
  exact P.initial_independent

/-- The paired-column matrix retains the full row rank of the initial normals. -/
theorem slabMatrix_linearIndependent (hk : k ≤ n) (hmk : Fintype.card m ≤ k) :
    LinearIndependent ℝ (P.slabMatrix hk) := by
  let r : (Fin k × Bool → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.funLeft ℝ ℝ (fun j : Fin k => (j, true))
  apply LinearIndependent.of_comp r
  exact P.prefixNormals_linearIndependent hk hmk

/-- Each prefix at or beyond the square initial block is compact. The
injective transpose maps it into the product of its closed slab intervals. -/
theorem isCompact_polytope (hk : k ≤ n) (hmk : Fintype.card m ≤ k) :
    IsCompact (P.polytope hk) := by
  let T := (P.prefixNormals hk)ᵀ.mulVecLin
  have hinj : Function.Injective T := by
    change Function.Injective (P.prefixNormals hk)ᵀ.mulVec
    rw [Matrix.mulVec_injective_iff]
    exact P.prefixNormals_linearIndependent hk hmk
  have hc := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  exact hc.isCompact_preimage isCompact_Icc

/-- Under the common-margin assumption, every prefix at or beyond the
initial block has a unique dual analytic center. -/
theorem existsUnique_dualAnalyticCenter {ε : ℝ} (hε : P.HasMargin ε) (hk : k ≤ n)
    (hmk : Fintype.card m ≤ k) :
    ∃! y, IsDualAnalyticCenter (P.slabMatrix hk) (P.slabRhs hk) y := by
  apply Ye.existsUnique_dualAnalyticCenter
  · rw [P.analyticPolytope_slabMatrix hk]
    exact P.isCompact_polytope hk hmk
  · obtain ⟨y, hy⟩ := hε.exists_slack_ge hk
    exact ⟨y, fun i => hε.1.trans_le (hy i)⟩
  · rw [Matrix.mulVec_injective_iff]
    exact P.slabMatrix_linearIndependent hk hmk

end NestedPolytopes

/-- **Lemma 8.1** of [ye1997interior]. Let the nested polytopes have common margin $\epsilon$
and let $1\le k\le n$. At every strictly positive $x$ in the null space of $A^k$ the primal
potential satisfies
$$\mathcal P(x,\Omega^k)\ge 2k\log\epsilon+2k\log(2k).$$

**Typo.** The source prints the first term as $\log 2k\log(\epsilon)$. Its proof gives
$2k\log\epsilon$. -/
theorem lemma_8_1 (P : NestedPolytopes m n) {k : ℕ} (hk : k ≤ n) (hk₀ : 0 < k)
    {ε : ℝ} (hε : P.HasMargin ε) {x : Fin k × Bool → ℝ}
    (hx : x ∈ primalAnalyticCone (P.slabMatrix hk)) :
    2 * (k : ℝ) * Real.log ε + 2 * (k : ℝ) * Real.log (2 * k) ≤ P.potential hk x := by
  let : Nonempty (Fin k) := ⟨⟨0, hk₀⟩⟩
  obtain ⟨y, hy⟩ := hε.exists_slack_ge hk
  let s := polytopeSlack (P.slabMatrix hk) (P.slabRhs hk) y
  have hs (j : Fin k × Bool) : 0 < s j := hε.1.trans_le (hy j)
  have hpy : y ∈ strictAnalyticPolytope (P.slabMatrix hk) (P.slabRhs hk) := hs
  have hgap := (analyticPrimalDualPotential_min hx.2 hs).1
  rw [analyticPrimalDualPotential_eq_primal_sub_dual hx hpy] at hgap
  have hcount : (Fintype.card (Fin k × Bool) : ℝ) = 2 * k := by
    simp [Fintype.card_prod, mul_comm]
  rw [hcount] at hgap
  have hdual : 2 * (k : ℝ) * Real.log ε ≤ dualAnalyticPotential s := by
    unfold dualAnalyticPotential
    rw [← hcount]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
        Real.log_le_log hε.1 (hy j))
  change 2 * (k : ℝ) * Real.log (2 * k) ≤ P.potential hk x - dualAnalyticPotential s at hgap
  linarith only [hgap, hdual]

end Ye
