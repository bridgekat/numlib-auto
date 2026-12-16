/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Mul
import Numlib.Analysis.Convex.Function.LogPotential
import Numlib.Optimization.LogBarrier

/-!
# Ye, Section 2.2: Analytic center

The analytic center maximizes the sum of the logarithms of the slacks of the given representation
of a polytope. This file defines the dual potential and proves its optimality equation and
the potential bounds for hyperplanes translated towards the analytic center [ye1997interior].

## Main definitions

* `Ye.polytopeSlack` gives the slack vector for a system of linear inequalities.
* `Ye.analyticPolytope` and `Ye.strictAnalyticPolytope` give its feasible sets.
* `Ye.slackProduct` and `Ye.dualAnalyticPotential` give the position and potential functions.
* `Ye.IsDualAnalyticCenter` specifies a center of the polytope.
* `Ye.slackAffineSet` and `Ye.slackPolytope` give the sets in slack coordinates.
* `Ye.coordinateSlackEllipsoid` gives the coordinate-aligned slack ellipsoids.
* `Ye.translatedRightHandSide` translates each inequality by a specified fraction of its slack.

## Main results

* Theorem 2.7, `Ye.theorem_2_7`. A translation through the center loses one unit of potential.
* Corollary 2.8, `Ye.corollary_2_8`. A fractional translation loses that fraction of potential.
* Corollary 2.9, `Ye.corollary_2_9`. Simultaneous translations lose the sum of their fractions.

Theorem 2.6 and the slack ellipsoid volume formula are in
`NumlibSurface.Texts.Ye.Chapter02.Section02.SlackEllipsoid`. The cut support formula, Theorem 2.10
and Corollary 2.11 are in `NumlibSurface.Texts.Ye.Chapter02.Section02.AnalyticCentralCut`.

## Conventions

* The strict feasible set is the set of points with positive slacks. Its definition also applies
  to systems with redundant inequalities.
* The potential is evaluated only on positive slacks. When a cut leaves no positive slack, the
  product formulation assigns zero to its feasible slack vectors.
-/

open Filter Matrix
open scoped BigOperators Matrix Topology

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Section 2.2.1** of [ye1997interior]. For a matrix $A$ with columns $a_j$, a right-hand
side $c$ and a point $y$, the **slack vector** is $s=c-A^T y$. -/
def polytopeSlack (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) : n → ℝ :=
  c - Aᵀ *ᵥ y

/-- **Section 2.2.1** of [ye1997interior]. The given inequality representation defines the
set $\{y : c-A^T y\geq 0\}$. -/
def analyticPolytope (A : Matrix m n ℝ) (c : n → ℝ) : Set (m → ℝ) :=
  {y | ∀ j, 0 ≤ polytopeSlack A c y j}

/-- **Section 2.2.1** of [ye1997interior]. The strict feasible domain of $A^T y\leq c$ consists
of the points with $c-A^T y>0$ coordinatewise. -/
def strictAnalyticPolytope (A : Matrix m n ℝ) (c : n → ℝ) : Set (m → ℝ) :=
  {y | ∀ j, 0 < polytopeSlack A c y j}

omit [Fintype n] in
/-- A point $y$ lies in the polytope exactly when every slack $c_j-a_j^Ty$ is nonnegative. -/
@[simp] theorem mem_analyticPolytope {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} :
    y ∈ analyticPolytope A c ↔ ∀ j, 0 ≤ polytopeSlack A c y j :=
  Iff.rfl

omit [Fintype n] in
/-- A point $y$ lies in the strict polytope exactly when every slack $c_j-a_j^Ty$ is positive. -/
@[simp] theorem mem_strictAnalyticPolytope {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} :
    y ∈ strictAnalyticPolytope A c ↔ ∀ j, 0 < polytopeSlack A c y j :=
  Iff.rfl

omit [Fintype m] in
/-- **Section 2.2.1** of [ye1997interior]. The **position function** is the product
$\prod_j s_j$ of the slack coordinates. -/
noncomputable def slackProduct (s : n → ℝ) : ℝ :=
  ∏ j, s j

omit [Fintype m] in
/-- **Equation (2.1)** of [ye1997interior]. The **dual analytic potential** of a positive slack
vector $s$ is $\sum_j \log s_j$, the negative logarithmic barrier of the orthant. -/
noncomputable def dualAnalyticPotential (s : n → ℝ) : ℝ :=
  ∑ j, Real.log (s j)

omit [Fintype m] in
/-- The dual analytic potential is the negative unit-weight logarithmic barrier. -/
theorem dualAnalyticPotential_eq_neg_logBarrier (s : n → ℝ) :
    dualAnalyticPotential s = -Optimization.logBarrier 1 s := by
  simp [dualAnalyticPotential, Optimization.logBarrier]

omit [Fintype m] in
/-- **Equation (2.1)** of [ye1997interior]. For positive slacks the exponential of the dual
analytic potential is the position function. -/
theorem exp_dualAnalyticPotential {s : n → ℝ} (hs : ∀ j, 0 < s j) :
    Real.exp (dualAnalyticPotential s) = slackProduct s := by
  rw [dualAnalyticPotential, Real.exp_sum, slackProduct]
  exact Finset.prod_congr rfl fun j _ ↦ Real.exp_log (hs j)

/-- **Section 2.2.1** of [ye1997interior]. A point $y$ is a **dual analytic center** of
$A^T y\leq c$ if its slacks are positive and it maximizes the logarithmic potential over points
with positive slacks. -/
def IsDualAnalyticCenter (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) : Prop :=
  y ∈ strictAnalyticPolytope A c ∧
    IsMaxOn (fun z ↦ dualAnalyticPotential (polytopeSlack A c z))
      (strictAnalyticPolytope A c) y

/-- An analytic center is strictly feasible. -/
theorem IsDualAnalyticCenter.positive_slack {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ}
    (h : IsDualAnalyticCenter A c y) : ∀ j, 0 < polytopeSlack A c y j := h.1

/-- The potential at an analytic center dominates the potential at every positive slack. -/
theorem IsDualAnalyticCenter.potential_le {A : Matrix m n ℝ} {c : n → ℝ} {y z : m → ℝ}
    (h : IsDualAnalyticCenter A c y) (hz : ∀ j, 0 < polytopeSlack A c z j) :
    dualAnalyticPotential (polytopeSlack A c z) ≤ dualAnalyticPotential (polytopeSlack A c y) :=
  h.2 hz

omit [Fintype n] in
private theorem slack_line (A : Matrix m n ℝ) (c : n → ℝ) (y d : m → ℝ) (t : ℝ) (j : n) :
    polytopeSlack A c (y + t • d) j = polytopeSlack A c y j - t * (Aᵀ *ᵥ d) j := by
  simp only [polytopeSlack, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

private theorem normalizedSlackSum (A : Matrix m n ℝ) (c c' : n → ℝ) (y z : m → ℝ)
    (hs : ∀ j, 0 < polytopeSlack A c y j)
    (hstationary : A *ᵥ (fun j ↦ (polytopeSlack A c y j)⁻¹) = 0) :
    (∑ j, (polytopeSlack A c' z j / polytopeSlack A c y j - 1)) =
      ∑ j, (c' j - c j) / polytopeSlack A c y j := by
  let x : n → ℝ := fun j ↦ (polytopeSlack A c y j)⁻¹
  have hd : (Aᵀ *ᵥ (z - y)) ⬝ᵥ x = 0 := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hstationary, dotProduct_zero]
  have hterm (j : n) : polytopeSlack A c' z j / polytopeSlack A c y j - 1 =
      (c' j - c j) / polytopeSlack A c y j - (Aᵀ *ᵥ (z - y)) j * x j := by
    dsimp only [x]
    rw [← div_eq_mul_inv, Matrix.mulVec_sub]
    simp only [Pi.sub_apply, polytopeSlack]
    have hden : c j - (Aᵀ *ᵥ y) j ≠ 0 := (hs j).ne'
    field_simp [hden]
    ring
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_sub_distrib]
  change _ - (Aᵀ *ᵥ (z - y)) ⬝ᵥ x = _
  rw [hd, sub_zero]

/-- **Equation (2.2)** of [ye1997interior]. At a strictly feasible $y$, with slack vector
$s=c-A^T y$, the analytic center condition is equivalent to $Ax=0$ for $x_j=1/s_j$.

This is the stationarity system $Ax=0$ and $x_j s_j=1$ of the text, with $x$ eliminated. -/
theorem isDualAnalyticCenter_iff_mulVec_inv_eq_zero
    {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ}
    (hs : ∀ j, 0 < polytopeSlack A c y j) :
    IsDualAnalyticCenter A c y ↔ A *ᵥ (fun j ↦ (polytopeSlack A c y j)⁻¹) = 0 := by
  classical
  let x : n → ℝ := fun j ↦ (polytopeSlack A c y j)⁻¹
  constructor
  · intro h
    have hdot (d : m → ℝ) : d ⬝ᵥ A *ᵥ x = 0 := by
      let f : ℝ → ℝ := fun t ↦ ∑ j, Real.log (polytopeSlack A c y j - t * (Aᵀ *ᵥ d) j)
      have hf (t : ℝ) : f t = dualAnalyticPotential (polytopeSlack A c (y + t • d)) := by
        simp only [f, dualAnalyticPotential, slack_line]
      have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, 0 < polytopeSlack A c (y + t • d) j := by
        rw [eventually_all]
        intro j
        simp only [slack_line]
        have hc : Continuous (fun t : ℝ ↦ polytopeSlack A c y j - t * (Aᵀ *ᵥ d) j) :=
          continuous_const.sub (continuous_id.mul continuous_const)
        have h0 : 0 < polytopeSlack A c y j - (0 : ℝ) * (Aᵀ *ᵥ d) j := by
          simpa using hs j
        exact hc.continuousAt (Ioi_mem_nhds h0)
      have hlocal : IsLocalMax f 0 := by
        filter_upwards [hpos] with t ht
        simpa [hf] using h.potential_le ht
      have hderiv (j : n) : HasDerivAt
          (fun t : ℝ ↦ Real.log (polytopeSlack A c y j - t * (Aᵀ *ᵥ d) j))
          (- (Aᵀ *ᵥ d) j * x j) 0 := by
        have hlin := ((hasDerivAt_id (0 : ℝ)).mul_const ((Aᵀ *ᵥ d) j)).const_sub
          (polytopeSlack A c y j)
        simpa [x, div_eq_mul_inv] using hlin.log (by simpa using (hs j).ne')
      have hzero := hlocal.hasDerivAt_eq_zero (HasDerivAt.fun_sum fun j _ ↦ hderiv j)
      have haux : -((Aᵀ *ᵥ d) ⬝ᵥ x) = 0 := by
        simpa only [dotProduct, Finset.sum_neg_distrib, neg_mul] using hzero
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      exact neg_eq_zero.mp haux
    ext j
    simpa [dotProduct, Pi.single_apply, ite_mul, Finset.sum_ite_eq'] using hdot (Pi.single j 1)
  · intro h
    refine ⟨hs, fun z hz ↦ ?_⟩
    have hb := Real.sum_log_sub_sum_log_le_sum_div_sub_one hs hz
    rw [normalizedSlackSum A c c y z hs h] at hb
    simpa [dualAnalyticPotential, sub_nonpos] using hb

omit [Fintype n] in
/-- The slack vector varies continuously with the dual point. -/
theorem continuous_polytopeSlack (A : Matrix m n ℝ) (c : n → ℝ) :
    Continuous (polytopeSlack A c) := by
  apply continuous_pi
  intro j
  change Continuous (fun y : m → ℝ ↦ c j - ∑ i, A i j * y i)
  fun_prop

/-- **Section 2.2.1** of [ye1997interior]. If the nonnegative polytope is compact, it has
a strictly feasible point, and $A^T$ is injective, then its analytic center exists and is unique.

Uniqueness in slack coordinates uses strictness in the tangent inequality for the logarithm.
Injectivity of $A^T$ then yields uniqueness in the dual coordinates. -/
theorem existsUnique_dualAnalyticCenter {A : Matrix m n ℝ} {c : n → ℝ}
    (hcompact : IsCompact (analyticPolytope A c))
    (hstrict : (strictAnalyticPolytope A c).Nonempty)
    (hinj : Function.Injective (Aᵀ.mulVec)) :
    ∃! y, IsDualAnalyticCenter A c y := by
  classical
  obtain ⟨w, hw⟩ := hstrict
  have hsub : strictAnalyticPolytope A c ⊆ analyticPolytope A c :=
    fun y hy j ↦ (hy j).le
  let p : (m → ℝ) → ℝ := fun y ↦ slackProduct (polytopeSlack A c y)
  have hp : Continuous p := by
    unfold p slackProduct
    have hs (j : n) : Continuous (fun y ↦ polytopeSlack A c y j) :=
      (continuous_apply j).comp (continuous_polytopeSlack A c)
    fun_prop
  obtain ⟨y, hy, hmax⟩ := hcompact.exists_isMaxOn ⟨w, hsub hw⟩ hp.continuousOn
  have hpy : 0 < p y := (Finset.prod_pos (fun j _ ↦ hw j)).trans_le (hmax (hsub hw))
  have hsy : ∀ j, 0 < polytopeSlack A c y j := by
    intro j
    refine lt_of_le_of_ne (hy j) ?_
    intro hj
    exact hpy.ne' (Finset.prod_eq_zero (Finset.mem_univ j) hj.symm)
  have hyc : IsDualAnalyticCenter A c y := by
    refine ⟨hsy, fun z hz ↦ Real.exp_le_exp.mp ?_⟩
    rw [exp_dualAnalyticPotential (mem_strictAnalyticPolytope.mp hz), exp_dualAnalyticPotential hsy]
    exact hmax (hsub hz)
  refine ⟨y, hyc, fun z hz ↦ ?_⟩
  by_contra hzy
  have hsne : polytopeSlack A c z ≠ polytopeSlack A c y := by
    intro he
    apply hzy (hinj ?_)
    exact (sub_right_inj.mp he)
  have hlog := Real.sum_log_sub_sum_log_lt_sum_div_sub_one hsy hz.positive_slack hsne
  have hstat := (isDualAnalyticCenter_iff_mulVec_inv_eq_zero hsy).mp hyc
  rw [normalizedSlackSum A c c y z hsy hstat] at hlog
  simp only [sub_self, zero_div, Finset.sum_const_zero] at hlog
  exact (not_lt_of_ge (hz.potential_le hsy)) (sub_neg.mp hlog)

/-- **Section 2.2.2** of [ye1997interior]. The **affine slack set** consists of
$s=c-A^T y$ for arbitrary $y$. -/
def slackAffineSet (A : Matrix m n ℝ) (c : n → ℝ) : Set (n → ℝ) :=
  Set.range (polytopeSlack A c)

/-- **Section 2.2.2** of [ye1997interior]. The **slack polytope** intersects the
affine slack set with the nonnegative orthant. -/
def slackPolytope (A : Matrix m n ℝ) (c : n → ℝ) : Set (n → ℝ) :=
  slackAffineSet A c ∩ Optimization.nonnegativeOrthant n

/-- **Section 2.2.2** of [ye1997interior]. For a positive vector $s$, the coordinate-aligned
**slack ellipsoid** of scaled radius $r$ is the set of $t$ for which the Euclidean norm of
$((t_j-s_j)/s_j)_j$ is at most $r$. The condition is the same as the book's $E_s$ when $r=1$. -/
def coordinateSlackEllipsoid (s : n → ℝ) (r : ℝ) : Set (n → ℝ) :=
  {t | ‖(WithLp.toLp 2 (fun j ↦ (t j - s j) / s j) : EuclideanSpace ℝ n)‖ ≤ r}

/-- **Section 2.2.3** of [ye1997interior]. Translating inequality $j$ by a fraction $\beta_j$
of its slack at $y$ replaces $c_j$ by $c_j - \beta_j (c_j-a_j^T y)$. -/
noncomputable def translatedRightHandSide (A : Matrix m n ℝ) (c : n → ℝ)
    (y : m → ℝ) (β : n → ℝ) : n → ℝ :=
  fun j ↦ c j - β j * polytopeSlack A c y j

/-- **Corollary 2.9** of [ye1997interior]. Translate the inequalities of $A^T y\leq c$ by
fractions $\beta_j\in[0,1]$ of their slacks at the analytic center $y^a$. At any strictly
feasible point for the new system, its dual potential is at most the old maximal potential minus
$\sum_j \beta_j$. Untranslated inequalities have $\beta_j=0$. In particular the bound holds at
the new analytic center when it exists. -/
theorem corollary_2_9 {A : Matrix m n ℝ} {c : n → ℝ} {y z : m → ℝ}
    (hy : IsDualAnalyticCenter A c y) (β : n → ℝ) (_hβ : ∀ j, β j ∈ Set.Icc 0 1)
    (hz : z ∈ strictAnalyticPolytope A (translatedRightHandSide A c y β)) :
    dualAnalyticPotential (polytopeSlack A (translatedRightHandSide A c y β) z) ≤
      dualAnalyticPotential (polytopeSlack A c y) - ∑ j, β j := by
  have hs := hy.positive_slack
  have hstat := (isDualAnalyticCenter_iff_mulVec_inv_eq_zero hs).mp hy
  have hlog := Real.sum_log_sub_sum_log_le_sum_div_sub_one hs (mem_strictAnalyticPolytope.mp hz)
  rw [normalizedSlackSum A c _ y z hs hstat] at hlog
  have hterm (j : n) :
      (translatedRightHandSide A c y β j - c j) / polytopeSlack A c y j = -β j := by
    rw [translatedRightHandSide]
    field_simp [(hs j).ne']
    ring
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_neg_distrib] at hlog
  unfold dualAnalyticPotential
  linarith

/-- **Corollary 2.8** of [ye1997interior]. Translating the single inequality $i$ by a fraction
$0\leq\beta\leq1$ of its slack at the analytic center lowers the maximum potential by at least
$\beta$. In fact this bound holds for the potential at every positive slack of the new system. -/
theorem corollary_2_8 [DecidableEq n] {A : Matrix m n ℝ} {c : n → ℝ} {y z : m → ℝ}
    (hy : IsDualAnalyticCenter A c y) (i : n) (β : ℝ) (hβ : β ∈ Set.Icc 0 1)
    (hz : z ∈ strictAnalyticPolytope A (translatedRightHandSide A c y (Pi.single i β))) :
    dualAnalyticPotential (polytopeSlack A (translatedRightHandSide A c y (Pi.single i β)) z) ≤
      dualAnalyticPotential (polytopeSlack A c y) - β := by
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h := corollary_2_9 hy (Pi.single i β)
    (fun j ↦ by by_cases hj : j = i <;> simp_all) hz
  simpa [Pi.single_apply, Finset.sum_ite_eq'] using h

/-- **Theorem 2.7** of [ye1997interior]. Translating one inequality through the old analytic
center yields a potential no greater than the old maximum minus one. The equivalent exponential
inequality multiplies the old potential's exponential by $\exp(-1)$. Both bounds hold at every
strictly feasible point of the translated system. -/
theorem theorem_2_7 [DecidableEq n] {A : Matrix m n ℝ} {c : n → ℝ} {y z : m → ℝ}
    (hy : IsDualAnalyticCenter A c y) (i : n)
    (hz : z ∈ strictAnalyticPolytope A (translatedRightHandSide A c y (Pi.single i 1))) :
    dualAnalyticPotential (polytopeSlack A (translatedRightHandSide A c y (Pi.single i 1)) z) ≤
      dualAnalyticPotential (polytopeSlack A c y) - 1 ∧
    Real.exp (dualAnalyticPotential (polytopeSlack A
      (translatedRightHandSide A c y (Pi.single i 1)) z)) ≤
      Real.exp (-1) * Real.exp (dualAnalyticPotential (polytopeSlack A c y)) := by
  have h := corollary_2_8 hy i 1 ⟨zero_le_one, le_rfl⟩ hz
  refine ⟨h, Real.exp_le_exp.mpr h |>.trans_eq ?_⟩
  rw [sub_eq_add_neg, Real.exp_add, mul_comm]

end Ye
