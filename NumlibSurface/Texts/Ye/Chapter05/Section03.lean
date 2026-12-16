/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section03

/-!
# Ye, Section 5.3: Initialization

Section 5.3 of [ye1997interior] solves (LP) and (LD) without any assumption on feasibility by
embedding them, for $x^0 > 0$, $s^0 > 0$ and $y^0$, in the homogeneous self-dual program
$$\begin{aligned}
\text{(HSDP)} \quad \min\ & n^0\theta \\
\text{s.t.}\ & Ax - b\tau + \bar b\theta = 0, \quad -A^Ty + c\tau - \bar c\theta = s \ge 0, \\
& b^Ty - c^Tx + \bar z\theta = \kappa \ge 0, \quad -\bar b^Ty + \bar c^Tx - \bar z\tau = -n^0,
\end{aligned}$$
with $x, \tau \ge 0$, where $\bar b = b - Ax^0$, $\bar c = c - A^Ty^0 - s^0$,
$\bar z = c^Tx^0 + 1 - b^Ty^0$ and $n^0 = (x^0)^Ts^0 + 1$. This module defines the embedding, proves
the gap identity $n^0\theta = x^Ts + \tau\kappa$ and the normalization (5.10), the orthogonality of
feasible directions, the Newton system (5.14)–(5.15), and the recovery of optimal solutions or
infeasibility certificates in Theorem 5.7 and Corollary 5.8.

## Main definitions

* Equation (5.9), `Ye.homogeneousSelfDualOffsets`: the data $\bar b$, $\bar c$, $\bar z$ and $n^0$
  of a starting point.
* §5.3.1, `Ye.homogeneousSelfDualLP`: the feasible set of (HSDP) in slack form.
* Equations (5.14)–(5.15), `Ye.homogeneousSelfDualNewtonSystem`: the Newton system.
* `Ye.homogeneousCentralPath`, `Ye.homogeneousCentralNeighborhood`: the central path of (HSDP) and
  its neighborhood $\mathcal{N}(\eta)$.

## Main results

* Theorem 5.6(iv), `Ye.homogeneousSelfDual_gap`: $n^0\theta = x^Ts + \tau\kappa$ on the feasible
  set.
* Theorem 5.6(ii), `Ye.homogeneousSelfDualStart_mem_interior`: the start $(y^0, x^0, 1, 1, s^0, 1)$
  is strictly feasible.
* Equation (5.10), `Ye.homogeneousSelfDual_normalization`: the normalizing constraint.
* Theorem 5.9(ii), `Ye.homogeneousSelfDualDirection_orthogonal`: $d_x^Td_s + d_\tau d_\kappa = 0$
  for every direction in the null space of the constraints.
* Theorem 5.7, `Ye.theorem_5_7`: at a strictly self-complementary solution, $\tau^* > 0$ if and only
  if (LP) has a solution, and $\kappa^* > 0$ if and only if it has none.
* Corollary 5.8, `Ye.corollary_5_8`: an optimal solution with $\kappa > 0$ certifies that (LP) or
  (LD) is infeasible.
* Exercise 10.4, `Ye.homogeneousSelfDualNewton_theta_eq`: the Newton increment of the artificial
  variable is $d_\theta = (\gamma - 1)\theta$.

## Deviations from the source

* **Exercise 10.4** (typo). The source prints $d_\theta = \gamma - 1$; the increment is
  $(\gamma - 1)\theta$. See `Ye.homogeneousSelfDualNewton_theta_eq`.
-/

namespace Ye

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The free multipliers and the four nonnegative components of the embedding. -/
structure HomogeneousSelfDualPoint (m n : Type*) where
  /-- The original dual multiplier. -/
  y : m → ℝ
  /-- The scaled original primal variable. -/
  x : n → ℝ
  /-- The homogenizing coordinate. -/
  tau : ℝ
  /-- The artificial coordinate in the embedded objective. -/
  theta : ℝ
  /-- The scaled original dual slack. -/
  s : n → ℝ
  /-- The scalar slack for the reversed gap inequality. -/
  kappa : ℝ

/-- The residual data in Equation (5.9) of [ye1997interior]. -/
structure HomogeneousSelfDualOffsets (m n : Type*) where
  /-- The primal residual at the prescribed start. -/
  b : m → ℝ
  /-- The dual residual at the prescribed start. -/
  c : n → ℝ
  /-- The original objective gap at the start plus one. -/
  z : ℝ
  /-- The embedded complementarity gap at the start. -/
  gap : ℝ

/-- **Equation (5.9)** of [ye1997interior]. The prescribed original variables
determine the coefficients of the artificial variable. -/
def homogeneousSelfDualOffsets (P : LinearProgram m n) (x₀ : n → ℝ)
    (y₀ : m → ℝ) (s₀ : n → ℝ) : HomogeneousSelfDualOffsets m n :=
  ⟨P.b - P.A *ᵥ x₀, P.c - P.Aᵀ *ᵥ y₀ - s₀,
    P.c ⬝ᵥ x₀ + 1 - P.b ⬝ᵥ y₀, x₀ ⬝ᵥ s₀ + 1⟩

/-- The four affine embedding equations after introducing the slacks.
The final right-hand side is negative initial gap for a point and zero
for a direction. -/
def homogeneousSelfDualAffine (P : LinearProgram m n) (o : HomogeneousSelfDualOffsets m n)
    (q : HomogeneousSelfDualPoint m n) (rhs : ℝ) : Prop :=
  P.A *ᵥ q.x - q.tau • P.b + q.theta • o.b = 0 ∧
  -(P.Aᵀ *ᵥ q.y) + q.tau • P.c - q.theta • o.c = q.s ∧
  P.b ⬝ᵥ q.y - P.c ⬝ᵥ q.x + o.z * q.theta = q.kappa ∧
  -(o.b ⬝ᵥ q.y) + o.c ⬝ᵥ q.x - o.z * q.tau = rhs

/-- **§5.3.1** of [ye1997interior]. The slack-form feasible set of (HSDP). -/
def homogeneousSelfDualLP (P : LinearProgram m n) (o : HomogeneousSelfDualOffsets m n) :
    Set (HomogeneousSelfDualPoint m n) :=
  {q | homogeneousSelfDualAffine P o q (-o.gap) ∧
    0 ≤ q.x ∧ 0 ≤ q.tau ∧ 0 ≤ q.s ∧ 0 ≤ q.kappa}

/-- The strictly feasible embedded points have positive original variables,
original slacks, homogenizing coordinate, and scalar slack. -/
def homogeneousSelfDualInterior (P : LinearProgram m n) (o : HomogeneousSelfDualOffsets m n) :
    Set (HomogeneousSelfDualPoint m n) :=
  {q | homogeneousSelfDualAffine P o q (-o.gap) ∧
    (∀ i, 0 < q.x i) ∧ 0 < q.tau ∧ (∀ i, 0 < q.s i) ∧ 0 < q.kappa}

/-- The embedded objective $n^0 θ$. -/
def homogeneousSelfDualObjective (o : HomogeneousSelfDualOffsets m n)
    (q : HomogeneousSelfDualPoint m n) : ℝ :=
  o.gap * q.theta

/-- Swapping two points in the skew system cancels all the terms except
those involving slacks and right-hand sides. -/
theorem homogeneousSelfDualAffine_pairing {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q d : HomogeneousSelfDualPoint m n}
    {r t : ℝ} (hq : homogeneousSelfDualAffine P o q r)
    (hd : homogeneousSelfDualAffine P o d t) :
    q.x ⬝ᵥ d.s + d.x ⬝ᵥ q.s + q.tau * d.kappa + d.tau * q.kappa +
      q.theta * t + d.theta * r = 0 := by
  have htranspose (x : n → ℝ) (y : m → ℝ) :
      x ⬝ᵥ (P.Aᵀ *ᵥ y) = y ⬝ᵥ (P.A *ᵥ x) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have heval (u v : HomogeneousSelfDualPoint m n) (b : ℝ)
      (hv : homogeneousSelfDualAffine P o v b) :
      u.x ⬝ᵥ v.s + u.tau * v.kappa + u.theta * b =
        u.y ⬝ᵥ (P.A *ᵥ v.x) - v.y ⬝ᵥ (P.A *ᵥ u.x) -
          v.tau * (u.y ⬝ᵥ P.b) + u.tau * (P.b ⬝ᵥ v.y) +
          v.theta * (u.y ⬝ᵥ o.b) - u.theta * (o.b ⬝ᵥ v.y) +
          v.tau * (u.x ⬝ᵥ P.c) - u.tau * (P.c ⬝ᵥ v.x) -
          v.theta * (u.x ⬝ᵥ o.c) + u.theta * (o.c ⬝ᵥ v.x) +
          u.tau * o.z * v.theta - u.theta * o.z * v.tau := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hv
    have hz := congrArg (u.y ⬝ᵥ ·) h₁
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_zero,
      smul_eq_mul] at hz
    rw [← h₂, ← h₃, ← h₄]
    simp only [dotProduct_sub, dotProduct_add, dotProduct_neg, dotProduct_smul,
      smul_eq_mul, htranspose]
    linarith only [hz]
  have hqd := heval q d t hd
  have hdq := heval d q r hq
  rw [dotProduct_comm P.b d.y, dotProduct_comm o.b d.y,
    dotProduct_comm P.c d.x, dotProduct_comm o.c d.x] at hqd
  rw [dotProduct_comm P.b q.y, dotProduct_comm o.b q.y,
    dotProduct_comm P.c q.x, dotProduct_comm o.c q.x] at hdq
  linear_combination hqd + hdq

/-- **Theorem 5.6** of [ye1997interior], the gap identity. -/
theorem homogeneousSelfDual_gap {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q : HomogeneousSelfDualPoint m n}
    (hq : homogeneousSelfDualAffine P o q (-o.gap)) :
    q.x ⬝ᵥ q.s + q.tau * q.kappa = homogeneousSelfDualObjective o q := by
  have h := homogeneousSelfDualAffine_pairing hq hq
  unfold homogeneousSelfDualObjective
  linear_combination h / 2

/-- **Theorem 5.9(ii)** of [ye1997interior]. Each homogeneous feasible direction
has zero quadratic complementarity contribution. -/
theorem homogeneousSelfDualDirection_orthogonal {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {d : HomogeneousSelfDualPoint m n}
    (hd : homogeneousSelfDualAffine P o d 0) :
    d.x ⬝ᵥ d.s + d.tau * d.kappa = 0 := by
  linear_combination homogeneousSelfDualAffine_pairing hd hd / 2

/-- The prescribed start $(y^0,x^0,1,1,s^0,1)$ satisfies the embedding equations. -/
theorem homogeneousSelfDualStart_affine (P : LinearProgram m n) (x₀ : n → ℝ)
    (y₀ : m → ℝ) (s₀ : n → ℝ) :
    homogeneousSelfDualAffine P (homogeneousSelfDualOffsets P x₀ y₀ s₀)
      ⟨y₀, x₀, 1, 1, s₀, 1⟩ (-(homogeneousSelfDualOffsets P x₀ y₀ s₀).gap) := by
  unfold homogeneousSelfDualAffine homogeneousSelfDualOffsets
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [one_smul, one_smul]
    abel
  · rw [one_smul, one_smul]
    abel
  · ring
  · have htranspose : x₀ ⬝ᵥ (P.Aᵀ *ᵥ y₀) = y₀ ⬝ᵥ (P.A *ᵥ x₀) := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    simp only [sub_dotProduct, mul_one]
    rw [dotProduct_comm (P.A *ᵥ x₀) y₀, dotProduct_comm (P.Aᵀ *ᵥ y₀) x₀,
      htranspose, dotProduct_comm s₀ x₀]
    ring

/-- **Theorem 5.6** of [ye1997interior], strict feasibility at the prescribed
positive start. -/
theorem homogeneousSelfDualStart_mem_interior (P : LinearProgram m n)
    (x₀ : n → ℝ) (y₀ : m → ℝ) (s₀ : n → ℝ) (hx : ∀ i, 0 < x₀ i)
    (hs : ∀ i, 0 < s₀ i) :
    (⟨y₀, x₀, 1, 1, s₀, 1⟩ : HomogeneousSelfDualPoint m n) ∈
      homogeneousSelfDualInterior P (homogeneousSelfDualOffsets P x₀ y₀ s₀) :=
  ⟨homogeneousSelfDualStart_affine P x₀ y₀ s₀, hx, zero_lt_one, hs, zero_lt_one⟩

/-- **Equation (5.10)** of [ye1997interior]. Pairing with the prescribed start
rewrites the last equation as a normalization with nonnegative coefficients. -/
theorem homogeneousSelfDual_normalization {P : LinearProgram m n}
    {x₀ : n → ℝ} {y₀ : m → ℝ} {s₀ : n → ℝ} {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualLP P (homogeneousSelfDualOffsets P x₀ y₀ s₀)) :
    s₀ ⬝ᵥ q.x + x₀ ⬝ᵥ q.s + q.tau + q.kappa -
      (homogeneousSelfDualOffsets P x₀ y₀ s₀).gap * q.theta =
      (homogeneousSelfDualOffsets P x₀ y₀ s₀).gap := by
  have h := homogeneousSelfDualAffine_pairing hq.1 (homogeneousSelfDualStart_affine P x₀ y₀ s₀)
  dsimp only at h
  rw [dotProduct_comm q.x s₀] at h
  linear_combination h

/-- Average complementarity across the original coordinates and the
homogenizing coordinate. -/
noncomputable def homogeneousSelfDualMean (q : HomogeneousSelfDualPoint m n) : ℝ :=
  (q.x ⬝ᵥ q.s + q.tau * q.kappa) / (Fintype.card n + 1)

/-- **Equations (5.14)–(5.15)** of [ye1997interior]. The direction satisfies the
homogeneous feasibility equations and the linearized complementarity targets. -/
def homogeneousSelfDualNewtonSystem (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (q : HomogeneousSelfDualPoint m n) (γ μ : ℝ)
    (d : HomogeneousSelfDualPoint m n) : Prop :=
  homogeneousSelfDualAffine P o d 0 ∧
    (∀ i, q.x i * d.s i + q.s i * d.x i = γ * μ - q.x i * q.s i) ∧
    q.tau * d.kappa + q.kappa * d.tau = γ * μ - q.tau * q.kappa

omit [Fintype m] in
/-- Summing the centering equations gives the first-order change of the
embedded complementarity gap. -/
theorem homogeneousSelfDualNewton_sum {q d : HomogeneousSelfDualPoint m n} {γ : ℝ}
    (hx : ∀ i, q.x i * d.s i + q.s i * d.x i =
      γ * homogeneousSelfDualMean q - q.x i * q.s i)
    (hk : q.tau * d.kappa + q.kappa * d.tau =
      γ * homogeneousSelfDualMean q - q.tau * q.kappa) :
    q.x ⬝ᵥ d.s + d.x ⬝ᵥ q.s + q.tau * d.kappa + d.tau * q.kappa =
      (γ - 1) * (q.x ⬝ᵥ q.s + q.tau * q.kappa) := by
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset n) = Finset.univ) fun i _ ↦ hx i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hs
  change q.x ⬝ᵥ d.s + q.s ⬝ᵥ d.x = ↑(Fintype.card n) *
    (γ * homogeneousSelfDualMean q) - q.x ⬝ᵥ q.s at hs
  rw [dotProduct_comm q.s d.x] at hs
  have hmean : (↑(Fintype.card n) + 1) * homogeneousSelfDualMean q =
      q.x ⬝ᵥ q.s + q.tau * q.kappa := by
    unfold homogeneousSelfDualMean
    exact mul_div_cancel₀ _ (by positivity)
  linear_combination hs + hk + γ * hmean

/-- **Exercise 10.4** of [ye1997interior], multiplied form. On the affine set of (HSDP), the
Newton system (5.14)–(5.15) gives $n^0 d_\theta = (\gamma - 1)(x^Ts + \tau\kappa)$. -/
theorem homogeneousSelfDualNewton_theta {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q d : HomogeneousSelfDualPoint m n} {γ : ℝ}
    (hq : homogeneousSelfDualAffine P o q (-o.gap))
    (hd : homogeneousSelfDualNewtonSystem P o q γ (homogeneousSelfDualMean q) d) :
    o.gap * d.theta = (γ - 1) * (q.x ⬝ᵥ q.s + q.tau * q.kappa) := by
  have hp := homogeneousSelfDualAffine_pairing hq hd.1
  linear_combination homogeneousSelfDualNewton_sum hd.2.1 hd.2.2 - hp

/-- **Exercise 10.4** of [ye1997interior]. Let $(y, x, \tau, \theta, s, \kappa)$ satisfy the
affine equations of (HSDP) with $n^0 \neq 0$, and let $d$ solve the Newton system
(5.14)–(5.15) with parameter $\gamma$. Then $d_\theta = (\gamma - 1)\theta$.

**Typo.** The source prints $d_\theta = \gamma - 1$. The factor $\theta$ is missing; the two
agree at the initial point, where $\theta = 1$. -/
theorem homogeneousSelfDualNewton_theta_eq {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q d : HomogeneousSelfDualPoint m n} {γ : ℝ}
    (hq : homogeneousSelfDualAffine P o q (-o.gap)) (ho : o.gap ≠ 0)
    (hd : homogeneousSelfDualNewtonSystem P o q γ (homogeneousSelfDualMean q) d) :
    d.theta = (γ - 1) * q.theta := by
  have h := homogeneousSelfDualNewton_theta hq hd
  rw [homogeneousSelfDual_gap hq, homogeneousSelfDualObjective] at h
  apply mul_left_cancel₀ ho
  rw [h]
  ring

/-- The homogeneous embedding recovers a feasible optimal original pair
from a zero-objective point with positive homogenizing coordinate. -/
theorem homogeneousSelfDual_recover {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualLP P o) (htheta : q.theta = 0) (htau : 0 < q.tau) :
    q.tau⁻¹ • q.x ∈ P.primalOptimal ∧
      (q.tau⁻¹ • q.y, q.tau⁻¹ • q.s) ∈ P.dualOptimal := by
  obtain ⟨hA, hAt, _, _⟩ := hq.1
  obtain ⟨hx, _, hs, hkappa⟩ := hq.2
  have hAx : P.A *ᵥ q.x = q.tau • P.b := by
    simpa [htheta, sub_eq_zero] using hA
  have hAts : P.Aᵀ *ᵥ q.y + q.s = q.tau • P.c := by
    rw [htheta, zero_smul, sub_zero] at hAt
    rw [← hAt]
    abel
  have hx' : q.tau⁻¹ • q.x ∈ P.primalFeasible := by
    refine ⟨?_, smul_nonneg (inv_nonneg.mpr htau.le) hx⟩
    rw [mulVec_smul, hAx, smul_smul, inv_mul_cancel₀ htau.ne', one_smul]
  have hy' : (q.tau⁻¹ • q.y, q.tau⁻¹ • q.s) ∈ P.dualFeasible := by
    refine ⟨?_, smul_nonneg (inv_nonneg.mpr htau.le) hs⟩
    change P.Aᵀ *ᵥ (q.tau⁻¹ • q.y) + q.tau⁻¹ • q.s = P.c
    rw [mulVec_smul, ← smul_add, hAts, smul_smul, inv_mul_cancel₀ htau.ne', one_smul]
  have hgap := homogeneousSelfDual_gap hq.1
  rw [homogeneousSelfDualObjective, htheta, mul_zero] at hgap
  have horth : q.x ⬝ᵥ q.s = 0 := le_antisymm
    (by linarith only [hgap, mul_nonneg htau.le hkappa]) (dotProduct_nonneg_of_nonneg hx hs)
  have hval : P.primalObjective (q.tau⁻¹ • q.x) =
      P.dualObjective (q.tau⁻¹ • q.y, q.tau⁻¹ • q.s) := by
    refine sub_eq_zero.mp ?_
    rw [← LinearProgram.dualityGap, LinearProgram.dualityGap_eq_dotProduct hx' hy']
    change (q.tau⁻¹ • q.x) ⬝ᵥ (q.tau⁻¹ • q.s) = 0
    simp [smul_dotProduct, dotProduct_smul, horth]
  refine ⟨(P.strong_duality_theorem_1_12 _).mpr ⟨hx', _, hy', hval⟩,
    ⟨hy', isMaxOn_iff.mpr fun ys hys ↦ ?_⟩⟩
  rw [← hval]
  exact LinearProgram.weak_duality_theorem_1_11 hx' hys

/-- A zero-objective embedded point with positive scalar slack produces an
original primal or dual Farkas certificate. -/
theorem homogeneousSelfDual_certificate {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualLP P o) (htheta : q.theta = 0) (hkappa : 0 < q.kappa) :
    (P.Aᵀ *ᵥ q.y ≤ 0 ∧ 0 < P.b ⬝ᵥ q.y) ∨
      (P.A *ᵥ q.x = 0 ∧ 0 ≤ q.x ∧ P.c ⬝ᵥ q.x < 0) := by
  obtain ⟨hA, hAt, hg, _⟩ := hq.1
  obtain ⟨hx, ht, hs, _⟩ := hq.2
  have hgap := homogeneousSelfDual_gap hq.1
  rw [homogeneousSelfDualObjective, htheta, mul_zero] at hgap
  have htau : q.tau = 0 := by
    by_contra h
    have hpos := mul_pos (lt_of_le_of_ne ht (Ne.symm h)) hkappa
    linarith only [hgap, dotProduct_nonneg_of_nonneg hx hs, hpos]
  by_cases hby : 0 < P.b ⬝ᵥ q.y
  · left
    refine ⟨fun i ↦ ?_, hby⟩
    simp only [htheta, htau, zero_smul, add_zero, sub_zero] at hAt
    have he := congrFun hAt i
    change -(P.Aᵀ *ᵥ q.y) i = q.s i at he
    exact (neg_nonneg.mp (he ▸ hs i) : (P.Aᵀ *ᵥ q.y) i ≤ 0)
  · right
    refine ⟨by simpa [htheta, htau] using hA, hx, ?_⟩
    simp only [htheta, mul_zero, add_zero] at hg
    linarith only [hg, le_of_not_gt hby, hkappa]

/-- **Corollary 5.8** of [ye1997interior]. A zero-objective embedded point with
positive scalar slack certifies infeasibility in at least one original program. -/
theorem corollary_5_8 {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualLP P o) (htheta : q.theta = 0) (hkappa : 0 < q.kappa) :
    ¬P.primalFeasible.Nonempty ∨ ¬P.dualFeasible.Nonempty := by
  rcases homogeneousSelfDual_certificate hq htheta hkappa with ⟨hy, hb⟩ | ⟨hA, hx, hc⟩
  · left
    rintro ⟨x, hxp⟩
    exact hb.not_ge ((farkas_nonnegative_theorem_1_9 P.A P.b).mp ⟨x, hxp⟩ q.y hy)
  · right
    rintro ⟨ys, hys⟩
    have hy : P.Aᵀ *ᵥ ys.1 ≤ P.c := fun j ↦ by
      have he := congrFun hys.1 j
      change (P.Aᵀ *ᵥ ys.1) j + ys.2 j = P.c j at he
      have hn : 0 ≤ ys.2 j := hys.2 j
      linarith only [he, hn]
    exact hc.not_ge ((farkas_inequality_theorem_1_10 P.A P.c).mp ⟨ys.1, hy⟩ q.x hA hx)

/-- **Theorem 5.7** of [ye1997interior]. At a zero-objective embedded point
with strictly complementary homogenizing coordinates, positive $τ$ is equivalent
to existence of an original primal optimum, and positive $κ$ is equivalent to
its absence. The recovery and certificate maps are given separately. -/
theorem theorem_5_7 {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualLP P o) (htheta : q.theta = 0)
    (hstrict : 0 < q.tau + q.kappa) :
    (P.primalOptimal.Nonempty ↔ 0 < q.tau) ∧
      (¬P.primalOptimal.Nonempty ↔ 0 < q.kappa) := by
  have hpos : 0 < q.tau → P.primalOptimal.Nonempty :=
    fun ht ↦ ⟨_, (homogeneousSelfDual_recover hq htheta ht).1⟩
  have hneg : 0 < q.kappa → ¬P.primalOptimal.Nonempty := by
    rintro hk ⟨x, hx⟩
    obtain ⟨hxp, ys, hys, _⟩ := (P.strong_duality_theorem_1_12 x).mp hx
    rcases corollary_5_8 hq htheta hk with hp | hd
    · exact hp ⟨x, hxp⟩
    · exact hd ⟨ys, hys⟩
  refine ⟨⟨fun hp ↦ ?_, hpos⟩, ⟨fun hp ↦ ?_, hneg⟩⟩
  · exact lt_of_not_ge fun ht ↦ hneg (by linarith only [hstrict, ht]) hp
  · exact lt_of_not_ge fun hk ↦ hp (hpos (by linarith only [hstrict, hk]))

/-- The source’s central path in the homogeneous embedding. -/
def homogeneousCentralPath (P : LinearProgram m n) (o : HomogeneousSelfDualOffsets m n) :
    Set (HomogeneousSelfDualPoint m n) :=
  {q ∈ homogeneousSelfDualInterior P o |
    (∀ i, q.x i * q.s i = homogeneousSelfDualMean q) ∧
      q.tau * q.kappa = homogeneousSelfDualMean q}

/-- The squared Euclidean neighborhood of the homogeneous central path. -/
def homogeneousCentralNeighborhood (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (η : ℝ) : Set (HomogeneousSelfDualPoint m n) :=
  {q ∈ homogeneousSelfDualInterior P o |
    (∑ i, (q.x i * q.s i - homogeneousSelfDualMean q) ^ 2) +
      (q.tau * q.kappa - homogeneousSelfDualMean q) ^ 2 ≤
        (η * homogeneousSelfDualMean q) ^ 2}

end Ye
