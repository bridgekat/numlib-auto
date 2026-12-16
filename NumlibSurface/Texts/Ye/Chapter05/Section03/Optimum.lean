/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03

/-!
# Ye, Section 5.3.1: Attainment in the homogeneous self-dual program

Parts (i), (iii) and (iv) of Theorem 5.6 of [ye1997interior]. An original optimal pair or a Farkas
certificate gives a feasible point of (HSDP) with $\theta = 0$ after scaling, so the optimal value
zero is attained, and the normalization (5.10) bounds the nonnegative blocks of every optimal
solution. The dual of (HSDP) has the same feasible set as (HSDP).

## Main results

* Theorem 5.6(iii)–(iv), `Ye.exists_homogeneousSelfDualLP_theta_eq_zero`: (HSDP) has a feasible
  point with $\theta = 0$.
* Theorem 5.6(iii), `Ye.homogeneousSelfDual_zero_coordinate_bounds`: bounds on $x$, $s$, $\tau$ and
  $\kappa$ at every optimal solution.
* Theorem 5.6(iii), `Ye.homogeneousSelfDual_zero_multiplier_bound`: with independent rows of $A$,
  the multiplier $y$ is bounded on the optimal set.
* Equations (5.11)–(5.12), `Ye.homogeneousSelfDualOffsets_unitStart`: the data at the start
  $y^0 = 0$, $x^0 = s^0 = e$.
* Theorem 5.6(i), `Ye.homogeneousSelfDualDual_eq`: (HSDD) has the same feasible set as (HSDP).

## Deviations from the source

* **Theorem 5.6(iii)** (correction). The bound on the free multiplier $y$ assumes independent rows
  of $A$; no counterexample has been formalized. See `Ye.homogeneousSelfDual_zero_multiplier_bound`.
-/

namespace Ye

open Matrix Set

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The original embedded objective is nonnegative at each feasible point. -/
theorem homogeneousSelfDualObjective_nonneg {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualLP P o) : 0 ≤ homogeneousSelfDualObjective o q := by
  rw [← homogeneousSelfDual_gap hq.1]
  exact add_nonneg (dotProduct_nonneg_of_nonneg hq.2.1 hq.2.2.2.1)
    (mul_nonneg hq.2.2.1 hq.2.2.2.2)

/-- Positive scaling multiplies the affine normalization right-hand side by
the same scalar. -/
theorem homogeneousSelfDualAffine_smul {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q : HomogeneousSelfDualPoint m n}
    {r : ℝ} (hq : homogeneousSelfDualAffine P o q r) (a : ℝ) :
    homogeneousSelfDualAffine P o
      ⟨a • q.y, a • q.x, a * q.tau, a * q.theta, a • q.s, a * q.kappa⟩ (a * r) := by
  obtain ⟨hA, hS, hK, hN⟩ := hq
  unfold homogeneousSelfDualAffine
  dsimp only
  simp only [mulVec_smul, ← smul_smul, ← smul_sub, ← smul_add, ← smul_neg,
    dotProduct_smul, smul_eq_mul, hA, hS, smul_zero, true_and]
  exact ⟨by linear_combination a * hK, by linear_combination a * hN⟩

/-- Let the first three homogeneous equations hold at artificial coordinate
zero, with a positive normalization pairing against the prescribed start.
Rescaling gives a feasible zero-objective point. -/
private theorem exists_homogeneousSelfDualLP_theta_eq_zero_of_ray
    (P : LinearProgram m n) (x₀ : n → ℝ) (y₀ : m → ℝ) (s₀ : n → ℝ)
    (hN : 0 < x₀ ⬝ᵥ s₀ + 1)
    {q : HomogeneousSelfDualPoint m n} {r : ℝ}
    (hq : homogeneousSelfDualAffine P (homogeneousSelfDualOffsets P x₀ y₀ s₀) q r)
    (ht : q.theta = 0) (hx : 0 ≤ q.x) (hs : 0 ≤ q.s) (hτ : 0 ≤ q.tau)
    (hκ : 0 ≤ q.kappa)
    (hp : 0 < q.x ⬝ᵥ s₀ + x₀ ⬝ᵥ q.s + q.tau + q.kappa) :
    ∃ z ∈ homogeneousSelfDualLP P (homogeneousSelfDualOffsets P x₀ y₀ s₀), z.theta = 0 := by
  let o := homogeneousSelfDualOffsets P x₀ y₀ s₀
  have he := homogeneousSelfDualAffine_pairing (homogeneousSelfDualStart_affine P x₀ y₀ s₀) hq
  change x₀ ⬝ᵥ q.s + q.x ⬝ᵥ s₀ + (1 : ℝ) * q.kappa + q.tau * 1 +
    (1 : ℝ) * r + q.theta * -o.gap = 0 at he
  rw [ht, zero_mul, add_zero, one_mul, mul_one, one_mul] at he
  have hr : r < 0 := by linarith only [he, hp]
  let a := -o.gap / r
  have ha : 0 < a := div_pos_of_neg_of_neg (neg_neg_of_pos hN) hr
  have har : a * r = -o.gap := div_mul_cancel₀ _ hr.ne
  have hscaled := homogeneousSelfDualAffine_smul hq a
  rw [har] at hscaled
  refine ⟨⟨a • q.y, a • q.x, a * q.tau, a * q.theta, a • q.s, a * q.kappa⟩,
    ⟨hscaled, smul_nonneg ha.le hx, mul_nonneg ha.le hτ, smul_nonneg ha.le hs,
      mul_nonneg ha.le hκ⟩, ?_⟩
  change a * q.theta = 0
  rw [ht, mul_zero]

/-- **Theorem 5.6(iii)–(iv)** of [ye1997interior], attainment and optimal value.
Under the positive prescribed start the embedded LP attains objective zero. -/
theorem exists_homogeneousSelfDualLP_theta_eq_zero (P : LinearProgram m n)
    (x₀ : n → ℝ) (y₀ : m → ℝ) (s₀ : n → ℝ)
    (hx₀ : ∀ i, 0 < x₀ i) (hs₀ : ∀ i, 0 < s₀ i) :
    ∃ z ∈ homogeneousSelfDualLP P (homogeneousSelfDualOffsets P x₀ y₀ s₀), z.theta = 0 := by
  classical
  let o := homogeneousSelfDualOffsets P x₀ y₀ s₀
  have hx₀' : 0 ≤ x₀ := fun i ↦ (hx₀ i).le
  have hs₀' : 0 ≤ s₀ := fun i ↦ (hs₀ i).le
  have hN : 0 < x₀ ⬝ᵥ s₀ + 1 := add_pos_of_nonneg_of_pos
    (dotProduct_nonneg_of_nonneg hx₀' hs₀') one_pos
  have normalize (q : HomogeneousSelfDualPoint m n)
      (hA : P.A *ᵥ q.x - q.tau • P.b = 0)
      (hS : -(P.Aᵀ *ᵥ q.y) + q.tau • P.c = q.s)
      (hK : P.b ⬝ᵥ q.y - P.c ⬝ᵥ q.x = q.kappa)
      (ht : q.theta = 0) (hx : 0 ≤ q.x) (hs : 0 ≤ q.s) (hτ : 0 ≤ q.tau)
      (hκ : 0 ≤ q.kappa) (hpos : 0 < q.tau ∨ 0 < q.kappa) :
      ∃ z ∈ homogeneousSelfDualLP P o, z.theta = 0 := by
    let r := -(o.b ⬝ᵥ q.y) + o.c ⬝ᵥ q.x - o.z * q.tau
    have hq : homogeneousSelfDualAffine P o q r := by
      unfold homogeneousSelfDualAffine
      rw [ht, zero_smul, zero_smul, mul_zero, add_zero, sub_zero, add_zero]
      exact ⟨hA, hS, hK, rfl⟩
    have hl := dotProduct_nonneg_of_nonneg hx hs₀'
    have hr := dotProduct_nonneg_of_nonneg hx₀' hs
    have hp : 0 < q.x ⬝ᵥ s₀ + x₀ ⬝ᵥ q.s + q.tau + q.kappa := by
      rcases hpos with h | h
      · linarith only [hl, hr, h, hκ]
      · linarith only [hl, hr, hτ, h]
    exact exists_homogeneousSelfDualLP_theta_eq_zero_of_ray P x₀ y₀ s₀ hN
      hq ht hx hs hτ hκ hp
  by_cases hp : P.primalFeasible.Nonempty
  · by_cases hd : P.dualFeasible.Nonempty
    · obtain ⟨x, hx, ys, hy, he⟩ := P.lp_duality_theorem_1_13 hp hd
      apply normalize ⟨ys.1, x, 1, 0, ys.2, 0⟩ ?_ ?_ ?_ rfl hx.1.2 hy.1.2
        zero_le_one le_rfl (Or.inl one_pos)
      · change P.A *ᵥ x - (1 : ℝ) • P.b = 0
        rw [one_smul, hx.1.1, sub_self]
      · change -(P.Aᵀ *ᵥ ys.1) + (1 : ℝ) • P.c = ys.2
        rw [one_smul, ← hy.1.1]
        abel
      · change P.b ⬝ᵥ ys.1 - P.c ⬝ᵥ x = 0
        exact sub_eq_zero.mpr he.symm
    · have hn : ¬ ∃ y, P.Aᵀ *ᵥ y ≤ P.c := by
        rintro ⟨y, hy⟩
        refine hd ⟨(y, P.c - P.Aᵀ *ᵥ y), ?_, sub_nonneg.mpr hy⟩
        change P.Aᵀ *ᵥ y + (P.c - P.Aᵀ *ᵥ y) = P.c
        abel
      have h := mt (farkas_inequality_theorem_1_10 P.A P.c).mpr hn
      push Not at h
      obtain ⟨x, hA, hx, hc⟩ := h
      apply normalize ⟨0, x, 0, 0, 0, -(P.c ⬝ᵥ x)⟩ ?_ ?_ ?_ rfl hx le_rfl
        le_rfl (neg_nonneg.mpr hc.le) (Or.inr (neg_pos.mpr hc))
      · simpa only [zero_smul, sub_zero] using hA
      · simp
      · simp
  · have hn : ¬ ∃ x, P.A *ᵥ x = P.b ∧ 0 ≤ x := fun ⟨x, hx⟩ ↦ hp ⟨x, hx⟩
    have h := mt (farkas_nonnegative_theorem_1_9 P.A P.b).mpr hn
    push Not at h
    obtain ⟨y, hA, hb⟩ := h
    apply normalize ⟨y, 0, 0, 0, -(P.Aᵀ *ᵥ y), P.b ⬝ᵥ y⟩ ?_ ?_ ?_ rfl le_rfl
      (neg_nonneg.mpr hA) le_rfl hb.le (Or.inr hb)
    · simp
    · simp
    · simp

/-- The optimal value of the homogeneous embedded problem is attained at zero. -/
theorem homogeneousSelfDual_has_minimum_zero (P : LinearProgram m n)
    (x₀ : n → ℝ) (y₀ : m → ℝ) (s₀ : n → ℝ)
    (hx₀ : ∀ i, 0 < x₀ i) (hs₀ : ∀ i, 0 < s₀ i) :
    let o := homogeneousSelfDualOffsets P x₀ y₀ s₀
    ∃ z ∈ homogeneousSelfDualLP P o, homogeneousSelfDualObjective o z = 0 ∧
      IsMinOn (homogeneousSelfDualObjective o) (homogeneousSelfDualLP P o) z := by
  dsimp only
  obtain ⟨z, hz, hθ⟩ := exists_homogeneousSelfDualLP_theta_eq_zero P x₀ y₀ s₀ hx₀ hs₀
  have h : homogeneousSelfDualObjective (homogeneousSelfDualOffsets P x₀ y₀ s₀) z = 0 := by
    rw [homogeneousSelfDualObjective, hθ, mul_zero]
  refine ⟨z, hz, h, isMinOn_iff.mpr fun q hq ↦ ?_⟩
  exact h ▸ homogeneousSelfDualObjective_nonneg hq


/-- **Theorem 5.6(iii)** of [ye1997interior]. The normalization bounds all
four nonnegative coordinates at every zero-objective feasible point. -/
theorem homogeneousSelfDual_zero_coordinate_bounds {P : LinearProgram m n}
    {x₀ : n → ℝ} {y₀ : m → ℝ} {s₀ : n → ℝ}
    (hx₀ : ∀ i, 0 < x₀ i) (hs₀ : ∀ i, 0 < s₀ i)
    {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualLP P (homogeneousSelfDualOffsets P x₀ y₀ s₀))
    (hθ : q.theta = 0) :
    let N := (homogeneousSelfDualOffsets P x₀ y₀ s₀).gap
    q.tau ≤ N ∧ q.kappa ≤ N ∧
      (∀ i, q.x i ≤ N / s₀ i) ∧ ∀ i, q.s i ≤ N / x₀ i := by
  dsimp only
  obtain ⟨hx, hτ, hs, hκ⟩ := hq.2
  have hn := homogeneousSelfDual_normalization hq
  rw [hθ, mul_zero, sub_zero] at hn
  have hl := dotProduct_nonneg_of_nonneg (fun i ↦ (hs₀ i).le) hx
  have hr := dotProduct_nonneg_of_nonneg (fun i ↦ (hx₀ i).le) hs
  refine ⟨by linarith only [hn, hl, hr, hκ], by linarith only [hn, hl, hr, hτ],
    fun i ↦ ?_, fun i ↦ ?_⟩
  · apply (le_div_iff₀ (hs₀ i)).mpr
    have hi : s₀ i * q.x i ≤ s₀ ⬝ᵥ q.x :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hs₀ j).le (hx j)) (Finset.mem_univ i)
    rw [mul_comm (q.x i)]
    linarith only [hn, hi, hr, hτ, hκ]
  · apply (le_div_iff₀ (hx₀ i)).mpr
    have hi : x₀ i * q.s i ≤ x₀ ⬝ᵥ q.s :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hx₀ j).le (hs j)) (Finset.mem_univ i)
    rw [mul_comm (q.s i)]
    linarith only [hn, hi, hl, hτ, hκ]

/-- **Theorem 5.6(iii)** of [ye1997interior], the free multipliers. Independent constraint rows
bound every free equality multiplier uniformly over the zero-objective embedded feasible set.

**Correction.** The source asserts in part (iii) that the optimal solution set of (HSDP) is
bounded, with no assumption on $A$. Its proof (by self-duality) does not bound the free
multiplier $y$, which can move along $\ker A^T$ when the rows of $A$ are dependent. Here the
bound on $y$ assumes independent rows of $A$, and the four nonnegative blocks are bounded
without this assumption. The printed form is not established here, and no counterexample has
been formalized. -/
theorem homogeneousSelfDual_zero_multiplier_bound (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {x₀ : n → ℝ} {y₀ : m → ℝ} {s₀ : n → ℝ}
    (hx₀ : ∀ i, 0 < x₀ i) (hs₀ : ∀ i, 0 < s₀ i) (i : m) :
    ∃ M : ℝ, ∀ q ∈ homogeneousSelfDualLP P (homogeneousSelfDualOffsets P x₀ y₀ s₀),
      q.theta = 0 → |q.y i| ≤ M := by
  classical
  obtain ⟨v, hv⟩ := hA.mulVec_surjective (Pi.single i (1 : ℝ))
  let N := (homogeneousSelfDualOffsets P x₀ y₀ s₀).gap
  refine ⟨∑ j, |v j| * (N * |P.c j| + N / x₀ j), fun q hq hθ ↦ ?_⟩
  obtain ⟨ht, _, _, hs⟩ := homogeneousSelfDual_zero_coordinate_bounds hx₀ hs₀ hq hθ
  have he : P.Aᵀ *ᵥ q.y = q.tau • P.c - q.s := by
    have h := hq.1.2.1
    rw [hθ, zero_smul, sub_zero] at h
    rw [← h]
    abel
  have hy : q.y i = v ⬝ᵥ (q.tau • P.c - q.s) := by
    rw [← he, dotProduct_transpose_mulVec, hv, dotProduct_single_one]
  rw [hy, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  change |q.tau * P.c j - q.s j| ≤ N * |P.c j| + N / x₀ j
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hq.2.2.1, abs_of_nonneg (hq.2.2.2.1 j)]
  exact add_le_add (mul_le_mul_of_nonneg_right ht (abs_nonneg _)) (hs j)


/-- At the prescribed positive start, a feasible embedded point minimizes the
objective exactly when the artificial coordinate vanishes. -/
theorem homogeneousSelfDual_isMinOn_iff_theta_eq_zero {P : LinearProgram m n}
    {x₀ : n → ℝ} {y₀ : m → ℝ} {s₀ : n → ℝ} (hx₀ : ∀ i, 0 < x₀ i)
    (hs₀ : ∀ i, 0 < s₀ i) {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualLP P (homogeneousSelfDualOffsets P x₀ y₀ s₀)) :
    let o := homogeneousSelfDualOffsets P x₀ y₀ s₀
    IsMinOn (homogeneousSelfDualObjective o) (homogeneousSelfDualLP P o) q ↔ q.theta = 0 := by
  dsimp only
  let o := homogeneousSelfDualOffsets P x₀ y₀ s₀
  constructor
  · intro hmin
    obtain ⟨z, hz, hzero, _⟩ := homogeneousSelfDual_has_minimum_zero P x₀ y₀ s₀ hx₀ hs₀
    have hg : 0 < o.gap := add_pos_of_nonneg_of_pos
      (dotProduct_nonneg_of_nonneg (fun i ↦ (hx₀ i).le) (fun i ↦ (hs₀ i).le)) one_pos
    have h₁ : o.gap * q.theta ≤ 0 := by
      have h := isMinOn_iff.mp hmin z hz
      rwa [hzero] at h
    have h₂ : 0 ≤ o.gap * q.theta := homogeneousSelfDualObjective_nonneg hq
    exact (mul_eq_zero.mp (le_antisymm h₁ h₂)).resolve_left hg.ne'
  · intro hθ
    refine isMinOn_iff.mpr fun z hz ↦ ?_
    rw [homogeneousSelfDualObjective, hθ, mul_zero]
    exact homogeneousSelfDualObjective_nonneg hz

/-- **Equations (5.11)–(5.12)** of [ye1997interior]. The all-ones primal and
slack start, and zero multiplier, fix the residual data and initial gap. -/
theorem homogeneousSelfDualOffsets_unitStart (P : LinearProgram m n) :
    homogeneousSelfDualOffsets P 1 0 1 =
      ⟨P.b - P.A *ᵥ 1, P.c - 1, P.c ⬝ᵥ 1 + 1, (Fintype.card n : ℝ) + 1⟩ := by
  simp [homogeneousSelfDualOffsets, dotProduct]

/-- At the all-ones start the artificial coordinate equals the mean
complementarity at every feasible point, as used in §5.3.2. -/
theorem homogeneousSelfDualMean_eq_theta_of_unitStart {P : LinearProgram m n}
    {q : HomogeneousSelfDualPoint m n} (hq : q ∈ homogeneousSelfDualLP P
      (homogeneousSelfDualOffsets P 1 0 1)) : homogeneousSelfDualMean q = q.theta := by
  unfold homogeneousSelfDualMean
  rw [homogeneousSelfDual_gap hq.1, homogeneousSelfDualObjective,
    homogeneousSelfDualOffsets_unitStart]
  change ((Fintype.card n : ℝ) + 1) * q.theta / ((Fintype.card n : ℝ) + 1) = q.theta
  exact mul_div_cancel_left₀ _ (by positivity)


/-- **§5.3.1** of [ye1997interior]. The embedded dual uses the transposed
skew system, with nonnegative slacks for the two nonnegative primal blocks.
Its objective is the negative of the embedded primal objective. -/
def homogeneousSelfDualDual (P : LinearProgram m n) (o : HomogeneousSelfDualOffsets m n) :
    Set (HomogeneousSelfDualPoint m n) :=
  {q | -(P.A *ᵥ q.x - q.tau • P.b + q.theta • o.b) = 0 ∧
    -(-(P.Aᵀ *ᵥ q.y) + q.tau • P.c - q.theta • o.c) + q.s = 0 ∧
    -(P.b ⬝ᵥ q.y - P.c ⬝ᵥ q.x + o.z * q.theta) + q.kappa = 0 ∧
    -(-(o.b ⬝ᵥ q.y) + o.c ⬝ᵥ q.x - o.z * q.tau) = o.gap ∧
    0 ≤ q.x ∧ 0 ≤ q.tau ∧ 0 ≤ q.s ∧ 0 ≤ q.kappa}

/-- **Theorem 5.6(i)** of [ye1997interior]. After identifying the embedded
primal and dual coordinates, the two slack-form feasible sets agree. -/
theorem homogeneousSelfDualDual_eq (P : LinearProgram m n) (o : HomogeneousSelfDualOffsets m n) :
    homogeneousSelfDualDual P o = homogeneousSelfDualLP P o := by
  ext q
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, hs⟩
    rw [neg_add_eq_sub, sub_eq_zero] at h₂ h₃
    exact ⟨⟨neg_eq_zero.mp h₁, h₂.symm, h₃.symm, neg_eq_iff_eq_neg.mp h₄⟩, hs⟩
  · rintro ⟨⟨h₁, h₂, h₃, h₄⟩, hs⟩
    refine ⟨neg_eq_zero.mpr h₁, ?_, ?_, neg_eq_iff_eq_neg.mpr h₄, hs⟩
    · rw [h₂, neg_add_cancel]
    · rw [h₃, neg_add_cancel]

/-- The difference between a primal and dual embedded objective equals the
mixed complementarity products of the primal and dual points. -/
theorem homogeneousSelfDual_mixed_gap {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q d : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualLP P o) (hd : d ∈ homogeneousSelfDualDual P o) :
    homogeneousSelfDualObjective o q - (-homogeneousSelfDualObjective o d) =
      q.x ⬝ᵥ d.s + d.x ⬝ᵥ q.s + q.tau * d.kappa + d.tau * q.kappa := by
  rw [homogeneousSelfDualDual_eq] at hd
  have h := homogeneousSelfDualAffine_pairing hq.1 hd.1
  unfold homogeneousSelfDualObjective
  linear_combination -h

end Ye
