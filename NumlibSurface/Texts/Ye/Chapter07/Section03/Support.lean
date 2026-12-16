/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section03.Complementarity
import NumlibSurface.Texts.Ye.Chapter04.Section07.Newton
import NumlibSurface.Texts.Ye.Chapter07.Section02.DirectionBlocks

/-!
# Ye, Section 7.3: Strict complementarity and the predictor blocks for the monotone LCP

Assumption 7.1 of [ye1997interior] requires a strictly complementary solution of the monotone
LCP. Its supports partition the coordinates. In a central neighborhood the coordinates on the
supports are bounded below, and the predictor blocks on the complementary sides are linear in
the mean.

## Main definitions

* Assumption 7.1, `Ye.assumption_7_1`: a strictly complementary solution exists.
* `Ye.LCPPathFollowingState`: a strictly feasible pair of the LCP.
* `Ye.lcpCentralNeighborhoodTwo`: the Euclidean central neighborhood.
* Equation (7.12), `Ye.IsLCPNewtonDirection`: the Newton equations with target $\gamma\mu$.

## Main results

* `Ye.IsStrictlyComplementaryLCP.partition`: the supports are disjoint and exhaustive.
* Equation (7.5), `Ye.lcpCentralNeighborhoodTwo_product_bounds`.
* `Ye.IsStrictlyComplementaryLCP.exists_neighborhood_support_lower_bound`: uniform lower bounds
  on the supports.
* Lemma 7.8, `Ye.lemma_7_8`: the small predictor blocks are $O(\mu)$.
-/

open Matrix Set
open scoped Matrix BigOperators

namespace Ye

variable {n : Type*} [Fintype n]

/-- Strict complementarity for a linear complementarity problem. -/
def IsStrictlyComplementaryLCP (M : Matrix n n ℝ) (q x s : n → ℝ) : Prop :=
  LinearComplementaritySolution M q x s ∧ ∀ j, 0 < x j + s j

/-- **Assumption 7.1** of [ye1997interior]. The LCP has a strictly complementary
solution. Monotonicity is imposed separately. -/
def assumption_7_1 (M : Matrix n n ℝ) (q : n → ℝ) : Prop :=
  ∃ x s, IsStrictlyComplementaryLCP M q x s

/-- **§7.3.2** of [ye1997interior]. Every solution vanishes on the blocks
opposite the positive supports of a strictly complementary solution. -/
theorem IsStrictlyComplementaryLCP.support_vanishes {M : Matrix n n ℝ} {q x s z t : n → ℝ}
    (h : IsStrictlyComplementaryLCP M q x s) (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    (hz : LinearComplementaritySolution M q z t) (j : n) :
    (0 < x j → t j = 0) ∧ (0 < s j → z j = 0) := by
  obtain ⟨hxt, hzs⟩ := lcpSolution_cross_zero hM h.1 hz
  have hxtj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (h.1.1.2.1 i) (hz.1.2.2 i))).mp hxt j (Finset.mem_univ j)
  have hzsj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (hz.1.2.1 i) (h.1.1.2.2 i))).mp hzs j (Finset.mem_univ j)
  exact ⟨fun hj ↦ (mul_eq_zero.mp hxtj).resolve_left hj.ne',
    fun hj ↦ (mul_eq_zero.mp hzsj).resolve_right hj.ne'⟩

/-- **§7.3.2** of [ye1997interior]. Strict complementarity makes the primal
and slack supports disjoint and exhaustive, and their choice is unique. -/
theorem IsStrictlyComplementaryLCP.partition {M : Matrix n n ℝ} {q x s : n → ℝ}
    (h : IsStrictlyComplementaryLCP M q x s) :
    Disjoint ({j | 0 < x j} : Set n) {j | 0 < s j} ∧
      ({j | 0 < x j} ∪ {j | 0 < s j} : Set n) = univ := by
  refine ⟨Set.disjoint_left.mpr (fun j hj hk ↦ (mul_pos hj hk).ne' (h.1.2 j)), ?_⟩
  apply eq_univ_of_forall
  intro j
  change 0 < x j ∨ 0 < s j
  by_cases hj : 0 < x j
  · exact Or.inl hj
  · exact Or.inr (by linarith only [le_of_not_gt hj, h.2 j])

/-- Both strictly complementary supports are independent of the chosen
strictly complementary solution of a monotone LCP. -/
theorem IsStrictlyComplementaryLCP.support_eq {M : Matrix n n ℝ} {q x s z t : n → ℝ}
    (h : IsStrictlyComplementaryLCP M q x s) (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    (hz : IsStrictlyComplementaryLCP M q z t) :
    ({j | 0 < x j} : Set n) = {j | 0 < z j} ∧ ({j | 0 < s j} : Set n) = {j | 0 < t j} := by
  have hp {x s z t : n → ℝ} (h : IsStrictlyComplementaryLCP M q x s)
      (hz : IsStrictlyComplementaryLCP M q z t) (j : n) (hj : 0 < x j) : 0 < z j := by
    have he := (h.support_vanishes hM hz.1 j).1 hj
    simpa only [he, add_zero] using hz.2 j
  have hs {x s z t : n → ℝ} (h : IsStrictlyComplementaryLCP M q x s)
      (hz : IsStrictlyComplementaryLCP M q z t) (j : n) (hj : 0 < s j) : 0 < t j := by
    have he := (h.support_vanishes hM hz.1 j).2 hj
    simpa only [he, zero_add] using hz.2 j
  exact ⟨Set.ext fun j ↦ ⟨hp h hz j, hp hz h j⟩,
    Set.ext fun j ↦ ⟨hs h hz j, hs hz h j⟩⟩

/-- A strictly feasible path-following state of the affine LCP. -/
structure LCPPathFollowingState (M : Matrix n n ℝ) (q : n → ℝ) where
  x : n → ℝ
  s : n → ℝ
  affine : s = M *ᵥ x + q
  primal_pos : ∀ j, 0 < x j
  slack_pos : ∀ j, 0 < s j

namespace LCPPathFollowingState

variable {M : Matrix n n ℝ} {q : n → ℝ}

/-- A strictly feasible state is feasible for the LCP. -/
theorem feasible (a : LCPPathFollowingState M q) : LinearComplementarityFeasible M q a.x a.s :=
  ⟨a.affine, fun i ↦ (a.primal_pos i).le, fun i ↦ (a.slack_pos i).le⟩

/-- The complementarity gap of an interior LCP state. -/
def gap (a : LCPPathFollowingState M q) : ℝ := a.x ⬝ᵥ a.s

/-- The complementarity gap is positive at an interior LCP state. -/
theorem gap_pos [Nonempty n] (a : LCPPathFollowingState M q) : 0 < a.gap :=
  Finset.sum_pos (fun j _ ↦ mul_pos (a.primal_pos j) (a.slack_pos j)) Finset.univ_nonempty

/-- The complementarity mean of an interior LCP state. -/
noncomputable def mean (a : LCPPathFollowingState M q) : ℝ := pathFollowingMean a.x a.s

/-- The complementarity mean is positive at an interior LCP state. -/
theorem mean_pos [Nonempty n] (a : LCPPathFollowingState M q) : 0 < a.mean :=
  div_pos a.gap_pos (by positivity)

/-- The gap is the dimension times the mean. -/
theorem gap_eq_card_mul_mean [Nonempty n] (a : LCPPathFollowingState M q) :
    a.gap = (Fintype.card n : ℝ) * a.mean := by
  have hN : 0 < (Fintype.card n : ℝ) := by positivity
  change a.gap = (Fintype.card n : ℝ) * (a.gap / (Fintype.card n : ℝ))
  rw [mul_div_cancel₀ _ hN.ne']

end LCPPathFollowingState

/-- **§7.3.1** of [ye1997interior]. The Euclidean central neighborhood of an
interior LCP state, using its own complementary mean. -/
noncomputable def lcpCentralNeighborhoodTwo {M : Matrix n n ℝ} {q : n → ℝ} (η : ℝ) :
    Set (LCPPathFollowingState M q) :=
  {a | ‖WithLp.toLp 2 (pathFollowingResidual a.x a.s)‖ ≤ η * a.mean}

/-- **Equation (7.12)** of [ye1997interior]. The specialization of the mixed
Newton equations with no free variables. The target is $\gamma\mu$. -/
structure IsLCPNewtonDirection (M : Matrix n n ℝ) (x s : n → ℝ) (target : ℝ)
    (d : PrimalDualAnalyticNewtonDirections PEmpty n) : Prop where
  complementarity : ∀ j, s j * d.primal j + x j * d.slack j = target - x j * s j
  affine : M *ᵥ d.primal = d.slack

/-- The LCP Newton direction exists at any strictly positive pair. -/
theorem exists_lcpNewtonDirection (M : Matrix n n ℝ) (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {x s : n → ℝ} (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (t : ℝ) :
    ∃ d, IsLCPNewtonDirection M x s t d := by
  let A : Matrix (n ⊕ PEmpty) (n ⊕ PEmpty) ℝ := fromBlocks M 0 0 0
  have hA (w : n ⊕ PEmpty → ℝ) : 0 ≤ w ⬝ᵥ A *ᵥ w := by
    let u := w ∘ Sum.inl
    let v := w ∘ Sum.inr
    have hw : Sum.elim u v = w := by funext i; cases i <;> rfl
    rw [← hw]
    simp only [A, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
      add_zero, sumElim_dotProduct_sumElim, dotProduct_zero]
    exact hM u
  obtain ⟨d, hd⟩ := exists_monotoneNewtonDirection A hA hx hs t
  refine ⟨d, ⟨hd.complementarity, ?_⟩⟩
  have ha := hd.affine
  simp only [A, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
    add_zero] at ha
  exact funext fun j ↦ congrFun ha (.inl j)

/-- A chosen solution of the LCP Newton equations. -/
noncomputable def lcpNewtonDirection (M : Matrix n n ℝ) (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {x s : n → ℝ} (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (t : ℝ) :
    PrimalDualAnalyticNewtonDirections PEmpty n :=
  Classical.choose (exists_lcpNewtonDirection M hM hx hs t)

/-- The chosen LCP direction satisfies Equation (7.12). -/
theorem lcpNewtonDirection_spec (M : Matrix n n ℝ) (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {x s : n → ℝ} (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (t : ℝ) :
    IsLCPNewtonDirection M x s t (lcpNewtonDirection M hM hx hs t) :=
  Classical.choose_spec (exists_lcpNewtonDirection M hM hx hs t)

/-- Monotonicity makes the direction cross product nonnegative. -/
theorem IsLCPNewtonDirection.dot_nonneg {M : Matrix n n ℝ} {x s : n → ℝ} {t : ℝ}
    {d : PrimalDualAnalyticNewtonDirections PEmpty n} (hd : IsLCPNewtonDirection M x s t d)
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) : 0 ≤ d.primal ⬝ᵥ d.slack := by
  rw [← hd.affine]
  exact hM _

/-- **Equation (7.5)** of [ye1997interior] for the monotone LCP neighborhood. -/
theorem lcpCentralNeighborhoodTwo_product_bounds {M : Matrix n n ℝ} {q : n → ℝ} {η : ℝ}
    {a : LCPPathFollowingState M q} (ha : a ∈ lcpCentralNeighborhoodTwo η) (j : n) :
    (1 - η) * a.mean ≤ a.x j * a.s j ∧ a.x j * a.s j ≤ (1 + η) * a.mean := by
  have h := (PiLp.norm_apply_le (WithLp.toLp 2 (pathFollowingResidual a.x a.s)) j).trans ha
  change |a.x j * a.s j - a.mean| ≤ η * a.mean at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

variable [Nonempty n]

/-- **§7.3.2** of [ye1997interior]. In a fixed relative neighborhood below
radius one, all coordinates on the strictly complementary supports have
a uniform positive lower bound. -/
theorem IsStrictlyComplementaryLCP.exists_neighborhood_support_lower_bound
    {M : Matrix n n ℝ} {q x s : n → ℝ} (h : IsStrictlyComplementaryLCP M q x s)
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) {η : ℝ} (hη : η < 1) :
    ∃ ξ > 0, ∀ a : LCPPathFollowingState M q, a ∈ lcpCentralNeighborhoodTwo η →
      (∀ j, 0 < x j → ξ ≤ a.x j) ∧ (∀ j, 0 < s j → ξ ≤ a.s j) := by
  classical
  let C := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ x j + s j)
  have hC : 0 < C := (Finset.lt_inf'_iff _).mpr fun j _ ↦ h.2 j
  have hCj (j : n) : C ≤ x j + s j := Finset.inf'_le _ (Finset.mem_univ j)
  let N : ℝ := Fintype.card n
  have hN : 0 < N := by positivity
  let ξ := (1 - η) * C / N
  have hξ : 0 < ξ := div_pos (mul_pos (sub_pos.mpr hη) hC) hN
  refine ⟨ξ, hξ, fun a ha ↦ ?_⟩
  have hgap := lcp_cross_dotProduct_le hM a.feasible h.1.1
  rw [lcpSolution_dotProduct_eq_zero h.1, add_zero] at hgap
  have hgap₁ : a.x ⬝ᵥ s ≤ a.gap :=
    (le_add_of_nonneg_right (dotProduct_nonneg_of_nonneg h.1.1.2.1 a.feasible.2.2)).trans hgap
  have hgap₂ : x ⬝ᵥ a.s ≤ a.gap :=
    (le_add_of_nonneg_left (dotProduct_nonneg_of_nonneg a.feasible.2.1 h.1.1.2.2)).trans hgap
  have key {u v : ℝ} (hv : 0 < v) (hl : (1 - η) * a.mean ≤ u * v)
      (hu : C * v ≤ a.gap) : ξ ≤ u := by
    apply le_of_mul_le_mul_right _ hv
    calc
      ξ * v = ((1 - η) / N) * (C * v) := by
        change ((1 - η) * C / N) * v = _
        ring
      _ ≤ ((1 - η) / N) * a.gap :=
        mul_le_mul_of_nonneg_left hu (div_nonneg (sub_pos.mpr hη).le hN.le)
      _ = (1 - η) * a.mean := by
        change ((1 - η) / N) * a.gap = (1 - η) * (a.gap / N)
        ring
      _ ≤ _ := hl
  constructor
  · intro j hj
    have hs : s j = 0 := (mul_eq_zero.mp (h.1.2 j)).resolve_left hj.ne'
    have hCx := hCj j
    rw [hs, add_zero] at hCx
    have hc : x j * a.s j ≤ x ⬝ᵥ a.s := Finset.single_le_sum
      (fun i _ ↦ mul_nonneg (h.1.1.2.1 i) (a.slack_pos i).le) (Finset.mem_univ j)
    exact key (a.slack_pos j) (lcpCentralNeighborhoodTwo_product_bounds ha j).1
      ((mul_le_mul_of_nonneg_right hCx (a.slack_pos j).le).trans (hc.trans hgap₂))
  · intro j hj
    have hx : x j = 0 := (mul_eq_zero.mp (h.1.2 j)).resolve_right hj.ne'
    have hCs := hCj j
    rw [hx, zero_add] at hCs
    have hc : a.x j * s j ≤ a.x ⬝ᵥ s := Finset.single_le_sum
      (fun i _ ↦ mul_nonneg (a.primal_pos i).le (h.1.1.2.2 i)) (Finset.mem_univ j)
    exact key (a.primal_pos j)
      (by simpa only [mul_comm (a.x j)] using (lcpCentralNeighborhoodTwo_product_bounds ha j).1)
      ((mul_le_mul_of_nonneg_right hCs (a.primal_pos j).le).trans
        (by simpa only [mul_comm (s j)] using hc.trans hgap₁))

/-- **Lemma 7.8** of [ye1997interior]. Under strict complementarity, the two
small predictor blocks are bounded linearly by the current complementary mean. -/
theorem lemma_7_8 [DecidableEq n]
    {M : Matrix n n ℝ} {q x s : n → ℝ} (h : IsStrictlyComplementaryLCP M q x s)
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) {η : ℝ} (hη : 0 ≤ η) (hη₁ : η < 1)
    (I : Finset n) (hI : (↑I : Set n) = {j | 0 < x j}) :
    ∃ C > 0, ∀ a : LCPPathFollowingState M q, a ∈ lcpCentralNeighborhoodTwo η →
      ∀ d : PrimalDualAnalyticNewtonDirections PEmpty n, IsLCPNewtonDirection M a.x a.s 0 d →
        ‖(WithLp.toLp 2 (fun j : ↥(Iᶜ) ↦ d.primal j) : EuclideanSpace ℝ ↥(Iᶜ))‖ ≤ C * a.mean ∧
        ‖(WithLp.toLp 2 (fun j : I ↦ d.slack j) : EuclideanSpace ℝ I)‖ ≤ C * a.mean := by
  obtain ⟨ξ, hξ, hbounds⟩ := h.exists_neighborhood_support_lower_bound hM hη₁
  let K := ((Fintype.card n : ℝ) * (1 + η) / ξ ^ 2)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK, fun a ha d hd ↦ ?_⟩
  obtain ⟨hx, hs⟩ := hbounds a ha
  have hP (j : n) (hj : j ∈ I) : ξ ≤ a.x j := by
    apply hx j
    change j ∈ {i | 0 < x i}
    rw [← hI]
    exact hj
  have hZ (j : n) (hj : j ∈ Iᶜ) : ξ ≤ a.s j := by
    apply hs j
    have hno : ¬ 0 < x j := by
      intro hj'
      apply Finset.mem_compl.mp hj
      change j ∈ (↑I : Set n)
      rw [hI]
      exact hj'
    linarith only [le_of_not_gt hno, h.2 j]
  have hdir (j : n) : a.x j * d.slack j + a.s j * d.primal j = -(a.x j * a.s j) := by
    simpa only [add_comm, zero_sub] using hd.complementarity j
  obtain ⟨hp, hz⟩ := lemma_7_3 I a.primal_pos a.slack_pos hη hξ
    (fun j ↦ (lcpCentralNeighborhoodTwo_product_bounds ha j).2) hP hZ hdir (hd.dot_nonneg hM)
  have hsq : 0 ≤ Real.sqrt K * a.mean := mul_nonneg (Real.sqrt_nonneg _) a.mean_pos.le
  have he : (Real.sqrt K * a.mean) ^ 2 = K * a.mean ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK.le]
  exact ⟨le_of_sq_le_sq (hp.trans_eq he.symm) hsq, le_of_sq_le_sq (hz.trans_eq he.symm) hsq⟩

end Ye
