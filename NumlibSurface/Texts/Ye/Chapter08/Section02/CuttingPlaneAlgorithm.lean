/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Data.Fin.Sum
import NumlibSurface.Texts.Ye.Chapter08.Section02.CentralCutUpdate
import NumlibSurface.Texts.Ye.Chapter08.Section02.CuttingPlaneQueryBound
import NumlibSurface.Texts.Ye.Chapter08.Section02.CuttingPlaneTermination

/-!
# Ye, Section 8.2.3: The analytic-center cutting-plane algorithm

Algorithm 8.1 of [ye1997interior] uses a separation oracle in the unit cube.
The recursion records the approximate center after every cut and returns
an accepted interior point or a prefix that uses the available queries.
For a target containing a ball, the explicit query bound rules out exhaustion.

## Deviations from the source

* **Theorem 8.10** (reading). The source calls the algorithm a fully polynomial-time
  approximation scheme for suitable parameters; the theorem fixes the tolerance $1/100$ and four
  Newton steps per cut and bounds the number of queries explicitly. See `Ye.theorem_8_10`.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [Fintype m] in
private theorem cubeCutPrefixMatrix_congr (a a' : ℕ → m → ℝ) (j : ℕ)
    (h : ∀ t < j, a t = a' t) :
    cubeCutPrefixMatrix a j = cubeCutPrefixMatrix a' j := by
  have he : cutPrefixNormals a j = cutPrefixNormals a' j := by
    ext i t
    exact congrFun (h t t.isLt) i
  simp only [cubeCutPrefixMatrix, he]

omit [DecidableEq m] in
private theorem cubeCutPrefixRightHandSide_congr (a a' q q' : ℕ → m → ℝ) (j : ℕ)
    (ha : ∀ t < j, a t = a' t) (hq : ∀ t < j, q t = q' t) :
    cubeCutPrefixRightHandSide a q j = cubeCutPrefixRightHandSide a' q' j := by
  have he : cutPrefixNormals a j = cutPrefixNormals a' j := by
    ext i t
    exact congrFun (ha t t.isLt) i
  have he' : (fun t : Fin j ↦ q t) = fun t : Fin j ↦ q' t :=
    funext fun t ↦ hq t t.isLt
  simp only [cubeCutPrefixRightHandSide, he, he']

private def appendCutIndexEquiv (m : Type*) (j : ℕ) :
    (((m ⊕ m) ⊕ Fin j) ⊕ Unit) ≃ ((m ⊕ m) ⊕ Fin (j + 1)) :=
  (Equiv.sumAssoc (m ⊕ m) (Fin j) Unit).trans
    (Equiv.sumCongr (Equiv.refl (m ⊕ m)) (finSuccEquivLastSumUnit j).symm)

omit [Fintype m] in
private theorem cubeCutPrefixMatrix_append (a : ℕ → m → ℝ) (j : ℕ) :
    (cubeCutPrefixMatrix a (j + 1)).submatrix id (appendCutIndexEquiv m j) =
      Matrix.fromCols (cubeCutPrefixMatrix a j) (Matrix.replicateCol Unit (a j)) := by
  ext i k
  rcases k with (k | t) | ⟨⟩
  · rcases k with k | k <;> rfl
  · rfl
  · rfl

omit [DecidableEq m] in
private theorem cubeCutPrefixRightHandSide_append (a q : ℕ → m → ℝ) (j : ℕ) :
    cubeCutPrefixRightHandSide a q (j + 1) ∘ appendCutIndexEquiv m j =
      centralCutRightHandSide (cubeCutPrefixRightHandSide a q j)
        (Matrix.replicateCol Unit (a j)) (q j) := by
  funext k
  rcases k with (k | t) | ⟨⟩
  · rcases k with k | k <;> rfl
  · rfl
  · rfl

omit [DecidableEq m] in
private theorem polytopeSlack_reindex_cutColumns {d d' : Type*}
    (A : Matrix m d ℝ) (c : d → ℝ) (s : m → ℝ) (e : d' ≃ d) :
    polytopeSlack (A.submatrix id e) (c ∘ e) s = polytopeSlack A c s ∘ e := by
  rfl

private theorem pairedProximity_comp_equiv {d d' : Type*} [Fintype d] [Fintype d']
    (x s : d → ℝ) (e : d' ≃ d) :
    primalDualCenterProximity (x ∘ e) (s ∘ e) = primalDualCenterProximity x s := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- This certificate is the approximate-center condition used at a query of
Algorithm 8.1. The primal multiplier can be computed by the last dual Newton step. -/
def IsCubeCutApproximateCenter (a q : ℕ → m → ℝ) (j : ℕ) (y : m → ℝ) : Prop :=
  let A := cubeCutPrefixMatrix a j
  let c := cubeCutPrefixRightHandSide a q j
  y ∈ strictAnalyticPolytope A c ∧
    ∃ x ∈ primalAnalyticCone A, primalDualCenterProximity x (polytopeSlack A c y) ≤ 1 / 100

private theorem cubeCutApproximateCenter_congr {a a' q q' : ℕ → m → ℝ} {j : ℕ} {y : m → ℝ}
    (ha : ∀ t < j, a t = a' t) (hq : ∀ t < j, q t = q' t) :
    IsCubeCutApproximateCenter a q j y ↔ IsCubeCutApproximateCenter a' q' j y := by
  simp only [IsCubeCutApproximateCenter, cubeCutPrefixMatrix_congr a a' j ha,
    cubeCutPrefixRightHandSide_congr a a' q q' j ha hq]

private theorem cubeCutApproximateCenter_initial (a q : ℕ → m → ℝ) :
    IsCubeCutApproximateCenter a q 0 (fun _ ↦ 1 / 2) := by
  let s := polytopeSlack (cubeCutPrefixMatrix a 0) (cubeCutPrefixRightHandSide a q 0)
    (fun _ ↦ 1 / 2)
  have hs (i : (m ⊕ m) ⊕ Fin 0) : s i = 1 / 2 := by
    rcases i with (i | i) | i
    · simp [s, cubeCutPrefixMatrix, cubeCutPrefixRightHandSide]
      norm_num
    · simp [s, cubeCutPrefixMatrix, cubeCutPrefixRightHandSide]
    · exact Fin.elim0 i
  refine ⟨mem_strictAnalyticPolytope.mpr (fun i ↦ by change 0 < s i; rw [hs]; norm_num),
    fun _ ↦ 2, ⟨?_, fun _ ↦ by norm_num⟩, ?_⟩
  · simp [cubeCutPrefixMatrix, cubeCutMatrix, Matrix.fromCols_mulVec, Matrix.neg_mulVec,
      Function.comp_def]
  · change primalDualCenterProximity (fun _ ↦ 2) s ≤ 1 / 100
    simp only [primalDualCenterProximity, hs]
    norm_num
    change ‖(WithLp.toLp 2 (0 : ((m ⊕ m) ⊕ Fin 0) → ℝ) :
      EuclideanSpace ℝ ((m ⊕ m) ⊕ Fin 0))‖ ≤ 1 / 100
    norm_num

private theorem cubeCutApproximateCenter_in_cube {a q : ℕ → m → ℝ} {j : ℕ} {y : m → ℝ}
    (hy : IsCubeCutApproximateCenter a q j y) : ∀ i : m, y i ∈ Icc (0 : ℝ) 1 := by
  intro i
  have h := mem_strictAnalyticPolytope.mp hy.1
  have h0 := (h (.inl (.inr i))).le
  have h1 := (h (.inl (.inl i))).le
  constructor
  · simpa only [cubeCutPrefixMatrix, cubeCutPrefixRightHandSide, cubeCutSlack_lower] using h0
  · simpa only [cubeCutPrefixMatrix, cubeCutPrefixRightHandSide, cubeCutSlack_upper, sub_nonneg]
      using h1

private theorem cubeCutPrefix_inj (a : ℕ → m → ℝ) (j : ℕ) :
    Function.Injective (cubeCutPrefixMatrix a j)ᵀ.mulVec := by
  intro x y he
  funext i
  have hi := congrFun he (.inl (.inl i))
  change ((cubeCutPrefixMatrix a j)ᵀ *ᵥ x) (.inl (.inl i)) =
    ((cubeCutPrefixMatrix a j)ᵀ *ᵥ y) (.inl (.inl i)) at hi
  simpa [cubeCutPrefixMatrix, cubeCutMatrix, Matrix.transpose_fromCols, Matrix.fromRows_mulVec]
    using hi

/-- The next approximate center of Algorithm 8.1, after cutting at `q j`
and applying the four Newton updates of Section 8.2.2. -/
noncomputable def cubeCutNextCenter (a q : ℕ → m → ℝ) (j : ℕ) : m → ℝ :=
  centralCutRecenterDual (cubeCutPrefixMatrix a j) (cubeCutPrefixRightHandSide a q j) (q j) (a j)

/-- A nonzero cut at an approximate center has a certified recentered successor. -/
theorem cubeCutNextCenter_approximate {a q : ℕ → m → ℝ} {j : ℕ}
    (hy : IsCubeCutApproximateCenter a q j (q j)) (ha : a j ≠ 0) :
    IsCubeCutApproximateCenter a q (j + 1) (cubeCutNextCenter a q j) := by
  let A := cubeCutPrefixMatrix a j
  let c := cubeCutPrefixRightHandSide a q j
  let A' := cubeCutPrefixMatrix a (j + 1)
  let c' := cubeCutPrefixRightHandSide a q (j + 1)
  let y' := cubeCutNextCenter a q j
  let s' := polytopeSlack A' c' y'
  let e := appendCutIndexEquiv m j
  have hA' : A'.submatrix id e = Matrix.fromCols A (Matrix.replicateCol Unit (a j)) :=
    cubeCutPrefixMatrix_append a j
  have hc' : c' ∘ e = centralCutRightHandSide c (Matrix.replicateCol Unit (a j)) (q j) :=
    cubeCutPrefixRightHandSide_append a q j
  obtain ⟨hs, x, hx, hp⟩ := hy
  have hs' := centralCutRecenterDual_spec (cubeCutPrefix_inj a j) hx.1 hs ha hp
  dsimp only at hs'
  rw [← hA', ← hc', polytopeSlack_reindex_cutColumns] at hs'
  change dualCenterPrimalFit (A'.submatrix id e) (s' ∘ e) ∈ primalAnalyticCone (A'.submatrix id e) ∧
    y' ∈ strictAnalyticPolytope (A'.submatrix id e) (c' ∘ e) ∧
    primalDualCenterProximity (dualCenterPrimalFit (A'.submatrix id e) (s' ∘ e)) (s' ∘ e) ≤
      1 / 100 at hs'
  let x' := dualCenterPrimalFit (A'.submatrix id e) (s' ∘ e) ∘ e.symm
  have hx' : x' ∘ e = dualCenterPrimalFit (A'.submatrix id e) (s' ∘ e) := by
    funext i
    simp [x']
  refine ⟨mem_strictAnalyticPolytope.mpr ?_, x', ⟨?_, ?_⟩, ?_⟩
  · intro i
    have h := (mem_strictAnalyticPolytope.mp hs'.2.1) (e.symm i)
    rw [polytopeSlack_reindex_cutColumns] at h
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
  · have hn := hs'.1.1
    change A'.submatrix id e *ᵥ dualCenterPrimalFit (A'.submatrix id e) (s' ∘ e) = 0 at hn
    rw [← hx', Matrix.submatrix_mulVec_equiv] at hn
    have hcomp : (x' ∘ e) ∘ e.symm = x' := by
      funext i
      simp
    rw [hcomp, Function.comp_id] at hn
    exact hn
  · intro i
    exact hs'.1.2 (e.symm i)
  · change primalDualCenterProximity x' s' ≤ 1 / 100
    rw [← pairedProximity_comp_equiv x' s' e, hx']
    exact hs'.2.2

omit [DecidableEq m] in
/-- A central cut intersects the current feasible set with the halfspace
whose boundary passes through the current query. -/
def centralCut (Ω : Set (m → ℝ)) (q a : m → ℝ) : Set (m → ℝ) :=
  Ω ∩ {y | a ⬝ᵥ y ≤ a ⬝ᵥ q}

omit [DecidableEq m] in
/-- Appending the cut column and its bound represents the central cut. -/
theorem analyticPolytope_append_eq_centralCut {n : Type*}
    (A : Matrix m n ℝ) (c : n → ℝ) (q a : m → ℝ) :
    analyticPolytope (Matrix.fromCols A (Matrix.replicateCol Unit a))
        (centralCutRightHandSide c (Matrix.replicateCol Unit a) q) =
      centralCut (analyticPolytope A c) q a := by
  ext y
  rw [mem_analyticPolytope, centralCut, mem_inter_iff, mem_analyticPolytope]
  have hnormal : (Matrix.replicateCol Unit a).col () = a := rfl
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · simpa only [polytopeSlack_centralCut_inl] using h (.inl i)
    · have hi := h (.inr ())
      rw [polytopeSlack_centralCut_inr, hnormal, dotProduct_sub, sub_nonneg] at hi
      exact hi
  · rintro ⟨h, hcut⟩ (i | ⟨⟩)
    · simpa only [polytopeSlack_centralCut_inl] using h i
    · rw [polytopeSlack_centralCut_inr, hnormal, dotProduct_sub, sub_nonneg]
      exact hcut

/-- A rejected query supplies a normalized separating inequality through the
query that contains the entire target. -/
def IsSeparatingUnitCut (target : Set (m → ℝ)) (q a : m → ℝ) : Prop :=
  q ∉ interior target ∧ ‖(WithLp.toLp 2 a : EuclideanSpace ℝ m)‖ = 1 ∧
    ∀ z ∈ target, a ⬝ᵥ z ≤ a ⬝ᵥ q

/-- The oracle either certifies an interior point or returns a unit-normal cut. -/
inductive ConvexFeasibilityReply (target : Set (m → ℝ)) (q : m → ℝ)
  | accepted (h : q ∈ interior target)
  | separated (a : m → ℝ) (h : IsSeparatingUnitCut target q a)

/-- **Section 8.2** of [ye1997interior]. The separation oracle answers every
query in the unit cube. -/
def ConvexFeasibilityOracle (target : Set (m → ℝ)) :=
  (q : m → ℝ) → (∀ i, q i ∈ Icc (0 : ℝ) 1) → ConvexFeasibilityReply target q

/-- A certified run prefix in which the first `k` queries were rejected
and the next approximate center is available. -/
structure CuttingPlanePrefix (target : Set (m → ℝ)) (k : ℕ) where
  normals : ℕ → m → ℝ
  points : ℕ → m → ℝ
  initial : points 0 = fun _ ↦ 1 / 2
  cuts : ∀ j < k, IsSeparatingUnitCut target (points j) (normals j)
  center_step : ∀ j < k, points (j + 1) = cubeCutNextCenter normals points j
  certificate : ∀ j ≤ k, IsCubeCutApproximateCenter normals points j (points j)

namespace CuttingPlanePrefix

private noncomputable def start (target : Set (m → ℝ)) : CuttingPlanePrefix target 0 where
  normals := fun _ ↦ 0
  points := fun _ _ ↦ 1 / 2
  initial := rfl
  cuts := fun _ h ↦ (Nat.not_lt_zero _ h).elim
  center_step := fun _ h ↦ (Nat.not_lt_zero _ h).elim
  certificate := by
    intro j hj
    have he : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    exact cubeCutApproximateCenter_initial _ _

private theorem nextCenter_congr {a a' q q' : ℕ → m → ℝ} {j : ℕ}
    (ha : ∀ t ≤ j, a t = a' t) (hq : ∀ t ≤ j, q t = q' t) :
    cubeCutNextCenter a q j = cubeCutNextCenter a' q' j := by
  have ham : ∀ t < j, a t = a' t := fun t ht ↦ ha t ht.le
  have hqm : ∀ t < j, q t = q' t := fun t ht ↦ hq t ht.le
  simp only [cubeCutNextCenter, cubeCutPrefixMatrix_congr a a' j ham,
    cubeCutPrefixRightHandSide_congr a a' q q' j ham hqm, ha j le_rfl, hq j le_rfl]

private noncomputable def append {target : Set (m → ℝ)} {k : ℕ}
    (run : CuttingPlanePrefix target k) (normal : m → ℝ)
    (hnormal : IsSeparatingUnitCut target (run.points k) normal) :
    CuttingPlanePrefix target (k + 1) := by
  let a := Function.update run.normals k normal
  let y := cubeCutNextCenter a run.points k
  let q := Function.update run.points (k + 1) y
  have haOld (t : ℕ) (ht : t < k) : a t = run.normals t :=
    Function.update_of_ne ht.ne _ _
  have hqOld (t : ℕ) (ht : t ≤ k) : q t = run.points t :=
    Function.update_of_ne (Nat.lt_succ_of_le ht).ne _ _
  have hn : a k = normal := Function.update_self ..
  have hqLast : q (k + 1) = y := Function.update_self ..
  have hyLast : q (k + 1) = cubeCutNextCenter a q k := hqLast.trans
    (nextCenter_congr (fun _ _ ↦ rfl) hqOld).symm
  refine ⟨a, q, (hqOld 0 (Nat.zero_le _)).trans run.initial, ?_, ?_, ?_⟩
  · intro t ht
    rcases (Nat.lt_succ_iff.mp ht).lt_or_eq with ht | rfl
    · simpa only [haOld t ht, hqOld t ht.le] using run.cuts t ht
    · rw [hn, hqOld _ le_rfl]
      exact hnormal
  · intro t ht
    rcases (Nat.lt_succ_iff.mp ht).lt_or_eq with ht | rfl
    · rw [hqOld _ ht, nextCenter_congr (fun j hj ↦ haOld j (hj.trans_lt ht))
        (fun j hj ↦ hqOld j (hj.trans ht.le))]
      exact run.center_step t ht
    · exact hyLast
  · intro t ht
    rcases ht.lt_or_eq with ht | rfl
    · rw [hqOld t (Nat.lt_succ_iff.mp ht)]
      exact (cubeCutApproximateCenter_congr
        (fun j hj ↦ haOld j (hj.trans_le (Nat.lt_succ_iff.mp ht)))
        (fun j hj ↦ hqOld j (hj.le.trans (Nat.lt_succ_iff.mp ht)))).mpr
        (run.certificate t (Nat.lt_succ_iff.mp ht))
    · rw [hyLast]
      have ha : a k ≠ 0 := by
        intro hzero
        have hz := hn.symm.trans hzero
        simpa only [hz, WithLp.toLp_zero, norm_zero, zero_ne_one] using hnormal.2.1
      apply cubeCutNextCenter_approximate _ ha
      rw [hqOld k le_rfl]
      exact (cubeCutApproximateCenter_congr haOld (fun j hj ↦ hqOld j hj.le)).mpr
        (run.certificate k le_rfl)

end CuttingPlanePrefix

/-- The run accepts an interior point within the query allowance or uses
the whole allowance on separating cuts. -/
inductive CuttingPlaneOutcome (target : Set (m → ℝ)) (allowed : ℕ)
  | accepted (j : ℕ) (hj : j < allowed) (run : CuttingPlanePrefix target j)
      (h : run.points j ∈ interior target)
  | exhausted (run : CuttingPlanePrefix target allowed)

/-- **Algorithm 8.1** of [ye1997interior]. Start at the center of the unit cube.
Query the oracle until it accepts or the query allowance is exhausted.
After a separating cut, use the scaled update and four Newton steps to recenter. -/
noncomputable def algorithm_8_1 {target : Set (m → ℝ)} (oracle : ConvexFeasibilityOracle target) :
    (allowed : ℕ) → CuttingPlaneOutcome target allowed
  | 0 => .exhausted (CuttingPlanePrefix.start target)
  | k + 1 =>
    match algorithm_8_1 oracle k with
    | .accepted j hj run h => .accepted j (hj.trans (Nat.lt_succ_self k)) run h
    | .exhausted run =>
      match oracle (run.points k) (cubeCutApproximateCenter_in_cube (run.certificate k le_rfl)) with
      | .accepted h => .accepted k (Nat.lt_succ_self _) run h
      | .separated a h => .exhausted (run.append a h)

variable [Nonempty m]

/-- The bounded oracle recursion accepts whenever its query allowance reaches
the stopping threshold of Theorem 8.9. -/
theorem algorithm_8_1_accepts_of_stoppingBound {target : Set (m → ℝ)}
    (oracle : ConvexFeasibilityOracle target)
    (hcube : target ⊆ Set.pi Set.univ (fun _ ↦ Icc (0 : ℝ) 1))
    {b : EuclideanSpace ℝ m} {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.closedBall b ε ⊆ WithLp.ofLp ⁻¹' target)
    (k : ℕ)
    (hstop : cuttingPlaneStoppingBound (Fintype.card m) k (approximateCentralCutLoss (1 / 100)) ≤
      ε ^ 2 / Fintype.card m) :
    ∃ (j : ℕ) (hj : j < k + 1) (run : CuttingPlanePrefix target j)
      (h : run.points j ∈ interior target),
      algorithm_8_1 oracle (k + 1) = .accepted j hj run h := by
  cases he : algorithm_8_1 oracle (k + 1) with
  | accepted j hj run h =>
    exact ⟨j, hj, run, h, rfl⟩
  | exhausted run =>
    obtain ⟨j, hj, hy⟩ := theorem_8_9 hcube run.normals run.points k (by norm_num) le_rfl hε hball
      (fun i hi _ ↦ (run.cuts i hi).2) (fun i hi ↦ run.certificate i hi.le) hstop
    exact ((run.cuts j hj).1 hy).elim

/-- **Theorem 8.10** of [ye1997interior], counting oracle queries and dual
Newton steps. The fixed tolerance $1/100$ and four Newton steps per cut yield
acceptance in at most `cuttingPlaneQueryBound` queries.

**Reading.** The source states that the algorithm is a fully polynomial-time approximation
scheme for values of $\eta$ and $\beta$ that depend on the mix of recentering and updating
steps. The theorem fixes one such choice and bounds the number of oracle queries and Newton
steps. -/
theorem theorem_8_10 {target : Set (m → ℝ)} (oracle : ConvexFeasibilityOracle target)
    (hcube : target ⊆ Set.pi Set.univ (fun _ ↦ Icc (0 : ℝ) 1))
    {b : EuclideanSpace ℝ m} {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hball : Metric.closedBall b ε ⊆ WithLp.ofLp ⁻¹' target) :
    let K := cuttingPlaneQueryBound (Fintype.card m) ε
    ∃ (j : ℕ) (hj : j < K) (run : CuttingPlanePrefix target j)
      (h : run.points j ∈ interior target), algorithm_8_1 oracle K = .accepted j hj run h := by
  let δ := approximateCentralCutLoss (1 / 100)
  have hδ : 0 < δ := approximateCentralCutLoss_pos (by norm_num) le_rfl
  obtain ⟨k, hk, hstop⟩ := cuttingPlaneStoppingBound_le_at_queryBound (Fintype.card m)
    Fintype.card_pos hε hε₁ hδ.le
  dsimp only
  rw [← hk]
  exact algorithm_8_1_accepts_of_stoppingBound oracle hcube hε hball k hstop

end Ye
