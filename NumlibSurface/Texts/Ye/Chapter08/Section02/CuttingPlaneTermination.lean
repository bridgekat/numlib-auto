/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section02.ApproximateCentralCut
import NumlibSurface.Texts.Ye.Chapter08.Section02.BallPotentialLowerBound
import NumlibSurface.Texts.Ye.Chapter08.Section02.CuttingPlaneStoppingBound

/-!
# Ye, Section 8.2.3: Termination of the cutting-plane algorithm

Theorem 8.9 of [ye1997interior] bounds the number of rejected queries in the
unit cube. Its analysis uses the analytic center of each finite cut system
while the queried point is only an approximate center.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The columns of the cut-normal matrix through the first `j` queries. -/
def cutPrefixNormals (a : ℕ → m → ℝ) (j : ℕ) : Matrix m (Fin j) ℝ :=
  fun i t ↦ a t i

/-- The unit cube inequalities and the first `j` cut normals. -/
def cubeCutPrefixMatrix (a : ℕ → m → ℝ) (j : ℕ) : Matrix m ((m ⊕ m) ⊕ Fin j) ℝ :=
  cubeCutMatrix (cutPrefixNormals a j)

/-- The unit cube bounds and the first `j` cuts through their query points. -/
def cubeCutPrefixRightHandSide (a q : ℕ → m → ℝ) (j : ℕ) : (m ⊕ m) ⊕ Fin j → ℝ :=
  cubeCutRightHandSide (cutPrefixNormals a j) (fun t ↦ q t)

private theorem cubeCutPrefix_transpose_injective (a : ℕ → m → ℝ) (j : ℕ) :
    Function.Injective (cubeCutPrefixMatrix a j)ᵀ.mulVec := by
  intro x y he
  funext i
  have hi := congrFun he (.inl (.inl i))
  change ((cubeCutPrefixMatrix a j)ᵀ *ᵥ x) (.inl (.inl i)) =
    ((cubeCutPrefixMatrix a j)ᵀ *ᵥ y) (.inl (.inl i)) at hi
  simpa [cubeCutPrefixMatrix, cubeCutMatrix, Matrix.transpose_fromCols, Matrix.fromRows_mulVec]
    using hi

private theorem cubeCutPrefix_mem_cube {a q : ℕ → m → ℝ} {j : ℕ} {y : m → ℝ}
    (hy : y ∈ analyticPolytope (cubeCutPrefixMatrix a j) (cubeCutPrefixRightHandSide a q j)) :
    ∀ i : m, y i ∈ Icc (0 : ℝ) 1 := by
  intro i
  have hi₀ := (mem_analyticPolytope.mp hy) (.inl (.inr i))
  have hi₁ := (mem_analyticPolytope.mp hy) (.inl (.inl i))
  refine ⟨?_, ?_⟩
  · simpa only [cubeCutPrefixMatrix, cubeCutPrefixRightHandSide, cubeCutSlack_lower] using hi₀
  · simpa only [cubeCutPrefixMatrix, cubeCutPrefixRightHandSide, cubeCutSlack_upper, sub_nonneg]
      using hi₁

private theorem cubeCutPrefix_compact (a q : ℕ → m → ℝ) (j : ℕ) :
    IsCompact (analyticPolytope (cubeCutPrefixMatrix a j) (cubeCutPrefixRightHandSide a q j)) := by
  have hclosed : IsClosed (analyticPolytope (cubeCutPrefixMatrix a j)
      (cubeCutPrefixRightHandSide a q j)) := by
    change IsClosed {y | ∀ i, 0 ≤ polytopeSlack (cubeCutPrefixMatrix a j)
      (cubeCutPrefixRightHandSide a q j) y i}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const
      ((continuous_apply i).comp (continuous_polytopeSlack _ _))
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : m ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)) hclosed ?_
  intro y hy
  exact mem_pi.mpr fun i _ ↦ cubeCutPrefix_mem_cube hy i

private theorem cubeCutPrefix_inside {a q : ℕ → m → ℝ} {j : ℕ} {y : m → ℝ}
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) (hcut : ∀ t < j, a t ⬝ᵥ y ≤ a t ⬝ᵥ q t) :
    y ∈ analyticPolytope (cubeCutPrefixMatrix a j) (cubeCutPrefixRightHandSide a q j) := by
  apply mem_analyticPolytope.mpr
  rintro ((i | i) | t)
  · simpa only [cubeCutPrefixMatrix, cubeCutPrefixRightHandSide, cubeCutSlack_upper, sub_nonneg]
      using (hy i).2
  · simpa only [cubeCutPrefixMatrix, cubeCutPrefixRightHandSide, cubeCutSlack_lower] using (hy i).1
  · rw [cubeCutPrefixMatrix, cubeCutPrefixRightHandSide, cubeCutSlack_cut]
    change 0 ≤ a t ⬝ᵥ (q t - y)
    rw [dotProduct_sub]
    exact sub_nonneg.mpr (hcut t t.isLt)

private theorem cubeCutPrefix_analyticCenter_zero (a q : ℕ → m → ℝ) :
    IsDualAnalyticCenter (cubeCutPrefixMatrix a 0) (cubeCutPrefixRightHandSide a q 0)
      (fun _ ↦ 1 / 2) := by
  have hs (i : (m ⊕ m) ⊕ Fin 0) :
      polytopeSlack (cubeCutPrefixMatrix a 0) (cubeCutPrefixRightHandSide a q 0)
        (fun _ ↦ 1 / 2) i = 1 / 2 := by
    rcases i with (i | i) | i
    · simp [cubeCutPrefixMatrix, cubeCutPrefixRightHandSide]
      norm_num
    · simp [cubeCutPrefixMatrix, cubeCutPrefixRightHandSide]
    · exact Fin.elim0 i
  apply (isDualAnalyticCenter_iff_mulVec_inv_eq_zero (fun i ↦ by rw [hs]; norm_num)).mpr
  rw [show (fun i ↦ (polytopeSlack (cubeCutPrefixMatrix a 0) (cubeCutPrefixRightHandSide a q 0)
      (fun _ ↦ 1 / 2) i)⁻¹) = (fun _ ↦ (2 : ℝ)) from funext fun i ↦ by rw [hs]; norm_num,
    cubeCutPrefixMatrix, cubeCutMatrix]
  simp [Matrix.fromCols_mulVec, Matrix.neg_mulVec, Function.comp_def]

private theorem cubeCutPrefix_potential_zero (a q : ℕ → m → ℝ) {y : m → ℝ}
    (hy : IsDualAnalyticCenter (cubeCutPrefixMatrix a 0) (cubeCutPrefixRightHandSide a q 0) y) :
    dualAnalyticPotential (polytopeSlack (cubeCutPrefixMatrix a 0)
      (cubeCutPrefixRightHandSide a q 0) y) = 2 * (Fintype.card m : ℝ) * Real.log (1 / 2) := by
  let b : m → ℝ := fun _ ↦ 1 / 2
  have hb := cubeCutPrefix_analyticCenter_zero a q
  have he := le_antisymm (hb.potential_le hy.positive_slack) (hy.potential_le hb.positive_slack)
  change dualAnalyticPotential (polytopeSlack (cubeCutPrefixMatrix a 0)
    (cubeCutPrefixRightHandSide a q 0) y) =
      dualAnalyticPotential (polytopeSlack (cubeCutPrefixMatrix a 0)
        (cubeCutPrefixRightHandSide a q 0) b) at he
  rw [he, dualAnalyticPotential]
  simp only [Fintype.sum_sum_type, Finset.sum_of_isEmpty, add_zero, cubeCutPrefixMatrix,
    cubeCutPrefixRightHandSide, cubeCutSlack_upper, cubeCutSlack_lower, b,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private theorem cubeCutPrefix_slack_succ_old (a q : ℕ → m → ℝ) (j : ℕ) (y : m → ℝ)
    (i : (m ⊕ m) ⊕ Fin j) :
    polytopeSlack (cubeCutPrefixMatrix a (j + 1)) (cubeCutPrefixRightHandSide a q (j + 1)) y
      (i.map id Fin.castSucc) =
      polytopeSlack (cubeCutPrefixMatrix a j) (cubeCutPrefixRightHandSide a q j) y i := by
  rcases i with (i | i) | i
  · simp [cubeCutPrefixMatrix, cubeCutPrefixRightHandSide]
  · simp [cubeCutPrefixMatrix, cubeCutPrefixRightHandSide]
  · simp only [Sum.map_inr, cubeCutPrefixMatrix, cubeCutPrefixRightHandSide, cubeCutSlack_cut]
    rfl

private theorem cubeCutPrefix_slack_succ_last (a q : ℕ → m → ℝ) (j : ℕ) (y : m → ℝ) :
    polytopeSlack (cubeCutPrefixMatrix a (j + 1)) (cubeCutPrefixRightHandSide a q (j + 1)) y
      (.inr (Fin.last j)) = a j ⬝ᵥ (q j - y) := by
  rw [cubeCutPrefixMatrix, cubeCutPrefixRightHandSide, cubeCutSlack_cut]
  rfl

private theorem cubeCutPrefix_append_strict (a q : ℕ → m → ℝ) (j : ℕ) {y : m → ℝ}
    (hy : y ∈ strictAnalyticPolytope (cubeCutPrefixMatrix a (j + 1))
      (cubeCutPrefixRightHandSide a q (j + 1))) :
    y ∈ strictAnalyticPolytope (Matrix.fromCols (cubeCutPrefixMatrix a j)
        (Matrix.replicateCol Unit (a j)))
      (centralCutRightHandSide (cubeCutPrefixRightHandSide a q j)
        (Matrix.replicateCol Unit (a j)) (q j)) := by
  apply mem_strictAnalyticPolytope.mpr
  rintro (i | ⟨⟩)
  · rw [polytopeSlack_centralCut_inl, ← cubeCutPrefix_slack_succ_old a q j y]
    exact hy _
  · rw [polytopeSlack_centralCut_inr, show (Matrix.replicateCol Unit (a j)).col () = a j from rfl,
      ← cubeCutPrefix_slack_succ_last]
    exact hy _

private theorem cubeCutPrefix_append_potential (a q : ℕ → m → ℝ) (j : ℕ) (y : m → ℝ) :
    dualAnalyticPotential (polytopeSlack (Matrix.fromCols (cubeCutPrefixMatrix a j)
        (Matrix.replicateCol Unit (a j)))
      (centralCutRightHandSide (cubeCutPrefixRightHandSide a q j)
        (Matrix.replicateCol Unit (a j)) (q j)) y) =
      dualAnalyticPotential (polytopeSlack (cubeCutPrefixMatrix a (j + 1))
        (cubeCutPrefixRightHandSide a q (j + 1)) y) := by
  simp only [dualAnalyticPotential, Fintype.sum_sum_type]
  rw [Fin.sum_univ_castSucc]
  simp only [polytopeSlack_centralCut_inl, polytopeSlack_centralCut_inr,
    ← cubeCutPrefix_slack_succ_old a q j y, cubeCutPrefix_slack_succ_last]
  simp [show (Matrix.replicateCol Unit (a j)).col () = a j from rfl, add_assoc]

variable [Nonempty m]

/-- **Theorem 8.9** of [ye1997interior]. For a target in the unit cube
containing a positive-radius closed ball, a run satisfying the approximate
center requirement and the separation oracle specification has a feasible
query among the first `k + 1` queries when the stopping threshold is met. -/
theorem theorem_8_9 {target : Set (m → ℝ)}
    (hcube : target ⊆ Set.pi Set.univ (fun _ ↦ Icc (0 : ℝ) 1))
    (a q : ℕ → m → ℝ) (k : ℕ) {η ε : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / 100)
    {b : EuclideanSpace ℝ m} (hε : 0 < ε)
    (hball : Metric.closedBall b ε ⊆ WithLp.ofLp ⁻¹' target)
    (horacle : ∀ j < k + 1, q j ∉ interior target →
      ‖(WithLp.toLp 2 (a j) : EuclideanSpace ℝ m)‖ = 1 ∧
        ∀ z ∈ target, a j ⬝ᵥ z ≤ a j ⬝ᵥ q j)
    (happrox : ∀ j < k + 1,
      let A := cubeCutPrefixMatrix a j
      let c := cubeCutPrefixRightHandSide a q j
      q j ∈ strictAnalyticPolytope A c ∧
        ∃ x ∈ primalAnalyticCone A, primalDualCenterProximity x (polytopeSlack A c (q j)) ≤ η)
    (hstop : cuttingPlaneStoppingBound (Fintype.card m) k (approximateCentralCutLoss η) ≤
      ε ^ 2 / Fintype.card m) :
    ∃ j < k + 1, q j ∈ interior target := by
  classical
  by_contra! hfailed
  have hu (j : ℕ) (hj : j < k + 1) :
      ‖(WithLp.toLp 2 (a j) : EuclideanSpace ℝ m)‖ = 1 := (horacle j hj (hfailed j hj)).1
  have hsep (j : ℕ) (hj : j < k + 1) (z : m → ℝ) (hz : z ∈ target) :
      a j ⬝ᵥ z ≤ a j ⬝ᵥ q j := (horacle j hj (hfailed j hj)).2 z hz
  let A := cubeCutPrefixMatrix a
  let c := cubeCutPrefixRightHandSide a q
  have huPrefix (j : ℕ) (hj : j ≤ k + 1) (t : Fin j) :
      ‖(WithLp.toLp 2 ((cutPrefixNormals a j).col t) : EuclideanSpace ℝ m)‖ = 1 :=
    hu t (t.isLt.trans_le hj)
  have hbPrefix (j : ℕ) (hj : j ≤ k + 1) :
      Metric.closedBall b ε ⊆ WithLp.ofLp ⁻¹' analyticPolytope (A j) (c j) := by
    intro z hz
    have hz' : z.ofLp ∈ target := hball hz
    exact cubeCutPrefix_inside (fun i ↦ mem_pi.mp (hcube hz') i (mem_univ i))
      (fun t ht ↦ hsep t (ht.trans_le hj) _ hz')
  have hcExists (j : ℕ) (hj : j ≤ k + 1) : ∃ y, IsDualAnalyticCenter (A j) (c j) y := by
    have hstrict : (strictAnalyticPolytope (A j) (c j)).Nonempty := by
      refine ⟨b.ofLp, mem_strictAnalyticPolytope.mpr fun t ↦ hε.trans_le ?_⟩
      exact ball_radius_le_polytopeSlack hε.le (hbPrefix j hj) t
        (cubeCutMatrix_norm_col (cutPrefixNormals a j) (huPrefix j hj) t)
    exact (existsUnique_dualAnalyticCenter (cubeCutPrefix_compact a q j) hstrict
      (cubeCutPrefix_transpose_injective a j)).exists
  let y (j : ℕ) : m → ℝ := if hj : j ≤ k + 1 then (hcExists j hj).choose else 0
  have hcenter (j : ℕ) (hj : j ≤ k + 1) : IsDualAnalyticCenter (A j) (c j) (y j) := by
    dsimp only [y]
    rw [dite_eq_left hj]
    exact (hcExists j hj).choose_spec
  let p (j : ℕ) : ℝ := dualAnalyticPotential (polytopeSlack (A j) (c j) (y j))
  let r (j : ℕ) : ℝ := cutRadius (A j) (polytopeSlack (A j) (c j) (y j)) (a j)
  have hinit : p 0 = 2 * (Fintype.card m : ℝ) * Real.log (1 / 2) :=
    cubeCutPrefix_potential_zero a q (hcenter 0 (Nat.zero_le _))
  have hlower : (2 * (Fintype.card m : ℝ) + k + 1) * Real.log ε ≤ p (k + 1) := by
    simpa only [p, A, c, cubeCutPrefixMatrix, cubeCutPrefixRightHandSide,
      Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_assoc] using
        lemma_8_4 (cutPrefixNormals a (k + 1)) (fun t ↦ q t)
          (huPrefix _ le_rfl) hε (hbPrefix _ le_rfl) (hcenter _ le_rfl)
  have hstep (j : ℕ) (hj : j < k + 1) :
      p (j + 1) ≤ p j + (1 / 2) * Real.log (r j ^ 2) - approximateCentralCutLoss η := by
    obtain ⟨hq, x, hx, hp⟩ := happrox j hj
    have hs := lemma_8_3 (cubeCutPrefix_transpose_injective a j) hx hq
      (hcenter j hj.le) hη₀ hη₁ hp (a j)
      (cubeCutPrefix_append_strict a q j (hcenter _ hj).1)
    rw [cubeCutPrefix_append_potential] at hs
    change p (j + 1) ≤ p j + Real.log (r j) - approximateCentralCutLoss η at hs
    rw [Real.log_pow]
    push_cast
    linarith only [hs]
  have hpos (j : ℕ) (hj : j < k + 1) : 0 < r j ^ 2 := by
    have ha : a j ≠ 0 := by
      intro hn
      simpa only [hn, WithLp.toLp_zero, norm_zero, zero_ne_one] using hu j hj
    exact pow_pos (cutRadius_pos (cubeCutPrefix_transpose_injective a j)
      (fun i ↦ ((hcenter j hj.le).positive_slack i).ne') ha) 2
  have hcomp (j : ℕ) (hj : j < k + 1) : r j ^ 2 ≤ cutComparisonRadiusSq a j := by
    have hq (t : Fin j) (i : m) : q t i ∈ Icc (0 : ℝ) 1 := by
      have ht := t.isLt.trans hj
      exact cubeCutPrefix_mem_cube
        (mem_analyticPolytope.mpr fun l ↦ ((happrox t ht).1 l).le) i
    exact lemma_8_7 (cutPrefixNormals a j) (fun t ↦ q t) hq
      (huPrefix j hj.le) (hcenter j hj.le).1 (a j)
  exact (not_lt_of_ge hstop)
    (cuttingPlane_unfinished_lt_stoppingBound a k hu p (fun j ↦ r j ^ 2)
      hε hinit hlower hstep hpos hcomp)

end Ye
