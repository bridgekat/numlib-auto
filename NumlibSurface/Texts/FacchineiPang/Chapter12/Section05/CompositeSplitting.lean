/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.AdjointPullback
import Numlib.Analysis.Variational.Inequality.MonotoneNormalRelation
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section04.DouglasRachford

/-!
# Section 12.5.2. Douglas–Rachford splitting for composite graphs
-/

open ConvexAnalysis Filter Set
open scoped InnerProductSpace Topology

namespace FacchineiPang.Chapter12

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {M : E →L[ℝ] F} {G : SetRel F F} {K : Set E}

/-- **Proposition 12.5.5** of [facchinei2003finite]. A full-row-rank
linear map preserves maximal monotonicity of the adjoint composite graph. -/
theorem proposition_12_5_5 [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hG : IsMaximalMonotoneRel (innerₗ F) G) (hM : Function.Surjective M) :
    IsMaximalMonotoneRel (innerₗ E) (adjointPullbackRel M G) :=
  hG.adjointPullbackRel hM

/-- **Algorithm 12.5.6** of [facchinei2003finite]. On each nonterminal step
the projected point and a unit-step resolvent value determine the update.
The terminal state is represented by a constant continuation. -/
def algorithm_12_5_6 (K : Set E) (M : E →L[ℝ] F) (G : SetRel F F)
    (x y : ℕ → E) : Prop :=
  let A := adjointPullbackRel M G
  let B := normalConeRel K
  ∀ k, y k = bestApprox K (x k) ∧
    ((y k, 0) ∈ pointwiseSumRel A B → x (k + 1) = x k) ∧
    ((y k, 0) ∉ pointwiseSumRel A B →
      ∃ v, ((2 : ℝ) • y k - x k, v) ∈ resolventRel A 1 ∧ x (k + 1) = v + x k - y k)

/-- **Algorithm 12.5.7** of [facchinei2003finite]. The intermediate point
in the image space is unique, and a compatible graph value recovers the
unit-step resolvent in the original space. -/
theorem algorithm_12_5_7 [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hG : IsMaximalMonotoneRel (innerₗ F) G) (hM : Function.Surjective M) (y : E) :
    let hA := proposition_12_5_5 hG hM
    ∃! r, ∃ z, (r, z) ∈ G ∧ M (M.adjoint z) = M y - r ∧
      hA.resolvent one_pos y = y - M.adjoint z := by
  dsimp only
  let hA := proposition_12_5_5 hG hM
  let x := hA.resolvent one_pos y
  have hx : (y, x) ∈ resolventRel (adjointPullbackRel M G) 1 :=
    (hA.mem_resolventRel_iff one_pos _ _).mpr rfl
  obtain ⟨z, hz, he⟩ := mem_resolventRel_adjointPullbackRel_iff.mp hx
  refine ⟨M x, ⟨z, hz, ?_, he⟩, ?_⟩
  · rw [he, map_sub]
    abel
  · rintro r ⟨w, -, hw, hxw⟩
    change x = y - M.adjoint w at hxw
    rw [hxw, map_sub, hw]
    abel

set_option maxHeartbeats 800000 in
-- The finite-stop and infinite branches share the resolvent interpretation.
/-- **Theorem 12.5.8** of [facchinei2003finite]. The projected iterates in
Algorithm 12.5.6 converge to a zero of the composite graph plus the normal cone. -/
theorem theorem_12_5_8 [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hG : IsMaximalMonotoneRel (innerₗ F) G) (hM : Function.Surjective M)
    (hcl : IsClosed K) (hK : Convex ℝ K)
    (hne : ∃ a, (a, 0) ∈ pointwiseSumRel (adjointPullbackRel M G) (normalConeRel K))
    {x y : ℕ → E} (hiter : algorithm_12_5_6 K M G x y) :
    ∃ a, (a, 0) ∈ pointwiseSumRel (adjointPullbackRel M G) (normalConeRel K) ∧
      Tendsto y atTop (𝓝 a) := by
  let A := adjointPullbackRel M G
  let B := normalConeRel K
  let S := pointwiseSumRel A B
  change ∃ a, (a, 0) ∈ S ∧ Tendsto y atTop (𝓝 a)
  change ∃ a, (a, 0) ∈ S at hne
  by_cases hstop : ∃ k, (y k, 0) ∈ S
  · obtain ⟨k, hk⟩ := hstop
    refine ⟨y k, hk, ?_⟩
    have hx (j : ℕ) : x (k + j) = x k := by
      induction j with
      | zero => simp
      | succ j hj =>
        have hy : y (k + j) = y k := by rw [(hiter (k + j)).1, hj, ← (hiter k).1]
        exact ((hiter (k + j)).2.1 (by rwa [hy])).trans hj
    have hsame : y =ᶠ[atTop] fun _ ↦ y k := by
      apply eventually_atTop.mpr
      refine ⟨k, fun j hj ↦ ?_⟩
      have he : x j = x k := by
        simpa only [Nat.add_sub_cancel' hj] using hx (j - k)
      rw [(hiter j).1, he, ← (hiter k).1]
    exact tendsto_const_nhds.congr' hsame.symm
  · have hneK : K.Nonempty := by
      obtain ⟨a, ha⟩ := hne
      obtain ⟨b, -, hb⟩ := (zero_mem_pointwiseSumRel_iff a).mp ha
      exact ⟨a, hb.1⟩
    let hA := proposition_12_5_5 hG hM
    let hB := isMaximalMonotoneRel_normalConeRel hneK hcl hK
    have hP (v : E) : hB.resolvent one_pos v = bestApprox K v := by
      apply (hB.mem_resolventRel_iff one_pos _ _).mp
      apply (mem_resolventRel_normalFieldRel_iff one_pos).mpr
      apply isVariationalInequalitySolution_zero_zero_iff.mpr
      have hp := (bestApprox_eq_iff hneK hcl hK).mp (show bestApprox K v = _ from rfl)
      refine ⟨hp.1, fun z hz ↦ ?_⟩
      rw [Pi.zero_apply, smul_zero, add_zero, ← neg_sub, inner_neg_left, neg_nonneg]
      exact hp.2 z hz
    have hy (k : ℕ) : y k = hB.resolvent one_pos (x k) := (hiter k).1.trans (hP _).symm
    have hx (k : ℕ) : x (k + 1) =
        douglasRachfordStep (hA.resolvent one_pos) (hB.resolvent one_pos) (x k) := by
      obtain ⟨v, hv, he⟩ := (hiter k).2.2 (fun hk ↦ hstop ⟨k, hk⟩)
      rw [douglasRachfordStep, ← hy k, (hA.mem_resolventRel_iff one_pos _ _).mp hv]
      exact he
    let v (k : ℕ) := hA.resolvent one_pos ((2 : ℝ) • y k - x k)
    obtain ⟨a, -, -, ha, hlim⟩ := tendsto_douglasRachford_of_inexact hA hB one_pos
      (x := x) (u := y) (v := v) (ρ := fun _ ↦ 1) (e₁ := fun _ ↦ 0) (e₂ := fun _ ↦ 0)
      (rm := 1) (rM := 1) one_pos (by norm_num)
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) summable_zero summable_zero
      (fun k ↦ by rw [hy k, sub_self, norm_zero]) (fun k ↦ by simp [v])
      (fun k ↦ by
        simpa only [douglasRachfordStep, sub_self, zero_smul, one_smul, zero_add, v, hy k]
          using hx k) hne
    exact ⟨hB.resolvent one_pos a, ha, hlim⟩

end FacchineiPang.Chapter12
