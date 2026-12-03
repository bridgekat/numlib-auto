/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Duality.Support
import Numlib.Analysis.Variational.Inequality.Standard

/-!
# Merit functions and the primal gap

A merit function is nonnegative and its feasible zero set is the solution set of a variational
inequality. The primal gap is an extended-real merit function on the feasible set, obtained by
taking the supremum of the violation of the defining inequalities.
-/

open Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {K X : Set V} {F : V → V} {x : V}

/-- A merit function for the standard variational inequality is nonnegative on its domain
$X \supseteq K$ and vanishes there precisely at the solutions. The codomain admits the
extended-real primal gap as well as real-valued merit functions. -/
def IsVariationalInequalityMeritFunction (K : Set V) (F : V → V)
    (X : Set V) (θ : V → EReal) : Prop :=
  K ⊆ X ∧ (∀ x ∈ X, 0 ≤ θ x) ∧
    ∀ x, IsVariationalInequalitySolution F 0 0 K x ↔ x ∈ X ∧ θ x = 0

/-- The primal gap is $\sup_{y \in K}\langle F(x), x-y\rangle$, the support function of
$x-K$ evaluated at $F(x)$. -/
noncomputable def variationalInequalityGap (K : Set V) (F : V → V) (x : V) : EReal :=
  ConvexAnalysis.supportFn (innerₗ V) ((fun y => x - y) '' K) (F x)

/-- The primal gap is the supremum over the feasible points of the signed violations. -/
theorem variationalInequalityGap_apply :
    variationalInequalityGap K F x = ⨆ y ∈ K, (inner ℝ (F x) (x - y) : EReal) := by
  rw [variationalInequalityGap, ConvexAnalysis.supportFn_apply]
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := hz
    rw [innerₗ_apply_apply, real_inner_comm (F x) (x - y)]
    exact le_iSup₂_of_le y hy le_rfl
  · refine iSup₂_le fun y hy => ?_
    rw [real_inner_comm (x - y) (F x), ← innerₗ_apply_apply]
    exact le_iSup₂_of_le (x - y) (mem_image_of_mem _ hy) le_rfl

/-- The primal gap is nonnegative at every feasible point. -/
theorem variationalInequalityGap_nonneg (hx : x ∈ K) : 0 ≤ variationalInequalityGap K F x := by
  rw [variationalInequalityGap_apply]
  exact le_iSup₂_of_le x hx (by simp)

/-- At a feasible point, the primal gap vanishes precisely when the variational inequality
holds. -/
theorem variationalInequalityGap_eq_zero_iff (hx : x ∈ K) :
    variationalInequalityGap K F x = 0 ↔ IsVariationalInequalitySolution F 0 0 K x := by
  have hnonneg := variationalInequalityGap_nonneg (F := F) hx
  rw [isVariationalInequalitySolution_zero_zero_iff, variationalInequalityGap_apply] at *
  constructor
  · intro h
    refine ⟨hx, fun y hy => ?_⟩
    have hle : (inner ℝ (F x) (x - y) : EReal) ≤ 0 :=
      h ▸ le_iSup₂ (f := fun z _ => (inner ℝ (F x) (x - z) : EReal)) y hy
    rwa [← EReal.coe_zero, EReal.coe_le_coe_iff, ← neg_sub y x, inner_neg_right,
      neg_nonpos] at hle
  · rintro ⟨_, h⟩
    refine le_antisymm (iSup₂_le fun y hy => ?_) hnonneg
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff, ← neg_sub y x, inner_neg_right, neg_nonpos]
    exact h y hy

/-- The primal gap is an extended-real merit function on the feasible set. -/
theorem isVariationalInequalityMeritFunction_gap :
    IsVariationalInequalityMeritFunction K F K (variationalInequalityGap K F) := by
  refine ⟨Subset.rfl, fun _ => variationalInequalityGap_nonneg, fun x => ?_⟩
  constructor
  · intro h
    have hx := (isVariationalInequalitySolution_zero_zero_iff.mp h).1
    exact ⟨hx, (variationalInequalityGap_eq_zero_iff hx).2 h⟩
  · rintro ⟨hx, h⟩
    exact (variationalInequalityGap_eq_zero_iff hx).1 h
