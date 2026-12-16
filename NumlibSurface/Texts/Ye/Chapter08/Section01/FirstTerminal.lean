/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter03.Section03.PotentialTermination

/-!
# Ye, Section 8.1.1: The first terminal affine-potential iterate

The first iterate with primal proximity below $3/4$ records precisely the
number of potential-reduction steps at one level of the nested-polytope
method [ye1997interior].
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The first index of the normalized affine-potential run with
primal proximity below $3/4$. -/
def IsFirstAffinePotentialTerminal (A : Matrix m n ℝ) (c x : n → ℝ) (t : ℕ) : Prop :=
  primalCenterProximity A c (affinePotentialRun A c x t) < 3 / 4 ∧
    ∀ j < t, 3 / 4 ≤ primalCenterProximity A c (affinePotentialRun A c x j)

/-- Theorem 3.9 supplies a unique first stopping index. -/
theorem existsUnique_affinePotentialRun_firstTerminal [Nonempty n]
    (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A)
    {c x : n → ℝ} {y : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hy : IsDualAnalyticCenter A c y) :
    ∃! t, IsFirstAffinePotentialTerminal A c x t := by
  obtain ⟨s, _, _, _, hs⟩ := theorem_3_9 A hA hx hy
  have hex : ∃ j, primalCenterProximity A c (affinePotentialRun A c x j) < 3 / 4 :=
    ⟨s, hs⟩
  classical
  let t := Nat.find hex
  have ht : IsFirstAffinePotentialTerminal A c x t :=
    ⟨Nat.find_spec hex, fun j hj => le_of_not_gt (Nat.find_min hex hj)⟩
  refine ⟨t, ht, fun j hj => le_antisymm ?_ ?_⟩
  · exact le_of_not_gt (fun h => not_lt_of_ge (hj.2 t h) ht.1)
  · exact le_of_not_gt (fun h => not_lt_of_ge (ht.2 j h) hj.1)

/-- Every step up to the first terminal index contributes at least
$1/6$ to the potential reduction. -/
theorem IsFirstAffinePotentialTerminal.decrease [Nonempty n] {A : Matrix m n ℝ}
    {c x : n → ℝ} {t : ℕ} (ht : IsFirstAffinePotentialTerminal A c x t)
    (hA : LinearIndependent ℝ A) {y : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hy : y ∈ strictAnalyticPolytope A c) :
    primalAnalyticPotential c (affinePotentialRun A c x t) - primalAnalyticPotential c x ≤
      -(t : ℝ) / 6 := by
  let φ (j : ℕ) := primalAnalyticPotential c (affinePotentialRun A c x j)
  have hzero : φ 0 = primalAnalyticPotential c x :=
    (normalizePrimalAnalyticObjective_spec hx hy).2.2
  have hdrop (j : ℕ) : j ≤ t → φ j ≤ φ 0 - (j : ℝ) / 6 := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hj' : j < t := hj
      have hd : φ (j + 1) ≤ φ j - 1 / 6 :=
        (affinePotentialRun_progress A hA hx hy j).2.2 (ht.2 j hj')
      have hh := ih hj'.le
      rw [Nat.cast_succ]
      linarith only [hd, hh]
  have hf := hdrop t le_rfl
  rw [hzero] at hf
  change φ t - primalAnalyticPotential c x ≤ _
  linarith only [hf]

/-- The first terminal vector is normalized, and its fitted multiplier
has strictly positive slacks and dual proximity below $3/4$. -/
theorem IsFirstAffinePotentialTerminal.normalized_center [Nonempty n] {A : Matrix m n ℝ}
    {c x : n → ℝ} {t : ℕ} (ht : IsFirstAffinePotentialTerminal A c x t)
    (hA : LinearIndependent ℝ A) {y : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hy : y ∈ strictAnalyticPolytope A c) :
    let u := affinePotentialRun A c x t
    let z := primalCenterDualFit A c u
    u ∈ primalAnalyticCone A ∧ c ⬝ᵥ u = (Fintype.card n : ℝ) ∧
      z ∈ strictAnalyticPolytope A c ∧
      primalDualCenterProximity u (polytopeSlack A c z) < 3 / 4 ∧
      dualCenterProximity A (polytopeSlack A c z) < 3 / 4 := by
  let u := affinePotentialRun A c x t
  let z := primalCenterDualFit A c u
  obtain ⟨hu, hn, _⟩ := affinePotentialRun_progress A hA hx hy t
  have hprox : primalCenterProximity A c u < 3 / 4 := ht.1
  have hz : z ∈ strictAnalyticPolytope A c :=
    primalCenterDualFit_mem_strictAnalyticPolytope A hu.2 (hprox.trans (by norm_num))
  have hp : primalDualCenterProximity u (polytopeSlack A c z) < 3 / 4 := by
    simpa only [primalCenterProximity, primalSlackProjection_eq_polytopeSlack] using hprox
  refine ⟨hu, hn, hz, hp, ?_⟩
  exact (dualCenterProximity_le_primalDualCenterProximity A hA hz hu.1).trans_lt hp

end Ye
