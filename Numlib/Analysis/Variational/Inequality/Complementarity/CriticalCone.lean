/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.Tangent
import Numlib.Analysis.Variational.Inequality.Complementarity.Connectedness
import Numlib.Analysis.Variational.Inequality.CriticalCone
import Numlib.Analysis.Variational.Inequality.Product

/-!
# Critical directions of an orthant complementarity problem
-/

open ConvexAnalysis Set

namespace Complementarity

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The nonnegative orthant is a polyhedron. -/
theorem polyhedral_nonnegOrthant : Polyhedral (nonnegOrthant ι) := by
  let φ (i : ι) : E →ₗ[ℝ] ℝ := -PiLp.projₗ 2 (fun _ : ι => ℝ) i
  rw [show nonnegOrthant ι = ⋂ i, {x : E | φ i x ≤ 0} by
    ext x
    simp [φ, PiLp.projₗ]]
  exact polyhedral_iInter fun i => polyhedral_halfSpace (φ i) 0

private theorem mem_posTangentConeAt_nonnegOrthant_iff {x d : E}
    (hx : x ∈ nonnegOrthant ι) :
    d ∈ posTangentConeAt (nonnegOrthant ι) x ↔ ∀ i, x i = 0 → 0 ≤ d i := by
  classical
  let e (i : ι) : E := PiLp.single 2 i 1
  have he (y : E) (i : ι) : inner ℝ y (-e i) = -y i := by
    simp [e, inner_neg_right, EuclideanSpace.inner_single_right]
  have hset : nonnegOrthant ι = {y : E | ∀ i, inner ℝ y (-e i) ≤ (0 : ℝ)} := by
    ext y
    simp [he]
  have hfeas : ∀ i, inner ℝ x (-e i) ≤ (0 : ℝ) := by simpa [he] using hx
  rw [hset, posTangentConeAt_halfspaces hfeas]
  simp only [SetLike.mem_coe, mem_activeHalfspaceCone, he, neg_eq_zero, neg_nonpos]

/-- At an orthant solution, the critical cone requires nonnegative directions
at zero primal coordinates and fixes every positive field coordinate to zero. -/
theorem mem_criticalConeAt_nonnegOrthant_iff {F : E → E} {x d : E}
    (hx : IsNonlinearSolution F x) :
    d ∈ criticalConeAt (nonnegOrthant ι) x (-F x) ↔
      (∀ i, x i = 0 → 0 ≤ d i) ∧ (∀ i, 0 < F x i → d i = 0) := by
  have h := isNonlinearSolution_iff.mp hx
  have hx₀ (i : ι) := (h i).1
  have hF₀ (i : ι) := (h i).2.1
  have hcomp (i : ι) := (h i).2.2
  rw [mem_criticalConeAt, mem_posTangentConeAt_nonnegOrthant_iff (mem_nonnegOrthant_iff.mpr hx₀),
    inner_neg_right, neg_eq_zero, PiLp.inner_apply]
  constructor
  · rintro ⟨ht, hsum⟩
    refine ⟨ht, fun i hi => ?_⟩
    have hp (j : ι) : 0 ≤ F x j * d j := by
      rcases (hx₀ j).eq_or_lt with h | h
      · exact mul_nonneg (hF₀ j) (ht j h.symm)
      · have hz := (mul_eq_zero.mp (hcomp j)).resolve_left h.ne'
        simp [hz]
    have hz : ∑ j, F x j * d j = 0 := by simpa [RCLike.inner_apply] using hsum
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp j)).mp
      hz i (Finset.mem_univ i))).resolve_left hi.ne'
  · rintro ⟨ht, hf⟩
    refine ⟨ht, Finset.sum_eq_zero fun i _ => ?_⟩
    rcases (hF₀ i).eq_or_lt with h | h
    · simp [h.symm, RCLike.inner_apply]
    · simp [hf i h, RCLike.inner_apply]

/-- The critical orthant VI separates into the equations on free coordinates,
complementarity on degenerate coordinates, and zeros on fixed coordinates. -/
theorem isVariationalInequalitySolution_criticalConeAt_nonnegOrthant_iff {F J : E → E} {x u : E}
    (hx : IsNonlinearSolution F x) :
    IsVariationalInequalitySolution J 0 0 (criticalConeAt (nonnegOrthant ι) x (-F x)) u ↔
      (∀ i, 0 < x i → J u i = 0) ∧
      (∀ i, x i = 0 → F x i = 0 → min (J u i) (u i) = 0) ∧
      (∀ i, 0 < F x i → u i = 0) := by
  have h := isNonlinearSolution_iff.mp hx
  have hx₀ (i : ι) := (h i).1
  have hF₀ (i : ι) := (h i).2.1
  have hcomp (i : ι) := (h i).2.2
  let K (i : ι) : Set ℝ := {v | (x i = 0 → 0 ≤ v) ∧ (0 < F x i → v = 0)}
  have hK : criticalConeAt (nonnegOrthant ι) x (-F x) = {d | ∀ i, d i ∈ K i} := by
    ext d
    rw [mem_criticalConeAt_nonnegOrthant_iff hx]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [hK, isVariationalInequalitySolution_zero_zero_pi_iff]
  have hs (i : ι) : u i ∈ K i ∧ (∀ y ∈ K i, 0 ≤ inner ℝ (J u i) (y - u i)) ↔
      (0 < x i → J u i = 0) ∧
      (x i = 0 → F x i = 0 → min (J u i) (u i) = 0) ∧
      (0 < F x i → u i = 0) := by
    rcases (hx₀ i).eq_or_lt with hxi | hxi
    · have hxi' : x i = 0 := hxi.symm
      rcases (hF₀ i).eq_or_lt with hfi | hfi
      · have hfi' : F x i = 0 := hfi.symm
        simp only [K, hxi', hfi', mem_ofPred_eq, true_implies, lt_self_iff_false, false_implies,
          and_true, true_and, RCLike.inner_apply, conj_trivial]
        constructor
        · rintro ⟨hu, h⟩
          have hnon : 0 ≤ J u i := by
            have hh := h (u i + 1) (by positivity)
            rwa [add_sub_cancel_left, one_mul] at hh
          have hzero : u i * J u i = 0 := by
            have hh := h 0 le_rfl
            rw [zero_sub, neg_mul, neg_nonneg] at hh
            exact le_antisymm hh (mul_nonneg hu hnon)
          rcases mul_eq_zero.mp hzero with hz | hz
          · rw [hz, min_eq_right hnon]
          · rw [hz, min_eq_left hu]
        · intro h
          have hnon : 0 ≤ J u i := h ▸ min_le_left _ _
          have hu : 0 ≤ u i := h ▸ min_le_right _ _
          refine ⟨hu, fun y hy => ?_⟩
          rcases min_choice (J u i) (u i) with he | he
          · rw [← he, h, mul_zero]
          · rw [← he, h, sub_zero]
            exact mul_nonneg hy hnon
      · simp only [K, hxi', hfi, mem_ofPred_eq, true_implies, hfi.ne', false_implies,
          lt_self_iff_false, true_and]
        exact ⟨fun h => h.1.2, fun h => ⟨⟨h ▸ le_rfl, h⟩, fun y hy => by
          rw [hy.2, h, sub_self, inner_zero_right]⟩⟩
    · have hfi : F x i = 0 := (mul_eq_zero.mp (hcomp i)).resolve_left hxi.ne'
      simp only [K, hxi, hxi.ne', hfi, mem_ofPred_eq, false_implies, lt_self_iff_false,
        true_implies, and_true, true_and, RCLike.inner_apply, conj_trivial]
      constructor
      · intro h
        have hp := h (u i + 1)
        have hn := h (u i - 1)
        rw [add_sub_cancel_left, one_mul] at hp
        have he : u i - 1 - u i = -1 := by ring
        rw [he, neg_mul, one_mul, neg_nonneg] at hn
        exact le_antisymm hn hp
      · intro h
        simp [h]
  exact ⟨fun h => ⟨fun i => ((hs i).mp (h i)).1,
    fun i => ((hs i).mp (h i)).2.1, fun i => ((hs i).mp (h i)).2.2⟩,
    fun h i => (hs i).mpr ⟨h.1 i, h.2.1 i, h.2.2 i⟩⟩

end Complementarity
