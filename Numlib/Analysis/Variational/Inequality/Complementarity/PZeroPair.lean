/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Lattice.Nat
import Numlib.Analysis.Variational.Inequality.Complementarity.MixedPZero
import Numlib.LinearAlgebra.Matrix.PrincipalMinors

/-!
# P₀ pairs and nonnegative principal minors

For an identity first block, a vector violating P₀ can be chosen with
maximum support. A nonzero output outside that support would allow
a small perturbation with a larger violating support.
-/

open Filter Set Matrix
open scoped Topology Matrix

namespace Complementarity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The pair consisting of the identity and a negated matrix is P₀ exactly
when the matrix has nonnegative principal minors. -/
theorem isPZeroPair_id_neg_matrix_iff (M : Matrix ι ι ℝ) :
    IsPZeroPair LinearMap.id (-M.toLin') ↔ M.HasNonnegPrincipalMinors := by
  constructor
  · intro hpair
    by_contra hneg
    classical
    have hviol : ∃ v : ι → ℝ, v ≠ 0 ∧ ∀ i, v i ≠ 0 → v i * (M *ᵥ v) i < 0 := by
      have hn : ¬ ∀ v : ι → ℝ, v ≠ 0 → ∃ i, v i ≠ 0 ∧ 0 ≤ v i * (M *ᵥ v) i :=
        fun hs ↦ hneg ((hasNonnegPrincipalMinors_iff_mulVec_sign M).mpr hs)
      push Not at hn
      exact hn
    let Bad (v : ι → ℝ) : Prop := v ≠ 0 ∧ ∀ i, v i ≠ 0 → v i * (M *ᵥ v) i < 0
    let support (v : ι → ℝ) := Finset.univ.filter fun i ↦ v i ≠ 0
    let sizes : Set ℕ := {k | ∃ v, Bad v ∧ (support v).card = k}
    have hne : sizes.Nonempty := by
      obtain ⟨v, hv⟩ := hviol
      exact ⟨_, v, hv, rfl⟩
    have hb : BddAbove sizes := by
      refine ⟨Fintype.card ι, ?_⟩
      rintro _ ⟨v, -, rfl⟩
      exact Finset.card_le_univ _
    obtain ⟨v, hv, hmax⟩ := Nat.sSup_mem hne hb
    have huv : (M *ᵥ v, v) ≠ (0, 0) := fun h ↦ hv.1 (congrArg Prod.snd h)
    have hsum : (LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (M *ᵥ v) + (-M.toLin') v = 0 := by
      simp [Matrix.toLin'_apply]
    obtain ⟨i, hi, hp⟩ := hpair (M *ᵥ v) v hsum huv
    have hvi : v i = 0 := by
      by_contra hvi
      have ht := hv.2 i hvi
      linarith only [hp, ht]
    have hMi : (M *ᵥ v) i ≠ 0 := hi.resolve_right (not_not_intro hvi)
    let w (t : ℝ) := v - t • Pi.single i ((M *ᵥ v) i)
    have hw : Continuous w := continuous_const.sub (continuous_id.smul continuous_const)
    have hw0 : w 0 = v := by simp [w]
    have hrow (j : ι) : Continuous (fun t ↦ (M *ᵥ w t) j) := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul ((continuous_apply k).comp hw)
    have hi₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (M *ᵥ v) i * (M *ᵥ w t) i := by
      have hcont : Continuous (fun t : ℝ ↦ (M *ᵥ v) i * (M *ᵥ w t) i) :=
        continuous_const.mul (hrow i)
      have hpos : 0 < (M *ᵥ v) i * (M *ᵥ w 0) i := by
        rw [hw0, ← pow_two]
        exact sq_pos_of_ne_zero hMi
      exact (hcont.continuousAt.eventually (lt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds
    have hall (j : support v) : ∀ᶠ t in 𝓝[>] (0 : ℝ), w t j * (M *ᵥ w t) j < 0 := by
      have hcont := ((continuous_apply (j : ι)).comp hw).mul (hrow j)
      have hneg : w 0 j * (M *ᵥ w 0) j < 0 := by
        rw [hw0]
        exact hv.2 j (Finset.mem_filter.mp j.2).2
      exact (hcont.continuousAt.eventually (gt_mem_nhds hneg)).filter_mono nhdsWithin_le_nhds
    have htset : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨t, ht, hti, htold⟩ := (htset.and (hi₁.and (eventually_all.mpr hall))).exists
    have htpos : 0 < t := ht
    have hwi : w t i = -(t * (M *ᵥ v) i) := by
      simp [w, hvi]
    have hwine : w t i ≠ 0 := by
      rw [hwi]
      exact neg_ne_zero.mpr (mul_ne_zero htpos.ne' hMi)
    have hwe (j : ι) (hj : j ≠ i) : w t j = v j := by
      simp [w, Pi.single_eq_of_ne hj]
    have hwBad : Bad (w t) := by
      refine ⟨fun he ↦ hwine (congrFun he i), fun j hj ↦ ?_⟩
      by_cases hij : j = i
      · subst j
        rw [hwi, neg_mul, mul_assoc]
        exact neg_neg_of_pos (mul_pos htpos hti)
      · have hvj : v j ≠ 0 := hwe j hij ▸ hj
        exact htold ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩⟩
    have hlt : (support v).card < (support (w t)).card := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun j hj ↦ ?_, fun he ↦ ?_⟩
      · have hvj := (Finset.mem_filter.mp hj).2
        have hji : j ≠ i := fun he ↦ hvj (he ▸ hvi)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwe j hji ▸ hvj⟩
      · have hm : i ∈ support (w t) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwine⟩
        have hm' : i ∈ support v := he.symm ▸ hm
        have hnz : v i ≠ 0 := (Finset.mem_filter.mp hm').2
        exact hnz hvi
    exact hlt.not_ge (hmax ▸ le_csSup hb (show (support (w t)).card ∈ sizes from
      ⟨w t, hwBad, rfl⟩))
  · intro h u v hsum hn
    have hu : u = M *ᵥ v := by
      simpa only [LinearMap.id_apply, LinearMap.neg_apply, Matrix.toLin'_apply,
        ← sub_eq_add_neg, sub_eq_zero] using hsum
    have hv : v ≠ 0 := by
      intro hz
      apply hn
      have hu0 : u = 0 := by simp [hu, hz]
      exact Prod.ext hu0 hz
    obtain ⟨i, hi, hp⟩ := (hasNonnegPrincipalMinors_iff_mulVec_sign M).mp h v hv
    exact ⟨i, Or.inr hi, by rw [hu, mul_comm]; exact hp⟩

end Complementarity
