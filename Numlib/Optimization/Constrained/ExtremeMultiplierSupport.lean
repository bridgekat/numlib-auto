/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.SignedKKTSchur
import Mathlib.Analysis.Convex.Extreme

/-!
# Extreme inequality multipliers and their supports
-/

open Set

namespace Constrained

variable {ι κ : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ κ
local notation "M" => EuclideanSpace ℝ ι

/-- A stationary multiplier is extreme exactly when its nonzero coordinates
multiply a linearly independent family of constraint gradients. -/
theorem mem_extremePoints_inequalityMultiplierSet_iff
    (I : Set ι) (a : ι → E) (f : E) (ell : M) :
    ell ∈ (inequalityMultiplierSet I a f).extremePoints ℝ ↔
      ell ∈ inequalityMultiplierSet I a f ∧
        LinearIndependent ℝ (fun i : multiplierSupport ell => a i) := by
  classical
  let S := multiplierSupport ell
  let K := inequalityMultiplierSet I a f
  have hsum (d : ι → ℝ) (hd : ∀ i ∉ S, d i = 0) : ∑ i : S, d i • a i = ∑ i, d i • a i := by
    change (∑ i ∈ S.attach, d i • a i) = _
    rw [Finset.sum_attach S (fun i => d i • a i)]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [hd i hi])
  rw [mem_extremePoints_iff_left]
  constructor
  · rintro ⟨hell, hExt⟩
    refine ⟨hell, Fintype.linearIndependent_iff.mpr fun d hd j => ?_⟩
    let δ (i : ι) : ℝ := if hi : i ∈ S then d ⟨i, hi⟩ else 0
    have hδ (i : ι) (hi : i ∉ S) : δ i = 0 := dite_eq_right hi
    have hδsum : ∑ i, δ i • a i = 0 := by
      rw [← hsum δ hδ]
      calc
        ∑ i : S, δ i • a i = ∑ i : S, d i • a i := by
          exact Finset.sum_congr rfl fun i _ => by rw [show δ i = d i from dite_eq_left i.2]
        _ = 0 := hd
    let r (i : Option ι) := i.elim' 1 fun j =>
      if j ∈ S then ell j / (|δ j| + 1) else 1
    have hr (i : Option ι) : 0 < r i := by
      cases i with
      | none => exact zero_lt_one
      | some i =>
        by_cases hi : i ∈ S
        · have hpos := lt_of_le_of_ne (hell.1 i) (Ne.symm (mem_multiplierSupport.mp hi))
          simpa only [r, Option.elim'_some, hi, ite_true] using
            div_pos hpos (by positivity : 0 < |δ i| + 1)
        · simpa only [r, Option.elim'_some, hi, ite_false] using (zero_lt_one : (0 : ℝ) < 1)
    let huniv : (Finset.univ : Finset (Option ι)).Nonempty := ⟨none, Finset.mem_univ _⟩
    let ε := Finset.univ.inf' huniv r
    have hε : 0 < ε := (Finset.lt_inf'_iff _).mpr fun i _ => hr i
    have hb (i : ι) : |ε * δ i| ≤ ell i := by
      by_cases hi : i ∈ S
      · have h := Finset.inf'_le r (Finset.mem_univ (some i))
        simp only [r, Option.elim'_some, hi, ite_true] at h
        rw [abs_mul, abs_of_pos hε]
        exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le).trans
          ((le_div_iff₀ (by positivity : 0 < |δ i| + 1)).mp h)
      · simp [hδ i hi, hell.1 i]
    let e : M := ε • WithLp.toLp 2 δ
    have hsumE : ∑ i, e i • a i = 0 := by
      simp only [e, PiLp.smul_apply, smul_eq_mul, mul_smul,
        ← Finset.smul_sum, hδsum, smul_zero]
    have hze (i : ι) (hi : i ∉ I) : e i = 0 := by
      have hnot : i ∉ S := fun h => (mem_multiplierSupport.mp h) (hell.2.1 i hi)
      change ε * δ i = 0
      rw [hδ i hnot, mul_zero]
    have hp : ell + e ∈ K := by
      refine ⟨fun i => ?_, fun i hi => by simp [hell.2.1 i hi, hze i hi], ?_⟩
      · change 0 ≤ ell i + ε * δ i
        linarith [(abs_le.mp (hb i)).1]
      · simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib, hsumE, add_zero]
        exact hell.2.2
    have hn : ell - e ∈ K := by
      refine ⟨fun i => ?_, fun i hi => by simp [hell.2.1 i hi, hze i hi], ?_⟩
      · change 0 ≤ ell i - ε * δ i
        linarith [(abs_le.mp (hb i)).2]
      · simp only [PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib, hsumE, sub_zero]
        exact hell.2.2
    have hseg : ell ∈ openSegment ℝ (ell + e) (ell - e) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      module
    have hE : e = 0 := by simpa only [add_eq_left] using hExt _ hp _ hn hseg
    have he := congrArg (fun z : M => z j) hE
    change ε * δ j = 0 at he
    exact (show δ j = d j by simp [δ]).symm.trans
      ((mul_eq_zero.mp he).resolve_left hε.ne')
  · rintro ⟨hell, hind⟩
    refine ⟨hell, fun u hu v hv hseg => ?_⟩
    obtain ⟨s, t, hs, ht, hst, hst'⟩ := hseg
    have hNot (i : ι) (hi : i ∉ S) : u i = 0 := by
      have h0 : ell i = 0 := not_ne_iff.mp (fun h => hi (mem_multiplierSupport.mpr h))
      have hh := congrArg (fun z : M => z i) hst'
      change s * u i + t * v i = ell i at hh
      rw [h0] at hh
      exact (mul_eq_zero.mp (le_antisymm
        (by linarith [mul_nonneg ht.le (hv.1 i)]) (mul_nonneg hs.le (hu.1 i)))).resolve_left hs.ne'
    have hNot' (i : ι) (hi : i ∉ S) : ell i = 0 :=
      not_ne_iff.mp (fun h => hi (mem_multiplierSupport.mpr h))
    have hzero : ∑ i : S, (u i - ell i) • a i = 0 := by
      rw [hsum (fun i => u i - ell i) (fun i hi => by simp [hNot i hi, hNot' i hi])]
      rw [show ∑ i, (u i - ell i) • a i = (∑ i, u i • a i) - ∑ i, ell i • a i by
        simp only [sub_smul, Finset.sum_sub_distrib]]
      rw [eq_neg_of_add_eq_zero_right hu.2.2, eq_neg_of_add_eq_zero_right hell.2.2, sub_self]
    ext i
    by_cases hi : i ∈ S
    · exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hind _ hzero ⟨i, hi⟩)
    · exact (hNot i hi).trans (hNot' i hi).symm

end Constrained
