/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Algebra.Polynomial.SturmEndpointSigns

/-!
# Finite sign guards for specialized Sturm sequences

The specialized coefficient signs determine vanishing, degree, and the
two signs at infinity. The remainder branch is determined by the
specialized degree of the divisor. Each branch can be computed over the
coefficient ring using division-free operations with positive rescaling.
-/

open SignType

namespace Polynomial

variable {R : Type*} [CommRing R]

private noncomputable def coefficientSignGuard (p : R[X]) : Finset R := by
  classical
  exact (Finset.range (p.natDegree + 1)).image p.coeff

private theorem coeff_sign_eq_of_signGuard {p : R[X]} {f₁ f₂ : R →+* ℝ}
    (h : ∀ r ∈ coefficientSignGuard p, sign (f₁ r) = sign (f₂ r)) (k : ℕ) :
    sign ((p.map f₁).coeff k) = sign ((p.map f₂).coeff k) := by
  classical
  rw [coeff_map, coeff_map]
  by_cases hk : k ≤ p.natDegree
  · exact h _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk), rfl⟩)
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hk)]
    exact congrArg sign (f₁.map_zero.trans f₂.map_zero.symm)

private theorem degree_and_endpointSigns_eq_of_signGuard {p : R[X]} {f₁ f₂ : R →+* ℝ}
    (h : ∀ r ∈ coefficientSignGuard p, sign (f₁ r) = sign (f₂ r)) :
    (p.map f₁).degree = (p.map f₂).degree ∧
      signAtNegInfinity (p.map f₁) = signAtNegInfinity (p.map f₂) ∧
      signAtPosInfinity (p.map f₁) = signAtPosInfinity (p.map f₂) := by
  have hcoeff (k : ℕ) := coeff_sign_eq_of_signGuard h k
  have hzero (k : ℕ) : (p.map f₁).coeff k = 0 ↔ (p.map f₂).coeff k = 0 := by
    rw [← sign_eq_zero_iff, hcoeff, sign_eq_zero_iff]
  have hdeg : (p.map f₁).degree = (p.map f₂).degree := by
    apply le_antisymm
    · apply (degree_le_iff_coeff_zero _ _).mpr
      intro k hk
      exact (hzero k).mpr (coeff_eq_zero_of_degree_lt hk)
    · apply (degree_le_iff_coeff_zero _ _).mpr
      intro k hk
      exact (hzero k).mp (coeff_eq_zero_of_degree_lt hk)
  have hnat : (p.map f₁).natDegree = (p.map f₂).natDegree := by
    simpa only [natDegree] using congrArg (fun d : WithBot ℕ => d.unbotD 0) hdeg
  have hlc : sign (p.map f₁).leadingCoeff = sign (p.map f₂).leadingCoeff := by
    rw [← coeff_natDegree, ← coeff_natDegree, hnat]
    exact hcoeff _
  refine ⟨hdeg, ?_, hlc⟩
  simp only [signAtNegInfinity, hnat, sign_mul, hlc]

private theorem sturmEndpointSigns_cons {p q : ℝ[X]} (hp : p ≠ 0) :
    sturmEndpointSigns p q =
      (signAtNegInfinity p :: (sturmEndpointSigns q (-p % q)).1,
        signAtPosInfinity p :: (sturmEndpointSigns q (-p % q)).2) := by
  simp only [sturmEndpointSigns, sturmSeq_cons hp, List.map_cons]

private theorem map_neg_guardedPseudoRemainder (f : R →+* ℝ) (p q : R[X]) {d : ℕ}
    (hq : (q.map f).degree = d) :
    ∃ c : ℝ, 0 < c ∧
      (-guardedPseudoRemainder d q (p.natDegree + 1) p).map f =
        C c * (-p.map f % q.map f) := by
  have hp : (p.map f).degree < ((d + (p.natDegree + 1) : ℕ) : WithBot ℕ) := by
    calc
      (p.map f).degree ≤ p.degree := degree_map_le
      _ ≤ p.natDegree := degree_le_natDegree
      _ < _ := by
        have hnat : p.natDegree < d + (p.natDegree + 1) := by omega
        exact WithBot.coe_lt_coe.mpr hnat
  obtain ⟨c, hc, he⟩ := map_guardedPseudoRemainder_eq_positive_mul_mod f p q hq hp
  exact ⟨c, hc, by rw [Polynomial.map_neg, he, ← mul_neg, neg_mod]⟩

set_option maxHeartbeats 700000 in
-- The guard is assembled by strong induction over all smaller specialized degrees.
private theorem exists_finset_eq_sturmEndpointSigns_of_sign_eq_bounded (N : ℕ) :
    ∀ p q : R[X], ∃ S : Finset R, ∀ f₁ f₂ : R →+* ℝ,
      (q.map f₁).degree < (N : WithBot ℕ) →
      (∀ r ∈ S, sign (f₁ r) = sign (f₂ r)) →
      sturmEndpointSigns (p.map f₁) (q.map f₁) = sturmEndpointSigns (p.map f₂) (q.map f₂) := by
  classical
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro p q
    let r (d : ℕ) := -guardedPseudoRemainder d q (p.natDegree + 1) p
    choose branches hbranches using fun d : Fin N => ih d d.isLt q (r d)
    let S := coefficientSignGuard p ∪ coefficientSignGuard q ∪ Finset.univ.biUnion branches
    refine ⟨S, fun f₁ f₂ hN hS => ?_⟩
    obtain ⟨hdegP, hneg, hpos⟩ := degree_and_endpointSigns_eq_of_signGuard
      (p := p) (f₁ := f₁) (f₂ := f₂) (fun r hr =>
        hS r (Finset.mem_union_left _ (Finset.mem_union_left _ hr)))
    obtain ⟨hdegQ, _, _⟩ := degree_and_endpointSigns_eq_of_signGuard
      (p := q) (f₁ := f₁) (f₂ := f₂) (fun r hr =>
        hS r (Finset.mem_union_left _ (Finset.mem_union_right _ hr)))
    by_cases hp₁ : p.map f₁ = 0
    · have hp₂ : p.map f₂ = 0 := by
        rw [← degree_eq_bot, ← hdegP, hp₁, degree_zero]
      simp only [hp₁, hp₂, sturmEndpointSigns, sturmSeq_zero_left]
    have hp₂ : p.map f₂ ≠ 0 := by
      rw [← degree_ne_bot, ← hdegP, degree_ne_bot]
      exact hp₁
    by_cases hq₁ : q.map f₁ = 0
    · have hq₂ : q.map f₂ = 0 := by
        rw [← degree_eq_bot, ← hdegQ, hq₁, degree_zero]
      simp only [hq₁, hq₂, sturmEndpointSigns, sturmSeq_zero_right, ite_eq_right hp₁,
        ite_eq_right hp₂, List.map_cons, List.map_nil, hneg, hpos]
    let d := (q.map f₁).natDegree
    have hd₁ : (q.map f₁).degree = d := degree_eq_natDegree hq₁
    have hd₂ : (q.map f₂).degree = d := hdegQ.symm.trans hd₁
    have hlt : d < N := by rw [hd₁] at hN; exact WithBot.coe_lt_coe.mp hN
    let k : Fin N := ⟨d, hlt⟩
    obtain ⟨c₁, hc₁, hr₁⟩ := map_neg_guardedPseudoRemainder f₁ p q hd₁
    obtain ⟨c₂, hc₂, hr₂⟩ := map_neg_guardedPseudoRemainder f₂ p q hd₂
    have hR : ((r d).map f₁).degree < (d : WithBot ℕ) := by
      change ((-guardedPseudoRemainder d q (p.natDegree + 1) p).map f₁).degree < _
      rw [hr₁, degree_C_mul hc₁.ne', ← hd₁]
      exact degree_mod_lt _ hq₁
    have hTail := hbranches k f₁ f₂ hR fun b hb =>
      hS b (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hb⟩))
    have hscale₁ : sturmEndpointSigns (q.map f₁) ((r d).map f₁) =
        sturmEndpointSigns (q.map f₁) (-p.map f₁ % q.map f₁) := by
      change sturmEndpointSigns (q.map f₁)
        ((-guardedPseudoRemainder d q (p.natDegree + 1) p).map f₁) = _
      rw [hr₁]
      simpa only [C_1, one_mul] using
        sturmEndpointSigns_C_mul one_pos hc₁ (q.map f₁) (-p.map f₁ % q.map f₁)
    have hscale₂ : sturmEndpointSigns (q.map f₂) ((r d).map f₂) =
        sturmEndpointSigns (q.map f₂) (-p.map f₂ % q.map f₂) := by
      change sturmEndpointSigns (q.map f₂)
        ((-guardedPseudoRemainder d q (p.natDegree + 1) p).map f₂) = _
      rw [hr₂]
      simpa only [C_1, one_mul] using
        sturmEndpointSigns_C_mul one_pos hc₂ (q.map f₂) (-p.map f₂ % q.map f₂)
    have he := hscale₁.symm.trans (hTail.trans hscale₂)
    rw [sturmEndpointSigns_cons hp₁, sturmEndpointSigns_cons hp₂, hneg, hpos, he]

/-- A finite set of elements of the coefficient ring determines both lists
of signs at infinity after any real specialization. -/
theorem exists_finset_eq_sturmEndpointSigns_of_sign_eq (p q : R[X]) :
    ∃ S : Finset R, ∀ f₁ f₂ : R →+* ℝ,
      (∀ r ∈ S, sign (f₁ r) = sign (f₂ r)) →
      sturmEndpointSigns (p.map f₁) (q.map f₁) = sturmEndpointSigns (p.map f₂) (q.map f₂) := by
  obtain ⟨S, hS⟩ := exists_finset_eq_sturmEndpointSigns_of_sign_eq_bounded (q.natDegree + 1) p q
  refine ⟨S, fun f₁ f₂ h => hS f₁ f₂ ?_ h⟩
  exact (degree_map_le.trans degree_le_natDegree).trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))

/-- A finite set of coefficient-ring signs determines the difference of
the two endpoint sign-variation counts after real specialization. -/
theorem exists_finset_eq_sturmVariationDifference_of_sign_eq (p q : R[X]) :
    ∃ S : Finset R, ∀ f₁ f₂ : R →+* ℝ,
      (∀ r ∈ S, sign (f₁ r) = sign (f₂ r)) →
      sturmVariationDifference (p.map f₁) (q.map f₁) =
        sturmVariationDifference (p.map f₂) (q.map f₂) := by
  obtain ⟨S, hS⟩ := exists_finset_eq_sturmEndpointSigns_of_sign_eq p q
  exact ⟨S, fun f₁ f₂ h => by simp only [sturmVariationDifference, hS f₁ f₂ h]⟩

end Polynomial
