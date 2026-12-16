/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.Order

/-!
# Centering polynomial families and reducing residual multiplicity
-/

open Filter
open scoped BigOperators Polynomial Topology

namespace Polynomial

variable {K : Type*} [CommSemiring K]

/-- A monic polynomial given by its degree and a family of lower coefficients. -/
noncomputable def monicWithLowerCoefficients (d : ℕ) (a : ℕ → K) : K[X] :=
  X ^ d + ∑ j ∈ Finset.range d, monomial j (a j)

/-- Coefficient formula for a monic polynomial with prescribed lower coefficients. -/
theorem coeff_monicWithLowerCoefficients (d : ℕ) (a : ℕ → K) (j : ℕ) :
    (monicWithLowerCoefficients d a).coeff j =
      if j < d then a j else if j = d then 1 else 0 := by
  classical
  simp only [monicWithLowerCoefficients, coeff_add, coeff_X_pow, finsetSum_coeff,
    coeff_monomial, Finsupp.single_apply]
  by_cases hj : j < d
  · rw [ite_eq_left hj, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · simp [hj.ne]
    · intro b _ hb
      simp [Ne.symm hb]
  · have h : (∑ b ∈ Finset.range d, if j = b then a b else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      exact ite_eq_right (fun he : j = b ↦ hj (he ▸ Finset.mem_range.mp hb))
    rw [h, add_zero, ite_eq_right hj]

/-- Evaluation of a monic polynomial with prescribed lower coefficients. -/
@[simp] theorem eval_monicWithLowerCoefficients (d : ℕ) (a : ℕ → K) (x : K) :
    (monicWithLowerCoefficients d a).eval x = x ^ d + ∑ j ∈ Finset.range d, a j * x ^ j := by
  simp [monicWithLowerCoefficients, eval_finsetSum]

variable [Nontrivial K]

/-- The natural degree is the prescribed monic degree. -/
@[simp] theorem natDegree_monicWithLowerCoefficients (d : ℕ) (a : ℕ → K) :
    (monicWithLowerCoefficients d a).natDegree = d := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    simp [coeff_monicWithLowerCoefficients, hm.not_gt, hm.ne']
  · refine le_natDegree_of_ne_zero ?_
    simp [coeff_monicWithLowerCoefficients]

/-- The polynomial with prescribed lower coefficients is monic. -/
@[simp] theorem monic_monicWithLowerCoefficients (d : ℕ) (a : ℕ → K) :
    (monicWithLowerCoefficients d a).Monic := by
  simp [Monic, leadingCoeff, coeff_monicWithLowerCoefficients]

/-- A nonconstant centered monic polynomial other than the pure power of X
has strictly smaller root multiplicity at every scalar. -/
theorem rootMultiplicity_lt_natDegree_of_centered {L : Type*} [Field L] [CharZero L]
    {p : L[X]} (hp : p.Monic) (hd : 0 < p.natDegree)
    (hcenter : p.coeff (p.natDegree - 1) = 0) (hnot : p ≠ X ^ p.natDegree) (z : L) :
    p.rootMultiplicity z < p.natDegree := by
  by_contra! h
  let d := p.natDegree
  have hd₀ : 0 < d := hd
  have hdiv : (X - C z) ^ d ∣ p := (le_rootMultiplicity_iff hp.ne_zero).mp h
  have hdeg : ((X - C z) ^ d).natDegree = d := by simp [natDegree_pow]
  have he := eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C z).pow d) hp hdiv
    (hdeg.symm.le)
  have hz : z = 0 := by
    have hchoose : d.choose (d - 1) = d := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd₀)
      rw [hn]
      exact Nat.choose_succ_self_right n
    have hn : d - (d - 1) = 1 := by omega
    change p.coeff (d - 1) = 0 at hcenter
    rw [he, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, hchoose, hn, pow_one] at hcenter
    have hcast : (d : L) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    exact neg_eq_zero.mp ((mul_eq_zero.mp hcenter).resolve_right hcast)
  apply hnot
  simpa [hz] using he

private theorem analyticAt_polynomial_eval_add (p : ℝ[X]) (a : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ p.eval (a + t)) 0 := by
  simp_rw [eval_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun n _ ↦
    analyticAt_const.mul ((analyticAt_const.add analyticAt_id).pow n)

/-- The order of a real polynomial on a line through one of its points equals its
polynomial multiplicity at that point. This also applies at a nonroot, with order zero. -/
theorem analyticOrderAt_eval_add_eq_rootMultiplicity {p : ℝ[X]} (hp : p ≠ 0) (a : ℝ) :
    analyticOrderAt (fun t : ℝ ↦ p.eval (a + t)) 0 = p.rootMultiplicity a := by
  obtain ⟨q, he, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  have hqa : q.eval a ≠ 0 := fun hz ↦ hq (dvd_iff_isRoot.mpr hz)
  apply (analyticAt_polynomial_eval_add p a).analyticOrderAt_eq_natCast.mpr
  refine ⟨fun t ↦ q.eval (a + t), analyticAt_polynomial_eval_add q a,
    by simpa using hqa, ?_⟩
  exact Eventually.of_forall fun t ↦ by
    conv_lhs => rw [he]
    simp [smul_eq_mul]

private def translateLowerCoefficients (d : ℕ) (a : ℕ → ℝ → ℝ) (c : ℝ → ℝ)
    (j : ℕ) (x : ℝ) : ℝ :=
  c x ^ (d - j) * (d.choose j : ℝ) +
    ∑ i ∈ Finset.range d, a i x * (c x ^ (i - j) * (i.choose j : ℝ))

private theorem coeff_comp_monicWithLowerCoefficients (d : ℕ) (a : ℕ → ℝ → ℝ) (c : ℝ → ℝ)
    (j : ℕ) (x : ℝ) :
    ((monicWithLowerCoefficients d (a · x)).comp (X + C (c x))).coeff j =
      translateLowerCoefficients d a c j x := by
  simp only [monicWithLowerCoefficients, add_comp, pow_comp, X_comp, sum_comp,
    ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, coeff_add, finsetSum_coeff, coeff_C_mul,
    coeff_X_add_C_pow, translateLowerCoefficients]

/-- Translate a distinguished analytic polynomial in its vertical variable by an
analytic function to remove the next-to-leading coefficient. -/
theorem exists_centered_analytic_monic_family (d : ℕ) (hd : 0 < d) (a : ℕ → ℝ → ℝ)
    (ha : ∀ j, AnalyticAt ℝ (a j) 0) (ha₀ : ∀ j < d, a j 0 = 0) :
    ∃ (c : ℝ → ℝ) (b : ℕ → ℝ → ℝ), AnalyticAt ℝ c 0 ∧ c 0 = 0 ∧
      (∀ j, AnalyticAt ℝ (b j) 0) ∧ (∀ j < d, b j 0 = 0) ∧ b (d - 1) = 0 ∧
      ∀ x y, (monicWithLowerCoefficients d (a · x)).eval (y + c x) =
        (monicWithLowerCoefficients d (b · x)).eval y := by
  let c (x : ℝ) := -a (d - 1) x / d
  let b := translateLowerCoefficients d a c
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hpred : d - 1 < d := by omega
  have hca : AnalyticAt ℝ c 0 := ((ha (d - 1)).fun_neg).div analyticAt_const hd'
  have hc₀ : c 0 = 0 := by simp [c, ha₀ (d - 1) hpred]
  have hba (j : ℕ) : AnalyticAt ℝ (b j) 0 := by
    refine ((hca.pow (d - j)).mul analyticAt_const).add
      (Finset.analyticAt_fun_sum _ (fun i _ ↦ ?_))
    exact (ha i).mul ((hca.pow (i - j)).mul analyticAt_const)
  have hb₀ (j : ℕ) (hj : j < d) : b j 0 = 0 := by
    have hexp : d - j ≠ 0 := by omega
    have hsum := Finset.sum_eq_zero
      (fun i hi ↦ by rw [ha₀ i (Finset.mem_range.mp hi), zero_mul] :
        ∀ i ∈ Finset.range d, a i 0 * (c 0 ^ (i - j) * (i.choose j : ℝ)) = 0)
    change c 0 ^ (d - j) * ↑(d.choose j) + _ = 0
    rw [hsum, add_zero, hc₀, zero_pow hexp, zero_mul]
  have hbpred : b (d - 1) = 0 := by
    funext x
    have hcD : d - (d - 1) = 1 := by omega
    have hchoose : d.choose (d - 1) = d := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [hn]
      exact Nat.choose_succ_self_right n
    simp only [b, translateLowerCoefficients, hcD, hchoose, pow_one]
    rw [Finset.sum_eq_single_of_mem (d - 1) (Finset.mem_range.mpr hpred)]
    · simp [c]
      field_simp
      ring
    · intro i hi hineq
      have hlt : i < d - 1 := by
        have := Finset.mem_range.mp hi
        omega
      simp [Nat.choose_eq_zero_of_lt hlt]
  refine ⟨c, b, hca, hc₀, hba, hb₀, hbpred, ?_⟩
  intro x y
  let P := monicWithLowerCoefficients d (a · x)
  let T := P.comp (X + C (c x))
  let Q := monicWithLowerCoefficients d (b · x)
  have hP : P.Monic := monic_monicWithLowerCoefficients _ _
  have hT : T.Monic := hP.comp (monic_X_add_C _) (by simp)
  have hTd : T.natDegree = d := by
    simp [T, P, natDegree_comp]
  have hEq : T = Q := by
    ext j
    by_cases hj : j < d
    · rw [show Q.coeff j = b j x by simp [Q, coeff_monicWithLowerCoefficients, hj]]
      exact coeff_comp_monicWithLowerCoefficients d a c j x
    · have hQd : Q.natDegree = d := natDegree_monicWithLowerCoefficients _ _
      by_cases h : j = d
      · subst j
        have hQ : Q.Monic := monic_monicWithLowerCoefficients _ _
        rw [← hTd, hT.coeff_natDegree, hTd, ← hQd, hQ.coeff_natDegree]
      · have hgt : d < j := by omega
        rw [coeff_eq_zero_of_natDegree_lt (hTd.symm ▸ hgt),
          coeff_eq_zero_of_natDegree_lt (hQd.symm ▸ hgt)]
  change P.eval (y + c x) = Q.eval y
  simpa [T, eval_comp] using congrArg (eval y) hEq

end Polynomial
