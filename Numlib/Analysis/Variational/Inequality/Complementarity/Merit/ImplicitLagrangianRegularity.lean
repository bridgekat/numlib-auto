/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.ImplicitLagrangian
import Numlib.LinearAlgebra.Matrix.Semicopositive

/-!
# Stationarity and sign tests for the implicit Lagrangian
-/

open Matrix Set

namespace Complementarity.ImplicitLagrangian

variable {ι : Type*} [Fintype ι]
  {a b : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}

local notation "E" => EuclideanSpace ℝ ι

/-- The sign-support regularity test from the nonzero dual-partial coordinates. -/
def IsRegular (D : E →L[ℝ] E) (v : E) : Prop :=
  ∀ z : E, z ≠ 0 →
    (∀ i, v i = 0 → z i = 0) →
    (∀ i, 0 < v i → 0 < z i) →
    (∀ i, v i < 0 → z i < 0) →
    ∃ y : E, y ≠ 0 ∧
      (∀ i, v i = 0 → y i = 0) ∧
      (∀ i, 0 < v i → 0 ≤ y i) ∧
      (∀ i, v i < 0 → y i ≤ 0) ∧
      0 < inner ℝ z (D y)

private theorem primal_nonpos_of_dual_neg (ha : 0 < a) (hab : a < b) {u v : ℝ}
    (h : partialDual a b u v < 0) : partialPrimal a b u v ≤ 0 := by
  by_contra! hp
  have hn := mul_neg_of_pos_of_neg hp h
  exact (not_le_of_gt hn) (partialPrimal_mul_partialDual_nonneg ha hab)

private theorem primal_nonneg_of_dual_pos (ha : 0 < a) (hab : a < b) {u v : ℝ}
    (h : 0 < partialDual a b u v) : 0 ≤ partialPrimal a b u v :=
  nonneg_of_mul_nonneg_left (partialPrimal_mul_partialDual_nonneg ha hab) h

/-- On the stationary set, signed-support regularity is equivalent to solving the NCP. -/
theorem isSolution_iff_isRegular (ha : 0 < a) (hab : a < b)
    (hF : DifferentiableAt ℝ F x) (hx : gradient (merit a b F) x = 0) :
    IsNonlinearSolution F x ↔ IsRegular (fderiv ℝ F x) (dualGradient a b F x) := by
  rw [isSolution_iff_dualGradient_eq_zero ha hab hF hx]
  let v := dualGradient a b F x
  change v = 0 ↔ IsRegular (fderiv ℝ F x) v
  constructor
  · intro hv z hz hzero _ _
    exfalso
    apply hz
    ext i
    exact hzero i (by rw [hv, PiLp.zero_apply])
  · intro h
    by_contra hv
    obtain ⟨y, -, hz, hp, hn, hpos⟩ := h v hv (fun _ h => h) (fun _ h => h) (fun _ h => h)
    have hnonneg : 0 ≤ inner ℝ (primalGradient a b F x) y := by
      rw [PiLp.inner_apply]
      apply Finset.sum_nonneg
      intro i _
      simp only [Real.inner_apply, primalGradient_apply]
      rcases lt_trichotomy (v i) 0 with hi | hi | hi
      · exact mul_nonneg_of_nonpos_of_nonpos (primal_nonpos_of_dual_neg ha hab hi) (hn i hi)
      · rw [hz i hi, mul_zero]
      · exact mul_nonneg (primal_nonneg_of_dual_pos ha hab hi) (hp i hi)
    have he := stationarity_pairing_eq_zero ha hab hF hx y
    change 0 < inner ℝ (dualGradient a b F x) (fderiv ℝ F x y) at hpos
    linarith only [hpos, hnonneg, he]

private noncomputable def sign (v : E) (i : ι) : ℝ := if 0 < v i then 1 else -1

/-- The signed principal Jacobian on the nonzero coordinates of the dual derivative.
Each selected row and column is multiplied by the sign of its dual derivative. -/
noncomputable def signedPrincipalJacobian (D : E →L[ℝ] E) (v : E) :
    Matrix {i : ι // v i ≠ 0} {i : ι // v i ≠ 0} ℝ := by
  classical
  exact fun i j => sign v i * D (PiLp.single 2 j.1 1) i * sign v j

/-- The signed principal Jacobian satisfies the S-matrix condition. -/
noncomputable def SignedPrincipalIsS (D : E →L[ℝ] E) (v : E) : Prop := by
  classical
  exact (signedPrincipalJacobian D v).IsS

/-- A positive witness for the signed principal Jacobian gives a regularity witness
for every nonzero vector with the same signs as the dual derivative. -/
theorem isRegular_of_signedPrincipalIsS {D : E →L[ℝ] E} {v : E}
    (h : SignedPrincipalIsS D v) : IsRegular D v := by
  classical
  obtain ⟨q, hq, hSq⟩ := h
  let y : E := WithLp.toLp 2 (fun i => if hi : v i ≠ 0 then sign v i * q ⟨i, hi⟩ else 0)
  have hy_exp :
      y = ∑ j : {i : ι // v i ≠ 0}, (sign v j * q j) • PiLp.single 2 j.1 1 := by
    ext i
    change y i = (PiLp.projₗ 2 (fun _ : ι => ℝ) i : E →ₗ[ℝ] ℝ)
      (∑ j : {i : ι // v i ≠ 0}, (sign v j * q j) • PiLp.single 2 j.1 1)
    rw [map_sum]
    by_cases hi : v i = 0
    · rw [show y i = 0 by simp [y, hi]]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have hn : i ≠ j.1 := fun he => j.2 (he ▸ hi)
      change (sign v j * q j) * (PiLp.single 2 j.1 1 : E) i = 0
      rw [PiLp.single_eq_of_ne 2 hn, mul_zero]
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · change y i = (sign v i * q ⟨i, hi⟩) * (PiLp.single 2 i 1 : E) i
        rw [PiLp.single_eq_same, mul_one]
        simp [y, hi]
      · intro j _ hj
        have hne : i ≠ j.1 := fun he => hj (Subtype.ext he.symm)
        change (sign v j * q j) * (PiLp.single 2 j.1 1 : E) i = 0
        rw [PiLp.single_eq_of_ne 2 hne, mul_zero]
      · simp
  have hdpos (i : ι) (hi : v i ≠ 0) : 0 < sign v i * D y i := by
    have h := hSq ⟨i, hi⟩
    rw [Matrix.mulVec, dotProduct] at h
    rw [hy_exp, map_sum]
    change 0 < sign v i * ((PiLp.projₗ 2 (fun _ : ι => ℝ) i : E →ₗ[ℝ] ℝ)
      (∑ j : {i : ι // v i ≠ 0}, D ((sign v j * q j) • PiLp.single 2 j.1 1)))
    rw [map_sum, Finset.mul_sum]
    have he : ∑ j : {i : ι // v i ≠ 0}, sign v i *
          (PiLp.projₗ 2 (fun _ : ι => ℝ) i : E →ₗ[ℝ] ℝ)
            (D ((sign v j * q j) • PiLp.single 2 j.1 1)) =
        ∑ j, signedPrincipalJacobian D v ⟨i, hi⟩ j * q j := by
      apply Finset.sum_congr rfl
      intro j _
      change sign v i * D ((sign v j * q j) • PiLp.single 2 j.1 1) i =
        sign v i * D (PiLp.single 2 j.1 1) i * sign v j * q j
      rw [map_smul, PiLp.smul_apply, smul_eq_mul]
      ring
    rwa [he]
  intro z hz hzC hzP hzN
  have hyC (i : ι) (hi : v i = 0) : y i = 0 := by simp [y, hi]
  have hyP (i : ι) (hi : 0 < v i) : 0 < y i := by
    simpa [y, sign, hi, hi.ne'] using hq ⟨i, hi.ne'⟩
  have hyN (i : ι) (hi : v i < 0) : y i < 0 := by
    simpa [y, sign, hi.ne, not_lt_of_ge hi.le] using hq ⟨i, hi.ne⟩
  have hzact : ∃ i, v i ≠ 0 := by
    by_contra! hv
    exact hz (by ext i; exact hzC i (hv i))
  obtain ⟨j, hj⟩ := hzact
  have hyne : y ≠ 0 := by
    intro he
    have hjy : y j = 0 := congrArg (fun w : E => w j) he
    rcases lt_or_gt_of_ne hj with h | h
    · exact (hyN j h).ne hjy
    · exact (hyP j h).ne' hjy
  refine ⟨y, hyne, hyC, fun i h => (hyP i h).le, fun i h => (hyN i h).le, ?_⟩
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  have hpos (i : ι) (hi : v i ≠ 0) : 0 < z i * (D y) i := by
    have hDy := hdpos i hi
    rcases lt_or_gt_of_ne hi with h | h
    · simp only [sign, not_lt_of_ge h.le, ite_false, neg_one_mul, neg_pos] at hDy
      exact mul_pos_of_neg_of_neg (hzN i h) hDy
    · simp only [sign, h, ite_true, one_mul] at hDy
      exact mul_pos (hzP i h) hDy
  exact (hpos j hj).trans_le <| Finset.single_le_sum (f := fun i => z i * (D y) i) (fun i _ => by
    by_cases h : v i = 0
    · rw [hzC i h, zero_mul]
    · exact (hpos i h).le) (Finset.mem_univ j)

/-- System (10.3.18) written in the original coordinates. The variables in the negative
block of the source's signed system are negated to obtain the vector `y`. -/
def HasSignedBlockWitness (a b : ℝ) (F : E → E) (x : E) : Prop :=
  let D := fderiv ℝ F x
  ∃ y : E,
    (∀ i, max (a * x i) (b * x i) ≤ F x i → y i = 0) ∧
    (∀ i, F x i < max (a * x i) (b * x i) ∧ F x i < 0 → 0 ≤ y i ∧ 0 < D y i) ∧
    (∀ i, 0 < F x i ∧ F x i < b * x i → y i ≤ 0 ∧ D y i < 0) ∧
    (∀ i, F x i = 0 ∧ 0 < x i → D y i = 0)

private theorem primal_eq_zero_of_dual_eq_zero_and_lt_max (ha : 0 < a) (hab : a < b)
    {u v : ℝ} (h : partialDual a b u v = 0) (hv : v < max (a * u) (b * u)) :
    partialPrimal a b u v = 0 := by
  have hb := ha.trans hab
  rcases lt_trichotomy v 0 with hneg | rfl | hpos
  · exact (((partialDual_neg_iff ha hab).mpr ⟨hneg, hv⟩).ne h).elim
  · have hu : 0 < u := by
      by_contra! hnu
      exact (not_lt_of_ge (max_le (mul_nonpos_of_nonneg_of_nonpos ha.le hnu)
        (mul_nonpos_of_nonneg_of_nonpos hb.le hnu))) hv
    have hz := (isComplementarityFunction_scalar ha hab u 0).mpr ⟨hu.le, le_rfl, mul_zero _⟩
    exact ((scalar_eq_zero_iff_partials_eq_zero ha hab).mp hz).1
  · have hvb : v < b * u := by
      by_contra! hn
      have h' : v < a * u := by
        by_contra! ha'
        exact (not_lt_of_ge (max_le ha' hn)) hv
      have hu : 0 < u := by
        by_contra! hnu
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le hnu)) (hpos.trans h')
      exact (not_lt_of_ge hn) (h'.trans (mul_lt_mul_of_pos_right hab hu))
    exact (((partialDual_pos_iff ha hab).mpr ⟨hpos, hvb⟩).ne' h).elim

/-- At a stationary point, the signed block system is consistent exactly for NCP solutions. -/
theorem isSolution_iff_hasSignedBlockWitness (ha : 0 < a) (hab : a < b)
    (hF : DifferentiableAt ℝ F x) (hx : gradient (merit a b F) x = 0) :
    IsNonlinearSolution F x ↔ HasSignedBlockWitness a b F x := by
  rw [isSolution_iff_dualGradient_eq_zero ha hab hF hx]
  let D := fderiv ℝ F x
  let v := dualGradient a b F x
  have hpos (i : ι) : 0 < v i ↔ 0 < F x i ∧ F x i < b * x i := partialDual_pos_iff ha hab
  have hneg (i : ι) : v i < 0 ↔ F x i < 0 ∧ F x i < max (a * x i) (b * x i) :=
    partialDual_neg_iff ha hab
  change v = 0 ↔ HasSignedBlockWitness a b F x
  constructor
  · intro hv
    refine ⟨0, fun _ _ => rfl, ?_, ?_, fun _ _ => by rw [map_zero, PiLp.zero_apply]⟩
    · intro i hi
      have hn := (hneg i).mpr hi.symm
      rw [hv, PiLp.zero_apply] at hn
      exact (lt_irrefl 0 hn).elim
    · intro i hi
      have hp := (hpos i).mpr hi
      rw [hv, PiLp.zero_apply] at hp
      exact (lt_irrefl 0 hp).elim
  · rintro ⟨y, hyC, hyP, hyN, _⟩
    by_contra hv
    have hex : ∃ i, v i ≠ 0 := by by_contra! hh; exact hv (by ext i; exact hh i)
    obtain ⟨j, hj⟩ := hex
    have hstrict (i : ι) (hi : v i ≠ 0) : v i * D y i < 0 := by
      rcases lt_or_gt_of_ne hi with hn | hp
      · exact mul_neg_of_neg_of_pos hn (hyP i ((hneg i).mp hn).symm).2
      · exact mul_neg_of_pos_of_neg hp (hyN i ((hpos i).mp hp)).2
    have hvy : inner ℝ v (D y) < 0 := by
      rw [PiLp.inner_apply]
      simp only [Real.inner_apply]
      exact Finset.sum_neg' (fun i _ => by
        by_cases hi : v i = 0
        · rw [hi, zero_mul]
        · exact (hstrict i hi).le) ⟨j, Finset.mem_univ j, hstrict j hj⟩
    have huy : inner ℝ (primalGradient a b F x) y ≤ 0 := by
      rw [PiLp.inner_apply]
      simp only [Real.inner_apply, primalGradient_apply]
      apply Finset.sum_nonpos
      intro i _
      rcases lt_trichotomy (v i) 0 with hn | hz | hp
      · exact mul_nonpos_of_nonpos_of_nonneg
          (primal_nonpos_of_dual_neg ha hab hn) (hyP i ((hneg i).mp hn).symm).1
      · by_cases hi : max (a * x i) (b * x i) ≤ F x i
        · rw [hyC i hi, mul_zero]
        · rw [primal_eq_zero_of_dual_eq_zero_and_lt_max ha hab hz (lt_of_not_ge hi), zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos
          (primal_nonneg_of_dual_pos ha hab hp) (hyN i ((hpos i).mp hp)).1
    have he := stationarity_pairing_eq_zero ha hab hF hx y
    change inner ℝ (primalGradient a b F x) y + inner ℝ v (D y) = 0 at he
    linarith only [hvy, huy, he]

end Complementarity.ImplicitLagrangian
