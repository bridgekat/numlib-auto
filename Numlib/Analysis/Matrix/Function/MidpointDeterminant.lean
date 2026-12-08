import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Numlib.Analysis.Matrix.Function.LogDet

/-!
# Determinant of a midpoint with the identity

If a real positive semidefinite matrix has determinant one, its midpoint with
the identity has determinant at least one, with equality only at the identity.
-/

open scoped Matrix

namespace Matrix

variable {m : Type*} [Fintype m]

/-- A real positive semidefinite matrix of determinant one has midpoint determinant
at least one. Equality forces every eigenvalue to equal one. -/
theorem det_half_smul_one_add_ge_one [DecidableEq m] {P : Matrix m m ℝ}
    (hP : P.PosSemidef) (hdet : P.det = 1) :
    1 ≤ (((1 / 2 : ℝ) • (1 + P)).det) ∧
      (((1 / 2 : ℝ) • (1 + P)).det ≤ 1 → P = 1) := by
  let vals := hP.1.eigenvalues
  have hprod : ∏ i, vals i = 1 := hP.1.det_eq_prod_eigenvalues.symm.trans hdet
  have hpos (i : m) : 0 < vals i := by
    refine lt_of_le_of_ne (hP.eigenvalues_nonneg i) (Ne.symm fun hz ↦ ?_)
    exact zero_ne_one ((Finset.prod_eq_zero (Finset.mem_univ i) hz).symm.trans hprod)
  have hroot : ∏ i, Real.sqrt (vals i) = 1 := by
    rw [← Real.sqrt_prod _ (fun i _ ↦ (hpos i).le), hprod, Real.sqrt_one]
  have hD : (((1 / 2 : ℝ) • (1 + P)).det) = ∏ i, ((1 + vals i) / 2) := by
    rw [Matrix.det_smul, hP.1.det_one_add_eq_prod_one_add_eigenvalues]
    rw [show (Fintype.card m) = Finset.univ.card from Finset.card_univ.symm,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ ↦ by ring)
  have havg (i : m) : 0 ≤ (1 + vals i) / 2 :=
    div_nonneg (add_nonneg zero_le_one (hpos i).le) (by norm_num)
  have hrule (i : m) : Real.sqrt (vals i) ≤ (1 + vals i) / 2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (havg i)).mp
    rw [Real.sq_sqrt (hpos i).le]
    nlinarith [sq_nonneg (vals i - 1)]
  refine ⟨?_, fun hle ↦ ?_⟩
  · calc
      (1 : ℝ) = ∏ i, Real.sqrt (vals i) := hroot.symm
      _ ≤ ∏ i, (1 + vals i) / 2 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) (fun i _ ↦ hrule i)
      _ = _ := hD.symm
  have hv (i : m) : vals i = 1 := by
    by_contra hi
    have hlt : Real.sqrt (vals i) < (1 + vals i) / 2 := by
      apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (havg i)).mp
      rw [Real.sq_sqrt (hpos i).le]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hi)]
    have hprod_lt := Finset.prod_lt_prod₀
      (fun j _ ↦ Real.sqrt_pos.mpr (hpos j)) (fun j _ ↦ hrule j)
      ⟨i, Finset.mem_univ i, hlt⟩
    rw [hroot, ← hD] at hprod_lt
    exact (not_lt_of_ge hle) hprod_lt
  have he : (RCLike.ofReal : ℝ → ℝ) ∘ hP.1.eigenvalues = fun _ ↦ 1 := by
    ext j
    simpa only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] using hv j
  rw [hP.1.spectral_theorem, he, Matrix.diagonal_one, map_one]

end Matrix
