/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.DiagonalPZero
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.BlockModels

/-!
# Nonsingularity of diagonal Fischer–Burmeister models

Source: [facchinei2003finite], Volume II, Lemma 9.1.22 and Theorem 9.1.23.
-/

open Complementarity Matrix Numlib.Optimization Set

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Pair" => ℝ × ℝ

/-- Lemma 9.1.22. The nonsingularity characterization holds with
either choice of common sign. -/
theorem lemma_9_1_22 (M : Matrix (Fin n) (Fin n) ℝ) :
    M.HasNonnegPrincipalMinors ↔
      (∀ a b : Fin n → ℝ, (∀ i, 0 < a i) → (∀ i, 0 ≤ b i) →
        IsUnit (diagonal a + diagonal b * M)) ∧
      (∀ a b : Fin n → ℝ, (∀ i, a i < 0) → (∀ i, b i ≤ 0) →
        IsUnit (diagonal a + diagonal b * M)) := by
  rw [and_iff_left_of_imp]
  · exact hasNonnegPrincipalMinors_iff_isUnit_diagonal_add_diagonal_mul M
  · intro h a b ha hb
    have hu := h (-a) (-b) (fun i ↦ neg_pos.mpr (ha i)) (fun i ↦ neg_nonneg.mpr (hb i))
    have he : diagonal (-a) + diagonal (-b) * M = -(diagonal a + diagonal b * M) := by
      change diagonal (fun i ↦ -a i) + diagonal (fun i ↦ -b i) * M = _
      rw [← diagonal_neg a, ← diagonal_neg b, neg_mul, neg_add]
    rw [he] at hu
    exact (IsUnit.neg_iff _).mp hu

private theorem fbWeights_rowSigns {p c : Pair} (h : IsFischerBurmeisterWeights p c) :
    HasResidualRowSigns p (fischerBurmeisterLinear c) := by
  have h₁ := congrArg Prod.fst h.radius_smul
  have h₂ := congrArg Prod.snd h.radius_smul
  change fischerBurmeisterRadius p * (c.1 + 1) = p.1 at h₁
  change fischerBurmeisterRadius p * (c.2 + 1) = p.2 at h₂
  have ha (hp : p.1 = 0 ∧ 0 < p.2) : c.2 = 0 := by
    have hr : fischerBurmeisterRadius p = p.2 := by
      unfold fischerBurmeisterRadius
      rw [hp.1, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hp.2.le]
    rw [hr, mul_add, mul_one] at h₂
    exact (mul_eq_zero.mp (by linarith : p.2 * c.2 = 0)).resolve_left hp.2.ne'
  have hb (hp : 0 < p.1 ∧ p.2 = 0) : c.1 = 0 := by
    have hr : fischerBurmeisterRadius p = p.1 := by
      unfold fischerBurmeisterRadius
      rw [hp.2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hp.1.le]
    rw [hr, mul_add, mul_one] at h₁
    exact (mul_eq_zero.mp (by linarith : p.1 * c.1 = 0)).resolve_left hp.1.ne'
  have hz (he : c.1 = 0) : (0 < p.1 ∧ p.2 = 0) ∨ p = 0 := by
    by_cases hp : p = 0
    · exact Or.inr hp
    have hC := h.1
    rw [he, zero_add, one_pow] at hC
    have he₂ : c.2 + 1 = 0 := by nlinarith [sq_nonneg (c.2 + 1)]
    rw [he, zero_add, mul_one] at h₁
    rw [he₂, mul_zero] at h₂
    exact Or.inl ⟨h₁ ▸ fischerBurmeisterRadius_pos hp, h₂.symm⟩
  have hnonzero : c.1 < 0 ∨ c.2 < 0 := by
    by_contra! hn
    have he₁ : c.1 = 0 := le_antisymm h.bounds.1 hn.1
    have he₂ : c.2 = 0 := le_antisymm h.bounds.2.1 hn.2
    have hd := h.1
    norm_num [he₁, he₂] at hd
  simpa only [HasResidualRowSigns, fischerBurmeisterLinear_apply, mul_one, mul_zero,
    add_zero, zero_add] using And.intro h.bounds.1
      (And.intro h.bounds.2.1 (And.intro ha (And.intro hb (And.intro hz hnonzero))))

/-- Theorem 9.1.23. Under the indicated principal-block and Schur
assumptions every jointly selected Fischer–Burmeister model is
nonsingular. -/
theorem theorem_9_1_23 {F : E → E} {x : E} {H : E →L[ℝ] E}
    (hH : IsFischerBurmeisterLinearModel F x H)
    (hM : let α := Finset.univ.filter (fun i ↦ x i = 0 ∧ 0 < F x i)
          let β := Finset.univ.filter (fun i ↦ x i = 0 ∧ F x i = 0)
          let γ := Finset.univ.filter (fun i ↦ 0 < x i ∧ F x i = 0)
          (Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap).HasComplementarityBlockRegularity
            α β γ) :
    IsUnit H := by
  obtain ⟨c, hc, hcH⟩ := hH
  refine isUnit_residualNewtonModel_of_blockRegularity
    (T := fun p ↦ {J | HasResidualRowSigns p J}) ?_ (fun _ _ h ↦ h) hM
  exact ⟨fun i ↦ fischerBurmeisterLinear (c i), fun i ↦ fbWeights_rowSigns (hc i),
    fun i v ↦ by
      rw [fischerBurmeisterLinear_apply]
      exact hcH i v⟩

/-- The in-particular clause of Theorem 9.1.23. It is enough that the
principal submatrix on the complement of the active positive-field
indices is P. -/
theorem theorem_9_1_23_of_positivePrincipalMinors {F : E → E} {x : E} {H : E →L[ℝ] E}
    (hH : IsFischerBurmeisterLinearModel F x H)
    (hM : let M := Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap
          ∀ s : Finset (Fin n), (∀ i ∈ s, ¬ (x i = 0 ∧ 0 < F x i)) →
            0 < (M.submatrix (Subtype.val : s → Fin n) Subtype.val).det) :
    IsUnit H := by
  obtain ⟨c, hc, hcH⟩ := hH
  let M := Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap
  let a (i : Fin n) := -(c i).1
  let b (i : Fin n) := -(c i).2
  let N := Matrix.diagonal a + Matrix.diagonal b * M
  have ha (i : Fin n) : 0 ≤ a i := neg_nonneg.mpr (hc i).bounds.1
  have hb (i : Fin n) : 0 ≤ b i := neg_nonneg.mpr (hc i).bounds.2.1
  have hrow (i : Fin n) : 0 < a i ∨ 0 < b i := by
    have h := (fbWeights_rowSigns (hc i)).2.2.2.2.2
    apply h.imp <;> intro hi
    · exact neg_pos.mpr (by simpa [fischerBurmeisterLinear_apply] using hi)
    · exact neg_pos.mpr (by simpa [fischerBurmeisterLinear_apply] using hi)
  have hN : IsUnit N := by
    apply isUnit_diagonal_add_diagonal_mul_of_posPrincipalMinors_on_support M ha hb hrow
    intro s hs
    apply hM s
    intro i hi hα
    have hzero := (fbWeights_rowSigns (hc i)).2.2.1 hα
    have hzero' : (c i).2 = 0 := by simpa [fischerBurmeisterLinear_apply] using hzero
    exact (hs i hi).ne' (by simp [b, hzero'])
  have he (v : E) : M *ᵥ WithLp.ofLp v = WithLp.ofLp (fderiv ℝ F x v) :=
    congrArg WithLp.ofLp (LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply _) v)
  have hNeg : Matrix.toEuclideanLin N = (-H).toLinearMap := by
    ext v i
    change (N *ᵥ WithLp.ofLp v) i = -H v i
    rw [show N = Matrix.diagonal a + Matrix.diagonal b * M from rfl, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, he, hcH i v]
    simp [a, b, Matrix.mulVec_diagonal]
    ring
  have hAlg : Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis N =
      (-H).toLinearMap := hNeg
  have hEnd : IsUnit (-H).toLinearMap := hAlg ▸ hN.map
    (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).toRingEquiv
  exact (IsUnit.neg_iff H).mp (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr hEnd)

end FacchineiPang.Chapter09
