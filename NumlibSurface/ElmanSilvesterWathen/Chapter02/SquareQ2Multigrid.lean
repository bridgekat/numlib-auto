/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Eigen.SymmetricPencil
import NumlibSurface.ElmanSilvesterWathen.Chapter02.RectangularQ2Stiffness
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareGeometricApproximation

/-! # Refined bilinear V-cycle preconditioning of biquadratic Poisson systems -/

open Matrix
open scoped Matrix

namespace ElmanSilvesterWathen.Chapter02

open Multigrid

noncomputable section

local notation "L" => Matrix.toEuclideanLin

/-- A symmetric positive-definite response with energy error at most $q$
gives spectral equivalence to its inverse with factors $1-q$ and $1+q$. -/
theorem poissonContractiveResponse_preconditioner_bounds {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] {A P : Matrix I I ℝ}
    (hA : A.PosDef) (hP : P.PosDef) {q : ℝ}
    (hq : ∀ y : EuclideanSpace ℝ I,
      energyNorm (L A) (residualError (L A) (L P⁻¹) y) ≤ q * energyNorm (L A) y)
    (x : I → ℝ) :
    (1 - q) * (x ⬝ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ x) ∧
      x ⬝ᵥ (A *ᵥ x) ≤ (1 + q) * (x ⬝ᵥ (P *ᵥ x)) := by
  have heigen (i : Fin (Fintype.card I)) :
      1 - q ≤ pencilEigenvalues hA.isHermitian hP i ∧
        pencilEigenvalues hA.isHermitian hP i ≤ 1 + q := by
    let μ := pencilEigenvalues hA.isHermitian hP i
    have hm : μ ∈ pencilSpectrum A P := by
      rw [pencilSpectrum_eq_range_pencilEigenvalues hA.isHermitian hP]
      exact ⟨i, rfl⟩
    obtain ⟨z, hz, hAz⟩ := (mem_pencilSpectrum_iff_exists A P μ).mp hm
    let u : EuclideanSpace ℝ I := WithLp.toLp 2 z
    have hu : u ≠ 0 := fun e => hz (congrArg WithLp.ofLp e)
    have hBu : L P⁻¹ (L A u) = μ • u := by
      apply WithLp.ofLp_injective
      change P⁻¹ *ᵥ (A *ᵥ z) = μ • z
      rw [hAz, mulVec_smul, mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit), one_mulVec]
    have hE : residualError (L A) (L P⁻¹) u = (1 - μ) • u := by
      change u - L P⁻¹ (L A u) = _
      rw [hBu, sub_smul, one_smul]
    have hn := hq u
    have hAc := hA.isSymmetricCoercive_toEuclideanLin
    rw [hE, ← WithEnergy.norm_equiv (L A) hAc ((1 - μ) • u),
      map_smul, norm_smul, WithEnergy.norm_equiv, Real.norm_eq_abs] at hn
    have h := (abs_le.mp (le_of_mul_le_mul_right hn (hAc.energyNorm_pos hu)))
    constructor <;> dsimp only [μ] at * <;> linarith [h.1, h.2]
  by_cases hx : x = 0
  · subst x
    simp
  have hp : 0 < x ⬝ᵥ (P *ᵥ x) := by simpa only [star_trivial] using hP.dotProduct_mulVec_pos hx
  let i₀ : Fin (Fintype.card I) := ⟨0, Fintype.card_pos⟩
  let i₁ : Fin (Fintype.card I) :=
    ⟨Fintype.card I - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  obtain ⟨U, hu, hU⟩ := (isLeast_pencilEigenvalues hA.isHermitian hP i₀).1
  obtain ⟨D, hd, hD⟩ := (isGreatest_pencilEigenvalues hA.isHermitian hP i₁).1
  have hUt : U = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card ℝ, hu]
    rfl
  have hDt : D = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card ℝ, hd]
    change Fintype.card I - 1 + 1 = Fintype.card I
    omega
  have hu' := hU x (by simp [hUt]) hx
  have hd' := hD x (by simp [hDt]) hx
  simp only [RCLike.re_to_real, star_trivial] at hu' hd'
  exact ⟨(le_div_iff₀ hp).1 ((heigen i₁).1.trans hd'),
    (div_le_iff₀ hp).1 (hu'.trans (heigen i₀).2)⟩

/-- The inverse of the one-cycle response is SPD and spectrally equivalent
to the physical square stiffness. The factors depend only on the sweep count. -/
theorem poissonSquareQ1VCycle_preconditioner_bounds :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m k, 0 < k → ∀ l,
      let A := poissonSquareLevelMatrix m l
      let B := Matrix.toEuclideanLin.symm (poissonSquareQ1VCycle m k l)
      let q := K / (K + (k : ℝ))
      B.PosDef ∧ q < 1 ∧ ∀ x : poissonSquareLevel m l → ℝ,
        (1 - q) * (x ⬝ᵥ (B⁻¹ *ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ x) ∧
          x ⬝ᵥ (A *ᵥ x) ≤ (1 + q) * (x ⬝ᵥ (B⁻¹ *ᵥ x)) := by
  obtain ⟨K, hK, hrate⟩ := theorem_2_15_physicalSquareQ1
  refine ⟨K, hK, fun m k hk l => ?_⟩
  dsimp only
  let A := poissonSquareLevelMatrix m
  let D (j : ℕ) := L (A j)⁻¹
  let S (j : ℕ) := L ((3 : ℝ)⁻¹ •
    (1 : Matrix (poissonSquareLevel m j) (poissonSquareLevel m j) ℝ))
  let P := poissonSquareLevelProlong m
  let tr (j : ℕ) := poissonEuclideanTransfer (P j)
  let q := K / (K + (k : ℝ))
  let B := Matrix.toEuclideanLin.symm (poissonSquareQ1VCycle m k l)
  have hB : L B = poissonSquareQ1VCycle m k l := Matrix.toEuclideanLin.apply_symm_apply _
  have hA (j : ℕ) : (A j).PosDef := by
    change (poissonSquareLevelMatrix m j).PosDef
    rw [poissonSquareLevelMatrix, poissonSquareQ1AssembledStiffness_eq]
    exact poissonSquareQ1Stencil_posDef _
  have hq : 0 ≤ q := div_nonneg hK (add_nonneg hK (Nat.cast_nonneg _))
  have hq' : q < 1 := (hrate m k hk l 0 0 0 (map_zero _)).2
  have he (y : EuclideanSpace ℝ (poissonSquareLevel m l)) :
      energyNorm (L (A l)) (residualError (L (A l)) (poissonSquareQ1VCycle m k l) y) ≤
        q * energyNorm (L (A l)) y := by
    have ht := (hrate m k hk l y 0 (L (A l) y) rfl).1
    change energyNorm (L (A l)) (y -
        residualCorrection (L (A l)) (poissonSquareQ1VCycle m k l) (L (A l) y) 0) ≤
      q * energyNorm (L (A l)) (y - 0) at ht
    rw [residualCorrection_error _ _ rfl, sub_zero] at ht
    exact ht
  have hR (j : ℕ) (x : EuclideanSpace ℝ (poissonSquareLevel m j))
      (y : EuclideanSpace ℝ (poissonSquareLevel m (j + 1))) :
      inner ℝ ((tr j).prolong x) y = inner ℝ x ((tr j).restrict y) := by
    change inner ℝ (L (P j) x) y = inner ℝ x (L (P j)ᵀ y)
    rw [Matrix.toEuclideanLin_transpose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hgal (j : ℕ) (x : EuclideanSpace ℝ (poissonSquareLevel m j)) :
      (tr j).restrict (L (A (j + 1)) ((tr j).prolong x)) = L (A j) x := by
    change L (P j)ᵀ (L (A (j + 1)) (L (P j) x)) = _
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
    exact congrArg (fun M => L M x) (poissonSquareLevel_galerkin m j).symm
  have hPair (j : ℕ) (x y : EuclideanSpace ℝ (poissonSquareLevel m j)) :
      inner ℝ (S j x) y = inner ℝ x (S j y) := by
    simp [S, inner_smul_left, inner_smul_right]
  have hpos := poissonMultigridRepeatedResponse_posDef (fun j => L (A j)) S S D tr k l
    (fun j => (hA j).isSymmetricCoercive_toEuclideanLin) hR hgal
    (fun j r => toEuclideanLin_mul_nonsing_inv_apply (hA j).isUnit r) hPair
    false 1 zero_lt_one hq hq' (by
      intro y
      exact he y)
  have hp : B.PosDef := by
    rw [Matrix.posDef_iff_isSymmetricCoercive, hB]
    simpa only [Bool.false_eq_true, ite_false, repeatResponse, combineResponses, mul_zero,
      sub_zero, mul_one, zero_add, poissonSquareQ1VCycle, A, P, S, D, tr] using hpos
  have hsize : 0 < poissonSquareLevelSize m l := by
    cases l <;> simp [poissonSquareLevelSize]
  let : Nonempty (poissonSquareLevel m l) := ⟨(⟨0, hsize⟩, ⟨0, hsize⟩)⟩
  refine ⟨hp, hq', fun x => ?_⟩
  apply poissonContractiveResponse_preconditioner_bounds (hA l) hp.inv _ x
  intro y
  rw [Matrix.nonsing_inv_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit), hB]
  exact he y

/-- **Remark 2.17** of [elman2014finite] on the uniform square hierarchy.
The refined bilinear V-cycle gives a uniformly positive pencil for the
biquadratic stiffness. As an undamped residual response it has an
expanding eigenmode when the sweep count exceeds the displayed threshold. -/
theorem remark_2_17 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m k, 0 < k → ∀ l,
      let I := Fin (2 * poissonSquareLevelSize m l + 1) × Fin (2 * poissonSquareLevelSize m l + 1)
      let A₂ : Matrix I I ℝ := poissonSquareQ2AssembledStiffness (poissonSquareLevelSize m l)
      let B : Matrix I I ℝ := Matrix.toEuclideanLin.symm (poissonSquareQ1VCycle m k (l + 1))
      let q := K / (K + (k : ℝ))
      (B⁻¹).PosDef ∧ 0 < (1 - q) / 3 ∧
        spectrum ℂ (Matrix.complexify (B * A₂)) ⊆
          Complex.ofReal '' Set.Icc ((1 - q) / 3) (4 * (1 + q)) ∧
        (15 * K < (k : ℝ) → ∃ a : ℝ, a < -1 ∧
          ∃ v : I → ℝ, v ≠ 0 ∧
            (1 - B * A₂) *ᵥ v = a • v) := by
  obtain ⟨K, hK, hVCycle⟩ := poissonSquareQ1VCycle_preconditioner_bounds
  refine ⟨K, hK, fun m k hk l => ?_⟩
  dsimp only
  let n := poissonSquareLevelSize m l
  let I := Fin (2 * n + 1) × Fin (2 * n + 1)
  let A₁ : Matrix I I ℝ := poissonSquareQ1AssembledStiffness (2 * n + 1)
  let A₂ : Matrix I I ℝ := poissonSquareQ2AssembledStiffness n
  let B : Matrix I I ℝ := Matrix.toEuclideanLin.symm (poissonSquareQ1VCycle m k (l + 1))
  let P := B⁻¹
  let q := K / (K + (k : ℝ))
  obtain ⟨hB, hq, hVC⟩ := hVCycle m k hk (l + 1)
  have hBP : B.PosDef := hB
  have hP : P.PosDef := hBP.inv
  have hA₂ : A₂.PosDef := poissonSquareQ2AssembledStiffness_posDef n
  have hBA : P⁻¹ = B := Matrix.nonsing_inv_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hBP.isUnit)
  have hVC' (x : I → ℝ) :
      (1 - q) * (x ⬝ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ (A₁ *ᵥ x) ∧
        x ⬝ᵥ (A₁ *ᵥ x) ≤ (1 + q) * (x ⬝ᵥ (P *ᵥ x)) := hVC x
  have hlocal (x : I → ℝ) :
      (1 / 3 : ℝ) * (x ⬝ᵥ (A₁ *ᵥ x)) ≤ x ⬝ᵥ (A₂ *ᵥ x) ∧
        x ⬝ᵥ (A₂ *ᵥ x) ≤ 4 * (x ⬝ᵥ (A₁ *ᵥ x)) := by
    obtain ⟨hl, hu⟩ := poissonSquareQ2_refinedQ1_bounds n
    have h₁ := hl.dotProduct_mulVec_nonneg x
    have h₂ := hu.dotProduct_mulVec_nonneg x
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul] at h₁ h₂
    exact ⟨sub_nonneg.mp h₁, sub_nonneg.mp h₂⟩
  refine ⟨hP, div_pos (sub_pos.mpr hq) (by norm_num), ?_, ?_⟩
  · have hL (x : I → ℝ) :
        (1 - q) / 3 * (P *ᵥ x ⬝ᵥ x) ≤ A₂ *ᵥ x ⬝ᵥ x := by
      rw [dotProduct_comm (P *ᵥ x), dotProduct_comm (A₂ *ᵥ x)]
      have h := mul_le_mul_of_nonneg_left (hVC' x).1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      exact (show (1 - q) / 3 * (x ⬝ᵥ (P *ᵥ x)) ≤ (1 / 3 : ℝ) * (x ⬝ᵥ (A₁ *ᵥ x)) by
        convert h using 1; ring).trans (hlocal x).1
    have hU (x : I → ℝ) :
        A₂ *ᵥ x ⬝ᵥ x ≤ 4 * (1 + q) * (P *ᵥ x ⬝ᵥ x) := by
      rw [dotProduct_comm (P *ᵥ x), dotProduct_comm (A₂ *ᵥ x), mul_assoc]
      exact (hlocal x).2.trans (mul_le_mul_of_nonneg_left (hVC' x).2 (by norm_num))
    simpa only [hBA, A₂, B, n, q] using
      Matrix.spectrum_inv_mul_subset_of_posDef hA₂.isHermitian hP hL hU
  · intro hkLarge
    have hsmall : q < 1 / 16 := by
      apply (div_lt_iff₀ (add_pos_of_nonneg_of_pos hK (by exact_mod_cast hk))).2
      linarith
    let v : I → ℝ := Pi.single (0, 0) 1
    have hcenter : v ≠ 0 ∧ v ⬝ᵥ (A₂ *ᵥ v) = (32 / 15 : ℝ) * (v ⬝ᵥ (A₁ *ᵥ v)) :=
      poissonSquareQ2_refinedQ1_center_ratio n
    have hp : 0 < v ⬝ᵥ (P *ᵥ v) :=
      by simpa only [star_trivial] using hP.dotProduct_mulVec_pos hcenter.1
    have hr : (2 : ℝ) < (v ⬝ᵥ (A₂ *ᵥ v)) / (v ⬝ᵥ (P *ᵥ v)) := by
      apply (lt_div_iff₀ hp).2
      have h := mul_pos (sub_pos.mpr hsmall) hp
      nlinarith only [h, hcenter.2, (hVC' v).1]
    let i : Fin (Fintype.card I) := ⟨0, Fintype.card_pos⟩
    let μ := pencilEigenvalues hA₂.isHermitian hP i
    obtain ⟨U, hu, hU⟩ := (isLeast_pencilEigenvalues hA₂.isHermitian hP i).1
    have htop : U = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fintype_fun_eq_card ℝ, hu]
      rfl
    have hμ : 2 < μ := hr.trans_le (by
      simpa only [RCLike.re_to_real, star_trivial, μ] using hU v (htop.symm ▸ Submodule.mem_top) hcenter.1)
    have hmem : μ ∈ pencilSpectrum A₂ P := by
      rw [pencilSpectrum_eq_range_pencilEigenvalues hA₂.isHermitian hP]
      exact ⟨i, rfl⟩
    obtain ⟨z, hz, hAz⟩ := (mem_pencilSpectrum_iff_exists A₂ P μ).mp hmem
    refine ⟨1 - μ, by linarith, z, hz, ?_⟩
    change (1 - B * A₂) *ᵥ z = (1 - μ) • z
    have hBZ : (B * A₂) *ᵥ z = μ • z := by
      rw [← mulVec_mulVec, hAz, mulVec_smul, mulVec_mulVec]
      change μ • ((B * B⁻¹) *ᵥ z) = μ • z
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hBP.isUnit), one_mulVec]
    rw [sub_mulVec, one_mulVec, hBZ, sub_smul, one_smul]

end
end ElmanSilvesterWathen.Chapter02
