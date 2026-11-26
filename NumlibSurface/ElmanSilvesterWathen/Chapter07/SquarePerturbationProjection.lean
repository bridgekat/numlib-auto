/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.MMatrix
import Numlib.Multigrid.PerturbationCycle
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareHorizontalStreamlineHierarchy
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquarePerturbationEstimates

/-! # Coarse projection and smoothing perturbations on the physical square -/

open Matrix Multigrid
open scoped InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter02

noncomputable section

local notation "L" => Matrix.toEuclideanLin
local notation "A[" m "," l "]" => poissonSquareLevelMatrix m l
local notation "N[" m "," l "]" => poissonSquareLevel m l
local notation "X[" m "," l "]" => EuclideanSpace ℝ N[m,l]

private theorem energyInner_abs_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {A : Module.End ℝ X} (hA : A.IsSymmetricCoercive) (x y : X) :
    |⟪A x, y⟫_ℝ| ≤ energyNorm A x * energyNorm A y := by
  have h := abs_real_inner_le_norm (WithEnergy.equiv A hA x) (WithEnergy.equiv A hA y)
  simpa only [WithEnergy.inner_equiv, WithEnergy.norm_equiv, energyInner] using h

private theorem nonneg_le_of_sq_le_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 ≤ b * a) : a ≤ b := by
  by_cases hz : a = 0
  · rwa [hz]
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne ha (Ne.symm hz))
    simpa only [pow_two] using h

/-- Natural bilinear prolongation preserves the reference gradient energy. -/
theorem squarePerturbation_prolong_energy (m l : ℕ) (z : X[m,l]) :
    energyNorm (L A[m,l + 1]) (L (poissonSquareLevelProlong m l) z) =
      energyNorm (L A[m,l]) z := by
  let P := poissonSquareLevelProlong m l
  have hf := (squarePerturbation_stiffness_posDef m (l + 1)).isSymmetricCoercive_toEuclideanLin
  have hc := (squarePerturbation_stiffness_posDef m l).isSymmetricCoercive_toEuclideanLin
  apply (sq_eq_sq₀ (energyNorm_nonneg _ _) (energyNorm_nonneg _ _)).mp
  rw [hf.energyNorm_sq, hc.energyNorm_sq]
  change ⟪L A[m,l + 1] (L P z), L P z⟫_ℝ = ⟪L A[m,l] z, z⟫_ℝ
  have hg : A[m,l] = Pᵀ * A[m,l + 1] * P := poissonSquareLevel_galerkin m l
  rw [hg, ← conjTranspose_eq_transpose_of_trivial P]
  exact (inner_toEuclideanLin_conjTranspose_mul_mul_apply _ _ _).symm

/-- The reference restricted Galerkin projection is nonexpansive in
gradient energy. -/
theorem squarePerturbation_referenceRestriction_bound (m l : ℕ) :
    let P := poissonSquareLevelProlong m l
    EnergyOperatorBound (L A[m,l + 1]) (L A[m,l])
      ((L A[m,l]⁻¹).comp ((L Pᵀ).comp (L A[m,l + 1]))) 1 := by
  intro P x
  let c := L A[m,l]⁻¹ (L Pᵀ (L A[m,l + 1] x))
  have hf := (squarePerturbation_stiffness_posDef m (l + 1)).isSymmetricCoercive_toEuclideanLin
  have hc := (squarePerturbation_stiffness_posDef m l).isSymmetricCoercive_toEuclideanLin
  have hsolve : L A[m,l] c = L Pᵀ (L A[m,l + 1] x) :=
    toEuclideanLin_mul_nonsing_inv_apply (squarePerturbation_stiffness_posDef m l).isUnit _
  have he : energyNorm (L A[m,l]) c ^ 2 = ⟪L A[m,l + 1] x, L P c⟫_ℝ := by
    rw [hc.energyNorm_sq]
    change ⟪L A[m,l] c, c⟫_ℝ = _
    rw [hsolve, toEuclideanLin_transpose_inner_left]
  change energyNorm (L A[m,l]) c ≤ 1 * energyNorm (L A[m,l + 1]) x
  rw [one_mul]
  apply nonneg_le_of_sq_le_mul (energyNorm_nonneg _ _) (energyNorm_nonneg _ _)
  rw [he, ← squarePerturbation_prolong_energy m l c]
  exact (le_abs_self _).trans (energyInner_abs_le hf x _)

private theorem squarePerturbation_complement_l2 (m l : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (ha : poissonApproximationProperty (fun j => A[m,j + 1])
      (poissonSquareLevelProlong m) (fun _ => 1) C) (x : X[m,l + 1]) :
    let P := poissonSquareLevelProlong m l
    let c := L A[m,l]⁻¹ (L Pᵀ (L A[m,l + 1] x))
    ‖x - L P c‖ ≤ C * energyNorm (L A[m,l + 1]) x := by
  intro P c
  let A := A[m,l + 1]
  let Ac := A[m,l]
  let D := A⁻¹ - P * Ac⁻¹ * Pᵀ
  let e := x - L P c
  have ha0 := squarePerturbation_stiffness_posDef m (l + 1)
  have hc0 := squarePerturbation_stiffness_posDef m l
  have hg : Ac = poissonCoarseMatrix A P := poissonSquareLevel_galerkin m l
  have hD (y : X[m,l + 1]) : energyNorm (L A) (L D y) ≤ C * ‖y‖ := by
    have he : D = A⁻¹ - poissonCoarseResponse A P := by rw [poissonCoarseResponse, ← hg]
    rw [he]
    simpa only [div_one] using ha l y
  have hsA : Aᵀ = A := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using ha0.isHermitian
  have hsC : Acᵀ = Ac := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hc0.isHermitian
  have hsD : Dᵀ = D := by
    change (A⁻¹ - P * Ac⁻¹ * Pᵀ)ᵀ = _
    rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose,
      transpose_nonsing_inv, transpose_nonsing_inv, hsA, hsC, ← Matrix.mul_assoc]
  have he : e = L D (L A x) := by
    change x - L P (L Ac⁻¹ (L Pᵀ (L A x))) = _
    rw [show D = A⁻¹ - P * Ac⁻¹ * Pᵀ from rfl, map_sub, LinearMap.sub_apply,
      toEuclideanLin_nonsing_inv_mul_apply ha0.isUnit,
      toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  change ‖e‖ ≤ C * energyNorm (L A) x
  apply nonneg_le_of_sq_le_mul (norm_nonneg _) (mul_nonneg hC (energyNorm_nonneg _ _))
  have hpair : ‖e‖ ^ 2 = ⟪L A x, L D e⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← toEuclideanLin_transpose_inner_left D e (L A x),
      hsD, ← he]
  rw [hpair]
  exact (le_abs_self _).trans ((energyInner_abs_le ha0.isSymmetricCoercive_toEuclideanLin x _).trans
    (calc
      _ ≤ energyNorm (L A) x * (C * ‖e‖) :=
        mul_le_mul_of_nonneg_left (hD e) (energyNorm_nonneg _ _)
      _ = _ := by ring))

/-- A positive lower energy bound makes the nonsymmetric square matrix invertible. -/
theorem squareCoercivePerturbation_isUnit (m l : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (F : Matrix N[m,l] N[m,l] ℝ)
    (hF : ∀ z : X[m,l], κ * energyNorm (L A[m,l]) z ^ 2 ≤ ⟪L F z, z⟫_ℝ) : IsUnit F := by
  apply Matrix.isUnit_of_forall_dotProduct_mulVec_pos
  intro v hv
  let z : X[m,l] := WithLp.toLp 2 v
  have hz : z ≠ 0 := fun h => hv (congrArg WithLp.ofLp h)
  have ha := (squarePerturbation_stiffness_posDef m l).isSymmetricCoercive_toEuclideanLin
  have hp := mul_pos hκ (pow_pos (ha.energyNorm_pos hz) 2)
  have h := hp.trans_le (hF z)
  rwa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanLin, star_trivial] at h

/-- A skew perturbation leaves the square diffusion energy exactly unchanged. -/
theorem squareSkewPerturbation_quadratic (m l : ℕ) (ε : ℝ) (K : Matrix N[m,l] N[m,l] ℝ)
    (hK : Kᵀ = -K) (z : X[m,l]) :
    ⟪L (ε • A[m,l] + K) z, z⟫_ℝ = ε * energyNorm (L A[m,l]) z ^ 2 := by
  have hzero : ⟪L K z, z⟫_ℝ = 0 := by
    have h := toEuclideanLin_transpose_inner_left K z z
    rw [hK, map_neg, LinearMap.neg_apply, inner_neg_left,
      real_inner_comm (L K z) z] at h
    linarith
  have ha := (squarePerturbation_stiffness_posDef m l).isSymmetricCoercive_toEuclideanLin
  rw [ha.energyNorm_sq, map_add, LinearMap.add_apply, toEuclideanLin_smul_apply,
    inner_add_left, real_inner_smul_left, hzero, add_zero]
  rfl

/-- A real skew perturbation leaves the diffusion quadratic form intact,
so every assembled level has an exact inverse at positive diffusivity. -/
theorem squareSkewPerturbation_isUnit (m l : ℕ) {ε : ℝ} (hε : 0 < ε)
    (K : Matrix N[m,l] N[m,l] ℝ) (hK : Kᵀ = -K) :
    IsUnit (ε • A[m,l] + K) := by
  exact squareCoercivePerturbation_isUnit m l hε _ fun z =>
    (squareSkewPerturbation_quadratic m l ε K hK z).ge

/-- The coarse Galerkin projection differs from the Poisson projection by
at most `C w h / κ` when the coarse form has energy coercivity `κ` and the
adjoint perturbation load is bounded by `w h`. -/
theorem squareCoercivePerturbation_restriction_difference (m l : ℕ) {C ε κ w : ℝ} (hC : 0 ≤ C)
    (ha : poissonApproximationProperty (fun j => A[m,j + 1])
      (poissonSquareLevelProlong m) (fun _ => 1) C)
    (hκ : 0 < κ) (hw : 0 ≤ w) (wind : ∀ j, Matrix N[m,j] N[m,j] ℝ)
    (hcoerc : ∀ z : X[m,l], κ * energyNorm (L A[m,l]) z ^ 2 ≤
      ⟪L (ε • A[m,l] + wind l) z, z⟫_ℝ)
    (hwindAdj : ∀ x : X[m,l + 1], ‖L (wind (l + 1))ᵀ x‖ ≤
      (w * poissonSquareLevelWidth m (l + 1) 1) * energyNorm (L A[m,l + 1]) x)
    (hgal : let P := poissonSquareLevelProlong m l
      ε • A[m,l] + wind l = Pᵀ * (ε • A[m,l + 1] + wind (l + 1)) * P) :
    let P := poissonSquareLevelProlong m l
    let F j := ε • A[m,j] + wind j
    let r₀ := (L A[m,l]⁻¹).comp ((L Pᵀ).comp (L A[m,l + 1]))
    let r₁ := (L (F l)⁻¹).comp ((L Pᵀ).comp (L (F (l + 1))))
    EnergyOperatorBound (L A[m,l + 1]) (L A[m,l]) (r₁ - r₀)
      (C * w * poissonSquareLevelWidth m (l + 1) 1 / κ) := by
  intro P F r₀ r₁ x
  let A := A[m,l + 1]
  let Ac := A[m,l]
  let K := wind (l + 1)
  let z := r₁ x - r₀ x
  let e := x - L P (r₀ x)
  let h := poissonSquareLevelWidth m (l + 1) 1
  have hAp := squarePerturbation_stiffness_posDef m l
  have hFunit : IsUnit (F l) := squareCoercivePerturbation_isUnit m l hκ (F l) hcoerc
  have hgalA : Ac = Pᵀ * A * P := poissonSquareLevel_galerkin m l
  have hgalF : F l = Pᵀ * F (l + 1) * P :=
    hgal
  have hFsplit : F (l + 1) = ε • A + K := rfl
  have haR : L Ac (r₀ x) = L Pᵀ (L A x) :=
    toEuclideanLin_mul_nonsing_inv_apply hAp.isUnit _
  have hfR : L (F l) (r₁ x) = L Pᵀ (L (F (l + 1)) x) :=
    toEuclideanLin_mul_nonsing_inv_apply hFunit _
  have hgalApply (M : Matrix N[m,l + 1] N[m,l + 1] ℝ) (v : X[m,l]) :
      L (Pᵀ * M * P) v = L Pᵀ (L M (L P v)) := by
    simp only [toEuclideanLin_mul_apply]
  have hae : L Pᵀ (L A e) = 0 := by
    change L Pᵀ (L A (x - L P (r₀ x))) = _
    rw [map_sub, map_sub, ← hgalApply, ← hgalA, haR, sub_self]
  have hze : L (F l) z = L Pᵀ (L K e) := by
    calc
      _ = L Pᵀ (L (F (l + 1)) e) := by
        change L (F l) (r₁ x - r₀ x) = L Pᵀ (L (F (l + 1)) (x - L P (r₀ x)))
        rw [map_sub, hfR, map_sub, map_sub, ← hgalApply, ← hgalF]
      _ = _ := by
        rw [hFsplit, map_add, LinearMap.add_apply, toEuclideanLin_smul_apply, map_add, map_smul,
          hae, smul_zero, zero_add]
  have hquad : κ * energyNorm (L Ac) z ^ 2 ≤ ⟪L Kᵀ (L P z), e⟫_ℝ := by
    have h := hcoerc z
    rw [show ε • A[m,l] + wind l = F l from rfl, hze,
      toEuclideanLin_transpose_inner_left, real_inner_comm (L P z) (L K e),
      ← toEuclideanLin_transpose_inner_left K] at h
    exact h
  have he : ‖e‖ ≤ C * energyNorm (L A) x :=
    squarePerturbation_complement_l2 m l hC ha x
  have hk : ‖L Kᵀ (L P z)‖ ≤ (w * h) * energyNorm (L A) (L P z) :=
    hwindAdj (L P z)
  rw [squarePerturbation_prolong_energy m l z] at hk
  have hquad' : κ * energyNorm (L Ac) z ^ 2 ≤
      (C * w * h * energyNorm (L A) x) * energyNorm (L Ac) z := by
    calc
      _ ≤ ⟪L Kᵀ (L P z), e⟫_ℝ := hquad
      _ ≤ ‖L Kᵀ (L P z)‖ * ‖e‖ := real_inner_le_norm _ _
      _ = ‖e‖ * ‖L Kᵀ (L P z)‖ := mul_comm _ _
      _ ≤ (C * energyNorm (L A) x) * ((w * h) * energyNorm (L Ac) z) :=
        mul_le_mul he hk (norm_nonneg _) (mul_nonneg hC (energyNorm_nonneg _ _))
      _ = _ := by ring
  have hh : 0 ≤ h := (poissonSquareLevelWidth_pos m (l + 1)).le
  change energyNorm (L Ac) z ≤ (C * w * h / κ) * energyNorm (L A) x
  apply nonneg_le_of_sq_le_mul (energyNorm_nonneg _ _)
    (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hC hw) hh) hκ.le)
      (energyNorm_nonneg _ _))
  have heq : (C * w * h / κ) * energyNorm (L A) x * energyNorm (L Ac) z =
      ((C * w * h * energyNorm (L A) x) * energyNorm (L Ac) z) / κ := by ring
  rw [heq, le_div_iff₀ hκ, mul_comm _ κ]
  exact hquad'

/-- The coarse Petrov--Galerkin projection changes by at most `C w h / ε`.
The Poisson inverse approximation bounds the coefficient norm of the orthogonal
complement. Skew symmetry places the convection derivative on the coarse test. -/
theorem squareSkewPerturbation_restriction_difference (m l : ℕ) {C ε w : ℝ} (hC : 0 ≤ C)
    (ha : poissonApproximationProperty (fun j => A[m,j + 1])
      (poissonSquareLevelProlong m) (fun _ => 1) C)
    (hε : 0 < ε) (hw : 0 ≤ w) (wind : ∀ j, Matrix N[m,j] N[m,j] ℝ)
    (hskew : ∀ j, (wind j)ᵀ = -wind j)
    (hwind : ∀ x : X[m,l + 1], ‖L (wind (l + 1)) x‖ ≤
      (w * poissonSquareLevelWidth m (l + 1) 1) * energyNorm (L A[m,l + 1]) x)
    (hgal : let P := poissonSquareLevelProlong m l
      ε • A[m,l] + wind l = Pᵀ * (ε • A[m,l + 1] + wind (l + 1)) * P) :
    let P := poissonSquareLevelProlong m l
    let F j := ε • A[m,j] + wind j
    let r₀ := (L A[m,l]⁻¹).comp ((L Pᵀ).comp (L A[m,l + 1]))
    let r₁ := (L (F l)⁻¹).comp ((L Pᵀ).comp (L (F (l + 1))))
    EnergyOperatorBound (L A[m,l + 1]) (L A[m,l]) (r₁ - r₀)
      (C * w * poissonSquareLevelWidth m (l + 1) 1 / ε) := by
  exact squareCoercivePerturbation_restriction_difference m l hC ha hε hw wind
    (fun z => (squareSkewPerturbation_quadratic m l ε (wind l) (hskew l) z).ge)
    (fun x => by
      rw [hskew (l + 1), map_neg, LinearMap.neg_apply, norm_neg]
      exact hwind x) hgal

/-- A coarse projection on the actual Galerkin convection–diffusion
matrix differs from the diffusion projection by at most
$C |s|h/epsilon$ in gradient energy. The factor $h$ comes from the
Poisson inverse approximation and the physical convection load. -/
theorem squarePerturbation_restriction_difference (m l : ℕ) {C ε : ℝ} (hC : 0 ≤ C)
    (ha : poissonApproximationProperty (fun j => A[m,j + 1])
      (poissonSquareLevelProlong m) (fun _ => 1) C)
    (hε : 0 < ε) (speed : ℝ) :
    let P := poissonSquareLevelProlong m l
    let F j := squareStreamlineLevelMatrix m j ε speed 0
    let r₀ := (L A[m,l]⁻¹).comp ((L Pᵀ).comp (L A[m,l + 1]))
    let r₁ := (L (F l)⁻¹).comp ((L Pᵀ).comp (L (F (l + 1))))
    EnergyOperatorBound (L A[m,l + 1]) (L A[m,l]) (r₁ - r₀)
      (C * |speed| * poissonSquareLevelWidth m (l + 1) 1 / ε) := by
  have h := squareSkewPerturbation_restriction_difference m l hC ha hε (abs_nonneg speed)
    (fun j => squarePerturbationWindMatrix m j speed)
    (fun j => squarePerturbationWindMatrix_transpose m j speed)
    (squarePerturbationWindMatrix_l2_le m (l + 1) speed) (by
      dsimp only
      simp only [← squarePerturbation_matrix_split]
      exact squareStreamlineLevelMatrix_galerkin m l ε speed 0)
  simpa only [← squarePerturbation_matrix_split] using h

end

end ElmanSilvesterWathen.Chapter07
