/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.SpectralNorm
import NumlibSurface.ElmanSilvesterWathen.Chapter09.BoundaryAdjustedLSC
import NumlibSurface.ElmanSilvesterWathen.Chapter09.LSCVariationalSchur

/-!
# Variational perturbation for boundary-adjusted LSC

The two pressure solves in (9.47) use different minimum-energy lifts.
Comparing these lifts in the ordinary diagonal velocity mass gives a
bilinear perturbation bound in the exact inverse Schur metric.
-/

open Matrix

namespace ElmanSilvesterWathen.Chapter09

noncomputable section

variable {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]

local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

private theorem boundaryLift_constraint (T : Matrix v v ℝ) (B : Matrix p v ℝ)
    (hG : IsUnit (pressureDivergenceLaplacian T B)) (q : p → ℝ) :
    B *ᵥ weightedDivergenceLift T B q = q := by
  rw [weightedDivergenceLift, mulVec_mulVec, mulVec_mulVec]
  exact mulVec_nonsing_inv_mulVec hG q

private theorem boundaryLift_orthogonal {T : Matrix v v ℝ} (hT : T.PosDef) (B : Matrix p v ℝ)
    (q : p → ℝ) {x : v → ℝ} (hx : B *ᵥ x = 0) :
    x ⬝ᵥ (T *ᵥ weightedDivergenceLift T B q) = 0 := by
  rw [weightedDivergenceLift, mulVec_nonsing_inv_mulVec hT.isUnit,
    dotProduct_transpose_mulVec, hx, dotProduct_zero]

/-- A relative change of the lift metric controls the difference of
the two lifts. Both lifts have the same prescribed divergence. -/
theorem weightedDivergenceLift_perturbation {T M : Matrix v v ℝ} (hT : T.PosDef) (hM : M.PosDef)
    (B : Matrix p v ℝ) (hB : Function.Injective Bᵀ.mulVec) {δ : ℝ} (hδ : 0 ≤ δ)
    (hE : (M - T).PosSemidef) (hupper : ∀ x : v → ℝ, energy (M - T) x ≤ δ * energy T x)
    (q : p → ℝ) :
    let u := weightedDivergenceLift T B q
    let d := weightedDivergenceLift M B q - u
    energy T d ≤ δ ^ 2 * energy T u := by
  intro u d
  let y := weightedDivergenceLift M B q
  have hG := pressureDivergenceLaplacian_posDef_of_injective hT B hB
  have hGw := pressureDivergenceLaplacian_posDef_of_injective hM B hB
  have hu : B *ᵥ u = q := boundaryLift_constraint T B hG.isUnit q
  have hy : B *ᵥ y = q := boundaryLift_constraint M B hGw.isUnit q
  have hd : B *ᵥ d = 0 := by rw [show d = y - u from rfl, mulVec_sub, hy, hu, sub_self]
  have htd : d ⬝ᵥ (T *ᵥ u) = 0 := boundaryLift_orthogonal hT B q hd
  have hmd : d ⬝ᵥ (M *ᵥ y) = 0 := boundaryLift_orthogonal hM B q hd
  have hrel : energy M d = -(d ⬝ᵥ ((M - T) *ᵥ u)) := by
    have hdy : d ⬝ᵥ (M *ᵥ d) = d ⬝ᵥ (M *ᵥ y) - d ⬝ᵥ (M *ᵥ u) := by
      rw [show d = y - u from rfl, mulVec_sub, dotProduct_sub]
    rw [hdy, sub_mulVec, dotProduct_sub, htd, hmd, zero_sub, sub_zero]
  have hTd : 0 ≤ energy T d := by
    simpa only [star_trivial] using hT.posSemidef.dotProduct_mulVec_nonneg d
  have hTu : 0 ≤ energy T u := by
    simpa only [star_trivial] using hT.posSemidef.dotProduct_mulVec_nonneg u
  have hEne (x : v → ℝ) : 0 ≤ energy (M - T) x := by
    simpa only [star_trivial] using hE.dotProduct_mulVec_nonneg x
  have hTM : energy T d ≤ energy M d := by
    have h := hEne d
    rw [sub_mulVec, dotProduct_sub] at h
    exact sub_nonneg.mp h
  rcases eq_or_lt_of_le hTd with hz | hpos
  · rw [← hz]
    exact mul_nonneg (sq_nonneg _) hTu
  · have hsq : energy T d ^ 2 ≤ (δ ^ 2 * energy T u) * energy T d := by
      calc
        _ ≤ energy M d ^ 2 := pow_le_pow_left₀ hTd hTM _
        _ = (d ⬝ᵥ ((M - T) *ᵥ u)) ^ 2 := by rw [hrel, neg_sq]
        _ ≤ energy (M - T) d * energy (M - T) u := hE.sq_dotProduct_mulVec_le d u
        _ ≤ (δ * energy T d) * (δ * energy T u) :=
          mul_le_mul (hupper d) (hupper u) (hEne u) (mul_nonneg hδ hTd)
        _ = _ := by ring
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using hsq) hpos

private theorem boundaryLift_metric (t : v → ℝ) (ht : ∀ i, 0 < t i) (tag : v → Bool)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let T := diagonal t
    let W := leastSquaresCommutatorBoundaryWeight T tag ε
    let M := diagonal (fun i => t i / (if tag i then ε else 1))
    let δ := ε⁻¹ - 1
    M.PosDef ∧ M⁻¹ = W ∧ 0 ≤ δ ∧ (M - T).PosSemidef ∧
      ∀ x : v → ℝ, energy (M - T) x ≤ δ * energy T x := by
  intro T W M δ
  let d : v → ℝ := fun i => if tag i then ε else 1
  have hd (i : v) : 0 < d i := by dsimp [d]; split <;> positivity
  have hM : M.PosDef := posDef_diagonal_iff.mpr fun i => div_pos (ht i) (hd i)
  have hW : W = diagonal (fun i => d i / t i) :=
    leastSquaresCommutatorBoundaryWeight_diagonal_entries t ht tag hε.le
  have hInv : M⁻¹ = W := by
    apply Matrix.inv_eq_right_inv
    rw [hW, show M = diagonal (fun i => t i / d i) from rfl, diagonal_mul_diagonal]
    have hfg : (fun i => (t i / d i) * (d i / t i)) = fun _ : v => (1 : ℝ) := by
      funext i
      field_simp [(ht i).ne', (hd i).ne']
    rw [hfg, diagonal_one]
  have hδ : 0 ≤ δ := sub_nonneg.mpr ((one_le_inv₀ hε).mpr hε₁)
  let e : v → ℝ := fun i => if tag i then δ * t i else 0
  have hD : M - T = diagonal e := by
    change diagonal (fun i => t i / d i) - diagonal t = diagonal e
    rw [diagonal_sub]
    congr 1
    funext i
    simp only [d, e, δ]
    split <;> simp [div_eq_mul_inv]
    ring
  have he (i : v) : 0 ≤ e i ∧ e i ≤ δ * t i := by
    dsimp only [e]
    split <;> simp [mul_nonneg hδ (ht i).le]
  refine ⟨hM, hInv, hδ, ?_, ?_⟩
  · rw [hD, posSemidef_diagonal_iff]
    exact fun i => (he i).1
  · intro x
    rw [hD]
    change energy (diagonal e) x ≤ δ * energy (diagonal t) x
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ = e i * (x i) ^ 2 := by ring
      _ ≤ (δ * t i) * (x i) ^ 2 := mul_le_mul_of_nonneg_right (he i).2 (sq_nonneg _)
      _ = _ := by ring

private theorem boundaryInv_transpose {i : Type*} [Fintype i] [DecidableEq i]
    {A : Matrix i i ℝ} (hA : A.PosDef) : A⁻¹ᵀ = A⁻¹ := by
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.inv.isHermitian

omit [DecidableEq v] [DecidableEq p] in
private theorem boundaryLift_matrix_pair (J₀ J₁ : Matrix v p ℝ) (F : Matrix v v ℝ)
    (x y : p → ℝ) :
    y ⬝ᵥ ((J₀ᵀ * F * J₁) *ᵥ x) = (J₀ *ᵥ y) ⬝ᵥ (F *ᵥ (J₁ *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    ← mulVec_mulVec]

set_option maxHeartbeats 3500000 in
-- The two pressure inverse actions use different lifts on the same gauge.
/-- A coercive momentum block can use the inverse Schur metric of a
positive-definite reference block. Relative continuity in the reference
energy controls the sensitivity to changing only the right divergence lift. -/
theorem boundaryAdjustedLSC_inv_perturbation_of_reference
    (t : v → ℝ) (ht : ∀ i, 0 < t i) (tag : v → Bool)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (F₀ F : Matrix v v ℝ) (hF₀ : F₀.PosDef)
    (B : Matrix p v ℝ) (hB : Function.Injective Bᵀ.mulVec)
    {η κ C : ℝ} (hη : 0 < η) (hκ : 1 ≤ κ) (hC : 0 ≤ C)
    (hsmall : C * κ * (ε⁻¹ - 1) < 1)
    (hlo : ∀ x, η * energy (diagonal t) x ≤ energy F₀ x)
    (hhi : ∀ x, energy F₀ x ≤ (κ * η) * energy (diagonal t) x)
    (hFlo : ∀ x, η * energy (diagonal t) x ≤ energy F x)
    (hFcont : ∀ x y, (y ⬝ᵥ (F *ᵥ x)) ^ 2 ≤ C ^ 2 * energy F₀ y * energy F₀ x) :
    let T := diagonal t
    let W := leastSquaresCommutatorBoundaryWeight T tag ε
    let Pₑ := boundaryAdjustedLeastSquaresCommutator T F W B
    let P₀ := leastSquaresCommutatorPreconditioner T F B
    let S := pressureDivergenceLaplacian F₀ B
    IsUnit Pₑ ∧ ∀ x y : p → ℝ,
      (y ⬝ᵥ ((Pₑ⁻¹ - P₀⁻¹) *ᵥ x)) ^ 2 ≤
        (C * κ * (ε⁻¹ - 1)) ^ 2 * energy S⁻¹ y * energy S⁻¹ x := by
  intro T W Pₑ P₀ S
  let δ := ε⁻¹ - 1
  let M : Matrix v v ℝ := diagonal (fun i => t i / (if tag i then ε else 1))
  obtain ⟨hM, hMW, hδ, hE, hEu⟩ := boundaryLift_metric t ht tag hε hε₁
  have hT : T.PosDef := posDef_diagonal_iff.mpr ht
  have hκ₀ : 0 ≤ κ := zero_le_one.trans hκ
  have hΛ : 0 ≤ κ * η := mul_nonneg hκ₀ hη.le
  have hL : 0 ≤ C * (κ * η) := mul_nonneg hC hΛ
  have hδeq : ε * δ = 1 - ε := by dsimp only [δ]; rw [mul_sub, mul_inv_cancel₀ hε.ne', mul_one]
  have hdif : 1 - ε ≤ δ := hδeq ▸ (mul_le_of_le_one_left hδ hε₁)
  have hmargin : (1 - ε) * (C * (κ * η)) < η := by
    calc
      _ ≤ δ * (C * (κ * η)) := mul_le_mul_of_nonneg_right hdif hL
      _ = (C * κ * δ) * η := by ring
      _ < 1 * η := mul_lt_mul_of_pos_right hsmall hη
      _ = _ := one_mul _
  have hnt (x : v → ℝ) : 0 ≤ energy T x := by
    simpa only [star_trivial] using hT.posSemidef.dotProduct_mulVec_nonneg x
  have hnf (x : v → ℝ) : 0 ≤ energy F₀ x := by
    simpa only [star_trivial] using hF₀.posSemidef.dotProduct_mulVec_nonneg x
  have hcont (x y : v → ℝ) : (y ⬝ᵥ (F *ᵥ x)) ^ 2 ≤
      (C * (κ * η)) ^ 2 * energy T x * energy T y := by
    refine (hFcont x y).trans ?_
    rw [mul_assoc (C ^ 2)]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (hhi y) (hhi x) (hnf x) (mul_nonneg hΛ (hnt y))) (sq_nonneg C)).trans_eq ?_
    ring
  obtain ⟨hGe, hCe, hPe⟩ :=
    boundaryAdjustedLSC_factors_of_small_weight_change t ht tag hε hε₁ F B hB
      hL hmargin hFlo hcont
  have hpos (x : v → ℝ) (hx : x ≠ 0) : 0 < energy F x :=
    (mul_pos hη (by simpa only [star_trivial] using hT.dotProduct_mulVec_pos hx)).trans_le (hFlo x)
  obtain ⟨hG₀, hC₀, _⟩ := leastSquaresCommutator_factors_of_injective hT B hB hpos
  let G₀ := pressureDivergenceLaplacian T B
  let Ge := pressureDivergenceLaplacian M B
  have hGeq : Ge = B * W * Bᵀ := by rw [show Ge = B * M⁻¹ * Bᵀ from rfl, hMW]
  have hS : S.PosDef := pressureDivergenceLaplacian_posDef_of_injective hF₀ B hB
  let J₀ := T⁻¹ * Bᵀ * G₀⁻¹
  let Je := M⁻¹ * Bᵀ * Ge⁻¹
  change M⁻¹ = W at hMW
  have hG₀t : G₀⁻¹ᵀ = G₀⁻¹ := boundaryInv_transpose hG₀
  have hRe : Pₑ⁻¹ = J₀ᵀ * F * Je := by
    rw [boundaryAdjustedLSC_inv T F W B hG₀.isUnit hGe.isUnit
      (isUnit_of_posDef_hermitianPart hCe)]
    simp only [J₀, Je, transpose_mul, transpose_transpose, boundaryInv_transpose hT,
      hG₀t, hMW, hGeq, Matrix.mul_assoc]
    rfl
  have hR₀ : P₀⁻¹ = J₀ᵀ * F * J₀ := by
    rw [leastSquaresCommutatorPreconditioner_inv T F B hG₀.isUnit
      (isUnit_of_posDef_hermitianPart hC₀)]
    simp only [J₀, transpose_mul, transpose_transpose, boundaryInv_transpose hT,
      hG₀t, pressureCommutatorCompressed, Matrix.mul_assoc]
    rfl
  have h0 (q : p → ℝ) : J₀ *ᵥ q = weightedDivergenceLift T B q := by
    simp only [J₀, weightedDivergenceLift, ← mulVec_mulVec]
    rfl
  have he (q : p → ℝ) : Je *ᵥ q = weightedDivergenceLift M B q := by
    simp only [Je, weightedDivergenceLift, ← mulVec_mulVec]
    rfl
  have hlift (q : p → ℝ) : η * energy T (J₀ *ᵥ q) ≤ energy S⁻¹ q := by
    let x := weightedDivergenceLift F₀ B q
    have hx : B *ᵥ x = q := boundaryLift_constraint F₀ B hS.isUnit q
    have hmin := (weightedDivergenceLift_min_energy hT B hB q).2 x hx
    rw [h0, ← (weightedDivergenceLift_min_energy hF₀ B hB q).1]
    exact (mul_le_mul_of_nonneg_left hmin hη.le).trans (hlo x)
  refine ⟨hPe, fun x y => ?_⟩
  let d := Je *ᵥ x - J₀ *ᵥ x
  have hd : energy T d ≤ δ ^ 2 * energy T (J₀ *ᵥ x) := by
    simpa only [d, he, h0] using weightedDivergenceLift_perturbation hT hM B hB hδ hE hEu x
  have hFy : energy F₀ (J₀ *ᵥ y) ≤ κ * energy S⁻¹ y := by
    calc
      _ ≤ (κ * η) * energy T (J₀ *ᵥ y) := hhi _
      _ = κ * (η * energy T (J₀ *ᵥ y)) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlift y) hκ₀
  have hFd : energy F₀ d ≤ (κ * δ ^ 2) * energy S⁻¹ x := by
    calc
      _ ≤ (κ * η) * energy T d := hhi _
      _ ≤ (κ * η) * (δ ^ 2 * energy T (J₀ *ᵥ x)) := mul_le_mul_of_nonneg_left hd hΛ
      _ = (κ * δ ^ 2) * (η * energy T (J₀ *ᵥ x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlift x) (mul_nonneg hκ₀ (sq_nonneg _))
  rw [hRe, hR₀, sub_mulVec, dotProduct_sub, boundaryLift_matrix_pair, boundaryLift_matrix_pair]
  rw [← dotProduct_sub, ← mulVec_sub]
  change ((J₀ *ᵥ y) ⬝ᵥ (F *ᵥ d)) ^ 2 ≤ _
  calc
    _ ≤ C ^ 2 * energy F₀ (J₀ *ᵥ y) * energy F₀ d := hFcont d (J₀ *ᵥ y)
    _ ≤ C ^ 2 * ((κ * energy S⁻¹ y) * ((κ * δ ^ 2) * energy S⁻¹ x)) := by
      rw [mul_assoc (C ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hFy hFd (hnf _) (mul_nonneg hκ₀ (by
          simpa only [star_trivial] using hS.inv.posSemidef.dotProduct_mulVec_nonneg y)))
        (sq_nonneg C)
    _ = _ := by dsimp only [δ]; ring

set_option maxHeartbeats 2300000 in
-- The two pressure inverse actions use different lifts on the same gauge.
/-- In the exact inverse Schur metric the boundary-adjusted inverse in
(9.47) differs from (9.45) by at most `κ (ε⁻¹-1)`. The squared bilinear
bound records the two pressure inputs and does not assume symmetry of
the boundary-adjusted operator. -/
theorem boundaryAdjustedLSC_inv_perturbation (t : v → ℝ) (ht : ∀ i, 0 < t i) (tag : v → Bool)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (F : Matrix v v ℝ) (hF : F.PosDef)
    (B : Matrix p v ℝ) (hB : Function.Injective Bᵀ.mulVec)
    {η κ : ℝ} (hη : 0 < η) (hκ : 1 ≤ κ) (hsmall : κ * (ε⁻¹ - 1) < 1)
    (hlo : ∀ x, η * energy (diagonal t) x ≤ energy F x)
    (hhi : ∀ x, energy F x ≤ (κ * η) * energy (diagonal t) x) :
    let T := diagonal t
    let W := leastSquaresCommutatorBoundaryWeight T tag ε
    let Pₑ := boundaryAdjustedLeastSquaresCommutator T F W B
    let P₀ := leastSquaresCommutatorPreconditioner T F B
    let S := pressureDivergenceLaplacian F B
    IsUnit Pₑ ∧ ∀ x y : p → ℝ,
      (y ⬝ᵥ ((Pₑ⁻¹ - P₀⁻¹) *ᵥ x)) ^ 2 ≤
        (κ * (ε⁻¹ - 1)) ^ 2 * energy S⁻¹ y * energy S⁻¹ x := by
  simpa only [one_mul, one_pow] using
    boundaryAdjustedLSC_inv_perturbation_of_reference t ht tag hε hε₁ F F hF B hB
      hη hκ zero_le_one (by simpa only [one_mul] using hsmall) hlo hhi hlo
      (fun x y => by
        simpa only [one_pow, one_mul] using hF.posSemidef.sq_dotProduct_mulVec_le y x)

private theorem boundaryLift_ifiss_energy (t : v → ℝ) (ht : ∀ i, 0 < t i) (tag : v → Bool)
    (B : Matrix p v ℝ) (hB : Function.Injective Bᵀ.mulVec) (q : p → ℝ) :
    let T := diagonal t
    let M := diagonal (fun i => t i / (if tag i then (1 / 10 : ℝ) else 1))
    energy T (weightedDivergenceLift M B q) ≤
      (49 / 16) * energy T (weightedDivergenceLift T B q) := by
  intro T M
  obtain ⟨hM, _, _, _, _⟩ := boundaryLift_metric t ht tag
    (show 0 < (1 / 10 : ℝ) by norm_num) (by norm_num)
  have hT : T.PosDef := posDef_diagonal_iff.mpr ht
  let u := weightedDivergenceLift T B q
  let y := weightedDivergenceLift M B q
  let c : v → ℝ := fun i => if tag i then 10 else 1
  let z : v → ℝ := fun i => c i * y i
  have hu : B *ᵥ u = q := boundaryLift_constraint T B
    (pressureDivergenceLaplacian_posDef_of_injective hT B hB).isUnit q
  have hy : B *ᵥ y = q := boundaryLift_constraint M B
    (pressureDivergenceLaplacian_posDef_of_injective hM B hB).isUnit q
  have hd : B *ᵥ (y - u) = 0 := by rw [mulVec_sub, hy, hu, sub_self]
  have hdM : (y - u) ⬝ᵥ (M *ᵥ y) = 0 := boundaryLift_orthogonal hM B q hd
  rw [sub_dotProduct, sub_eq_zero] at hdM
  have hm (i : v) : t i / (if tag i then (1 / 10 : ℝ) else 1) = t i * c i := by
    dsimp only [c]
    split <;> norm_num [div_eq_mul_inv]
  have hMz : T *ᵥ z = M *ᵥ y := by
    funext i
    change (diagonal t *ᵥ z) i =
      (diagonal (fun j => t j / (if tag j then (1 / 10 : ℝ) else 1)) *ᵥ y) i
    rw [mulVec_diagonal, mulVec_diagonal, hm]; exact (mul_assoc _ _ _).symm
  have hz : energy T z = 11 * energy M y - 10 * energy T y := by
    change energy (diagonal t) z =
      11 * energy (diagonal (fun j => t j / (if tag j then (1 / 10 : ℝ) else 1))) y -
        10 * energy (diagonal t) y
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hm]
    dsimp only [z, c]
    split <;> ring
  have hs := hT.posSemidef.sq_dotProduct_mulVec_le u z
  rw [hz, hMz, ← hdM] at hs
  have hu0 : 0 ≤ energy T u := by
    simpa only [star_trivial] using hT.posSemidef.dotProduct_mulVec_nonneg u
  have hy0 : 0 ≤ energy T y := by
    simpa only [star_trivial] using hT.posSemidef.dotProduct_mulVec_nonneg y
  change energy T y ≤ (49 / 16) * energy T u
  rcases eq_or_lt_of_le hu0 with huZ | huP
  · have hMz0 : energy M y = 0 := by
      rw [← huZ, zero_mul] at hs
      nlinarith only [hs, sq_nonneg (energy M y)]
    have hyZ : y = 0 := by
      by_contra hyN
      have hp : 0 < energy M y := by
        simpa only [star_trivial] using hM.dotProduct_mulVec_pos hyN
      rw [hMz0] at hp
      exact (lt_irrefl (0 : ℝ)) hp
    rw [hyZ, zero_dotProduct, ← huZ, mul_zero]
  · have hbound : energy T u * (10 * energy T y) ≤
        energy T u * ((121 / 4) * energy T u) := by
      nlinarith only [hs, sq_nonneg (energy M y - (11 / 2) * energy T u)]
    have := le_of_mul_le_mul_left hbound huP
    linarith only [this, hu0]

omit [DecidableEq v] in
private theorem boundary_centered_pair {T F : Matrix v v ℝ} (hT : T.PosDef)
    (hF : F.PosDef) (u y : v → ℝ)
    (hlo : ∀ x, energy T x ≤ energy F x)
    (hhi : ∀ x, energy F x ≤ 3 * energy T x)
    (hpair : u ⬝ᵥ (T *ᵥ y) = energy T u)
    (hy : energy T y ≤ (49 / 16) * energy T u) :
    (1 / 4) * energy T u ≤ u ⬝ᵥ (F *ᵥ y) := by
  let E := F - (2 : ℝ) • T
  let z := (4 / 7 : ℝ) • y
  have hdiag (x : v → ℝ) : energy E x = energy F x - 2 * energy T x := by
    simp only [E, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hp : energy E (u + z) - energy E (u - z) = 4 * (u ⬝ᵥ (E *ᵥ z)) := by
    have hE : E.IsHermitian :=
      hF.isHermitian.sub (hT.isHermitian.smul (by simp : IsSelfAdjoint (2 : ℝ)))
    have hEt : Eᵀ = E := by
      simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hE
    have hswap : z ⬝ᵥ (E *ᵥ u) = u ⬝ᵥ (E *ᵥ z) := by
      rw [← hEt, dotProduct_transpose_mulVec, hEt, dotProduct_comm]
    simp only [mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
      sub_dotProduct, hswap]
    ring
  have hTs : energy T (u + z) + energy T (u - z) = 2 * energy T u + 2 * energy T z := by
    simp only [mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
      sub_dotProduct]
    ring
  have hre : (u ⬝ᵥ (E *ᵥ z)) = (4 / 7) * (u ⬝ᵥ (F *ᵥ y) - 2 * energy T u) := by
    simp only [E, z, sub_mulVec, smul_mulVec, mulVec_smul, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hpair]
  have hz : energy T z = (4 / 7) ^ 2 * energy T y := by
    simp only [z, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hl := hlo (u + z)
  have hh := hhi (u - z)
  rw [hdiag, hdiag, hre] at hp
  rw [hz] at hTs
  linarith only [hl, hh, hp, hTs, hy]

set_option maxHeartbeats 2300000 in
-- The estimate keeps the distinct velocity lifts of (9.47).
/-- At the IFISS wall weight, momentum between one and three times the
diagonal mass gives an accretive adjusted pressure inverse in the exact
Schur metric. The estimate holds for either tag on each coefficient. -/
theorem boundaryAdjustedLSC_ifiss_inv_bounds (t : v → ℝ) (ht : ∀ i, 0 < t i)
    (tag : v → Bool) (F : Matrix v v ℝ) (hF : F.PosDef)
    (B : Matrix p v ℝ) (hB : Function.Injective Bᵀ.mulVec)
    (hlo : ∀ x, energy (diagonal t) x ≤ energy F x)
    (hhi : ∀ x, energy F x ≤ 3 * energy (diagonal t) x) :
    let T := diagonal t
    let W := leastSquaresCommutatorBoundaryWeight T tag (1 / 10)
    let P := boundaryAdjustedLeastSquaresCommutator T F W B
    let S := pressureDivergenceLaplacian F B
    IsUnit P ∧ (∀ x, (1 / 12) * energy S⁻¹ x ≤ energy P⁻¹ x) ∧
      ∀ x y, (y ⬝ᵥ (P⁻¹ *ᵥ x)) ^ 2 ≤ 36 * energy S⁻¹ y * energy S⁻¹ x := by
  intro T W P S
  let M : Matrix v v ℝ := diagonal (fun i => t i / (if tag i then (1 / 10 : ℝ) else 1))
  obtain ⟨hM, hMW, _, _, _⟩ := boundaryLift_metric t ht tag
    (show 0 < (1 / 10 : ℝ) by norm_num) (by norm_num)
  change M⁻¹ = W at hMW
  have hT : T.PosDef := posDef_diagonal_iff.mpr ht
  have hS : S.PosDef := pressureDivergenceLaplacian_posDef_of_injective hF B hB
  let G₀ := pressureDivergenceLaplacian T B
  let Ge := pressureDivergenceLaplacian M B
  have hG₀ : G₀.PosDef := pressureDivergenceLaplacian_posDef_of_injective hT B hB
  have hGe : Ge.PosDef := pressureDivergenceLaplacian_posDef_of_injective hM B hB
  have hGeq : Ge = B * W * Bᵀ := by rw [show Ge = B * M⁻¹ * Bᵀ from rfl, hMW]
  let J₀ := T⁻¹ * Bᵀ * G₀⁻¹
  let Je := M⁻¹ * Bᵀ * Ge⁻¹
  let R := J₀ᵀ * F * Je
  have h0 (q : p → ℝ) : J₀ *ᵥ q = weightedDivergenceLift T B q := by
    simp only [J₀, weightedDivergenceLift, ← mulVec_mulVec]; rfl
  have he (q : p → ℝ) : Je *ᵥ q = weightedDivergenceLift M B q := by
    simp only [Je, weightedDivergenceLift, ← mulVec_mulVec]; rfl
  have hlow (q : p → ℝ) : (1 / 12) * energy S⁻¹ q ≤ energy R q := by
    let u := J₀ *ᵥ q
    let y := Je *ᵥ q
    have hu : B *ᵥ u = q := by
      change B *ᵥ (J₀ *ᵥ q) = q
      rw [h0]
      exact boundaryLift_constraint T B hG₀.isUnit q
    have hy : B *ᵥ y = q := by
      change B *ᵥ (Je *ᵥ q) = q
      rw [he]
      exact boundaryLift_constraint M B hGe.isUnit q
    have hd : B *ᵥ (y - u) = 0 := by rw [mulVec_sub, hy, hu, sub_self]
    have ho : (y - u) ⬝ᵥ (T *ᵥ u) = 0 := by
      change (y - u) ⬝ᵥ (T *ᵥ (J₀ *ᵥ q)) = 0
      rw [h0]
      exact boundaryLift_orthogonal hT B q hd
    have hp : u ⬝ᵥ (T *ᵥ y) = energy T u := by
      have hTt : Tᵀ = T := diagonal_transpose _
      rw [sub_dotProduct, sub_eq_zero] at ho
      calc
        _ = u ⬝ᵥ (Tᵀ *ᵥ y) := by rw [hTt]
        _ = y ⬝ᵥ (T *ᵥ u) := dotProduct_transpose_mulVec _ _ _
        _ = _ := ho
    have hyu : energy T y ≤ (49 / 16) * energy T u := by
      simpa only [y, u, h0, he] using boundaryLift_ifiss_energy t ht tag B hB q
    have hmin := (weightedDivergenceLift_min_energy hF B hB q).2 u hu
    rw [(weightedDivergenceLift_min_energy hF B hB q).1] at hmin
    have hpair := boundary_centered_pair hT hF u y hlo hhi hp hyu
    rw [show energy R q = u ⬝ᵥ (F *ᵥ y) from boundaryLift_matrix_pair J₀ Je F q q]
    linarith only [hmin, hpair, hhi u]
  have hR : IsUnit R := isUnit_of_posDef_hermitianPart (by
    apply (posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos _).mpr
    intro q hq
    simp only [star_trivial, RCLike.re_to_real]
    have hs := hS.inv.dotProduct_mulVec_pos hq
    simp only [star_trivial] at hs
    exact (mul_pos (by norm_num) hs).trans_le (hlow q))
  let C := B * T⁻¹ * F * W * Bᵀ
  have hRt : R = G₀⁻¹ * C * Ge⁻¹ := by
    have htT : T⁻¹ᵀ = T⁻¹ := boundaryInv_transpose hT
    have htG : G₀⁻¹ᵀ = G₀⁻¹ := boundaryInv_transpose hG₀
    simp only [R, J₀, Je, C, transpose_mul, transpose_transpose, htT, htG, hMW,
      Matrix.mul_assoc]
  have hC : IsUnit C := by
    rw [hRt] at hR
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hR)
  have hP : IsUnit P :=
    ((hGeq ▸ hGe.isUnit).mul (isUnit_nonsing_inv_iff.mpr hC)).mul hG₀.isUnit
  have hRinv : P⁻¹ = R := by
    rw [boundaryAdjustedLSC_inv T F W B hG₀.isUnit (hGeq ▸ hGe.isUnit) hC, hRt, hGeq]
  refine ⟨hP, fun q => ?_, fun x y => ?_⟩
  · rw [hRinv]
    exact hlow q
  · have hlift (q : p → ℝ) : energy T (J₀ *ᵥ q) ≤ energy S⁻¹ q := by
      let z := weightedDivergenceLift F B q
      have hz : B *ᵥ z = q := boundaryLift_constraint F B hS.isUnit q
      rw [h0, ← (weightedDivergenceLift_min_energy hF B hB q).1]
      exact ((weightedDivergenceLift_min_energy hT B hB q).2 z hz).trans (hlo z)
    have hyu : energy T (Je *ᵥ x) ≤ (49 / 16) * energy T (J₀ *ᵥ x) := by
      simpa only [h0, he] using boundaryLift_ifiss_energy t ht tag B hB x
    have h₁ : energy F (J₀ *ᵥ y) ≤ 3 * energy S⁻¹ y :=
      (hhi _).trans (mul_le_mul_of_nonneg_left (hlift y) (by norm_num))
    have h₂ : energy F (Je *ᵥ x) ≤ 12 * energy S⁻¹ x := by
      have h := mul_le_mul_of_nonneg_left
        (hyu.trans (mul_le_mul_of_nonneg_left (hlift x) (by norm_num))) (by norm_num : (0 : ℝ) ≤ 3)
      have hnon : 0 ≤ energy S⁻¹ x := by
        simpa only [star_trivial] using hS.inv.posSemidef.dotProduct_mulVec_nonneg x
      linarith only [hhi (Je *ᵥ x), h, hnon]
    have hnon₁ : 0 ≤ energy S⁻¹ y := by
      simpa only [star_trivial] using hS.inv.posSemidef.dotProduct_mulVec_nonneg y
    have hnon₂ : 0 ≤ energy F (Je *ᵥ x) := by
      simpa only [star_trivial] using hF.posSemidef.dotProduct_mulVec_nonneg (Je *ᵥ x)
    rw [hRinv, show R = J₀ᵀ * F * Je from rfl, boundaryLift_matrix_pair]
    calc
      _ ≤ energy F (J₀ *ᵥ y) * energy F (Je *ᵥ x) :=
        hF.posSemidef.sq_dotProduct_mulVec_le _ _
      _ ≤ (3 * energy S⁻¹ y) * (12 * energy S⁻¹ x) :=
        mul_le_mul h₁ h₂ hnon₂ (mul_nonneg (by norm_num) hnon₁)
      _ = _ := by ring

end

end ElmanSilvesterWathen.Chapter09
