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
  intro T W Pₑ P₀ S
  let δ := ε⁻¹ - 1
  let M : Matrix v v ℝ := diagonal (fun i => t i / (if tag i then ε else 1))
  obtain ⟨hM, hMW, hδ, hE, hEu⟩ := boundaryLift_metric t ht tag hε hε₁
  have hT : T.PosDef := posDef_diagonal_iff.mpr ht
  have hκ₀ : 0 ≤ κ := zero_le_one.trans hκ
  have hΛ : 0 ≤ κ * η := mul_nonneg hκ₀ hη.le
  have hδeq : ε * δ = 1 - ε := by dsimp only [δ]; rw [mul_sub, mul_inv_cancel₀ hε.ne', mul_one]
  have hdif : 1 - ε ≤ δ := hδeq ▸ (mul_le_of_le_one_left hδ hε₁)
  have hmargin : (1 - ε) * (κ * η) < η := by
    calc
      _ ≤ δ * (κ * η) := mul_le_mul_of_nonneg_right hdif hΛ
      _ = (κ * δ) * η := by ring
      _ < 1 * η := mul_lt_mul_of_pos_right hsmall hη
      _ = _ := one_mul _
  have hnt (x : v → ℝ) : 0 ≤ energy T x := by
    simpa only [star_trivial] using hT.posSemidef.dotProduct_mulVec_nonneg x
  have hnf (x : v → ℝ) : 0 ≤ energy F x := by
    simpa only [star_trivial] using hF.posSemidef.dotProduct_mulVec_nonneg x
  have hcont (x y : v → ℝ) : (y ⬝ᵥ (F *ᵥ x)) ^ 2 ≤
      (κ * η) ^ 2 * energy T x * energy T y := by
    calc
      _ ≤ energy F y * energy F x := hF.posSemidef.sq_dotProduct_mulVec_le y x
      _ ≤ ((κ * η) * energy T y) * ((κ * η) * energy T x) :=
        mul_le_mul (hhi y) (hhi x) (hnf x) (mul_nonneg hΛ (hnt y))
      _ = _ := by ring
  obtain ⟨hGe, hCe, hPe⟩ :=
    boundaryAdjustedLSC_factors_of_small_weight_change t ht tag hε hε₁ F B hB
      hΛ hmargin hlo hcont
  have hpos (x : v → ℝ) (hx : x ≠ 0) : 0 < energy F x := by
    simpa only [star_trivial] using hF.dotProduct_mulVec_pos hx
  obtain ⟨hG₀, hC₀, _⟩ := leastSquaresCommutator_factors_of_injective hT B hB hpos
  let G₀ := pressureDivergenceLaplacian T B
  let Ge := pressureDivergenceLaplacian M B
  have hGeq : Ge = B * W * Bᵀ := by rw [show Ge = B * M⁻¹ * Bᵀ from rfl, hMW]
  have hS : S.PosDef := pressureDivergenceLaplacian_posDef_of_injective hF B hB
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
    let x := weightedDivergenceLift F B q
    have hx : B *ᵥ x = q := boundaryLift_constraint F B hS.isUnit q
    have hmin := (weightedDivergenceLift_min_energy hT B hB q).2 x hx
    rw [h0, ← (weightedDivergenceLift_min_energy hF B hB q).1]
    exact (mul_le_mul_of_nonneg_left hmin hη.le).trans (hlo x)
  refine ⟨hPe, fun x y => ?_⟩
  let d := Je *ᵥ x - J₀ *ᵥ x
  have hd : energy T d ≤ δ ^ 2 * energy T (J₀ *ᵥ x) := by
    simpa only [d, he, h0] using weightedDivergenceLift_perturbation hT hM B hB hδ hE hEu x
  have hFy : energy F (J₀ *ᵥ y) ≤ κ * energy S⁻¹ y := by
    calc
      _ ≤ (κ * η) * energy T (J₀ *ᵥ y) := hhi _
      _ = κ * (η * energy T (J₀ *ᵥ y)) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlift y) hκ₀
  have hFd : energy F d ≤ (κ * δ ^ 2) * energy S⁻¹ x := by
    calc
      _ ≤ (κ * η) * energy T d := hhi _
      _ ≤ (κ * η) * (δ ^ 2 * energy T (J₀ *ᵥ x)) := mul_le_mul_of_nonneg_left hd hΛ
      _ = (κ * δ ^ 2) * (η * energy T (J₀ *ᵥ x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlift x) (mul_nonneg hκ₀ (sq_nonneg _))
  rw [hRe, hR₀, sub_mulVec, dotProduct_sub, boundaryLift_matrix_pair, boundaryLift_matrix_pair]
  rw [← dotProduct_sub, ← mulVec_sub]
  change ((J₀ *ᵥ y) ⬝ᵥ (F *ᵥ d)) ^ 2 ≤ _
  calc
    _ ≤ energy F (J₀ *ᵥ y) * energy F d := hF.posSemidef.sq_dotProduct_mulVec_le _ _
    _ ≤ (κ * energy S⁻¹ y) * ((κ * δ ^ 2) * energy S⁻¹ x) :=
      mul_le_mul hFy hFd (hnf _) (mul_nonneg hκ₀ (by
        simpa only [star_trivial] using hS.inv.posSemidef.dotProduct_mulVec_nonneg y))
    _ = _ := by dsimp only [δ]; ring

end

end ElmanSilvesterWathen.Chapter09
