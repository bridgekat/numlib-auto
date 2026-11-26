/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.LeastSquaresCommutatorSpectrum

/-!
# Variational comparison for the least-squares commutator Schur inverse

For symmetric positive definite momentum, the exact inverse Schur energy
minimizes momentum energy over velocities with prescribed divergence.
The inverse LSC energy evaluates that same energy on the minimum lift
in the velocity weight from (9.45).
-/

open Matrix

namespace ElmanSilvesterWathen.Chapter09

noncomputable section

variable {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]

local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

/-- The weighted minimum-energy lift of a prescribed divergence. -/
def weightedDivergenceLift (A : Matrix v v ℝ) (B : Matrix p v ℝ) (q : p → ℝ) : v → ℝ :=
  A⁻¹ *ᵥ (Bᵀ *ᵥ ((pressureDivergenceLaplacian A B)⁻¹ *ᵥ q))

private theorem weightedDivergenceLift_constraint (A : Matrix v v ℝ) (B : Matrix p v ℝ)
    (hG : IsUnit (pressureDivergenceLaplacian A B)) (q : p → ℝ) :
    B *ᵥ weightedDivergenceLift A B q = q := by
  rw [weightedDivergenceLift, mulVec_mulVec, mulVec_mulVec]
  change pressureDivergenceLaplacian A B *ᵥ ((pressureDivergenceLaplacian A B)⁻¹ *ᵥ q) = q
  exact mulVec_nonsing_inv_mulVec hG q

/-- The minimum lift realizes the quadratic form of the inverse Schur
matrix. Every velocity with the same divergence has at least this energy. -/
theorem weightedDivergenceLift_min_energy {A : Matrix v v ℝ} (hA : A.PosDef)
    (B : Matrix p v ℝ) (hB : Function.Injective Bᵀ.mulVec) (q : p → ℝ) :
    let u := weightedDivergenceLift A B q
    energy A u = energy (pressureDivergenceLaplacian A B)⁻¹ q ∧
      ∀ y : v → ℝ, B *ᵥ y = q → energy A u ≤ energy A y := by
  intro u
  let G := pressureDivergenceLaplacian A B
  have hG : G.PosDef := pressureDivergenceLaplacian_posDef_of_injective hA B hB
  have hu : B *ᵥ u = q := weightedDivergenceLift_constraint A B hG.isUnit q
  have hAu : A *ᵥ u = Bᵀ *ᵥ (G⁻¹ *ᵥ q) := mulVec_nonsing_inv_mulVec hA.isUnit _
  refine ⟨?_, ?_⟩
  · rw [hAu, dotProduct_transpose_mulVec, hu, dotProduct_comm]
  · intro y hy
    let z := y - u
    have hz : B *ᵥ z = 0 := by rw [show z = y - u from rfl, mulVec_sub, hy, hu, sub_self]
    have hzAu : z ⬝ᵥ (A *ᵥ u) = 0 := by
      rw [hAu, dotProduct_transpose_mulVec, hz, dotProduct_zero]
    have hsym : Aᵀ = A := by
      simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.isHermitian
    have huAz : u ⬝ᵥ (A *ᵥ z) = 0 := by
      rw [← hsym, dotProduct_transpose_mulVec, dotProduct_comm]
      simpa only [transpose_transpose, hsym, dotProduct_comm] using hzAu
    have hn : 0 ≤ energy A z := by
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg z
    have hyz : y = u + z := by dsimp only [z]; abel
    calc
      energy A u ≤ energy A u + energy A z := le_add_of_nonneg_right hn
      _ = energy A y := by
        rw [hyz, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hzAu, huAz,
          zero_add, add_zero]

private theorem transpose_inv_eq_of_posDef {i : Type*} [Fintype i] [DecidableEq i]
    {A : Matrix i i ℝ} (hA : A.PosDef) : A⁻¹ᵀ = A⁻¹ := by
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.inv.isHermitian

set_option maxHeartbeats 1000000 in
-- Use the two weighted lifts on the same gauged pressure carrier.
/-- For SPD momentum and velocity weight, the inverse LSC Schur factor
is the momentum energy of the lift in the velocity weight. Its quadratic
form lies between the exact inverse Schur form and `κ` times that form
when the momentum energy lies between `η` and `κ η` times the weight. -/
theorem leastSquaresCommutator_inv_compare_schur
    {F T : Matrix v v ℝ} (hF : F.PosDef) (hT : T.PosDef)
    (B : Matrix p v ℝ) (hB : Function.Injective Bᵀ.mulVec) {η κ : ℝ}
    (hη : 0 ≤ η) (hκ : 0 ≤ κ) (hlo : ∀ x, η * energy T x ≤ energy F x)
    (hhi : ∀ x, energy F x ≤ (κ * η) * energy T x) :
    let P := leastSquaresCommutatorPreconditioner T F B
    let S := pressureDivergenceLaplacian F B
    P⁻¹.PosDef ∧ ∀ q : p → ℝ, energy S⁻¹ q ≤ energy P⁻¹ q ∧
      energy P⁻¹ q ≤ κ * energy S⁻¹ q := by
  intro P S
  let G := pressureDivergenceLaplacian T B
  let C := pressureCommutatorCompressed T F B
  let D := T⁻¹ * Bᵀ
  have hG : G.PosDef := pressureDivergenceLaplacian_posDef_of_injective hT B hB
  have hS : S.PosDef := pressureDivergenceLaplacian_posDef_of_injective hF B hB
  have hD : Function.Injective D.mulVec := by
    intro a b hab
    apply hB
    apply (mulVec_injective_iff_isUnit.mpr hT.inv.isUnit)
    simpa only [D, ← mulVec_mulVec] using hab
  have hCeq : C = Dᴴ * F * D := by
    simp only [D, C, pressureCommutatorCompressed, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, transpose_transpose, transpose_inv_eq_of_posDef hT, Matrix.mul_assoc]
  have hC : C.PosDef := hCeq ▸ hF.conjTranspose_mul_mul_same hD
  have hPinv : P⁻¹ = G⁻¹ * C * G⁻¹ :=
    leastSquaresCommutatorPreconditioner_inv T F B hG.isUnit hC.isUnit
  have hPpos : P⁻¹.PosDef := by
    rw [hPinv]
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_inv_eq_of_posDef hG] using
      hC.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hG.inv.isUnit)
  refine ⟨hPpos, fun q => ?_⟩
  let x := weightedDivergenceLift F B q
  let y := weightedDivergenceLift T B q
  have hx : B *ᵥ x = q := weightedDivergenceLift_constraint F B hS.isUnit q
  have hy : B *ᵥ y = q := weightedDivergenceLift_constraint T B hG.isUnit q
  have hFmin := weightedDivergenceLift_min_energy hF B hB q
  have hTmin := weightedDivergenceLift_min_energy hT B hB q
  have hPenergy : energy P⁻¹ q = energy F y := by
    have heq : P⁻¹ = G⁻¹ * C * G⁻¹ᵀ := by
      rw [transpose_inv_eq_of_posDef hG, hPinv]
    rw [heq, lscCompression_pair, transpose_inv_eq_of_posDef hG,
      pressureCommutatorCompressed_pair hT F B]
    rfl
  rw [hPenergy, ← hFmin.1]
  refine ⟨hFmin.2 y hy, ?_⟩
  calc
    energy F y ≤ (κ * η) * energy T y := hhi y
    _ = κ * (η * energy T y) := mul_assoc _ _ _
    _ ≤ κ * (η * energy T x) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hTmin.2 x hx) hη) hκ
    _ ≤ κ * energy F x := mul_le_mul_of_nonneg_left (hlo x) hκ

end

end ElmanSilvesterWathen.Chapter09
