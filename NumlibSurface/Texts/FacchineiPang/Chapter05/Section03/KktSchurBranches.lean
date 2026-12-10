/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.SelectedSchur
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.KktAffineSolvability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.KktCriticalSigns
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.KktDeterminantBranches

/-!
# KKT Schur complements and the original solution branch
-/

open Complementarity Complementarity.KKT Constrained Matrix

namespace FacchineiPang.Chapter05

variable {n e m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "κ" => (Fin n ⊕ Fin e)
local notation "ι" => Fin m

private theorem constraintRows_independent_of_selectedDet_ne_zero
    (Q : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin e) (Fin n) ℝ)
    (C : Matrix ι (Fin n) ℝ) (S : Finset ι)
    (hd : selectedDet (KKT.saddleMatrix Q B C) S ≠ 0) :
    LinearIndependent ℝ (constraintRows B C S).row := by
  let A := constraintRows B C S
  let M := Matrix.fromBlocks Q Aᵀ (-A) 0
  have hM : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact (selectedDet_eq_bordered Q B C S) ▸ hd
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc' : Aᵀ *ᵥ c = 0 := by
    funext j
    have hj := congrFun hc j
    simpa only [A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
      Matrix.transpose_apply, mulVec, dotProduct, mul_comm] using hj
  have hker : M *ᵥ Sum.elim (0 : Fin n → ℝ) c = 0 := by
    change Matrix.fromBlocks Q Aᵀ (-A) 0 *ᵥ Sum.elim (0 : Fin n → ℝ) c = 0
    rw [Matrix.fromBlocks_mulVec]
    simp [hc']
  have hv := (Matrix.mulVec_injective_iff_isUnit.mpr hM)
    (hker.trans (Matrix.mulVec_zero M).symm)
  exact congrFun hv (Sum.inr i)

/-- **Corollary 5.3.22** of [facchinei2003finite] for the original KKT system.
The first block retains the primal and equality coordinates and the
positive multipliers. The degenerate block uses the inactive-sign
convention of the slack field, so the products in (c) are nonnegative.
Continuity of the base mixed field admits constant shifts as perturbations
in the strong stability definition. -/
theorem corollary_5_3_22
    {F : E → E} {h : Fin e → E → ℝ} {g : ι → E → ℝ} {x : E}
    {μ : Fin e → ℝ} {l : ι → ℝ} (hz : IsVIKKTPoint F h g x μ l)
    (hF : ContDiffAt ℝ 1 F x) (hh : ∀ i, ContDiffAt ℝ 2 (h i) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hc : Continuous (mixedComplementarityField (freeField F h g) (slackField g))) :
    let P := positive (fun i => g i x) l
    let Z := biactive (fun i => g i x) l
    let G := indexSet κ P
    let W := Z.map (Function.Embedding.inr : ι ↪ κ ⊕ ι)
    let Q := Matrix.toEuclideanLin.symm
      (fderiv ℝ (fun y => vectorLagrangian F h g y μ l) x).toLinearMap
    let A := KKT.saddleMatrix Q (gradientRows h x) (gradientRows g x)
    let B : Matrix G G ℝ := A.submatrix Subtype.val Subtype.val
    let D : Matrix W G ℝ := -(A.submatrix Subtype.val Subtype.val)
    let U : Matrix G W ℝ := A.submatrix Subtype.val Subtype.val
    let a := IsVIStronglyStableSolution mixedComplementarityOrthant
      (mixedComplementarityField (freeField F h g) (slackField g)) (pack x μ l)
    let b := IsUnit B ∧ ∀ S : Finset W,
      0 < ((D * B⁻¹ * U).submatrix (Subtype.val : S → W) Subtype.val).det
    let c := ∀ (v : G → ℝ) (w : W → ℝ), B *ᵥ v + U *ᵥ w = 0 →
      (∀ i, 0 ≤ w i * (D *ᵥ v) i) → v = 0 ∧ w = 0
    let d := ∀ (q : G → ℝ) (r : W → ℝ), ∃! p : (G → ℝ) × (W → ℝ),
      q + B *ᵥ p.1 + U *ᵥ p.2 = 0 ∧ ∀ i,
        0 ≤ p.2 i ∧ r i + (D *ᵥ p.1) i ≤ 0 ∧ p.2 i * (r i + (D *ᵥ p.1) i) = 0
    (a ↔ b) ∧ (b ↔ c) ∧ (b ↔ d) ∧ (a → IsLICQPoint h g x) := by
  classical
  dsimp only
  let P := positive (fun i => g i x) l
  let Z := biactive (fun i => g i x) l
  let G := indexSet κ P
  let W := Z.map (Function.Embedding.inr : ι ↪ κ ⊕ ι)
  let Q := Matrix.toEuclideanLin.symm
    (fderiv ℝ (fun y => vectorLagrangian F h g y μ l) x).toLinearMap
  let A := KKT.saddleMatrix Q (gradientRows h x) (gradientRows g x)
  let B : Matrix G G ℝ := A.submatrix Subtype.val Subtype.val
  let D : Matrix W G ℝ := -(A.submatrix Subtype.val Subtype.val)
  let U : Matrix G W ℝ := A.submatrix Subtype.val Subtype.val
  have hPZ : Disjoint P Z := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    have hp := (show g i x = 0 ∧ 0 < l i by simpa [P, positive] using hi).2
    have hzero := And.right (show g i x = 0 ∧ l i = 0 by simpa [Z, biactive] using hj)
    exact hp.ne' hzero
  have hWW : A.submatrix (Subtype.val : W → κ ⊕ ι) (Subtype.val : W → κ ⊕ ι) = 0 := by
    ext i j
    obtain ⟨i', _, hi⟩ := Finset.mem_map.mp i.property
    obtain ⟨j', _, hj⟩ := Finset.mem_map.mp j.property
    change A i.val j.val = 0
    rw [← hi, ← hj]
    rfl
  have hSchur : A.principalSchur G W = D * B⁻¹ * U := by
    simp only [Matrix.principalSchur, hWW, zero_sub, B, D, U, Matrix.neg_mul]
  have hsig := corollary_5_3_22_a_iff_selected_determinants hz hF hh hg hc
  dsimp only at hsig
  have hsr := selectedDet_products_iff_principalSchur A P Z hPZ
  dsimp only at hsr
  change (∀ J ⊆ Z, 0 < selectedDet A P * selectedDet A (P ∪ J)) ↔
    (IsUnit B ∧ ∀ S : Finset W,
      0 < ((A.principalSchur G W).submatrix (Subtype.val : S → W) Subtype.val).det) at hsr
  rw [hSchur] at hsr
  refine ⟨hsig.trans hsr, corollary_5_3_22_b_iff_corrected_c B D U,
    corollary_5_3_22_b_iff_d B D U, fun hs => ?_⟩
  have hp := hsig.mp hs Z Finset.Subset.rfl
  exact (linearIndependent_constraintRows_iff_isLICQPoint hz).mp
    (constraintRows_independent_of_selectedDet_ne_zero Q (gradientRows h x)
      (gradientRows g x) (P ∪ Z) (right_ne_zero_of_mul hp.ne'))

end FacchineiPang.Chapter05
