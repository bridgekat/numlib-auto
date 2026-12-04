/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.PosDef
import Numlib.LinearAlgebra.Matrix.BorderedSchurSigns
import Numlib.LinearAlgebra.Matrix.NonsingularInverse
import Numlib.LinearAlgebra.Matrix.PrincipalSchurSigns

/-!
# Positivity on the mandatory KKT nullspace
-/

namespace Matrix

variable {n κ ι : Type*} [Fintype n] [Fintype κ] [Fintype ι]

private theorem symmetric_pairing {Q : Matrix n n ℝ} (hQ : Qᵀ = Q) (v w : n → ℝ) :
    v ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ (Q *ᵥ v) := by
  rw [← hQ, dotProduct_transpose_mulVec, hQ, dotProduct_comm]

private theorem dotProduct_self_pos {v : n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

private theorem posDef_of_symmetric_sign {C : Matrix ι ι ℝ} (hC : Cᵀ = C)
    (hs : ∀ v : ι → ℝ, v ≠ 0 → ∃ i, 0 < v i * (C *ᵥ v) i) : C.PosDef := by
  classical
  have hH : C.IsHermitian := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hC
  apply hH.posDef_iff_eigenvalues_pos.mpr
  intro i
  let v : ι → ℝ := WithLp.ofLp (hH.eigenvectorBasis i)
  have hv : v ≠ 0 := by
    intro he
    exact hH.eigenvectorBasis.toBasis.ne_zero i (WithLp.ofLp_injective 2 he)
  obtain ⟨j, hj⟩ := hs v hv
  have he := congrFun (hH.mulVec_eigenvectorBasis i) j
  change (C *ᵥ v) j = hH.eigenvalues i * v j at he
  rw [he, mul_left_comm] at hj
  exact pos_of_mul_pos_left hj (mul_self_nonneg _)

private theorem zero_pairing_of_quadratic_ge {Q : Matrix n n ℝ} (hQ : Qᵀ = Q)
    {v w : n → ℝ} (hv : v ⬝ᵥ (Q *ᵥ v) = 0)
    (hw : 0 ≤ w ⬝ᵥ (Q *ᵥ w))
    (h : ∀ t : ℝ, 0 ≤ (v + t • w) ⬝ᵥ (Q *ᵥ (v + t • w))) :
    v ⬝ᵥ (Q *ᵥ w) = 0 := by
  let b := v ⬝ᵥ (Q *ᵥ w)
  let a := w ⬝ᵥ (Q *ᵥ w)
  have ha : 0 ≤ a := hw
  have hd : 0 < a + 1 := by linarith
  have hz := h (-b / (a + 1))
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, hv, symmetric_pairing hQ w v, smul_eq_mul] at hz
  change 0 ≤ 0 + -b / (a + 1) * b +
    (-b / (a + 1) * (b + -b / (a + 1) * a)) at hz
  have he : 0 + -b / (a + 1) * b + (-b / (a + 1) * (b +
      -b / (a + 1) * a)) = -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
    field_simp
    ring
  rw [he] at hz
  by_contra! hb
  have hp : 0 < b ^ 2 * (a + 2) := mul_pos (sq_pos_of_ne_zero hb) (by linarith)
  exact (not_lt_of_ge hz) (div_neg_of_neg_of_pos (neg_neg_of_pos hp) (pow_pos hd _))

private theorem bordered_mulVec_eq {j : Type*} [Fintype j]
    (Q : Matrix n n ℝ) (A : Matrix j n ℝ) (r v : n → ℝ) (z : j → ℝ) :
    fromBlocks Q Aᵀ (-A) 0 *ᵥ Sum.elim v z = Sum.elim r 0 ↔
      Q *ᵥ v + Aᵀ *ᵥ z = r ∧ A *ᵥ v = 0 := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_eq_iff]
  simp [neg_mulVec]

/-- A symmetric Lagrangian block which is copositive on the critical cone
is positive definite on the mandatory constraint nullspace if its
homogeneous bordered sign test has only the trivial solution. -/
theorem nullspace_positive_of_symmetric_copositive_of_bordered_sign
    {Q : Matrix n n ℝ} {T : Matrix κ n ℝ} {U : Matrix ι n ℝ} (hQ : Qᵀ = Q)
    (hCop : ∀ v, T *ᵥ v = 0 → (∀ i, (U *ᵥ v) i ≤ 0) → 0 ≤ v ⬝ᵥ (Q *ᵥ v))
    (hSign : ∀ (v : n → ℝ) (μ : κ → ℝ) (l : ι → ℝ),
      Q *ᵥ v + Tᵀ *ᵥ μ + Uᵀ *ᵥ l = 0 → T *ᵥ v = 0 →
      (∀ i, 0 ≤ l i * (U *ᵥ v) i) → v = 0 ∧ μ = 0 ∧ l = 0) :
    ∀ v, T *ᵥ v = 0 → v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v) := by
  classical
  let V : Matrix (κ ⊕ ι) n ℝ := Matrix.of fun i => i.elim T U
  have hV (v : n → ℝ) : V *ᵥ v = Sum.elim (T *ᵥ v) (U *ᵥ v) := by
    funext i
    cases i <;> rfl
  have hVt (μ : κ → ℝ) (l : ι → ℝ) : Vᵀ *ᵥ Sum.elim μ l = Tᵀ *ᵥ μ + Uᵀ *ᵥ l := by
    funext i
    simp only [V, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
    rfl
  let B := fromBlocks Q Tᵀ (-T) 0
  let A := fromBlocks Q Vᵀ (-V) 0
  have hB : IsUnit B := by
    apply mulVec_injective_iff_isUnit.mp
    apply (LinearMap.ker_eq_bot (f := Matrix.mulVecLin B)).mp
    rw [LinearMap.ker_eq_bot']
    intro y hy
    change B *ᵥ y = 0 at hy
    let v := y ∘ Sum.inl
    let μ := y ∘ Sum.inr
    have hy' : B *ᵥ Sum.elim v μ = Sum.elim (0 : n → ℝ) 0 := by
      simpa only [v, μ, Sum.elim_comp_inl_inr, Sum.elim_zero_zero] using hy
    obtain ⟨h₁, h₂⟩ := (bordered_mulVec_eq Q T 0 v μ).mp hy'
    obtain ⟨hv, hμ, _⟩ := hSign v μ 0 (by simpa using h₁) h₂ (by simp)
    rw [← Sum.elim_comp_inl_inr y]
    change Sum.elim v μ = 0
    rw [hv, hμ, Sum.elim_zero_zero]
  have hA : IsUnit A := by
    apply mulVec_injective_iff_isUnit.mp
    apply (LinearMap.ker_eq_bot (f := Matrix.mulVecLin A)).mp
    rw [LinearMap.ker_eq_bot']
    intro y hy
    change A *ᵥ y = 0 at hy
    let v := y ∘ Sum.inl
    let μ := y ∘ (Sum.inr ∘ Sum.inl)
    let l := y ∘ (Sum.inr ∘ Sum.inr)
    have hy' : A *ᵥ Sum.elim v (Sum.elim μ l) = Sum.elim (0 : n → ℝ) 0 := by
      have hyy : Sum.elim v (Sum.elim μ l) = y := by
        funext i
        rcases i with i | i | i <;> rfl
      rw [hyy, Sum.elim_zero_zero]
      exact hy
    obtain ⟨h₁, h₂⟩ := (bordered_mulVec_eq Q V 0 v (Sum.elim μ l)).mp hy'
    rw [hVt] at h₁
    rw [hV, ← Sum.elim_zero_zero, Sum.elim_eq_iff] at h₂
    obtain ⟨hv, hμ, hl⟩ := hSign v μ l (by rw [add_assoc]; exact h₁) h₂.1
      (by simp [h₂.2])
    funext i
    rcases i with i | i | i
    · exact congrFun hv i
    · exact congrFun hμ i
    · exact congrFun hl i
  let R : Matrix n ι ℝ := (B⁻¹).submatrix Sum.inl Sum.inl * Uᵀ
  let C := U * R
  have hR (l : ι → ℝ) : ∃ μ, Q *ᵥ (R *ᵥ l) + Tᵀ *ᵥ μ = Uᵀ *ᵥ l ∧
      T *ᵥ (R *ᵥ l) = 0 := by
    let y := B⁻¹ *ᵥ Sum.elim (Uᵀ *ᵥ l) 0
    have hY : B *ᵥ y = Sum.elim (Uᵀ *ᵥ l) 0 := mulVec_nonsing_inv_mulVec hB _
    have hy : y ∘ Sum.inl = R *ᵥ l := by
      dsimp only [R]
      rw [← mulVec_mulVec]
      change (B⁻¹ *ᵥ Sum.elim (Uᵀ *ᵥ l) 0) ∘ Sum.inl =
        (B⁻¹).submatrix Sum.inl Sum.inl *ᵥ (Uᵀ *ᵥ l)
      conv_lhs => rw [← fromBlocks_toBlocks B⁻¹, fromBlocks_mulVec]
      simp [toBlocks₁₁]
      rfl
    rw [← Sum.elim_comp_inl_inr y] at hY
    exact ⟨y ∘ Sum.inr, hy ▸ (bordered_mulVec_eq Q T _ (y ∘ Sum.inl) (y ∘ Sum.inr)).mp hY⟩
  have hPair (v : n → ℝ) (hv : T *ᵥ v = 0) (l : ι → ℝ) :
      v ⬝ᵥ (Q *ᵥ (R *ᵥ l)) = (U *ᵥ v) ⬝ᵥ l := by
    obtain ⟨μ, hμ, _⟩ := hR l
    have he := congrArg (fun w => v ⬝ᵥ w) hμ
    rw [dotProduct_add, dotProduct_transpose_mulVec, hv, dotProduct_zero, add_zero,
      dotProduct_transpose_mulVec, dotProduct_comm l (U *ᵥ v)] at he
    exact he
  have hCC : Cᵀ = C := by
    ext i j
    have he := (hPair (R *ᵥ Pi.single i 1) (hR _).choose_spec.2 (Pi.single j 1)).symm.trans
      ((symmetric_pairing hQ _ _).trans
        (hPair (R *ᵥ Pi.single j 1) (hR _).choose_spec.2 (Pi.single i 1)))
    rw [mulVec_mulVec, mulVec_mulVec] at he
    simpa only [C, Matrix.transpose_apply, dotProduct_single_one, mulVec_single_one,
      col_apply] using he
  have hCs : ∀ v : ι → ℝ, v ≠ 0 → ∃ i, 0 < v i * (C *ᵥ v) i := by
    intro l hl
    by_contra! hn
    obtain ⟨μ, hμ, hTμ⟩ := hR l
    have h₁ : Q *ᵥ (-(R *ᵥ l)) + Tᵀ *ᵥ (-μ) + Uᵀ *ᵥ l = 0 := by
      rw [mulVec_neg, mulVec_neg, ← neg_add, hμ, neg_add_cancel]
    have h₂ : T *ᵥ (-(R *ᵥ l)) = 0 := by rw [mulVec_neg, hTμ, neg_zero]
    have h₃ (i : ι) : 0 ≤ l i * (U *ᵥ (-(R *ᵥ l))) i := by
      rw [mulVec_neg, Pi.neg_apply, mul_neg, neg_nonneg, mulVec_mulVec]
      exact hn i
    exact hl (hSign (-(R *ᵥ l)) (-μ) l h₁ h₂ h₃).2.2
  have hC : C.PosDef := posDef_of_symmetric_sign hCC hCs
  have hFull : ∀ v, T *ᵥ v = 0 → U *ᵥ v = 0 → v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v) := by
    intro v hvT hvU hv
    have hv₀ := hCop v hvT (fun i => by rw [hvU, Pi.zero_apply])
    by_contra! hnp
    have he := le_antisymm hnp hv₀
    let y := A⁻¹ *ᵥ Sum.elim v 0
    let w := y ∘ Sum.inl
    let μ := y ∘ Sum.inr
    have hY : A *ᵥ y = Sum.elim v 0 := mulVec_nonsing_inv_mulVec hA _
    rw [← Sum.elim_comp_inl_inr y] at hY
    obtain ⟨h₁, h₂⟩ := (bordered_mulVec_eq Q V v w μ).mp hY
    have hw (t : ℝ) : 0 ≤ (v + t • w) ⬝ᵥ (Q *ᵥ (v + t • w)) := by
      rw [hV, ← Sum.elim_zero_zero, Sum.elim_eq_iff] at h₂
      apply hCop
      · rw [mulVec_add, mulVec_smul, hvT, h₂.1, smul_zero, add_zero]
      · intro i
        rw [mulVec_add, mulVec_smul, hvU, h₂.2, smul_zero, add_zero, Pi.zero_apply]
    have hw₀ : 0 ≤ w ⬝ᵥ (Q *ᵥ w) := by
      rw [hV, ← Sum.elim_zero_zero, Sum.elim_eq_iff] at h₂
      exact hCop w h₂.1 (fun i => by rw [h₂.2, Pi.zero_apply])
    have hh := congrArg (fun u => v ⬝ᵥ u) h₁
    have hvV : V *ᵥ v = 0 := by rw [hV, hvT, hvU, Sum.elim_zero_zero]
    rw [dotProduct_add, dotProduct_transpose_mulVec, hvV, dotProduct_zero, add_zero,
      zero_pairing_of_quadratic_ge hQ he hw₀ hw] at hh
    exact (dotProduct_self_pos hv).ne' hh.symm
  intro v hvT hv
  let l := C⁻¹ *ᵥ (U *ᵥ v)
  let w := v - R *ᵥ l
  have hwT : T *ᵥ w = 0 := by simp [w, mulVec_sub, hvT, (hR l).choose_spec.2]
  have hwU : U *ᵥ w = 0 := by
    dsimp only [w]
    rw [mulVec_sub, mulVec_mulVec]
    change U *ᵥ v - C *ᵥ l = 0
    dsimp only [l]
    rw [mulVec_nonsing_inv_mulVec hC.isUnit, sub_self]
  have hw := hCop w hwT (fun i => by rw [hwU, Pi.zero_apply])
  have hsum : v ⬝ᵥ (Q *ᵥ v) = w ⬝ᵥ (Q *ᵥ w) + l ⬝ᵥ (C *ᵥ l) := by
    have he : v = w + R *ᵥ l := by dsimp [w]; abel
    conv_lhs => rw [he]
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      symmetric_pairing hQ (R *ᵥ l) w, hPair w hwT l, hPair (R *ᵥ l) (hR l).choose_spec.2 l,
      hwU, zero_dotProduct, add_zero, zero_add, mulVec_mulVec, dotProduct_comm l (C *ᵥ l)]
  rw [hsum]
  by_cases hl : l = 0
  · have hw' : w = v := by simp [w, hl]
    simpa [hl, hw'] using hFull v hvT (by simpa [hw'] using hwU) hv
  · have hp := hC.dotProduct_mulVec_pos hl
    exact add_pos_of_nonneg_of_pos hw hp

end Matrix
