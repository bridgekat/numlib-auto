/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter07.Section02.WeightedMinima
import NumlibSurface.Texts.Ye.Chapter07.Section03.MonotoneBlocks
import NumlibSurface.Texts.Ye.Chapter07.Section03.Support

/-!
# Ye, Section 7.3.2: The weighted least-squares problem for the monotone predictor

Lemma 7.11 of [ye1997interior] characterizes the large predictor blocks of the monotone LCP as
the solution of one weighted least-squares problem (7.24), whose constraints use the block
matrix (7.21) arranged by the two supports.

## Main definitions

* `Ye.lcpSupportBlockMatrix`: the matrix of Equation (7.21).
* `Ye.lcpPredictorWeights`: the weights of problem (7.24).

## Main results

* Lemma 7.11, `Ye.lemma_7_11`: the large primal and slack blocks solve problem (7.24).
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The rearrangement that lists the chosen primal support and its complement. -/
def lcpSupportEquiv (I : Finset n) : (↥I ⊕ ↥(Iᶜ)) ≃ n :=
  (Equiv.sumCongr (Equiv.refl I)
    (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)).trans
      (Equiv.sumCompl fun j ↦ j ∈ I)

/-- The rearrangement sends a support coordinate to itself. -/
@[simp] theorem lcpSupportEquiv_inl (I : Finset n) (j : I) :
    lcpSupportEquiv I (.inl j) = j := rfl

/-- The rearrangement sends a complement coordinate to itself. -/
@[simp] theorem lcpSupportEquiv_inr (I : Finset n) (j : ↥(Iᶜ)) :
    lcpSupportEquiv I (.inr j) = j := rfl

/-- The matrix of Equation (7.21), rearranged by the two supports. -/
def lcpSupportBlockMatrix (M : Matrix n n ℝ) (I : Finset n) :
    Matrix (↥I ⊕ ↥(Iᶜ)) (↥I ⊕ ↥(Iᶜ)) ℝ :=
  M.submatrix (lcpSupportEquiv I) (lcpSupportEquiv I)

/-- Taking the rearranged matrix product commutes with rearranging the vector. -/
theorem lcpSupportBlockMatrix_mulVec (M : Matrix n n ℝ) (I : Finset n) (v : n → ℝ) :
    lcpSupportBlockMatrix M I *ᵥ (v ∘ lcpSupportEquiv I) = (M *ᵥ v) ∘ lcpSupportEquiv I := by
  rw [lcpSupportBlockMatrix, submatrix_mulVec_equiv, Function.comp_assoc]
  simp only [Equiv.self_comp_symm, Function.comp_id]

/-- The rearrangement preserves a nonnegative quadratic form. -/
theorem lcpSupportBlockMatrix_monotone (M : Matrix n n ℝ) (I : Finset n)
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) (v : ↥I ⊕ ↥(Iᶜ) → ℝ) :
    0 ≤ v ⬝ᵥ lcpSupportBlockMatrix M I *ᵥ v := by
  let e := lcpSupportEquiv I
  have hv : (v ∘ e.symm) ∘ e = v := by
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  rw [← hv, lcpSupportBlockMatrix_mulVec, comp_equiv_dotProduct_comp_equiv]
  exact hM _

/-- The joint equality constraint in Equation (7.24). -/
def lcpPredictorBlockMatrix (M : Matrix n n ℝ) (I : Finset n) :
    Matrix (↥I ⊕ ↥(Iᶜ)) (↥I ⊕ ↥(Iᶜ)) ℝ :=
  let B := lcpSupportBlockMatrix M I
  fromBlocks B.toBlocks₁₁ 0 B.toBlocks₂₁ (-1)

/-- The two fixed small blocks give the right-hand side in Equation (7.24). -/
def lcpPredictorBlockRhs (M : Matrix n n ℝ) (I : Finset n)
    (d : PrimalDualAnalyticNewtonDirections PEmpty n) : ↥I ⊕ ↥(Iᶜ) → ℝ :=
  let B := lcpSupportBlockMatrix M I
  let dxZ : ↥(Iᶜ) → ℝ := fun i ↦ d.primal i
  Sum.elim ((fun i : I ↦ d.slack i) - B.toBlocks₁₂ *ᵥ dxZ) (-(B.toBlocks₂₂ *ᵥ dxZ))

/-- The two predictor blocks minimized by the joint least-squares problem. -/
def lcpPredictorLargeBlock (I : Finset n) (d : PrimalDualAnalyticNewtonDirections PEmpty n) :
    ↥I ⊕ ↥(Iᶜ) → ℝ :=
  Sum.elim (fun i : I ↦ d.primal i) (fun i : ↥(Iᶜ) ↦ d.slack i)

/-- The weights on the two parts of the joint problem, $D_P^{-2}$ and $D_Z^2$. -/
noncomputable def lcpPredictorWeights {M : Matrix n n ℝ} {q : n → ℝ}
    (a : LCPPathFollowingState M q) (I : Finset n) : ↥I ⊕ ↥(Iᶜ) → ℝ :=
  Sum.elim (fun i : I ↦ a.s i / a.x i) (fun i : ↥(Iᶜ) ↦ a.x i / a.s i)

private theorem weighted_min_of_transpose {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) {w u : β → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∃ y, Aᵀ *ᵥ y = fun i ↦ w i * u i) :
    IsMinOn (lpWeightedSquaredNorm w) {v | A *ᵥ v = A *ᵥ u} u := by
  obtain ⟨y, hy⟩ := h
  intro v hv
  change A *ᵥ v = A *ᵥ u at hv
  have horth : (fun i ↦ w i * u i) ⬝ᵥ (v - u) = 0 := by
    rw [← hy, dotProduct_comm, dotProduct_transpose_mulVec, mulVec_sub, hv, sub_self,
      dotProduct_zero]
  have hs : (∑ i, w i * v i ^ 2) = (∑ i, w i * u i ^ 2) +
      (∑ i, w i * (v i - u i) ^ 2) + 2 * (∑ i, (w i * u i) * (v i - u i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hn : 0 ≤ ∑ i, w i * (v i - u i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  change (∑ i, (w i * u i) * (v i - u i)) = 0 at horth
  change (1 / 2 : ℝ) * (∑ i, w i * u i ^ 2) ≤ (1 / 2 : ℝ) * (∑ i, w i * v i ^ 2)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [hs, horth, mul_zero, add_zero]
  exact le_add_of_nonneg_right hn

/-- **Lemma 7.11** of [ye1997interior]. The other primal and slack direction
blocks solve the joint weighted least-squares problem (7.24). -/
theorem lemma_7_11 {M : Matrix n n ℝ} {q xs ss : n → ℝ} (a : LCPPathFollowingState M q)
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) (hstar : LinearComplementaritySolution M q xs ss)
    (I : Finset n) (hP : ∀ i ∈ I, ss i = 0) (hZ : ∀ i ∈ Iᶜ, xs i = 0)
    {d : PrimalDualAnalyticNewtonDirections PEmpty n} (hd : IsLCPNewtonDirection M a.x a.s 0 d) :
    let A := lcpPredictorBlockMatrix M I
    let b := lcpPredictorBlockRhs M I d
    let u := lcpPredictorLargeBlock I d
    A *ᵥ u = b ∧ IsMinOn (lpWeightedSquaredNorm (lcpPredictorWeights a I))
      {v | A *ᵥ v = b} u := by
  intro A b u
  let e := lcpSupportEquiv I
  let B := lcpSupportBlockMatrix M I
  have hdB : B *ᵥ (d.primal ∘ e) = d.slack ∘ e := by rw [lcpSupportBlockMatrix_mulVec, hd.affine]
  have htop (i : I) : (B.toBlocks₁₁ *ᵥ (fun j : I ↦ d.primal j)) i +
      (B.toBlocks₁₂ *ᵥ (fun j : ↥(Iᶜ) ↦ d.primal j)) i = d.slack i := by
    rw [← fromBlocks_toBlocks B, fromBlocks_mulVec] at hdB
    exact congrFun hdB (.inl i)
  have hbottom (i : ↥(Iᶜ)) :
      (B.toBlocks₂₁ *ᵥ (fun j : I ↦ d.primal j)) i +
        (B.toBlocks₂₂ *ᵥ (fun j : ↥(Iᶜ) ↦ d.primal j)) i = d.slack i := by
    rw [← fromBlocks_toBlocks B, fromBlocks_mulVec] at hdB
    exact congrFun hdB (.inr i)
  have hfeas : A *ᵥ u = b := by
    dsimp only [A, b, u, lcpPredictorBlockMatrix, lcpPredictorBlockRhs, lcpPredictorLargeBlock]
    rw [fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, neg_mulVec, one_mulVec]
    funext i
    cases i with
    | inl j => simpa only [Sum.elim_inl, Pi.sub_apply] using eq_sub_of_add_eq (htop j)
    | inr j =>
      simp only [Sum.elim_inr, Pi.add_apply, Pi.neg_apply]
      linarith only [hbottom j]
  let w := lcpPredictorWeights a I
  let T := fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ 0 (1 : Matrix ↥(Iᶜ) ↥(Iᶜ) ℝ)
  let v : ↥I ⊕ ↥(Iᶜ) → ℝ := -(a.x + d.primal - xs) ∘ e
  have hMv : M *ᵥ (-(a.x + d.primal - xs)) = -(a.s + d.slack - ss) := by
    rw [mulVec_neg, mulVec_sub, mulVec_add, hd.affine, a.affine, hstar.1.1]
    abel
  have hBv : B *ᵥ v = (-(a.s + d.slack - ss)) ∘ e := by
    rw [show v = (-(a.x + d.primal - xs)) ∘ lcpSupportEquiv I from rfl,
      lcpSupportBlockMatrix_mulVec, hMv]
  have hv : T *ᵥ v = fun i ↦ w i * u i := by
    funext i
    cases i with
    | inl j =>
      have hBv' : (T *ᵥ v) (.inl j) = (B *ᵥ v) (.inl j) := by
        rw [← fromBlocks_toBlocks B]
        simp only [T, fromBlocks_mulVec, Sum.elim_inl]
      rw [hBv', hBv]
      change -(a.s j + d.slack j - ss j) = (a.s j / a.x j) * d.primal j
      rw [hP j j.2, sub_zero]
      field_simp [(a.primal_pos j).ne']
      linear_combination -(hd.complementarity j)
    | inr j =>
      dsimp only [T]
      rw [fromBlocks_mulVec, zero_mulVec, zero_add, one_mulVec]
      change -(a.x j + d.primal j - xs j) = (a.x j / a.s j) * d.slack j
      rw [hZ j j.2, sub_zero]
      field_simp [(a.slack_pos j).ne']
      linear_combination -(hd.complementarity j)
  have hA : Aᵀ =
      fromBlocks B.toBlocks₁₁ᵀ B.toBlocks₂₁ᵀ 0 (-1 : Matrix ↥(Iᶜ) ↥(Iᶜ) ℝ) := by
    unfold A lcpPredictorBlockMatrix
    rw [fromBlocks_transpose, transpose_zero, transpose_neg, transpose_one]
  have hspan : LinearMap.range T.mulVecLin = LinearMap.range Aᵀ.mulVecLin := by
    rw [hA]
    exact lemma_7_10 B (lcpSupportBlockMatrix_monotone M I hM)
  have hnormal : ∃ y, Aᵀ *ᵥ y = fun i ↦ w i * u i := by
    change (fun i ↦ w i * u i) ∈ LinearMap.range Aᵀ.mulVecLin
    rw [← hspan]
    exact ⟨v, hv⟩
  have hw (i : ↥I ⊕ ↥(Iᶜ)) : 0 ≤ w i := by
    cases i with
    | inl j => exact div_nonneg (a.slack_pos j).le (a.primal_pos j).le
    | inr j => exact div_nonneg (a.primal_pos j).le (a.slack_pos j).le
  exact ⟨hfeas, by simpa only [hfeas] using weighted_min_of_transpose A hw hnormal⟩

end Ye
