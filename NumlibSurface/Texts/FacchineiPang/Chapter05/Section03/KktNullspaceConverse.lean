/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.CriticalConePositivity
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.KktSchurBranches

/-!
# The KKT nullspace necessary condition
-/

open Complementarity Complementarity.KKT Constrained Matrix Optimization

namespace FacchineiPang.Chapter05

variable {n e m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "ι" => Fin m
local notation "κ" => (Fin n ⊕ Fin e)
local notation "J" => (κ ⊕ ι)

private theorem vectorLagrangianJacobian_isSymm
    {F : E → E} {h : Fin e → E → ℝ} {g : ι → E → ℝ} {x : E}
    (μ : Fin e → ℝ) (l : ι → ℝ)
    (hF : DifferentiableAt ℝ F x) (hh : ∀ i, ContDiffAt ℝ 2 (h i) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hJ : (fderiv ℝ F x).toLinearMap.IsSymmetric) :
    (Matrix.toEuclideanLin.symm
      (fderiv ℝ (fun y => vectorLagrangian F h g y μ l) x).toLinearMap).IsSymm := by
  apply Matrix.isHermitian_iff_isSymm.mp
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  rw [LinearEquiv.apply_symm_apply]
  have hD := (hF.hasFDerivAt.add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        (hasFDerivAt_gradient_hessianOperator (hh i)).const_smul
        (μ i)) |>.add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        (hasFDerivAt_gradient_hessianOperator (hg i)).const_smul
        (l i))).fderiv
  change (fderiv ℝ (fun y => vectorLagrangian F h g y μ l) x).toLinearMap.IsSymmetric
  rw [show fderiv ℝ (fun y => vectorLagrangian F h g y μ l) x =
    fderiv ℝ F x + (∑ i, μ i • hessianOperator (h i) x) + ∑ i, l i • hessianOperator (g i) x
    from hD]
  push_cast
  exact (hJ.add (LinearMap.isSymmetric_sum _ fun i _ =>
    (hessianOperator_isSymmetric (hh i)).smul (by simp))).add
    (LinearMap.isSymmetric_sum _ fun i _ =>
      (hessianOperator_isSymmetric (hg i)).smul (by simp))

private noncomputable def freeIndices (P : Finset ι) : (Fin n ⊕ (Fin e ⊕ P)) ≃ indexSet κ P := by
  let f : Fin n ⊕ (Fin e ⊕ P) → J :=
    Sum.elim (fun i => Sum.inl (Sum.inl i))
      (Sum.elim (fun i => Sum.inl (Sum.inr i)) (fun i => Sum.inr i))
  let u (i : Fin n ⊕ (Fin e ⊕ P)) : indexSet κ P := ⟨f i, by
    rcases i with i | i | i <;> simp [f, indexSet]⟩
  apply Equiv.ofBijective u
  constructor
  · rintro (i | i | i) (j | j | j) he
    all_goals
      have h := congrArg Subtype.val he
      simp_all only [u, f, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
        Sum.inl_ne_inr, Sum.inr_ne_inl, Subtype.coe_inj]
  · rintro ⟨((i | i) | i), hi⟩
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr (Sum.inl i), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨i, by simpa [indexSet] using hi⟩), rfl⟩

private theorem corrected_bordered_sign_of_grouped_sign
    (Q : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin e) (Fin n) ℝ) (C : Matrix ι (Fin n) ℝ)
    (P Z : Finset ι)
    (hSign :
      let A := KKT.saddleMatrix Q H C
      let G := indexSet κ P
      let W := Z.map (Function.Embedding.inr : ι ↪ J)
      let B : Matrix G G ℝ := A.submatrix Subtype.val Subtype.val
      let D : Matrix W G ℝ := -(A.submatrix Subtype.val Subtype.val)
      let U : Matrix G W ℝ := A.submatrix Subtype.val Subtype.val
      ∀ (v : G → ℝ) (w : W → ℝ), B *ᵥ v + U *ᵥ w = 0 →
        (∀ i, 0 ≤ w i * (D *ᵥ v) i) → v = 0 ∧ w = 0) :
    let T := constraintRows H C P
    let R : Matrix Z (Fin n) ℝ := C.submatrix Subtype.val id
    ∀ (v : Fin n → ℝ) (μ : Fin e ⊕ P → ℝ) (l : Z → ℝ),
      Q *ᵥ v + Tᵀ *ᵥ μ + Rᵀ *ᵥ l = 0 → T *ᵥ v = 0 →
      (∀ i, 0 ≤ l i * (R *ᵥ v) i) → v = 0 ∧ μ = 0 ∧ l = 0 := by
  classical
  dsimp only at hSign ⊢
  let A := KKT.saddleMatrix Q H C
  let G := indexSet κ P
  let W := Z.map (Function.Embedding.inr : ι ↪ J)
  let B : Matrix G G ℝ := A.submatrix Subtype.val Subtype.val
  let D : Matrix W G ℝ := -(A.submatrix Subtype.val Subtype.val)
  let U : Matrix G W ℝ := A.submatrix Subtype.val Subtype.val
  let T := constraintRows H C P
  let R : Matrix Z (Fin n) ℝ := C.submatrix Subtype.val id
  let p : Fin n ⊕ (Fin e ⊕ P) ≃ G := freeIndices P
  let w : Z ≃ W := Finset.equivMap (Function.Embedding.inr : ι ↪ J) Z
  have hB : B.submatrix p p = Matrix.fromBlocks Q Tᵀ (-T) 0 := by
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j <;> rfl
  have hU : U.submatrix p w = Matrix.of (fun i j =>
      i.elim (fun k => R j k) (fun _ => 0)) := by
    ext i j
    rcases i with i | i | i <;> rfl
  have hD : D.submatrix w p = Matrix.of (fun i j =>
      j.elim (fun k => R i k) (fun _ => 0)) := by
    ext i j
    rcases j with j | j | j
    · change -(-C i j) = C i j
      exact neg_neg _
    · change -(0 : ℝ) = 0
      exact neg_zero
    · change -(0 : ℝ) = 0
      exact neg_zero
  intro v μ l hstation hmandatory hproduct
  let y : G → ℝ := Sum.elim v μ ∘ p.symm
  let ell : W → ℝ := l ∘ w.symm
  have hEq : B *ᵥ y + U *ᵥ ell = 0 := by
    funext i
    obtain ⟨j, rfl⟩ := p.surjective i
    have hb := congrFun (Matrix.submatrix_mulVec_equiv B (Sum.elim v μ) p p) j
    have hu := congrFun (Matrix.submatrix_mulVec_equiv U l p w) j
    change (B.submatrix p p *ᵥ Sum.elim v μ) j = (B *ᵥ y) (p j) at hb
    change (U.submatrix p w *ᵥ l) j = (U *ᵥ ell) (p j) at hu
    change (B *ᵥ y) (p j) + (U *ᵥ ell) (p j) = 0
    rw [← hb, ← hu, hB, hU, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rcases j with j | j
    · change (Q *ᵥ v + Tᵀ *ᵥ μ) j +
        (Matrix.of (fun i k => i.elim (fun t => R k t) (fun _ => 0)) *ᵥ l) (Sum.inl j) = 0
      exact congrFun hstation j
    · change ((-T) *ᵥ v + (0 : Matrix (Fin e ⊕ P) (Fin e ⊕ P) ℝ) *ᵥ μ) j +
        (Matrix.of (fun i k => i.elim (fun t => R k t) (fun _ => 0)) *ᵥ l) (Sum.inr j) = 0
      have hz : (Matrix.of (fun i k => i.elim (fun t => R k t) (fun _ => 0)) *ᵥ l)
          (Sum.inr j) = 0 := by simp [mulVec, dotProduct]
      change T *ᵥ v = 0 at hmandatory
      rw [hz, neg_mulVec, hmandatory, neg_zero, Matrix.zero_mulVec]
      simp
  have hProd (i : W) : 0 ≤ ell i * (D *ᵥ y) i := by
    obtain ⟨j, rfl⟩ := w.surjective i
    have he := congrFun (Matrix.submatrix_mulVec_equiv D (Sum.elim v μ) w p) j
    change (D.submatrix w p *ᵥ Sum.elim v μ) j = (D *ᵥ y) (w j) at he
    change 0 ≤ l (w.symm (w j)) * (D *ᵥ y) (w j)
    rw [w.symm_apply_apply, ← he, hD]
    simpa [R, mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hproduct j
  obtain ⟨h₁, h₂⟩ := hSign y ell hEq hProd
  refine ⟨?_, ?_, ?_⟩
  · funext i
    simpa [y] using congrFun h₁ (p (Sum.inl i))
  · funext i
    simpa [y] using congrFun h₁ (p (Sum.inr i))
  · funext i
    simpa [ell] using congrFun h₂ (w i)

/-- The converse of **Corollary 5.3.23** of [facchinei2003finite].
For a strongly stable KKT triple, symmetry of the field Jacobian and
copositivity of the Lagrangian derivative on the linearized critical
cone imply LICQ and strict positivity on the mandatory nullspace. -/
theorem corollary_5_3_23_stronglyStableKKT_implies_nullspace_condition
    {F : E → E} {h : Fin e → E → ℝ} {g : ι → E → ℝ} {x : E}
    {μ : Fin e → ℝ} {l : ι → ℝ} (hz : IsVIKKTPoint F h g x μ l)
    (hF : ContDiffAt ℝ 1 F x) (hh : ∀ i, ContDiffAt ℝ 2 (h i) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hc : Continuous (mixedComplementarityField (freeField F h g) (slackField g)))
    (hs : IsVIStronglyStableSolution mixedComplementarityOrthant
      (mixedComplementarityField (freeField F h g) (slackField g)) (pack x μ l))
    (hSymm : (fderiv ℝ F x).toLinearMap.IsSymmetric)
    (hCop : let P := positive (fun i => g i x) l
      let Z := biactive (fun i => g i x) l
      let T := constraintRows (gradientRows h x) (gradientRows g x) P
      let R : Matrix Z (Fin n) ℝ := (gradientRows g x).submatrix Subtype.val id
      let Q := Matrix.toEuclideanLin.symm
        (fderiv ℝ (fun y => vectorLagrangian F h g y μ l) x).toLinearMap
      ∀ v, T *ᵥ v = 0 → (∀ i, (R *ᵥ v) i ≤ 0) → 0 ≤ v ⬝ᵥ (Q *ᵥ v)) :
    IsLICQPoint h g x ∧
      let P := positive (fun i => g i x) l
      let T := constraintRows (gradientRows h x) (gradientRows g x) P
      let Q := Matrix.toEuclideanLin.symm
        (fderiv ℝ (fun y => vectorLagrangian F h g y μ l) x).toLinearMap
      ∀ v, T *ᵥ v = 0 → v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v) := by
  have h := corollary_5_3_22 hz hF hh hg hc
  dsimp only at h
  refine ⟨h.2.2.2 hs, Matrix.nullspace_positive_of_symmetric_copositive_of_bordered_sign
    (vectorLagrangianJacobian_isSymm μ l (hF.differentiableAt one_ne_zero) hh hg hSymm) hCop ?_⟩
  exact corrected_bordered_sign_of_grouped_sign _ _ _ _ _ (h.2.1.mp (h.1.mp hs))

end FacchineiPang.Chapter05
