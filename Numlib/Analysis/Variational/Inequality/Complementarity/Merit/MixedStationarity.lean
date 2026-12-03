/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.MixedRegularity
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Regularity
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Existence

/-!
# Mixed Fischer–Burmeister stationarity via Schur reduction
-/

open Filter InnerProductSpace Numlib.Optimization Set Topology

namespace Complementarity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "X" => EuclideanSpace ℝ (ι ⊕ κ)
local notation "U" => EuclideanSpace ℝ ι
local notation "V" => EuclideanSpace ℝ κ
local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ
local notation "split" => (EuclideanSpace.sumEquivProd : X ≃L[ℝ] U × V)
private noncomputable abbrev fbScalar (p : Pair) := fischerBurmeister p.1 p.2

omit [Fintype ι] [Fintype κ] in
private theorem exists_mixed_clarke_rows (H : X → V) (x : X) :
    ∃ J : κ → Row, ∀ i,
      J i ∈ clarkeJacobianWithin fbScalar univ (mixedResidualCoordinate H i x) := by
  obtain ⟨K, hL⟩ := exists_lipschitzWith_fischerBurmeister
  have hne (i : κ) :
      (clarkeJacobianWithin fbScalar univ (mixedResidualCoordinate H i x)).Nonempty := by
    obtain ⟨J, hJ⟩ := limitingJacobianWithin_nonempty_of_lipschitzOnWith isOpen_univ
      (mem_univ (mixedResidualCoordinate H i x)) univ_mem hL.lipschitzOnWith
    exact ⟨J, limitingJacobianWithin_subset_clarkeJacobianWithin hJ⟩
  exact Classical.axiomOfChoice hne

private theorem mixed_adjoint_pairing_eq_sum {G : X → U} {H : X → V}
    {x : X} {J : κ → Row} {A : X →L[ℝ] X}
    (h₁ : ∀ i w, A w (Sum.inl i) = fderiv ℝ G x w i)
    (h₂ : ∀ i w, A w (Sum.inr i) = J i (w (Sum.inr i), fderiv ℝ H x w i)) (w : X) :
    inner ℝ (mixedFischerBurmeisterResidual G H x) (A w) =
      (∑ i, G x i * fderiv ℝ G x w i) +
        ∑ i, fbScalar (mixedResidualCoordinate H i x) * J i (w (Sum.inr i), fderiv ℝ H x w i) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [mixedFischerBurmeisterResidual, h₁, mul_comm]
  · apply Finset.sum_congr rfl
    intro i _
    simp [mixedFischerBurmeisterResidual, mixedResidualCoordinate, h₂, mul_comm]

private theorem exists_mixed_schur_direction {G : X → U} {H : X → V} {x : X}
    (hInv : IsUnit (mixedFreeFDeriv G x)) (y : V) :
    ∃ w : X, (split w).2 = y ∧ fderiv ℝ G x w = 0 ∧
      fderiv ℝ H x w = mixedDerivativeSchur G H x y := by
  let D := mixedFreeFDeriv G x
  let Q := Ring.inverse D
  let q := fderiv ℝ G x ((split).symm (0, y))
  let w := (split).symm (-Q q, y)
  have hw : (split w).2 = y := by simp [w]
  have hD : D (Q q) = q :=
    congrArg (fun L : U →L[ℝ] U ↦ L q) (Ring.mul_inverse_cancel D hInv)
  have hwAdd : w = (split).symm (-Q q, 0) + (split).symm (0, y) := by
    rw [← map_add]
    simp [w]
  refine ⟨w, hw, ?_, ?_⟩
  · rw [hwAdd, map_add]
    change D (-Q q) + q = 0
    rw [map_neg, hD, neg_add_cancel]
  · rw [hwAdd, map_add]
    let H₁ := (fderiv ℝ H x).comp ((split).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ U V))
    let H₂ := (fderiv ℝ H x).comp ((split).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ U V))
    change H₁ (-Q q) + H₂ y = H₂ y - H₁ (Q q)
    rw [map_neg, sub_eq_add_neg, add_comm]

private theorem exists_mixed_free_direction {G : X → U} {x : X}
    (hInv : IsUnit (mixedFreeFDeriv G x)) (u : U) :
    ∃ w : X, fderiv ℝ G x w = u := by
  let w := (split).symm (Ring.inverse (mixedFreeFDeriv G x) u, (0 : V))
  refine ⟨w, ?_⟩
  change mixedFreeFDeriv G x (Ring.inverse (mixedFreeFDeriv G x) u) = u
  exact congrArg (fun L : U →L[ℝ] U ↦ L u) (Ring.mul_inverse_cancel _ hInv)

/-- A stationary mixed Fischer–Burmeister merit point satisfying the mixed
FB regularity condition solves mixed complementarity. -/
theorem IsMixedFischerBurmeisterRegular.isMixedSolution_of_stationary
    {G : X → U} {H : X → V} {x : X}
    (hReg : IsMixedFischerBurmeisterRegular G H x)
    (hG : DifferentiableAt ℝ G x) (hH : DifferentiableAt ℝ H x)
    (hStat : gradient (mixedFischerBurmeisterMerit G H) x = 0) :
    IsMixedSolution (G ∘ (split).symm) (H ∘ (split).symm) (split x) := by
  obtain ⟨J, hJ⟩ := exists_mixed_clarke_rows H x
  let A := assembleResidualRows (Sum.elim
    (fun i ↦ (EuclideanSpace.proj i).comp (fderiv ℝ G x))
    (fun i ↦ (J i).comp ((EuclideanSpace.proj (Sum.inr i)).prod
      ((EuclideanSpace.proj i).comp (fderiv ℝ H x)))))
  have h₁ (i : ι) (w : X) : A w (Sum.inl i) = fderiv ℝ G x w i := rfl
  have h₂ (i : κ) (w : X) :
      A w (Sum.inr i) = J i (w (Sum.inr i), fderiv ℝ H x w i) := rfl
  have hA : A ∈ mixedResidualNewtonModels (clarkeJacobianWithin fbScalar univ) G H x :=
    ⟨J, hJ, h₁, h₂⟩
  have hg := gradient_mixedFischerBurmeisterMerit_eq_adjoint hG hH (fun _ _ h ↦ h) hA
  have hPair (w : X) : inner ℝ (mixedFischerBurmeisterResidual G H x) (A w) = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← hg, hStat, inner_zero_left]
  let v := (split x).2
  let S := mixedDerivativeSchur G H x
  let F (y : V) := H x + S (y - v)
  have hv (i : κ) : v i = x (Sum.inr i) := rfl
  have hFv : F v = H x := by simp [F]
  have hF : HasFDerivAt F S v := by
    have h := ((S.hasFDerivAt (x := v)).const_add (H x)).sub_const (S v)
    convert h using 1
    funext y
    simp [F, map_sub, add_sub_assoc]
  let B := assembleResidualRows (fun i ↦ (J i).comp ((EuclideanSpace.proj i).prod
    ((EuclideanSpace.proj i).comp S)))
  have hB : IsClarkeResidualModel fbScalar F v B := by
    refine ⟨J, fun i ↦ ?_, fun i y ↦ ?_⟩
    · simpa only [hv, hFv, mixedResidualCoordinate] using hJ i
    · rw [hF.fderiv]
      rfl
  have hBg := gradient_euclideanResidualMerit_eq_adjoint_of_model
    hF.differentiableAt (by
      obtain ⟨_, hL⟩ := exists_lipschitzWith_fischerBurmeister
      exact hL.locallyLipschitz)
    (by
      intro p hp
      exact contDiffAt_fischerBurmeister (fun he ↦ hp (by simp [he, fischerBurmeister])))
    hB
  have hElim (y : V) : inner ℝ (fischerBurmeisterResidual F v) (B y) = 0 := by
    obtain ⟨w, hw, hwG, hwH⟩ := exists_mixed_schur_direction hReg.1 y
    have hwv (i : κ) : w (Sum.inr i) = y i := congrArg (fun z : V ↦ z i) hw
    have hEq := hPair w
    rw [mixed_adjoint_pairing_eq_sum h₁ h₂, hwG] at hEq
    simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hEq
    rw [PiLp.inner_apply]
    convert hEq using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [fischerBurmeisterResidual_apply, hv, hFv, hwv, hwH]
    change inner ℝ (fischerBurmeister (x (Sum.inr i)) (H x i)) (J i (y i, S y i)) =
      fbScalar (mixedResidualCoordinate H i x) * J i (y i, S y i)
    simp [mixedResidualCoordinate, mul_comm]
  have hGrad : gradient (fischerBurmeisterMerit F) v = 0 := by
    change gradient (euclideanResidualMerit fbScalar F) v = 0
    rw [hBg]
    refine (ext_iff_inner_right (𝕜 := ℝ)).mpr fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    exact hElim y
  have hFD : fderiv ℝ (fischerBurmeisterMerit F) v = 0 := by
    apply (toDual ℝ V).symm.injective
    simpa only [gradient, map_zero] using hGrad
  have hRegF : IsFischerBurmeisterRegular F v := by
    simpa only [IsFischerBurmeisterRegular, fischerBurmeisterResidual_apply, hv, hFv, hF.fderiv]
      using hReg.2
  have hSol := (isNonlinearSolution_iff_isFischerBurmeisterRegular_of_stationary
    hF.differentiableAt hFD).mpr hRegF
  have hZero (i : κ) : fbScalar (mixedResidualCoordinate H i x) = 0 := by
    have hi := (isNonlinearSolution_iff.mp hSol) i
    rw [hv, hFv] at hi
    exact fischerBurmeister_eq_zero_iff.mpr hi
  have hGzero : G x = 0 := by
    obtain ⟨w, hw⟩ := exists_mixed_free_direction hReg.1 (G x)
    have hEq := hPair w
    rw [mixed_adjoint_pairing_eq_sum h₁ h₂, hw] at hEq
    simp only [hZero, zero_mul, Finset.sum_const_zero, add_zero] at hEq
    apply norm_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [pow_two] using hEq
  apply isMixedSolution_iff.mpr
  refine ⟨?_, fun i ↦ ?_⟩
  · simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using hGzero
  · simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, hFv]
      using (isNonlinearSolution_iff.mp hSol) i

end Complementarity
