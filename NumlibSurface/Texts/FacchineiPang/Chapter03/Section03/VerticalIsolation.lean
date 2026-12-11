/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Numlib.Analysis.Calculus.FDeriv.Bouligand.Minimum
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Products
import Numlib.Analysis.Variational.Inequality.Complementarity.Function
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section03

/-!
# Section 3.3. Isolated solutions of the vertical complementarity problem
-/

open Filter Set
open scoped Matrix Topology

namespace FacchineiPang.Chapter03

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "H" => (Fin m → ℝ)

/-- The zero set of the coordinatewise minimum is the vertical
complementarity solution set. -/
theorem verticalSolutionSet_eq_minZero (F G : E → H) :
    {y | ∀ i, 0 ≤ F y i ∧ 0 ≤ G y i ∧ F y i * G y i = 0} =
      {y | (fun i => min (F y i) (G y i)) = 0} :=
  Set.ext fun _ => (Complementarity.isComplementarityFunction_min.residual_eq_zero_iff F G _).symm

/-- **Corollary 3.3.22** of [facchinei2003finite]. If the active-branch system
has only the zero direction, the vertical complementarity solution is isolated. -/
theorem corollary_3_3_22 {F G DF DG : E → H} {x : E}
    (hF : ∀ i, HasBouligandDerivativeAt (fun y => F y i) (fun d => DF d i) x)
    (hG : ∀ i, HasBouligandDerivativeAt (fun y => G y i) (fun d => DG d i) x)
    (hx : ∀ i, 0 ≤ F x i ∧ 0 ≤ G x i ∧ F x i * G x i = 0)
    (hD : ∀ d, (∀ i, minimumDirectionalModel (fun y => F y i) (fun y => G y i)
      (fun v => DF v i) (fun v => DG v i) x d = 0) → d = 0) :
    ∃ U ∈ 𝓝 x, {y | ∀ i, 0 ≤ F y i ∧ 0 ≤ G y i ∧ F y i * G y i = 0} ∩ U = {x} := by
  let N (y : E) (i : Fin m) := min (F y i) (G y i)
  let D (d : E) (i : Fin m) := minimumDirectionalModel (fun y => F y i) (fun y => G y i)
    (fun v => DF v i) (fun v => DG v i) x d
  have hN : HasBouligandDerivativeAt N D x :=
    HasBouligandDerivativeAt.pi fun i => (hF i).minimum (hG i)
  have hxN : N x = 0 := by
    have hx' : x ∈ {y | ∀ i, 0 ≤ F y i ∧ 0 ≤ G y i ∧ F y i * G y i = 0} := hx
    rwa [verticalSolutionSet_eq_minZero] at hx'
  have hDz (v : E) (hv : D v = 0) : v = 0 :=
    hD v fun i => congrFun hv i
  have h := hN.eventually_ne_of_eq_zero_imp hDz
  rw [eventually_nhdsWithin_iff] at h
  refine ⟨_, h, ?_⟩
  rw [verticalSolutionSet_eq_minZero]
  ext y
  simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, mem_compl_iff]
  exact ⟨fun hy => not_not.mp (fun hne => hy.2 hne (hy.1.trans hxN.symm)),
    fun hy => ⟨hy ▸ hxN, fun hne => (hne hy).elim⟩⟩

/-- The affine converse of **Corollary 3.3.22** of [facchinei2003finite],
expressed by the exact affine increments of both branches. -/
theorem corollary_3_3_22_affine {F G : E → H} {A B : E →L[ℝ] H} {x : E}
    (hF : ∀ y, F y = F x + A (y - x)) (hG : ∀ y, G y = G x + B (y - x))
    (hx : ∀ i, 0 ≤ F x i ∧ 0 ≤ G x i ∧ F x i * G x i = 0)
    (hiso : ∃ U ∈ 𝓝 x, {y | ∀ i, 0 ≤ F y i ∧ 0 ≤ G y i ∧ F y i * G y i = 0} ∩ U = {x})
    {d : E}
    (hd : ∀ i, minimumDirectionalModel (fun y => F y i) (fun y => G y i)
      (fun v => A v i) (fun v => B v i) x d = 0) : d = 0 := by
  have hcF : Continuous F := by
    have he : F = fun y => F x + A (y - x) := funext hF
    rw [he]
    exact continuous_const.add (A.continuous.comp (continuous_id.sub continuous_const))
  have hcG : Continuous G := by
    have he : G = fun y => G x + B (y - x) := funext hG
    rw [he]
    exact continuous_const.add (B.continuous.comp (continuous_id.sub continuous_const))
  have he : ∀ᶠ y in 𝓝 x, ∀ i, min (F y i) (G y i) = min (F x i) (G x i) +
      minimumDirectionalModel (fun z => F z i) (fun z => G z i)
        (fun v => A v i) (fun v => B v i) x (y - x) := by
    apply eventually_all.mpr
    intro i
    exact eventually_min_eq_add_minimumDirectionalModel
      (((continuous_apply i).comp hcF).continuousAt) (((continuous_apply i).comp hcG).continuousAt)
      (Eventually.of_forall fun y => congrFun (hF y) i)
      (Eventually.of_forall fun y => congrFun (hG y) i)
  obtain ⟨U, hU, hUiso⟩ := hiso
  rw [verticalSolutionSet_eq_minZero] at hUiso
  let Y (t : ℝ) := x + t • d
  have hY : Tendsto Y (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hC : Continuous Y := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [Y, zero_smul, add_zero] using (hC.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨hteq, htU⟩, ht⟩ := (((hY.eventually he).and (hY.eventually hU)).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have ht' : 0 < t := ht
  have hzero : (fun i => min (F (Y t) i) (G (Y t) i)) = 0 := by
    funext i
    have hx0 := Complementarity.isComplementarityFunction_min (F x i) (G x i) |>.2 (hx i)
    have hhom : minimumDirectionalModel (fun y => F y i) (fun y => G y i)
        (fun v => A v i) (fun v => B v i) x (t • d) =
      t * minimumDirectionalModel (fun y => F y i) (fun y => G y i)
        (fun v => A v i) (fun v => B v i) x d := by
      by_cases hab : F x i < G x i
      · simp [minimumDirectionalModel, hab, smul_eq_mul]
      · by_cases hba : G x i < F x i
        · simp [minimumDirectionalModel, hab, hba, smul_eq_mul]
        · simp only [minimumDirectionalModel, ite_eq_right hab, ite_eq_right hba,
            map_smul, Pi.smul_apply, smul_eq_mul]
          rw [mul_min_of_nonneg _ _ ht'.le]
    have hsub : Y t - x = t • d := by dsimp only [Y]; abel
    simpa only [hx0, hsub, hhom, hd i, mul_zero, add_zero, Pi.zero_apply] using hteq i
  have hh : Y t ∈ {y | (fun i => min (F y i) (G y i)) = 0} ∩ U := ⟨hzero, htU⟩
  have htEq := mem_singleton_iff.mp (hUiso ▸ hh)
  change x + t • d = x at htEq
  exact (smul_eq_zero.mp (add_left_cancel (htEq.trans (add_zero x).symm))).resolve_left ht'.ne'

/-- **Corollary 3.3.24** of [facchinei2003finite]. Nonsingularity
of every row representative compatible with the strictly active
branches implies local uniqueness. -/
theorem corollary_3_3_24 {F G : E → E} {A B : Matrix (Fin n) (Fin n) ℝ} {x : E}
    (hFL : ∃ K, ∃ W ∈ 𝓝 x, LipschitzOnWith K F W)
    (hGL : ∃ K, ∃ W ∈ 𝓝 x, LipschitzOnWith K G W)
    (hF : HasFDerivAt F (Matrix.toEuclideanLin A).toContinuousLinearMap x)
    (hG : HasFDerivAt G (Matrix.toEuclideanLin B).toContinuousLinearMap x)
    (hx : ∀ i, 0 ≤ F x i ∧ 0 ≤ G x i ∧ F x i * G x i = 0)
    (hreg : ∀ C : Matrix (Fin n) (Fin n) ℝ, definition_3_3_23_row A B C →
      (∀ i, F x i < G x i → C i = A i) → (∀ i, G x i < F x i → C i = B i) →
      IsUnit C) :
    ∃ U ∈ 𝓝 x, {y | ∀ i, 0 ≤ F y i ∧ 0 ≤ G y i ∧ F y i * G y i = 0} ∩ U = {x} := by
  have hpart {H₀ : E → E} {M₀ : Matrix (Fin n) (Fin n) ℝ}
      (hL : ∃ K, ∃ W ∈ 𝓝 x, LipschitzOnWith K H₀ W)
      (h : HasFDerivAt H₀ (Matrix.toEuclideanLin M₀).toContinuousLinearMap x) (i : Fin n) :
      HasBouligandDerivativeAt (fun y => H₀ y i) (fun d => (M₀ *ᵥ WithLp.ofLp d) i) x := by
    let P : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
    obtain ⟨K, S, hS, hK⟩ := hL
    exact (P.hasFDerivAt.comp x h).hasBouligandDerivativeAt_of_lipschitzOnWith hS
      (P.lipschitzWith.comp_lipschitzOnWith hK)
  apply corollary_3_3_22 (hpart hFL hF) (hpart hGL hG) hx
  intro d hd
  let v := WithLp.ofLp d
  let C (i : Fin n) :=
    if F x i < G x i then A i else if G x i < F x i then B i else
      if (A *ᵥ v) i ≤ (B *ᵥ v) i then A i else B i
  have hC : definition_3_3_23_row A B C := by
    intro i
    dsimp only [C]
    split
    · exact Or.inl rfl
    split
    · exact Or.inr rfl
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hC₁ (i : Fin n) (hi : F x i < G x i) : C i = A i := by simp [C, hi]
  have hC₂ (i : Fin n) (hi : G x i < F x i) : C i = B i := by simp [C, hi.not_gt, hi]
  have hCv : C *ᵥ v = 0 := by
    funext i
    change dotProduct (C i) v = 0
    have hdi := hd i
    dsimp only [minimumDirectionalModel] at hdi
    rcases lt_trichotomy (F x i) (G x i) with hlt | heq | hgt
    · rw [hC₁ i hlt]
      simpa only [ite_eq_left hlt, Matrix.mulVec, v] using hdi
    · have hn₁ : ¬ F x i < G x i := heq.not_lt
      have hn₂ : ¬ G x i < F x i := heq.symm.not_lt
      simp only [ite_eq_right hn₁, ite_eq_right hn₂] at hdi
      change min ((A *ᵥ v) i) ((B *ᵥ v) i) = 0 at hdi
      by_cases hab : (A *ᵥ v) i ≤ (B *ᵥ v) i
      · rw [min_eq_left hab] at hdi
        have hrow : C i = A i :=
          by simp only [C, ite_eq_right hn₁, ite_eq_right hn₂, ite_eq_left hab]
        rw [hrow]
        simpa only [Matrix.mulVec] using hdi
      · rw [min_eq_right (le_of_not_ge hab)] at hdi
        have hrow : C i = B i :=
          by simp only [C, ite_eq_right hn₁, ite_eq_right hn₂, ite_eq_right hab]
        rw [hrow]
        simpa only [Matrix.mulVec] using hdi
    · rw [hC₂ i hgt]
      simpa only [ite_eq_right hgt.not_gt, ite_eq_left hgt, Matrix.mulVec, v] using hdi
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr (hreg C hC hC₁ hC₂)
  exact WithLp.ofLp_injective 2 (hinj (hCv.trans (Matrix.mulVec_zero C).symm))

end FacchineiPang.Chapter03
