/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.LocalHomeomorphism
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section06.CoherentSmoothInverse

/-!
# Local coherent orientation for piecewise smooth homeomorphisms
-/

open Filter Metric Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter04

variable {n k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- On a locally bi-Lipschitz chart the determinants in the limiting Jacobian
have the sign of the local degree. -/
theorem limitingJacobian_det_sign_of_locallyLipschitzHomeomorphAtOn
    (d : BrouwerDegree E) {f : E → E} {U : Set E} {a : E}
    (hInv : IsLocallyLipschitzHomeomorphAtOn U f a) :
    (d.index f a = 1 ∨ d.index f a = -1) ∧
      ∀ A ∈ limitingJacobianWithin f U a, 0 < (d.index f a : ℝ) * A.toLinearMap.det := by
  classical
  obtain ⟨N, -, hN, haN, K, L, hLip, hAnti⟩ := hInv
  have hi : InjOn f N := fun y hy z hz he =>
    congrArg Subtype.val (hAnti.injective (show f (⟨y, hy⟩ : N) = f (⟨z, hz⟩ : N) from he))
  obtain ⟨ρ, hρ, hρN⟩ := Metric.isOpen_iff.mp hN a haN
  let B := ball a (ρ / 2)
  have hBN : closure B ⊆ N := closure_ball_subset_closedBall.trans
    ((closedBall_subset_ball (half_lt_self hρ)).trans hρN)
  have hconst := d.eventually_index_eq_of_injOn hN haN hLip.continuousOn hi
  let σ := d.index f a
  have hσ : σ = 1 ∨ σ = -1 := d.index_eq_one_or_neg_one_of_bilipschitz hN haN hLip hAnti
  refine ⟨hσ, fun A hA => ?_⟩
  have hn : A.toLinearMap.det ≠ 0 := by
    intro hzero
    have hinj := (limitingJacobianWithin_antilipschitzWith hN haN hLip hAnti hA).injective
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero) (LinearMap.ker_eq_bot.mpr hinj)
  obtain ⟨z, hz, hzlim, hlim⟩ := hA
  have hsign : ∀ᶠ j in atTop, 0 < (σ : ℝ) * (fderiv ℝ f (z j)).toLinearMap.det := by
    filter_upwards [hzlim.eventually hconst, hzlim.eventually (ball_mem_nhds a (half_pos hρ))]
      with j hindex hj
    have hjN := hBN (subset_closure hj)
    have hder := (hz j).2.hasFDerivAt
    have hB := hder.hasBouligandDerivativeAt_of_lipschitzOnWith (hN.mem_nhds hjN) hLip
    have hjInj := (hB.antilipschitzWith (hN.mem_nhds hjN) hAnti).injective
    have he := d.index_eq_det_sign_of_hasFDerivAt isOpen_ball hj
      (hLip.continuousOn.mono hBN) hder hjInj
    rw [hindex] at he
    by_cases hpos : 0 < (fderiv ℝ f (z j)).toLinearMap.det
    · rw [ite_eq_left hpos] at he
      simpa only [σ, he, Int.cast_one, one_mul] using hpos
    · rw [ite_eq_right hpos] at he
      have hjne : (fderiv ℝ f (z j)).toLinearMap.det ≠ 0 := fun hzero =>
        (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero) (LinearMap.ker_eq_bot.mpr hjInj)
      have hneg := lt_of_le_of_ne (le_of_not_gt hpos) hjne
      simpa only [σ, he, Int.cast_neg, Int.cast_one, neg_one_mul, neg_pos] using hneg
  have hdet : Tendsto (fun j => (fderiv ℝ f (z j)).toLinearMap.det) atTop
      (𝓝 A.toLinearMap.det) := ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp hlim
  have hnonneg := ge_of_tendsto (hdet.const_mul (σ : ℝ)) (hsign.mono fun _ h => h.le)
  refine lt_of_le_of_ne hnonneg ?_
  have hc : (σ : ℝ) ≠ 0 := by rcases hσ with h | h <;> simp [h]
  exact (mul_ne_zero hc hn).symm

/-- The equivalence of (a) and (b) in **Theorem 4.6.5** of
[facchinei2003finite], with explicit ambient Brouwer degree. -/
theorem theorem_4_6_5_a_iff_b (d : BrouwerDegree E)
    {f : E → E} {P : Fin k → E → E} {U : Set E} {a : E}
    (hf : IsPiecewiseC1WithOn f P U) (hU : IsOpen U) (ha : a ∈ U) :
    IsLocallyLipschitzHomeomorphAtOn U f a ↔
      ((∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ A ∈ limitingJacobianWithin f U a,
        0 < (σ : ℝ) * A.toLinearMap.det) ∧ (d.index f a = 1 ∨ d.index f a = -1)) := by
  constructor
  · intro hInv
    obtain ⟨hidx, hs⟩ := limitingJacobian_det_sign_of_locallyLipschitzHomeomorphAtOn d hInv
    exact ⟨⟨d.index f a, hidx, hs⟩, hidx⟩
  · rintro ⟨⟨σ, hσ, hsign⟩, hidx⟩
    classical
    obtain ⟨V, hVU, hV, haV, hVsel⟩ := hf.exists_effective_selection hU ha
    let I := locallyEffectivePieces f P U a
    let := Fintype.ofFinite I
    let e := Fintype.equivFin I
    let R (i : Fin (Fintype.card I)) := P (e.symm i)
    have hR : IsPiecewiseC1WithOn f R V := by
      refine ⟨⟨hVsel.1.1, ?_⟩, fun i => hVsel.2 (e.symm i)⟩
      intro x hx
      obtain ⟨i, hi⟩ := hVsel.1.2 x hx
      exact ⟨e i, by simpa only [activePieces, mem_ofPred_eq, R, Equiv.symm_apply_apply] using hi⟩
    have hbase (i : Fin (Fintype.card I)) : R i a = f a :=
      (hf.1.locallyEffectivePieces_subset_activePieces (fun i => (hf.2 i).continuousOn) ha
        (e.symm i).2).symm
    have hRS (i : Fin (Fintype.card I)) : 0 < (σ : ℝ) * (fderiv ℝ (R i) a).toLinearMap.det := by
      apply hsign
      rw [hf.limitingJacobianWithin_eq hU ha]
      exact mem_image_of_mem _ (e.symm i).2
    obtain ⟨W, hWV, hW, haW, C, L, hL, hAnti⟩ :=
      theorem_4_6_5_local_inverse_of_unit_index_and_coherent_charts d hR hV haV hbase hσ hRS hidx
    exact ⟨W, hWV.trans hVU, hW, haW, C, L, hL, hAnti⟩

/-- The equivalence of (d) and (e) in **Theorem 4.6.5** of
[facchinei2003finite], using the supplied degree in the ambient space. -/
theorem theorem_4_6_5_d_iff_e (d : BrouwerDegree E)
    {f : E → E} {P : Fin k → E → E} {U : Set E} {a : E}
    (hf : IsPiecewiseC1WithOn f P U) (hU : IsOpen U) (ha : a ∈ U) :
    Function.Bijective (bouligandDerivative f a) ↔
      Function.Injective (bouligandDerivative f a) := by
  classical
  have hPA : IsPiecewiseAffine (bouligandDerivative f a) := by
    obtain ⟨hc, S, hS⟩ := (lemma_4_6_1 hf hU ha).2.1
    refine ⟨hc, S.image ContinuousLinearMap.toContinuousAffineMap, fun x => ?_⟩
    obtain ⟨P, hP, he⟩ := hS x
    exact ⟨P.toContinuousAffineMap, Finset.mem_image.mpr ⟨P, hP, rfl⟩, he⟩
  exact ⟨Function.Bijective.injective, fun hi => hPA.bijective_of_injective_of_degree hi d⟩

/-- The implication from (b) to (c) in **Theorem 4.6.5** of
[facchinei2003finite]. -/
theorem theorem_4_6_5_b_implies_c (d : BrouwerDegree E)
    {f : E → E} {P : Fin k → E → E} {U : Set E} {a : E}
    (hf : IsPiecewiseC1WithOn f P U) (hU : IsOpen U) (ha : a ∈ U)
    (hSign : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ A ∈ limitingJacobianWithin f U a,
      0 < (σ : ℝ) * A.toLinearMap.det)
    (hIndex : d.index f a = 1 ∨ d.index f a = -1) :
    IsGloballyLipschitzHomeomorphism (bouligandDerivative f a) := by
  have hI := (theorem_4_6_5_a_iff_b d hf hU ha).mpr ⟨hSign, hIndex⟩
  have hInj := (theorem_4_6_5_a_injective_and_nonsingular hf hU ha hI).1
  exact (theorem_4_6_5_c_iff_d hf hU ha).mpr ((theorem_4_6_5_d_iff_e d hf hU ha).mpr hInj)

/-- Under the limiting-Jacobian inclusion in **Theorem 4.6.5**, global
bi-Lipschitz invertibility of the directional model implies local
bi-Lipschitz invertibility of the original piecewise smooth map. -/
theorem theorem_4_6_5_c_implies_a_of_limitingJacobian_subset (d : BrouwerDegree E)
    {f : E → E} {P : Fin k → E → E} {U : Set E} {a : E}
    (hf : IsPiecewiseC1WithOn f P U) (hU : IsOpen U) (ha : a ∈ U)
    (hsub : limitingJacobianWithin f U a ⊆ limitingJacobianWithin (bouligandDerivative f a) univ 0)
    (hInv : IsGloballyLipschitzHomeomorphism (bouligandDerivative f a)) :
    IsLocallyLipschitzHomeomorphAtOn U f a := by
  let D := bouligandDerivative f a
  obtain ⟨e, he, K, L, hL, hR⟩ := hInv
  have hLoc : IsLocallyLipschitzHomeomorphAtOn univ D 0 := by
    change (e : E → E) = D at he
    rw [← he]
    refine ⟨univ, subset_rfl, isOpen_univ, mem_univ _, K, L, hL.lipschitzOnWith,
      AntilipschitzWith.of_le_mul_dist ?_⟩
    intro x y
    have h := hR.dist_le_mul (e (x : E)) (e (y : E))
    change dist (x : E) (y : E) ≤ (L : ℝ) * dist (e (x : E)) (e (y : E))
    simpa only [e.symm_apply_apply] using h
  obtain ⟨hidx, hs⟩ := limitingJacobian_det_sign_of_locallyLipschitzHomeomorphAtOn d hLoc
  have hdet (A : E →L[ℝ] E) (hA : A ∈ limitingJacobianWithin f U a) :
      0 < (d.index D 0 : ℝ) * A.toLinearMap.det := hs A (hsub hA)
  have hUnit (A : E →L[ℝ] E) (hA : A ∈ definition_4_6_2 U f a) : IsUnit A := by
    have hn : A.toLinearMap.det ≠ 0 := fun he => lt_irrefl (0 : ℝ) (by simpa [he] using hdet A hA)
    have hi : Function.Injective A := LinearMap.ker_eq_bot.mp
      (not_not.mp fun he => hn (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr he))
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  have heq : d.index f a = d.index D 0 := theorem_4_6_5_index_eq d hf hU ha hUnit
  apply (theorem_4_6_5_a_iff_b d hf hU ha).mpr
  exact ⟨⟨d.index D 0, hidx, hdet⟩, heq.symm ▸ hidx⟩

/-- The five conditions in **Theorem 4.6.5** of [facchinei2003finite]. The
limiting-Jacobian inclusion supplies the implication back to local invertibility. -/
theorem theorem_4_6_5 (d : BrouwerDegree E)
    {f : E → E} {P : Fin k → E → E} {U : Set E} {a : E}
    (hf : IsPiecewiseC1WithOn f P U) (hU : IsOpen U) (ha : a ∈ U) :
    let A := IsLocallyLipschitzHomeomorphAtOn U f a
    let B := (∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ M ∈ limitingJacobianWithin f U a,
      0 < (σ : ℝ) * M.toLinearMap.det) ∧ (d.index f a = 1 ∨ d.index f a = -1)
    let C := IsGloballyLipschitzHomeomorphism (bouligandDerivative f a)
    let D := Function.Bijective (bouligandDerivative f a)
    let I := Function.Injective (bouligandDerivative f a)
    (A ↔ B) ∧ (B → C) ∧ (C ↔ D) ∧ (D ↔ I) ∧
      (limitingJacobianWithin f U a ⊆ limitingJacobianWithin (bouligandDerivative f a) univ 0 →
        C → A) :=
  ⟨theorem_4_6_5_a_iff_b d hf hU ha,
    fun h => theorem_4_6_5_b_implies_c d hf hU ha h.1 h.2,
    theorem_4_6_5_c_iff_d hf hU ha, theorem_4_6_5_d_iff_e d hf hU ha,
    theorem_4_6_5_c_implies_a_of_limitingJacobian_subset d hf hU ha⟩

end FacchineiPang.Chapter04
