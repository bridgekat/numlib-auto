/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.VaryingRange
import Numlib.Optimization.Constrained.DirectionalPrimalDual
import Numlib.Optimization.Constrained.PersistentGradientBasis

/-!
# Invariance of the directional AVI under the choice of multiplier
-/

open ContinuousLinearMap Filter Function Set Topology
open scoped RealInnerProductSpace

namespace Constrained

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "E" => EuclideanSpace ℝ κ
local notation "M" => EuclideanSpace ℝ ι

set_option maxHeartbeats 1000000 in
-- Comparing the directional models requires two stationarity derivatives and a finite basis sum.
/-- The two directional models agree on differences of primal optimal
directions when the gradients on their combined multiplier support have
a persistent basis. -/
theorem isDirectionalAVI_iff_of_persistentGradientBasis
    {a : ι → E × P → E} {F : E × P → E} {q₀ : E × P} {b : ι → ℝ} {I : Set ι}
    {v : E} {dp : P} {ell μ : M}
    (hF : DifferentiableAt ℝ F q₀) (ha : ∀ i, DifferentiableAt ℝ (a i) q₀)
    (hell : ell ∈ directionalCriticalMultipliers I (fun i => a i q₀) b (F q₀))
    (hμ : μ ∈ directionalCriticalMultipliers I (fun i => a i q₀) b (F q₀))
    (hp : persistentGradientBasis a q₀ {i | 0 < ell i ∨ 0 < μ i}) :
    let D := directionalCriticalPrimalSet I (fun i => a i q₀) b (F q₀)
    let L (l : M) (q : E × P) := F q + ∑ i, l i • a i q
    IsVariationalInequalitySolution (fun z => fderiv ℝ (L ell) q₀ (z, dp)) 0 0 D v ↔
      IsVariationalInequalitySolution (fun z => fderiv ℝ (L μ) q₀ (z, dp)) 0 0 D v := by
  classical
  let D := directionalCriticalPrimalSet I (fun i => a i q₀) b (F q₀)
  let L (l : M) (q : E × P) := F q + ∑ i, l i • a i q
  let H (q : E × P) := L ell q - L μ q
  obtain ⟨J, hJ, hind, hspan⟩ := hp
  let A (q : E × P) : EuclideanSpace ℝ J →L[ℝ] E :=
    ∑ j : J, (PiLp.proj 2 (fun _ : J => ℝ) j).smulRight (a j q)
  have hA (q : E × P) (z : EuclideanSpace ℝ J) : A q z = ∑ j : J, z j • a j q := by
    simp only [A, sum_apply, smulRight_apply, PiLp.proj_apply]
  have hAi : Injective (A q₀) := by
    intro x y hxy
    simp only [hA] at hxy
    have he : ∑ j : J, (x j - y j) • a j q₀ = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hxy, sub_self]
    ext i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hind _ he i)
  have hAd : DifferentiableAt ℝ A q₀ := by
    apply DifferentiableAt.fun_sum
    intro j _
    exact (smulRightL ℝ (EuclideanSpace ℝ J) E
      (PiLp.proj 2 (fun _ : J => ℝ) j)).differentiableAt.comp _ (ha j)
  have hLd (l : M) : DifferentiableAt ℝ (L l) q₀ :=
    hF.add (DifferentiableAt.fun_sum fun i _ => (ha i).const_smul (l i))
  have hHd := (hLd ell).hasFDerivAt.sub (hLd μ).hasFDerivAt
  have hH0 : H q₀ = 0 := by
    change L ell q₀ - L μ q₀ = 0
    rw [show L ell q₀ = 0 from hell.1.2.2, show L μ q₀ = 0 from hμ.1.2.2, sub_zero]
  have hR : ∀ᶠ q in 𝓝 q₀, H q ∈ (A q).range := by
    filter_upwards [hspan] with q hq
    have hgen : Submodule.span ℝ (range fun j : J => a j q) ≤ (A q).range := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      refine ⟨EuclideanSpace.single j 1, ?_⟩
      change (A q) (EuclideanSpace.single j 1) = a j q
      rw [hA]
      simp [PiLp.single_apply, ite_smul]
    have hH : H q = ∑ i, (ell i - μ i) • a i q := by
      simp only [H, L, sub_smul, Finset.sum_sub_distrib, add_sub_add_left_eq_sub]
    rw [hH]
    apply Submodule.sum_mem
    intro i _
    by_cases hh : 0 < ell i ∨ 0 < μ i
    · exact Submodule.smul_mem _ _ (hgen (hq i hh))
    · have he : ell i = 0 := le_antisymm (le_of_not_gt fun h => hh (Or.inl h)) (hell.1.1 i)
      have hm : μ i = 0 := le_antisymm (le_of_not_gt fun h => hh (Or.inr h)) (hμ.1.1 i)
      simp [he, hm]
  have hdiff := hHd.range_le_of_eventually_mem_range hH0 hAd hAi hR
  have he (z w : E) (hz : z ∈ D) (hw : w ∈ D) :
      ⟪fderiv ℝ (L ell) q₀ (z, dp), w - z⟫ =
        ⟪fderiv ℝ (L μ) q₀ (z, dp), w - z⟫ := by
    apply sub_eq_zero.mp
    rw [← inner_sub_left]
    have hh : (fderiv ℝ (L ell) q₀ - fderiv ℝ (L μ) q₀) (z, dp) ∈ (A q₀).range :=
      hdiff ⟨(z, dp), rfl⟩
    obtain ⟨l, hl⟩ := hh
    change A q₀ l =
      fderiv ℝ (L ell) q₀ (z, dp) - fderiv ℝ (L μ) q₀ (z, dp) at hl
    rw [← hl, hA, sum_inner]
    apply Finset.sum_eq_zero
    intro j _
    have hrow : ⟪a j q₀, w⟫ + b j = 0 ∧ ⟪a j q₀, z⟫ + b j = 0 := by
      rcases hJ j.2 with h | h
      · exact ⟨directional_primal_complementary_of_dual_optimal hell hw h,
          directional_primal_complementary_of_dual_optimal hell hz h⟩
      · exact ⟨directional_primal_complementary_of_dual_optimal hμ hw h,
          directional_primal_complementary_of_dual_optimal hμ hz h⟩
    have hzero : ⟪a j q₀, w - z⟫ = 0 := by rw [inner_sub_right]; linarith
    rw [real_inner_smul_left, hzero, mul_zero]
  dsimp only
  rw [isVariationalInequalitySolution_zero_zero_iff, isVariationalInequalitySolution_zero_zero_iff]
  exact and_congr_right fun hv => forall₂_congr fun w hw => by rw [he v w hv hw]

end Constrained
