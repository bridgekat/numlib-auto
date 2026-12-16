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
/-- Directional models at two optimal multipliers agree at a direction
realized by a curve along which their combined gradient support has a
persistent spanning basis. -/
theorem isDirectionalAVI_iff_of_persistentGradientBasis_along_curve
    {a : ι → E × P → E} {F : E × P → E} {q₀ : E × P} {b : ι → ℝ} {I : Set ι}
    {v : E} {dp : P} {ell μ : M}
    (hF : DifferentiableAt ℝ F q₀) (ha : ∀ i, DifferentiableAt ℝ (a i) q₀)
    (hell : ell ∈ directionalCriticalMultipliers I (fun i => a i q₀) b (F q₀))
    (hμ : μ ∈ directionalCriticalMultipliers I (fun i => a i q₀) b (F q₀))
    {q : ℝ → E × P} (hq₀ : q 0 = q₀) (hq : HasDerivWithinAt q (v, dp) (Ici 0) 0)
    (hp : ∃ J : Finset ι, (J : Set ι) ⊆ {i | 0 < ell i ∨ 0 < μ i} ∧
      LinearIndependent ℝ (fun j : J => a j q₀) ∧
      ∀ᶠ t in 𝓝[≥] 0, ∀ i, (0 < ell i ∨ 0 < μ i) →
        a i (q t) ∈ Submodule.span ℝ (range fun j : J => a j (q t))) :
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
    exact (smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ J) E
      (PiLp.proj 2 (fun _ : J => ℝ) j)).differentiableAt.comp _ (ha j)
  have hLd (l : M) : DifferentiableAt ℝ (L l) q₀ :=
    hF.add (DifferentiableAt.fun_sum fun i _ => (ha i).const_smul (l i))
  have hHd := (hLd ell).hasFDerivAt.sub (hLd μ).hasFDerivAt
  have hH0 : H q₀ = 0 := by
    change L ell q₀ - L μ q₀ = 0
    rw [show L ell q₀ = 0 from hell.1.2.2, show L μ q₀ = 0 from hμ.1.2.2, sub_zero]
  have hR : ∀ᶠ t in 𝓝[≥] 0, H (q t) ∈ (A (q t)).range := by
    filter_upwards [hspan] with t ht
    let q' := q t
    change H q' ∈ (A q').range
    have hgen : Submodule.span ℝ (range fun j : J => a j q') ≤ (A q').range := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      refine ⟨EuclideanSpace.single j 1, ?_⟩
      change (A q') (EuclideanSpace.single j 1) = a j q'
      rw [hA]
      simp [PiLp.single_apply, ite_smul]
    have hH : H q' = ∑ i, (ell i - μ i) • a i q' := by
      simp only [H, L, sub_smul, Finset.sum_sub_distrib, add_sub_add_left_eq_sub]
    rw [hH]
    apply Submodule.sum_mem
    intro i _
    by_cases hh : 0 < ell i ∨ 0 < μ i
    · exact Submodule.smul_mem _ _ (hgen (ht i hh))
    · have he : ell i = 0 := le_antisymm (le_of_not_gt fun h => hh (Or.inl h)) (hell.1.1 i)
      have hm : μ i = 0 := le_antisymm (le_of_not_gt fun h => hh (Or.inr h)) (hμ.1.1 i)
      simp [he, hm]
  have hdiff := hHd.mem_range_of_derivWithinAt_curve hH0 hAd hAi hq₀ hq hR
  have he (w : E) (hz : v ∈ D) (hw : w ∈ D) :
      ⟪fderiv ℝ (L ell) q₀ (v, dp), w - v⟫ =
        ⟪fderiv ℝ (L μ) q₀ (v, dp), w - v⟫ := by
    apply sub_eq_zero.mp
    rw [← inner_sub_left]
    obtain ⟨l, hl⟩ := hdiff
    change A q₀ l =
      fderiv ℝ (L ell) q₀ (v, dp) - fderiv ℝ (L μ) q₀ (v, dp) at hl
    rw [← hl, hA, sum_inner]
    apply Finset.sum_eq_zero
    intro j _
    have hrow : ⟪a j q₀, w⟫ + b j = 0 ∧ ⟪a j q₀, v⟫ + b j = 0 := by
      rcases hJ j.2 with h | h
      · exact ⟨directional_primal_complementary_of_dual_optimal hell hw h,
          directional_primal_complementary_of_dual_optimal hell hz h⟩
      · exact ⟨directional_primal_complementary_of_dual_optimal hμ hw h,
          directional_primal_complementary_of_dual_optimal hμ hz h⟩
    have hzero : ⟪a j q₀, w - v⟫ = 0 := by rw [inner_sub_right]; linarith
    rw [real_inner_smul_left, hzero, mul_zero]
  dsimp only
  rw [isVariationalInequalitySolution_zero_zero_iff, isVariationalInequalitySolution_zero_zero_iff]
  exact and_congr_right fun hv => forall₂_congr fun w hw => by rw [he w hv hw]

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
  let q (t : ℝ) := q₀ + t • (v, dp)
  have hq₀ : q 0 = q₀ := by simp [q]
  have hq : HasDerivWithinAt q (v, dp) (Ici 0) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (v, dp)).const_add q₀
    simpa only [id_eq, one_smul] using h.hasDerivWithinAt
  have hT : Tendsto q (𝓝[≥] 0) (𝓝 q₀) := hq₀ ▸ hq.continuousWithinAt.tendsto
  obtain ⟨J, hJ, hJi, hspan⟩ := hp
  exact isDirectionalAVI_iff_of_persistentGradientBasis_along_curve hF ha hell hμ hq₀ hq
    ⟨J, hJ, hJi, hT.eventually hspan⟩

end Constrained
