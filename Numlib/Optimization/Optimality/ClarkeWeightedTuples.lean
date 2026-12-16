/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.ScalarCompositionRules
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Products

/-!
# Clarke gradient bounds from finite families
-/

open Filter Set
open scoped Topology NNReal RealInnerProductSpace

namespace Optimization

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]
variable {f : ι → E → ℝ} {a : E}

omit [FiniteDimensional ℝ E] in
/-- A derivative along the base ray is bounded by the Clarke derivative
for a locally Lipschitz scalar function. -/
theorem HasRightLineDerivAt.le_clarkeDerivative {f₀ : E → ℝ} {d : E} {v : ℝ}
    {U : Set E} {K : NNReal} (h : HasRightLineDerivAt f₀ v a d)
    (hU : U ∈ 𝓝 a) (hK : LipschitzOnWith K f₀ U) :
    v ≤ clarkeDerivative f₀ a d := by
  by_contra! hn
  obtain ⟨q, hq, hq'⟩ := exists_between hn
  have hlim := hasRightLineDerivAt_iff_tendsto.mp h
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), q ≤ (f₀ (a + t • d) - f₀ a) / t := by
    simpa only [rightLineSlope, smul_eq_mul, ← div_eq_inv_mul] using
      (hlim.eventually (lt_mem_nhds hq')).mono fun _ ht => ht.le
  exact hq.not_ge (le_clarkeDerivative_of_eventually_base_quotient_ge hU hK hb)

/-- Weighted sums of one Clarke subgradient from each member of a finite family. -/
def clarkeWeightedSubgradients (c : ι → ℝ) (f : ι → E → ℝ) (a : E) : Set E :=
  {ξ | ∃ u : ι → E, (∀ i, u i ∈ clarkeSubgradient (f i) a) ∧ ∑ i, c i • u i = ξ}

/-- For a smooth scalar outer function of finitely many scalar functions,
the weighted sum of their subgradients bounds the composite gradient.
With nonnegative outer coefficients and regular inner functions the
bound is exact. -/
theorem clarkeSubgradient_comp_finite_outer
    (hf : ∀ i, ∃ Ki : NNReal, ∃ Ui ∈ 𝓝 a, LipschitzOnWith Ki (f i) Ui)
    {q : EuclideanSpace ℝ ι → ℝ} {c : ι → ℝ}
    (hq : ContDiffAt ℝ 1 q (WithLp.toLp 2 (fun i => f i a)))
    (hD : HasFDerivAt q (∑ i, c i • PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i)
      (WithLp.toLp 2 (fun i => f i a))) :
    let F (x : E) := WithLp.toLp 2 (fun i => f i x)
    clarkeSubgradient (q ∘ F) a ⊆ clarkeWeightedSubgradients c f a ∧
      ((∀ i, 0 ≤ c i) → (∀ i, IsClarkeRegularAt (f i) a) →
        clarkeSubgradient (q ∘ F) a = clarkeWeightedSubgradients c f a) := by
  classical
  let F (x : E) := WithLp.toLp 2 (fun i => f i x)
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  choose K U hU hLip using hf
  let W := {x : E | ∀ i, x ∈ U i}
  have hW : W ∈ 𝓝 a := eventually_all.mpr hU
  let KW := Finset.univ.sup K
  have hFW₀ : LipschitzOnWith KW (fun x i => f i x) W := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    exact ((hLip i).norm_sub_le (hx i) (hy i)).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup (f := K) (Finset.mem_univ i)) (norm_nonneg _))
  have hFW : LipschitzOnWith (‖T.toContinuousLinearMap‖₊ * KW) F W :=
    T.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith hFW₀
  obtain ⟨L, V, hV, hqL⟩ := hq.exists_lipschitzOnWith
  let Q := W ∩ F ⁻¹' V
  have hQ : Q ∈ 𝓝 a := inter_mem hW ((hFW.continuousOn.continuousAt hW).eventually hV)
  have hLQ : LipschitzOnWith (L * (‖T.toContinuousLinearMap‖₊ * KW)) (q ∘ F) Q :=
    hqL.comp (hFW.mono inter_subset_left) (fun _ hy => hy.2)
  let L₀ : EuclideanSpace ℝ ι →L[ℝ] ℝ := ∑ i, c i • PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i
  have hJ : clarkeJacobianWithin (q ∘ F) univ a =
      (fun A => L₀.comp A) '' clarkeJacobianWithin F univ a := by
    rw [clarkeJacobianWithin_comp_eq_of_contDiffAt_outer hW hFW hq, hD.fderiv]
  have hrepr : clarkeJacobianWithin (q ∘ F) univ a =
      (InnerProductSpace.toDual ℝ E) '' clarkeSubgradient (q ∘ F) a :=
    clarkeJacobianWithin_eq_toDual_image_clarkeSubgradient isOpen_univ (mem_univ _) hQ hLQ
  have hsubset : clarkeSubgradient (q ∘ F) a ⊆ clarkeWeightedSubgradients c f a := by
    intro ξ hξ
    let B := InnerProductSpace.toDual ℝ E ξ
    have hB : B ∈ clarkeJacobianWithin (q ∘ F) univ a :=
      hrepr.symm ▸ mem_image_of_mem _ hξ
    rw [hJ] at hB
    obtain ⟨A, hA, hAB⟩ := hB
    have hrow (i : ι) : ∃ ξi ∈ clarkeSubgradient (f i) a,
        (InnerProductSpace.toDual ℝ E ξi) = (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i).comp A := by
      have h :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i).comp_mem_clarkeJacobianWithin hA
      change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i).comp A ∈
        clarkeJacobianWithin (f i) univ a at h
      rwa [clarkeJacobianWithin_eq_toDual_image_clarkeSubgradient
        isOpen_univ (mem_univ _) (hU i) (hLip i)] at h
    choose u hu hAu using hrow
    refine ⟨u, hu, ?_⟩
    apply (InnerProductSpace.toDual ℝ E).injective
    apply ContinuousLinearMap.ext
    intro d
    change InnerProductSpace.toDual ℝ E (∑ i, c i • u i) d = B d
    rw [← hAB]
    simp only [map_sum, map_smul, sum_apply, smul_apply, hAu,
      ContinuousLinearMap.comp_apply, PiLp.proj_apply, L₀]
  refine ⟨hsubset, fun hc hreg => le_antisymm hsubset ?_⟩
  rintro ξ ⟨u, hu, rfl⟩
  let D (d : E) (i : ι) := clarkeDerivative (f i) a d
  have hFdir₀ : HasBouligandDerivativeAt (fun x i => f i x) D a :=
    HasBouligandDerivativeAt.pi fun i => ⟨⟨K i, U i, hU i, hLip i⟩, hreg i⟩
  have hT : HasBouligandDerivativeAt (T : (ι → ℝ) → EuclideanSpace ℝ ι)
      (T : (ι → ℝ) → EuclideanSpace ℝ ι) (fun i => f i a) :=
    T.toContinuousLinearMap.hasStrictFDerivAt.hasStrongBouligandDerivativeAt.1
  have hFdir : HasBouligandDerivativeAt F (fun d => T (D d)) a :=
    HasBouligandDerivativeAt.comp (f := fun x i => f i x) (x := a) hT hFdir₀
  have hqDir : HasBouligandDerivativeAt q (L₀ : EuclideanSpace ℝ ι → ℝ) (F a) := by
    have h := (hq.hasStrictFDerivAt_fderiv one_ne_zero).hasStrongBouligandDerivativeAt.1
    rwa [hD.fderiv] at h
  have hQdir := HasBouligandDerivativeAt.comp (f := F) (x := a) hqDir hFdir
  intro d
  have hD' : L₀ (T (D d)) ≤ clarkeDerivative (q ∘ F) a d :=
    HasRightLineDerivAt.le_clarkeDerivative (hQdir.2 d) hQ hLQ
  refine le_trans ?_ hD'
  simp only [L₀, sum_apply, smul_apply, PiLp.proj_apply, sum_inner,
    real_inner_smul_left, T, PiLp.continuousLinearEquiv_symm_apply, D, smul_eq_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i d) (hc i)

/-- The weighted-sum rule with arbitrary coefficients, and exactness
for regular summands with nonnegative coefficients. -/
theorem clarkeSubgradient_weightedSum
    (hf : ∀ i, ∃ Ki : NNReal, ∃ Ui ∈ 𝓝 a, LipschitzOnWith Ki (f i) Ui) (c : ι → ℝ) :
    clarkeSubgradient (fun x => ∑ i, c i * f i x) a ⊆ clarkeWeightedSubgradients c f a ∧
      ((∀ i, 0 ≤ c i) → (∀ i, IsClarkeRegularAt (f i) a) →
        clarkeSubgradient (fun x => ∑ i, c i * f i x) a = clarkeWeightedSubgradients c f a) := by
  let P : EuclideanSpace ℝ ι →L[ℝ] ℝ := ∑ i, c i • PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i
  have h := clarkeSubgradient_comp_finite_outer hf P.contDiff.contDiffAt P.hasFDerivAt
  have he : (P : EuclideanSpace ℝ ι → ℝ) ∘ (fun x => WithLp.toLp 2 (fun i => f i x)) =
      fun x => ∑ i, c i * f i x := by
    funext x
    simp only [Function.comp_apply, P, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
  dsimp only at h
  rwa [he] at h

end Optimization
