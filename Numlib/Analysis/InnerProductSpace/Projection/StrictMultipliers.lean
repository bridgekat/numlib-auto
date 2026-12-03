/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.SchurModel
import Numlib.Analysis.Variational.Inequality.Projection

/-!
# Strict multipliers and uniqueness of projection models
-/

open Set

namespace Constrained

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {g : κ → E → ℝ} {F : E → E} {x : E}

open scoped Classical in
omit [FiniteDimensional ℝ E] in
private theorem supportedGradientMap_zeroExtend {J L : Finset κ} (hsub : L ⊆ J)
    (p : E) (l : EuclideanSpace ℝ L) :
    let w (i : κ) := if hi : i ∈ L then l ⟨i, hi⟩ else 0
    supportedGradientMap g J p (WithLp.toLp 2 fun j : J => w j) =
      supportedGradientMap g L p l := by
  classical
  let w (i : κ) := if hi : i ∈ L then l ⟨i, hi⟩ else 0
  calc
    _ = ∑ j : J, w j • gradient (g j) p := supportedGradientMap_apply _ _ _ _
    _ = ∑ j ∈ J, w j • gradient (g j) p :=
      Finset.sum_coe_sort J (fun j => w j • gradient (g j) p)
    _ = ∑ j ∈ L, w j • gradient (g j) p := by
      symm
      apply Finset.sum_subset hsub
      intro i _ hi
      simp [w, hi]
    _ = ∑ j : L, w j • gradient (g j) p :=
      (Finset.sum_coe_sort L (fun j => w j • gradient (g j) p)).symm
    _ = ∑ j : L, l j • gradient (g j) p := by
      apply Finset.sum_congr rfl
      intro j _
      simp [w, j.2]
    _ = _ := (supportedGradientMap_apply _ _ _ _).symm

omit [CompleteSpace E] in
private theorem schurProjectionOperator_congr
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {G G' : E →ₗ[ℝ] E} {T T' : U →ₗ[ℝ] E}
    {hG : G.IsCoercive} {hG' : G'.IsCoercive}
    {hT : Function.Injective T} {hT' : Function.Injective T'}
    (h₁ : G = G') (h₂ : T = T') :
    schurProjectionOperator G hG T hT = schurProjectionOperator G' hG' T' hT' := by
  cases h₁
  cases h₂
  rfl

/-- At the scaled projection input of a VI solution, an independent full
active block with a strictly positive multiplier produces the only model.
Its multiplier is scaled by the inverse weight. -/
theorem projectionNewtonOperators_eq_singleton_of_strictMultiplier
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (J : Finset κ) (hJ : (J : Set κ) = activeSet g x)
    (hI : LinearIndependent ℝ (fun j : J => gradient (g j) x))
    (l : EuclideanSpace ℝ J) (hl : ∀ j, 0 < l j)
    (hstat : supportedGradientMap g J x l = -F x) {c : ℝ} (hc : 0 < c) :
    let l' := c⁻¹ • l
    let G := projectionNewtonMetric g J x l'
    let T : EuclideanSpace ℝ J →ₗ[ℝ] E := supportedGradientMap g J x
    let hG : G.IsCoercive := ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one hg hcv
      J x l' (fun j => mul_nonneg (inv_nonneg.mpr hc.le) (hl j).le)⟩
    let hT : Function.Injective T := (supportedGradientMap_injective_iff g J x).mpr hI
    projectionNewtonOperators hg hcv (x - c⁻¹ • F x) =
      {schurProjectionOperator G hG T hT} := by
  classical
  let K := inequalityFeasible g
  let u := x - c⁻¹ • F x
  have hK : K = ⋂ j, {p | g j p ≤ 0} := by ext p; simp [K, inequalityFeasible]
  have hKne : K.Nonempty := ⟨x, hx.1⟩
  have hKcl : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun j => isClosed_le (hg j).continuous continuous_const
  have hKcv : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun j => by simpa using (hcv j).convex_le 0
  have hp : bestApprox K u = x := by
    refine (bestApprox_eq_iff hKne hKcl hKcv).mpr ⟨hx.1, fun z hz => ?_⟩
    have hv := (isVariationalInequalitySolution_zero_zero_iff.mp hx).2 z hz
    rw [show u - x = -(c⁻¹ • F x) by dsimp only [u]; abel, inner_neg_left,
      real_inner_smul_left, neg_nonpos]
    exact mul_nonneg (inv_nonneg.mpr hc.le) hv
  let l₀ := c⁻¹ • l
  let G := projectionNewtonMetric g J x l₀
  let T : EuclideanSpace ℝ J →ₗ[ℝ] E := supportedGradientMap g J x
  have hpos (j : J) : 0 < l₀ j := mul_pos (inv_pos.mpr hc) (hl j)
  let hG : G.IsCoercive := ⟨1, one_pos,
    projectionNewtonMetric_isCoerciveWith_one hg hcv J x l₀ fun j => (hpos j).le⟩
  let hT : Function.Injective T := (supportedGradientMap_injective_iff g J x).mpr hI
  change projectionNewtonOperators hg hcv u = {schurProjectionOperator G hG T hT}
  have hI' : LinearIndependent ℝ (fun j : J => gradient (g j) (bestApprox K u)) := hp ▸ hI
  have hm₀ : IsSupportedProjectionMultiplier g J u l₀ := by
    change (J : Set κ) ⊆ activeSet g (bestApprox K u) ∧ (∀ j, 0 ≤ l₀ j) ∧
      supportedGradientMap g J (bestApprox K u) l₀ = u - bestApprox K u
    rw [hp]
    refine ⟨hJ.le, fun j => (hpos j).le, ?_⟩
    rw [show l₀ = c⁻¹ • l from rfl, map_smul, hstat, smul_neg]
    dsimp only [u]
    abel
  have he : ∀ (L : Finset κ) (w : EuclideanSpace ℝ L)
      (hL : LinearIndependent ℝ (fun j : L => gradient (g j) (bestApprox K u)))
      (hw : IsSupportedProjectionMultiplier g L u w),
      schurProjectionOperator (projectionNewtonMetric g L (bestApprox K u) w)
        ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one hg hcv L (bestApprox K u) w hw.2.1⟩
        (supportedGradientMap g L (bestApprox K u) : EuclideanSpace ℝ L →ₗ[ℝ] E)
        ((supportedGradientMap_injective_iff g L (bestApprox K u)).mpr hL) =
          schurProjectionOperator G hG T hT := by
    intro L w hL hw
    have hsub : L ⊆ J := by
      intro i hi
      have hh : i ∈ activeSet g (bestApprox K u) := hw.1 hi
      rw [hp, ← hJ] at hh
      exact hh
    let e : EuclideanSpace ℝ J := WithLp.toLp 2 fun i =>
      if hi : i.1 ∈ L then w ⟨i, hi⟩ else 0
    have he : supportedGradientMap g J x e = supportedGradientMap g L x w :=
      supportedGradientMap_zeroExtend hsub x w
    have ht : supportedGradientMap g L x w = supportedGradientMap g J x l₀ := by
      have hh := hw.2.2.trans hm₀.2.2.symm
      change supportedGradientMap g L (bestApprox K u) w =
        supportedGradientMap g J (bestApprox K u) l₀ at hh
      rwa [hp] at hh
    have hel : e = l₀ := hT (he.trans ht)
    have hJL : J ⊆ L := by
      intro i hi
      by_contra hn
      have hzero : e ⟨i, hi⟩ = 0 := by simp [e, hn]
      rw [hel] at hzero
      exact (hpos ⟨i, hi⟩).ne' hzero
    have hh : L = J := Finset.Subset.antisymm hsub hJL
    subst L
    have hw' := IsSupportedProjectionMultiplier.eq hI' hw hm₀
    subst w
    exact schurProjectionOperator_congr
      (congrArg (fun p => projectionNewtonMetric g J p l₀) hp)
      (congrArg (fun p => (supportedGradientMap g J p : EuclideanSpace ℝ J →ₗ[ℝ] E)) hp)
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨?_, ?_⟩
  · refine ⟨J, l₀, hI', hm₀, ?_⟩
    exact (he J l₀ hI' hm₀).symm
  · rintro A ⟨L, w, hL, hw, rfl⟩
    exact he L w hL hw

end Constrained
