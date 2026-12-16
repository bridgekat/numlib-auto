/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Numlib.Analysis.Variational.Inequality.Gap.Derivative
import Numlib.Analysis.Variational.Inequality.Isolation
import Numlib.Analysis.Variational.Inequality.AffineKernel

/-!
# Stationarity of the regularized gap program
-/

open Set Filter ConvexAnalysis
open scoped Topology

namespace RegularizedGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {A : E →ₗ[ℝ] E} {F : E → E} {x : E}

/-- The gap pair cone intersects the tangent at the test point, the negative tangent at
its maximizer, and the halfspace with nonpositive pairing with the field value. -/
def pairCone (K : Set E) (v x y : E) : Set E :=
  {d | d ∈ posTangentConeAt K x ∧ -d ∈ posTangentConeAt K y ∧ inner ℝ v d ≤ 0}

/-- Stationarity of the constrained regularized-gap objective. -/
def IsStationary (K : Set E) (A : E →ₗ[ℝ] E) (F : E → E) (x : E) : Prop :=
  IsVariationalInequalitySolution (fun _ => gradient (value K A F) x) 0 0 K x

variable (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
  (hA : A.IsCoercive) (hS : A.IsSymmetric)

private theorem orthogonalOn_pairCone_of_isSolution
    (hx : IsVariationalInequalitySolution F 0 0 K x) :
    ∀ d ∈ pairCone K (F x) x (maximizer hne hcl hcv hA F x),
      inner ℝ (F x) d = 0 := by
  intro d hd
  exact le_antisymm hd.2.2
    (inner_nonneg_on_posTangentConeAt (isVariationalInequalitySolution_zero_zero_iff.mp hx).2 hd.1)

include hne hcl hcv hA hS in
/-- At a VI solution, the gap gradient equals the original field and the point is stationary. -/
theorem isStationary_of_isSolution {D : E →L[ℝ] E} (hF : HasFDerivAt F D x)
    (hx : IsVariationalInequalitySolution F 0 0 K x) : IsStationary K A F x := by
  have hy := (maximizer_eq_self_iff hne hcl hcv hA F x).mpr hx
  have hg := (hasGradientAt_value hne hcl hcv hA hS hF).gradient
  rw [hy, sub_self, map_zero, add_zero, map_zero, sub_zero] at hg
  rw [IsStationary, hg, isVariationalInequalitySolution_zero_zero_iff]
  exact isVariationalInequalitySolution_zero_zero_iff.mp hx

include hS in
/-- At a stationary point, the VI and the two pair-cone criteria are equivalent. -/
theorem stationarity_criteria {D : E →L[ℝ] E} (hF : HasFDerivAt F D x)
    (hx : IsStationary K A F x) :
    let T := pairCone K (F x) x (maximizer hne hcl hcv hA F x)
    (IsVariationalInequalitySolution F 0 0 K x ↔ ∀ d ∈ T, inner ℝ (F x) d = 0) ∧
      ((∀ d ∈ T, inner ℝ (F x) d = 0) ↔
        ∀ d ∈ T, -D.adjoint d ∈ PointedCone.dual (innerₗ E) T → inner ℝ (F x) d = 0) := by
  let y := maximizer hne hcl hcv hA F x
  let T := pairCone K (F x) x y
  have himp₁ := orthogonalOn_pairCone_of_isSolution hne hcl hcv hA (F := F) (x := x)
  have himp₂ : (∀ d ∈ T, inner ℝ (F x) d = 0) →
      ∀ d ∈ T, -D.adjoint d ∈ PointedCone.dual (innerₗ E) T → inner ℝ (F x) d = 0 :=
    fun h d hd _ => h d hd
  have himp₃ : (∀ d ∈ T, -D.adjoint d ∈ PointedCone.dual (innerₗ E) T → inner ℝ (F x) d = 0) →
      IsVariationalInequalitySolution F 0 0 K x := by
    intro h
    obtain ⟨hxK, hstat⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
    obtain ⟨hyK, hy⟩ := maximizer_spec hne hcl hcv hA F x
    let dx := y - x
    have hyv : 0 ≤ inner ℝ (F x + A dx) (-dx) := by simpa only [dx, neg_sub] using hy x hxK
    rw [inner_neg_right, inner_add_left] at hyv
    obtain ⟨μ, hμ, hco⟩ := hA
    have hco' : μ * ‖dx‖ ^ 2 ≤ inner ℝ (A dx) dx := hco dx
    have hd₁ := sub_mem_posTangentConeAt_of_segment_subset (hcv.segment_subset hxK hyK)
    have hd₂ : -dx ∈ posTangentConeAt K y := by
      rw [show -dx = x - y by exact neg_sub _ _]
      exact sub_mem_posTangentConeAt_of_segment_subset (hcv.segment_subset hyK hxK)
    have hdx : dx ∈ T := by
      refine ⟨hd₁, hd₂, ?_⟩
      linarith only [hyv, hco', mul_nonneg hμ.le (sq_nonneg ‖dx‖)]
    have hgrad : gradient (value K A F) x = F x + A dx - D.adjoint dx := by
      rw [(hasGradientAt_value hne hcl hcv ⟨μ, hμ, hco⟩ hS hF).gradient]
      change F x + D.adjoint (x - y) - A (x - y) = F x + A dx - D.adjoint dx
      rw [show x - y = -dx by exact (neg_sub _ _).symm, map_neg, map_neg]
      abel
    have hddual : -D.adjoint dx ∈ PointedCone.dual (innerₗ E) T := by
      rw [PointedCone.mem_dual]
      intro d hd
      have hs := inner_nonneg_on_posTangentConeAt hstat hd.1
      have hm := inner_nonneg_on_posTangentConeAt hy hd.2.1
      rw [hgrad, inner_sub_left] at hs
      rw [inner_neg_right] at hm
      rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm _ d]
      linarith only [hs, hm]
    have he := h dx hdx hddual
    have hdx0 : dx = 0 := by
      by_contra hne'
      have hp : 0 < inner ℝ (A dx) dx := (show A.IsCoercive from ⟨μ, hμ, hco⟩).inner_self_pos hne'
      linarith only [hyv, he, hp]
    exact (maximizer_eq_self_iff hne hcl hcv ⟨μ, hμ, hco⟩ F x).mp (sub_eq_zero.mp hdx0)
  exact ⟨⟨himp₁, himp₃ ∘ himp₂⟩, ⟨himp₂, himp₁ ∘ himp₃⟩⟩

include hS in
/-- A solution is a stationary point satisfying the negative-adjoint pair-cone test. -/
theorem isSolution_iff_stationary_and_adjoint_criterion {D : E →L[ℝ] E}
    (hF : HasFDerivAt F D x) :
    let T := pairCone K (F x) x (maximizer hne hcl hcv hA F x)
    IsVariationalInequalitySolution F 0 0 K x ↔
      IsStationary K A F x ∧
        (∀ d ∈ T, -D.adjoint d ∈ PointedCone.dual (innerₗ E) T → inner ℝ (F x) d = 0) := by
  refine ⟨fun hx => ⟨isStationary_of_isSolution hne hcl hcv hA hS hF hx, ?_⟩, ?_⟩
  · exact fun d hd _ => orthogonalOn_pairCone_of_isSolution hne hcl hcv hA hx d hd
  · rintro ⟨hs, hc⟩
    obtain ⟨h₁, h₂⟩ := stationarity_criteria hne hcl hcv hA hS hF hs
    exact h₁.mpr (h₂.mpr hc)

omit [FiniteDimensional ℝ E] in
include hcv in
/-- The pair cone of two feasible points is a closed convex cone. -/
theorem exists_closed_pointedCone_pairCone {y v : E} (hx : x ∈ K) (hy : y ∈ K) :
    ∃ C : PointedCone ℝ E, IsClosed (C : Set E) ∧ (C : Set E) = pairCone K v x y := by
  obtain ⟨Cx, hxcl, hxC⟩ := exists_isClosed_pointedCone_eq_posTangentConeAt hcv hx
  obtain ⟨Cy, hycl, hyC⟩ := exists_isClosed_pointedCone_eq_posTangentConeAt hcv hy
  let C : PointedCone ℝ E :=
    { carrier := {d | d ∈ Cx ∧ -d ∈ Cy ∧ inner ℝ v d ≤ 0}
      zero_mem' := ⟨Cx.zero_mem, by simpa only [neg_zero] using Cy.zero_mem,
        by rw [inner_zero_right]⟩
      add_mem' := by
        rintro a b ⟨hax, hay, hav⟩ ⟨hbx, hby, hbv⟩
        exact ⟨Cx.add_mem hax hbx, by rw [neg_add]; exact Cy.add_mem hay hby,
          by rw [inner_add_right]; linarith only [hav, hbv]⟩
      smul_mem' := by
        rintro r a ⟨hax, hay, hav⟩
        refine ⟨Cx.smul_mem r.val_nonneg hax, ?_, ?_⟩
        · rw [← smul_neg]
          exact Cy.smul_mem r.val_nonneg hay
        · change inner ℝ v ((r : ℝ) • a) ≤ 0
          rw [real_inner_smul_right]
          exact mul_nonpos_of_nonneg_of_nonpos r.val_nonneg hav }
  refine ⟨C, ?_, ?_⟩
  · exact hxcl.inter ((hycl.preimage continuous_neg).inter
      (isClosed_le (innerSL ℝ v).continuous continuous_const))
  · ext d
    change (d ∈ Cx ∧ -d ∈ Cy ∧ inner ℝ v d ≤ 0) ↔
      d ∈ posTangentConeAt K x ∧ -d ∈ posTangentConeAt K y ∧ inner ℝ v d ≤ 0
    rw [hxC, hyC]
    rfl

include hS in
/-- At a stationary point, copositivity gives the kernel and R-zero criteria. Strict
copositivity on the field halfspace of the tangent cone yields an isolated solution. -/
theorem copositive_stationarity_criteria (hF : ContDiffAt ℝ 1 F x) (hx : IsStationary K A F x) :
    let D := fderiv ℝ F x
    let T := pairCone K (F x) x (maximizer hne hcl hcv hA F x)
    ((D : E →ₗ[ℝ] E).IsCopositiveOn T →
      (IsVariationalInequalitySolution F 0 0 K x ↔
        ∀ d ∈ AffineVI.cpKernel T D, inner ℝ (F x) d = 0)) ∧
    ((D : E →ₗ[ℝ] E).IsCopositiveOn T → AffineVI.IsRZero T D →
      IsVariationalInequalitySolution F 0 0 K x) ∧
    ((D : E →ₗ[ℝ] E).IsStrictlyCopositiveOn {d ∈ posTangentConeAt K x | inner ℝ (F x) d ≤ 0} →
      IsVariationalInequalitySolution F 0 0 K x ∧
        ∃ U ∈ 𝓝 x, {y | IsVariationalInequalitySolution F 0 0 K y} ∩ U = {x}) := by
  let D := fderiv ℝ F x
  let y := maximizer hne hcl hcv hA F x
  let T := pairCone K (F x) x y
  have hd := hF.hasStrictFDerivAt_fderiv (by norm_num)
  obtain ⟨h₁, h₂⟩ := stationarity_criteria hne hcl hcv hA hS hd.hasFDerivAt hx
  have hxK := (isVariationalInequalitySolution_zero_zero_iff.mp hx).1
  have hyK := (maximizer_spec hne hcl hcv hA F x).1
  obtain ⟨C, hCcl, hC⟩ := exists_closed_pointedCone_pairCone (v := F x) hcv hxK hyK
  have ha (hco : (D : E →ₗ[ℝ] E).IsCopositiveOn T) :
      (IsVariationalInequalitySolution F 0 0 K x ↔
        ∀ d ∈ AffineVI.cpKernel T D, inner ℝ (F x) d = 0) := by
    refine ⟨fun hs d hd => h₁.mp hs d (Complementarity.isSolution_iff.mp hd).1, ?_⟩
    intro h
    apply h₁.mpr ∘ h₂.mpr
    intro d hd hdual
    have hco' : (D : E →ₗ[ℝ] E).IsCopositiveOn (C : Set E) := hC.symm ▸ hco
    have hh := (AffineVI.cpKernel_characterization_of_isCopositiveOn C hco').1
    rw [hC] at hh
    exact h d (hh ⟨hd, by rw [ContinuousLinearMap.adjoint_toLinearMap]; exact hdual⟩)
  refine ⟨ha, ?_, ?_⟩
  · intro hco hr
    apply (ha hco).mpr
    intro d hd
    have hk := AffineVI.kernel_eq_cpKernel (A := (D : E →ₗ[ℝ] E)) C hCcl
    rw [hC] at hk
    change AffineVI.kernel T D = {0} at hr
    rw [← hk, hr, mem_singleton_iff] at hd
    rw [hd, inner_zero_right]
  · intro hstrict
    have hs : IsVariationalInequalitySolution F 0 0 K x := by
      apply h₁.mpr ∘ h₂.mpr
      intro d hd hp
      by_cases hzero : d = 0
      · rw [hzero, inner_zero_right]
      have hlt := hstrict d ⟨hd.1, hd.2.2⟩ hzero
      change 0 < inner ℝ (D d) d at hlt
      have hle := PointedCone.mem_dual.mp hp hd
      rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right] at hle
      linarith only [hle, hlt]
    refine ⟨hs, exists_nhds_inter_setOf_isVariationalInequalitySolution_eq_singleton hs
      hd.hasStrongBouligandDerivativeAt.1 fun d hd hne => ?_⟩
    have hp : inner ℝ d (-F x) = 0 := hd.2
    rw [inner_neg_right, neg_eq_zero, real_inner_comm] at hp
    exact hstrict d ⟨hd.1, hp.le⟩ hne

end RegularizedGap
