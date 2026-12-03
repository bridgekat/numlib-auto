/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.DGap
import Numlib.Analysis.Variational.Inequality.Gap.Stationarity

/-!
# Stationarity criteria for the D-gap

The proof uses only the paired projected-step displacement, so the same test
applies when the pair cone is restricted to blockwise halfspaces containing it.
-/

open Set

namespace DGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {A : E →ₗ[ℝ] E} {F : E → E} {a b : ℝ} {x : E}
  (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
  (hA : A.IsCoercive) (hS : A.IsSymmetric)

/-- The displacement between the maximizing points belongs to their pair cone. -/
theorem sub_point_mem_pairCone (ha : 0 < a) (hab : a < b) (F : E → E) (x : E) :
    let yₐ := point hne hcl hcv hA ha F x
    let yᵦ := point hne hcl hcv hA (ha.trans hab) F x
    yₐ - yᵦ ∈ RegularizedGap.pairCone K (F x) yᵦ yₐ := by
  have hb := ha.trans hab
  let yₐ := point hne hcl hcv hA ha F x
  let yᵦ := point hne hcl hcv hA hb F x
  obtain ⟨haK, haVI⟩ := point_spec hne hcl hcv hA ha F x
  obtain ⟨hbK, hbVI⟩ := point_spec hne hcl hcv hA hb F x
  have hu : inner ℝ (F x + a • A (yₐ - x)) (yₐ - yᵦ) ≤ 0 := by
    have h := haVI yᵦ hbK
    change 0 ≤ inner ℝ (F x + a • A (yₐ - x)) (yᵦ - yₐ) at h
    rwa [← neg_sub yₐ yᵦ, inner_neg_right, neg_nonneg] at h
  have h := scaled_pairing_bound ha.le hb.le hu (hbVI yₐ haK)
  obtain ⟨m, hm, hco⟩ := hA
  have hq : 0 ≤ inner ℝ (A (yₐ - yᵦ)) (yₐ - yᵦ) :=
    (mul_nonneg hm.le (sq_nonneg _)).trans (hco _)
  refine ⟨sub_mem_posTangentConeAt_of_segment_subset (hcv.segment_subset hbK haK), ?_, ?_⟩
  · rw [neg_sub]
    exact sub_mem_posTangentConeAt_of_segment_subset (hcv.segment_subset haK hbK)
  · exact nonpos_of_mul_nonpos_right
      (le_trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha.le hb.le) hq)) h)
      (sub_pos.mpr hab)

include hS in
/-- The two orthogonality criteria apply to any restriction of the pair cone
that contains the displacement between the maximizing points. -/
theorem stationarity_criteria_on (ha : 0 < a) (hab : a < b) {D : E →L[ℝ] E} {T : Set E}
    (hF : HasFDerivAt F D x) (hx : gradient (value K A F a b) x = 0)
    (hT : T ⊆ RegularizedGap.pairCone K (F x)
      (point hne hcl hcv hA (ha.trans hab) F x) (point hne hcl hcv hA ha F x))
    (hd : point hne hcl hcv hA ha F x - point hne hcl hcv hA (ha.trans hab) F x ∈ T) :
    (IsVariationalInequalitySolution F 0 0 K x ↔ ∀ d ∈ T, inner ℝ (F x) d = 0) ∧
      ((∀ d ∈ T, inner ℝ (F x) d = 0) ↔
        ∀ d ∈ T, -D.adjoint d ∈ PointedCone.dual (innerₗ E) T → inner ℝ (F x) d = 0) := by
  have hb := ha.trans hab
  let yₐ := point hne hcl hcv hA ha F x
  let yᵦ := point hne hcl hcv hA hb F x
  let dx := yₐ - yᵦ
  have h₁ : IsVariationalInequalitySolution F 0 0 K x → ∀ d ∈ T, inner ℝ (F x) d = 0 := by
    intro hs d hdT
    have hy : yᵦ = x := (RegularizedGap.maximizer_eq_self_iff hne hcl hcv
      (RegularizedGap.isCoercive_smul hA hb) F x).mpr hs
    have hp := (hT hdT).1
    change d ∈ posTangentConeAt K yᵦ at hp
    rw [hy] at hp
    exact le_antisymm (hT hdT).2.2 (inner_nonneg_on_posTangentConeAt
      (isVariationalInequalitySolution_zero_zero_iff.mp hs).2 hp)
  have h₂ : (∀ d ∈ T, inner ℝ (F x) d = 0) →
      ∀ d ∈ T, -D.adjoint d ∈ PointedCone.dual (innerₗ E) T → inner ℝ (F x) d = 0 :=
    fun h d hdT _ => h d hdT
  have h₃ : (∀ d ∈ T, -D.adjoint d ∈ PointedCone.dual (innerₗ E) T → inner ℝ (F x) d = 0) →
      IsVariationalInequalitySolution F 0 0 K x := by
    intro h
    have hg := (hasGradientAt_value hne hcl hcv hA hS ha hb hF).gradient
    change gradient (value K A F a b) x =
      D.adjoint (yᵦ - yₐ) + a • A (yₐ - x) - b • A (yᵦ - x) at hg
    have he : -D.adjoint dx = b • A (yᵦ - x) - a • A (yₐ - x) := by
      rw [hx, show yᵦ - yₐ = -dx from (neg_sub _ _).symm, map_neg] at hg
      exact eq_sub_of_add_eq (sub_eq_zero.mp hg.symm)
    obtain ⟨haK, haVI⟩ := point_spec hne hcl hcv hA ha F x
    obtain ⟨hbK, hbVI⟩ := point_spec hne hcl hcv hA hb F x
    have hdual : -D.adjoint dx ∈ PointedCone.dual (innerₗ E) T := by
      rw [PointedCone.mem_dual]
      intro d hdT
      have hvₐ := inner_nonneg_on_posTangentConeAt haVI (hT hdT).2.1
      have hvᵦ := inner_nonneg_on_posTangentConeAt hbVI (hT hdT).1
      change 0 ≤ inner ℝ (F x + a • A (yₐ - x)) (-d) at hvₐ
      change 0 ≤ inner ℝ (F x + b • A (yᵦ - x)) d at hvᵦ
      rw [inner_neg_right, inner_add_left] at hvₐ
      rw [inner_add_left] at hvᵦ
      rw [innerₗ_apply_apply, real_inner_comm _ d, he, inner_sub_left]
      linarith only [hvₐ, hvᵦ]
    have horth : inner ℝ (F x) dx = 0 := h dx hd hdual
    have hu : inner ℝ (F x + a • A (yₐ - x)) dx ≤ 0 := by
      have hv := haVI yᵦ hbK
      change 0 ≤ inner ℝ (F x + a • A (yₐ - x)) (yᵦ - yₐ) at hv
      rwa [← neg_sub yₐ yᵦ, inner_neg_right, neg_nonneg] at hv
    have hbound := scaled_pairing_bound ha.le hb.le hu (hbVI yₐ haK)
    change (b - a) * inner ℝ (F x) dx + (a * b) * inner ℝ (A dx) dx ≤ 0 at hbound
    have hzero : dx = 0 := by
      by_contra hn
      have hp : 0 < inner ℝ (A dx) dx := hA.inner_self_pos hn
      rw [horth, mul_zero, zero_add] at hbound
      exact (not_le_of_gt (mul_pos (mul_pos ha hb) hp)) hbound
    have hyy : yₐ = yᵦ := sub_eq_zero.mp hzero
    rw [hzero, map_zero, neg_zero, hyy, ← sub_smul] at he
    have hdist : yᵦ = x := sub_eq_zero.mp <| hA.injective <| by
      rw [map_zero]
      exact (smul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr hab.ne')
    exact (RegularizedGap.maximizer_eq_self_iff hne hcl hcv
      (RegularizedGap.isCoercive_smul hA hb) F x).mp hdist
  exact ⟨⟨h₁, h₃ ∘ h₂⟩, ⟨h₂, h₁ ∘ h₃⟩⟩

include hS in
/-- For a stationary D-gap point, the two orthogonality criteria on the pair cone
are equivalent to the original VI. -/
theorem stationarity_criteria (ha : 0 < a) (hab : a < b) {D : E →L[ℝ] E}
    (hF : HasFDerivAt F D x) (hx : gradient (value K A F a b) x = 0) :
    let T := RegularizedGap.pairCone K (F x)
      (point hne hcl hcv hA (ha.trans hab) F x) (point hne hcl hcv hA ha F x)
    (IsVariationalInequalitySolution F 0 0 K x ↔ ∀ d ∈ T, inner ℝ (F x) d = 0) ∧
      ((∀ d ∈ T, inner ℝ (F x) d = 0) ↔
        ∀ d ∈ T, -D.adjoint d ∈ PointedCone.dual (innerₗ E) T → inner ℝ (F x) d = 0) :=
  stationarity_criteria_on hne hcl hcv hA hS ha hab hF hx (Subset.rfl)
    (sub_point_mem_pairCone hne hcl hcv hA ha hab F x)

include hS in
/-- With copositivity, the D-gap stationarity criterion can use the homogeneous
complementarity kernel. An R-zero pair then suffices for a solution. -/
theorem copositive_stationarity_criteria (ha : 0 < a) (hab : a < b) {D : E →L[ℝ] E}
    (hF : HasFDerivAt F D x) (hx : gradient (value K A F a b) x = 0) :
    let T := RegularizedGap.pairCone K (F x)
      (point hne hcl hcv hA (ha.trans hab) F x) (point hne hcl hcv hA ha F x)
    ((D : E →ₗ[ℝ] E).IsCopositiveOn T →
      (IsVariationalInequalitySolution F 0 0 K x ↔
        ∀ d ∈ AffineVI.cpKernel T D, inner ℝ (F x) d = 0)) ∧
    ((D : E →ₗ[ℝ] E).IsCopositiveOn T → AffineVI.IsRZero T D →
      IsVariationalInequalitySolution F 0 0 K x) := by
  have hb := ha.trans hab
  let yₐ := point hne hcl hcv hA ha F x
  let yᵦ := point hne hcl hcv hA hb F x
  let T := RegularizedGap.pairCone K (F x) yᵦ yₐ
  obtain ⟨h₁, h₂⟩ := stationarity_criteria hne hcl hcv hA hS ha hab hF hx
  obtain ⟨C, hCcl, hC⟩ := RegularizedGap.exists_closed_pointedCone_pairCone (v := F x) hcv
    (point_spec hne hcl hcv hA hb F x).1 (point_spec hne hcl hcv hA ha F x).1
  have ha' (hco : (D : E →ₗ[ℝ] E).IsCopositiveOn T) :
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
  refine ⟨ha', fun hco hr => (ha' hco).mpr ?_⟩
  intro d hd
  have hk := AffineVI.kernel_eq_cpKernel (A := (D : E →ₗ[ℝ] E)) C hCcl
  rw [hC] at hk
  change AffineVI.kernel T D = {0} at hr
  rw [← hk, hr, mem_singleton_iff] at hd
  rw [hd, inner_zero_right]

end DGap
