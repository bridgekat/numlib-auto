/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.StationarityJacobian
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.StrongRegularity

/-!
# The original KKT branch and its selected determinants
-/

open Complementarity Complementarity.KKT Constrained Matrix

namespace FacchineiPang.Chapter05

variable {n e m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem extendedStrongStability_iff_selectedDet_products
    {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    {A : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ} {P Z : Finset ι} :
    HasExtendedStrongStability A P Z ∅ ↔
      ∀ S ⊆ Z, 0 < selectedDet A P * selectedDet A (P ∪ S) := by
  refine ⟨And.left, fun hs => ⟨hs, ?_⟩⟩
  intro J hJ J' hJ'
  rw [Finset.union_empty] at hJ hJ'
  have h₁ := hs J hJ
  have h₂ := hs J' hJ'
  rcases (mul_pos_iff.mp h₁) with h | h
  · exact mul_nonneg h.2.le (pos_of_mul_pos_right h₂ h.1.le).le
  · exact mul_nonneg_of_nonpos_of_nonpos h.2.le (neg_of_mul_pos_right h₂ h.1.le).le

private theorem residual_empty_of_isVIKKTPoint
    {F : E → E} {h : Fin e → E → ℝ} {g : Fin m → E → ℝ} {x : E}
    {μ : Fin e → ℝ} {l : Fin m → ℝ} (hz : IsVIKKTPoint F h g x μ l) :
    residual (fun i => g i x) l = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i
  have hl := hz.nonneg i
  have hgi := hz.feasible_ineq i
  rcases hgi.lt_or_eq with hlt | he
  · have hl₀ := (mul_eq_zero.mp (hz.complementary i)).resolve_right hlt.ne
    simp [KKT.residual, inactive, hlt, hl₀]
  · rcases hl.lt_or_eq' with hlt | hl₀
    · simp [KKT.residual, positive, he, hlt]
    · simp [KKT.residual, biactive, he, hl₀]

/-- The KKT strong regularity criterion behind **Corollary 5.3.22(a)–(b)**
of [facchinei2003finite]. The locally unique Lipschitz solution branch
under constant shifts of the original stationarity, equality and slack
equations exists exactly when the selected bordered determinants have a
common strict sign. -/
theorem corollary_5_3_22_stronglyRegular_iff_selected_determinants
    {F : E → E} {h : Fin e → E → ℝ} {g : Fin m → E → ℝ} {x : E}
    {μ : Fin e → ℝ} {l : Fin m → ℝ} (hz : IsVIKKTPoint F h g x μ l)
    (hF : ContDiffAt ℝ 1 F x) (hh : ∀ i, ContDiffAt ℝ 2 (h i) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) :
    let P := positive (fun i => g i x) l
    let Z := biactive (fun i => g i x) l
    let Q := Matrix.toEuclideanLin.symm
      (fderiv ℝ (fun y => vectorLagrangian F h g y μ l) x).toLinearMap
    let A := Complementarity.KKT.saddleMatrix Q (gradientRows h x) (gradientRows g x)
    IsVIStronglyRegularSolution mixedComplementarityOrthant
      (mixedComplementarityField (freeField F h g) (slackField g)) (pack x μ l) ↔
        ∀ S ⊆ Z, 0 < selectedDet A P * selectedDet A (P ∪ S) := by
  dsimp only
  obtain ⟨hG, hH⟩ := contDiffAt_fields_pack μ l hF hh hg
  rw [isVIStronglyRegularSolution_iff_hasExtendedStrongStabilityAt hG hH
    ((fischerBurmeisterResidual_pack_eq_zero_iff F h g x μ l).mpr hz),
      hasExtendedStrongStabilityAt, mixedFieldJacobian_pack μ l hF hh hg]
  have he : (fun i : Fin m => -(slackField g (pack x μ l)) i) = fun i => g i x :=
    funext fun i => neg_neg (g i x)
  have hl : (fun i : Fin m => (pack x μ l) (Sum.inr i)) = l := rfl
  rw [he, hl]
  dsimp only
  rw [residual_empty_of_isVIKKTPoint hz, extendedStrongStability_iff_selectedDet_products]

/-- Clause (a) of **Corollary 5.3.22** is equivalent to the selected
bordered determinant criterion when the original mixed field is continuous. -/
theorem corollary_5_3_22_a_iff_selected_determinants
    {F : E → E} {h : Fin e → E → ℝ} {g : Fin m → E → ℝ} {x : E}
    {μ : Fin e → ℝ} {l : Fin m → ℝ} (hz : IsVIKKTPoint F h g x μ l)
    (hF : ContDiffAt ℝ 1 F x) (hh : ∀ i, ContDiffAt ℝ 2 (h i) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hc : Continuous (mixedComplementarityField (freeField F h g) (slackField g))) :
    let P := positive (fun i => g i x) l
    let Z := biactive (fun i => g i x) l
    let Q := Matrix.toEuclideanLin.symm
      (fderiv ℝ (fun y => vectorLagrangian F h g y μ l) x).toLinearMap
    let A := Complementarity.KKT.saddleMatrix Q (gradientRows h x) (gradientRows g x)
    IsVIStronglyStableSolution mixedComplementarityOrthant
      (mixedComplementarityField (freeField F h g) (slackField g)) (pack x μ l) ↔
        ∀ S ⊆ Z, 0 < selectedDet A P * selectedDet A (P ∪ S) := by
  exact ⟨fun hs => (corollary_5_3_22_stronglyRegular_iff_selected_determinants hz hF hh hg).mp
      (hs.isVIStronglyRegularSolution hc),
    fun hs => ((corollary_5_3_22_stronglyRegular_iff_selected_determinants hz hF hh hg).mpr
      hs).isVIStronglyStableSolution hc⟩

end FacchineiPang.Chapter05
