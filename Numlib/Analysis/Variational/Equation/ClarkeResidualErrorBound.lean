/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Numlib.Analysis.Calculus.FDeriv.Bouligand.TangentDescent
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.SquaredNorm
import Numlib.Analysis.Normed.Module.VariationalErrorBound

/-!
# Error bounds from Clarke adjoint estimates

For a residual with continuously differentiable squared norm, an
adjoint lower bound gives steep norm descent wherever the residual is
nonzero. This can extend an error bound from a complementary region.
-/

open Metric Set
open scoped InnerProductSpace

namespace ErrorBound

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A lower bound on one Clarke adjoint acting on the residual gives a
unit direction of descent for its norm. -/
private theorem exists_descent_norm_of_clarke {G : E → F} (hG : Continuous G)
    (hθ : ContDiff ℝ 1 (fun x ↦ ‖G x‖ ^ 2)) {x : E} (hx : G x ≠ 0)
    {A : E →L[ℝ] F} (hA : A ∈ clarkeJacobianWithin G univ x)
    {c b : ℝ} (hc : 0 < c) (hb : b < c) (hn : c * ‖G x‖ ≤ ‖A.adjoint (G x)‖) :
    ∃ y : E, y ≠ x ∧ ‖G y‖ + b * ‖x - y‖ < ‖G x‖ := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let p := A.adjoint (G x)
  have hGpos : 0 < ‖G x‖ := norm_pos_iff.mpr hx
  have hp : 0 < ‖p‖ := (mul_pos hc hGpos).trans_le hn
  let d := ‖p‖⁻¹ • (-p)
  have hunit : ‖d‖ = 1 := by
    rw [show d = ‖p‖⁻¹ • (-p) from rfl, norm_smul, norm_neg,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  have hpair : inner ℝ (G x) (A d) = -‖p‖ := by
    rw [← A.adjoint_inner_left, show d = ‖p‖⁻¹ • (-p) from rfl, inner_smul_right,
      inner_neg_right, real_inner_self_eq_norm_sq]
    change ‖p‖⁻¹ * -(‖p‖ ^ 2) = -‖p‖
    field_simp
  let L := (1 / (2 * ‖G x‖)) • fderiv ℝ (fun y ↦ ‖G y‖ ^ 2) x
  have hnn : ‖G x‖ ^ 2 ≠ 0 := pow_ne_zero _ hGpos.ne'
  have hD : HasFDerivAt (fun y ↦ ‖G y‖) L x := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using
      ((hθ.differentiable one_ne_zero x).hasFDerivAt.sqrt hnn)
  have hC : ContDiffAt ℝ 1 (fun y ↦ ‖G y‖) x := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hθ.contDiffAt.sqrt hnn
  have hLd : L d ≤ -c := by
    change (1 / (2 * ‖G x‖)) * fderiv ℝ (fun y ↦ ‖G y‖ ^ 2) x d ≤ _
    rw [fderiv_sq_norm_apply_of_mem_clarkeJacobianWithin hG hθ hA, hpair]
    have he : (1 / (2 * ‖G x‖)) * (2 * -‖p‖) = -(‖p‖ / ‖G x‖) := by
      field_simp
    rw [he, neg_le_neg_iff]
    exact (le_div_iff₀ hGpos).mpr hn
  obtain ⟨K, V, hV, hLip⟩ := hC.exists_lipschitzOnWith
  have hB := hD.hasBouligandDerivativeAt_of_lipschitzOnWith hV hLip
  have hd : d ∈ posTangentConeAt (univ : Set E) x := by simp
  obtain ⟨y, _, hy, hdesc⟩ :=
    hB.exists_descent_of_unit_posTangent hd hunit (hLd.trans_lt (neg_lt_neg hb))
  exact ⟨y, hy, hdesc⟩

/-- An error bound outside a region extends globally when a Clarke
adjoint controls the norm of every nonzero residual inside the region. -/
theorem infDist_zeroSet_le_inv_mul_norm_of_clarke {G : E → F} (hG : Continuous G)
    (hθ : ContDiff ℝ 1 (fun x ↦ ‖G x‖ ^ 2)) (hne : (G ⁻¹' {0}).Nonempty)
    {W : Set E} {c : ℝ} (hc : 0 < c)
    (hclarke : ∀ x ∈ W, G x ≠ 0 → ∃ A ∈ clarkeJacobianWithin G univ x,
      c * ‖G x‖ ≤ ‖A.adjoint (G x)‖)
    (houtside : ∀ x ∉ W, infDist x (G ⁻¹' {0}) ≤ c⁻¹ * ‖G x‖) :
    ∀ x, infDist x (G ⁻¹' {0}) ≤ c⁻¹ * ‖G x‖ := by
  let r (x : E) := ‖G x‖
  let S := G ⁻¹' ({0} : Set F)
  have hS : IsClosed S := isClosed_singleton.preimage hG
  have hnonneg : ∀ y ∈ r '' (univ : Set E), 0 ≤ y := by
    rintro _ ⟨x, _, rfl⟩
    exact norm_nonneg _
  have hn : BddBelow (r '' (univ : Set E)) := ⟨0, hnonneg⟩
  have h₀ : sInf (r '' (univ : Set E)) = 0 := by
    obtain ⟨z, hz⟩ := hne
    have hrz : r z = 0 := norm_eq_zero.mpr hz
    refine le_antisymm ?_ (le_csInf ⟨r z, mem_image_of_mem r (mem_univ z)⟩ hnonneg)
    exact hrz ▸ csInf_le hn (mem_image_of_mem r (mem_univ z))
  have he : optimalSet (univ : Set E) r = S := by
    ext x
    change (x ∈ (univ : Set E) ∧ r x = sInf (r '' (univ : Set E))) ↔ G x = 0
    simp only [mem_univ, true_and, h₀, r, norm_eq_zero]
  have hdesc : HasWeakSharpMinimaOn (univ : Set E) r c := by
    refine hasWeakSharpMinimaOn_of_descent_below isClosed_univ
      (hne.mono (subset_univ _)) hG.norm.continuousOn hn hc fun b hb x _ hx ↦ ?_
    rw [h₀] at hx
    have hx₀ : G x ≠ 0 := norm_pos_iff.mp hx
    by_cases hxW : x ∈ W
    · obtain ⟨A, hA, hn⟩ := hclarke x hxW hx₀
      obtain ⟨y, hy, h⟩ := exists_descent_norm_of_clarke hG hθ hx₀ hA hc hb.2 hn
      exact ⟨y, mem_univ y, hy, by simpa only [dist_eq_norm] using h.le⟩
    · obtain ⟨y, hy, hyd⟩ := hS.exists_infDist_eq_dist hne x
      have hy₀ : G y = 0 := hy
      have hyx : y ≠ x := fun heq ↦ hx₀ (heq ▸ hy₀)
      have hdist := houtside x hxW
      change infDist x S ≤ c⁻¹ * ‖G x‖ at hdist
      rw [hyd] at hdist
      have h := mul_le_mul_of_nonneg_left hdist hc.le
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h
      have hb' := mul_le_mul_of_nonneg_right hb.2.le (dist_nonneg (x := x) (y := y))
      refine ⟨y, mem_univ y, hyx, ?_⟩
      simpa only [r, hy₀, norm_zero, zero_add] using hb'.trans h
  intro x
  have h := hdesc.2 x (mem_univ x)
  rw [he, h₀, sub_zero] at h
  change infDist x S ≤ c⁻¹ * r x
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using h)

end ErrorBound
