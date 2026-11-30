/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Galerkin.ProjectionMethod

/-!
# Operator-norm convergence of compact Galerkin solution operators
-/

open Filter Set ContinuousLinearMap
open scoped Topology

namespace SesqForm

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

set_option maxHeartbeats 1500000 in
-- Both the conforming projection and the consistency correction use the local coercive form.
/-- For a compact solution operator, conforming Galerkin spaces that approximate each
vector and a vanishing defect of the discrete right-hand side yield extensions
of the discrete operators converging in operator norm. The defect is extended
to the ambient trial argument by orthogonal projection. -/
theorem exists_galerkinOperators_tendsto_of_isCompactOperator
    (a : SesqForm ℝ X) {c : ℝ} (hc : 0 < c) (ha : a.IsCoerciveWith c)
    (T : X →L[ℝ] X) (hT : IsCompactOperator T)
    (K : ℕ → Submodule ℝ X) [∀ j, CompleteSpace (K j)]
    (hK : ∀ (x : X) (δ : ℝ), 0 < δ → ∀ᶠ j in atTop, ∃ y ∈ K j, ‖x - y‖ < δ)
    (E : ∀ j, SesqForm ℝ (K j)) (hE : Tendsto (fun j => ‖E j‖) atTop (𝓝 0)) :
    ∃ Tj : ℕ → (X →L[ℝ] X), (∀ j x, Tj j x ∈ K j) ∧
      (∀ j (u v : K j), a (Tj j u) v = a (T u) v + E j u v) ∧
      Tendsto Tj atTop (𝓝 T) := by
  classical
  let A (j : ℕ) : SesqForm ℝ (K j) := a.restrict (K j)
  have hA (j : ℕ) : (A j).IsCoerciveWith c := ha.restrict (K j)
  choose S hS hSn using fun j => (A j).exists_solutionEquiv hc (hA j)
  let D (j : ℕ) : (K j →L[ℝ] ℝ) →L[ℝ] K j := (S j).toContinuousLinearMap
  let restrictTest (j : ℕ) : (X →L[ℝ] ℝ) →L[ℝ] K j →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ (K j) X ℝ).flip (K j).subtypeL
  let P (j : ℕ) : X →L[ℝ] X :=
    (K j).subtypeL ∘L D j ∘L restrictTest j ∘L a
  let C (j : ℕ) : X →L[ℝ] X :=
    (K j).subtypeL ∘L D j ∘L E j ∘L (K j).orthogonalProjectionOnto
  have hPmem (j : ℕ) (x : X) : P j x ∈ K j :=
    (D j (restrictTest j (a x))).property
  have hP (j : ℕ) (x : X) (v : K j) : a (P j x) v = a x v :=
    hS j (restrictTest j (a x)) v
  have hCmem (j : ℕ) (x : X) : C j x ∈ K j :=
    (D j (E j ((K j).orthogonalProjectionOnto x))).property
  have hC (j : ℕ) (u v : K j) : a (C j u) v = E j u v := by
    change (A j) (S j (E j ((K j).orthogonalProjectionOnto (u : X)))) v = E j u v
    rw [(K j).orthogonalProjectionOnto_mem_subspace_eq_self u, hS]
  have hCn (j : ℕ) : ‖C j‖ ≤ (1 / c) * ‖E j‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    let q := (K j).orthogonalProjectionOnto x
    change ‖D j (E j q)‖ ≤ (1 / c) * ‖E j‖ * ‖x‖
    calc
      ‖D j (E j q)‖ ≤ ‖D j‖ * ‖E j q‖ := (D j).le_opNorm _
      _ ≤ (1 / c) * (‖E j‖ * ‖q‖) :=
        mul_le_mul (hSn j) ((E j).le_opNorm q) (norm_nonneg _) (by positivity)
      _ ≤ (1 / c) * ‖E j‖ * ‖x‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left ((K j).norm_orthogonalProjectionOnto_apply_le x)
          (by positivity)
  have hCzero : Tendsto (fun j => ‖C j‖) atTop (𝓝 0) := by
    have ht : Tendsto (fun j => (1 / c) * ‖E j‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hE.const_mul (1 / c)
    exact squeeze_zero (fun _ => norm_nonneg _) hCn ht
  have hPstrong (x : X) :
      Tendsto (fun j => (P j - 1 : X →L[ℝ] X) x) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let B := ‖a‖ / c
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have hB1 : 0 < B + 1 := by linarith
    filter_upwards [hK x (ε / (B + 1)) (div_pos hε hB1)] with j hj
    obtain ⟨y, hy, hxy⟩ := hj
    have hbd : a.IsBoundedWith ‖a‖ := fun u v =>
      ((a u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (a.le_opNorm u) (norm_nonneg v))
    have hsol : IsGalerkinSolution a (a x) (K j) (P j x) :=
      ⟨hPmem j x, fun v hv => hP j x ⟨v, hv⟩⟩
    have h := hsol.norm_sub_le hc hbd ha (fun _ => rfl) hy
    rw [dist_zero_right, sub_apply, one_apply_eq_self,
      norm_sub_rev]
    change ‖x - P j x‖ < ε
    calc
      ‖x - P j x‖ ≤ B * ‖x - y‖ := h
      _ ≤ (B + 1) * ‖x - y‖ := by gcongr; linarith
      _ < ε := by
        rw [mul_comm, ← lt_div_iff₀ hB1]
        exact hxy
  have hPzero := tendsto_opNorm_comp_of_isCompactOperator hPstrong hT
  let Tj (j : ℕ) := P j ∘L T + C j
  refine ⟨Tj, fun j x => (K j).add_mem (hPmem j (T x)) (hCmem j x), ?_, ?_⟩
  · intro j u v
    change a (P j (T u) + C j u) v = a (T u) v + E j u v
    rw [map_add, add_apply, hP, hC]
  have hdiff (j : ℕ) : Tj j - T = (P j - 1 : X →L[ℝ] X) ∘L T + C j := by
    ext x
    change P j (T x) + C j x - T x = P j (T x) - T x + C j x
    abel
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hu := hPzero.add hCzero
  simp only [add_zero] at hu
  apply squeeze_zero (fun _ => norm_nonneg _) _ hu
  intro j
  rw [hdiff]
  exact norm_add_le _ _

end SesqForm
