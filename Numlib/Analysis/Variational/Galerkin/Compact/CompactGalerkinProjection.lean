/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Galerkin.Compact.CompactGalerkinStability

/-!
# Coarse Galerkin projections for a compact perturbation
-/

open ContinuousLinearMap Filter
open scoped InnerProductSpace Topology

namespace SesqForm

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

set_option maxHeartbeats 1400000 in
-- Galerkin orthogonality leaves only the perturbation of the reference residual.
omit [CompleteSpace X] in
/-- The norm difference of two Galerkin projections is controlled by the
perturbation on the complement of the reference projection. The denominator
is the discrete inf–sup constant for the perturbed form. -/
theorem norm_galerkinProjection_sub_le (a b : SesqForm ℝ X) (K : Submodule ℝ X)
    (R P : X →L[ℝ] X)
    (hRmem : ∀ x, R x ∈ K) (hPmem : ∀ x, P x ∈ K)
    (hR : ∀ (x : X) (v : K), a (R x) v = a x v)
    (hP : ∀ (x : X) (v : K), (a + b) (P x) v = (a + b) x v)
    {β : ℝ} (hβ : 0 < β) (hstab : ∀ u : K, β * ‖u‖ ≤ ‖((a + b).restrict K) u‖) :
    ‖P - R‖ ≤ ‖b ∘L (1 - R)‖ / β := by
  apply opNorm_le_bound _ (by positivity)
  intro x
  let u : K := ⟨(P - R) x, K.sub_mem (hPmem x) (hRmem x)⟩
  let F := b ∘L (1 - R)
  have h (v : K) : ((a + b).restrict K) u v = F x v := by
    change (a + b) (P x - R x) v = b (x - R x) v
    have hp := hP x v
    simp only [add_apply, map_sub, sub_apply] at hp ⊢
    rw [hR x v]
    linarith only [hp]
  have hu : ‖((a + b).restrict K) u‖ ≤ ‖F x‖ := by
    apply opNorm_le_bound _ (norm_nonneg _)
    intro v
    rw [h v]
    exact (F x).le_opNorm v
  have hnorm : β * ‖(P - R) x‖ ≤ ‖F‖ * ‖x‖ :=
    ((hstab u).trans hu).trans (F.le_opNorm x)
  calc
    ‖(P - R) x‖ ≤ ‖F‖ * ‖x‖ / β :=
      (le_div_iff₀ hβ).2 (by simpa only [mul_comm ‖(P - R) x‖ β] using hnorm)
    _ = _ := by ring

omit [CompleteSpace X] in
private theorem exists_coercive_galerkinProjection (a : SesqForm ℝ X) {c : ℝ}
    (hc : 0 < c) (ha : a.IsCoerciveWith c) (K : Submodule ℝ X) [CompleteSpace K] :
    ∃ R : X →L[ℝ] X, (∀ x, R x ∈ K) ∧ ∀ (x : X) (v : K), a (R x) v = a x v := by
  obtain ⟨S, hS, _⟩ := (a.restrict K).exists_solutionEquiv hc (ha.restrict K)
  let r : (X →L[ℝ] ℝ) →L[ℝ] K →L[ℝ] ℝ := (compL ℝ K X ℝ).flip K.subtypeL
  let R : X →L[ℝ] X := K.subtypeL ∘L S.toContinuousLinearMap ∘L r ∘L a
  exact ⟨R, fun x => (S (r (a x))).property, fun x v => hS (r (a x)) v⟩

set_option maxHeartbeats 2100000 in
-- Transfer Galerkin orthogonality through the symmetric form and the compact adjoint.
/-- For conforming spaces approximating each vector, a compact perturbation
applied to the complementary symmetric Galerkin projection tends to zero
in operator norm. The estimate needs only approximation in the energy space. -/
theorem tendsto_galerkinProjection_defect_of_isCompactOperator
    (a b : SesqForm ℝ X) {c : ℝ} (hc : 0 < c) (ha : a.IsCoerciveWith c)
    (hsym : ∀ u v, a u v = a v u) (hb : IsCompactOperator b)
    (K : ℕ → Submodule ℝ X)
    (hK : ∀ (x : X) (δ : ℝ), 0 < δ → ∀ᶠ j in atTop, ∃ y ∈ K j, ‖x - y‖ < δ)
    (R : ℕ → X →L[ℝ] X) (hRmem : ∀ j x, R j x ∈ K j)
    (hR : ∀ (j : ℕ) (x : X) (v : K j), a (R j x) v = a x v) :
    Tendsto (fun j => ‖b ∘L (1 - R j)‖) atTop (𝓝 0) := by
  let B := b.toOperator
  have hB : IsCompactOperator B :=
    hb.clm_comp (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨S, hS, _⟩ := a.exists_solutionEquiv hc ha
  let H : X →L[ℝ] X := S.toContinuousLinearMap ∘L (innerSL ℝ) ∘L B.adjoint
  have hcH : IsCompactOperator H := hB.adjoint.clm_comp (S.toContinuousLinearMap ∘L innerSL ℝ)
  have hH (u v : X) : a (H v) u = b u v := by
    change a (S ((innerSL ℝ) (B.adjoint v))) u = _
    rw [hS]
    change ⟪B.adjoint v, u⟫_ℝ = b u v
    rw [adjoint_inner_left, real_inner_comm, inner_toOperator]
  have hD (j : ℕ) (u v : X) : a (R j u) v = a u (R j v) := by
    calc
      _ = a v (R j u) := hsym _ _
      _ = a (R j v) (R j u) := (hR j v ⟨R j u, hRmem j u⟩).symm
      _ = a (R j u) (R j v) := hsym _ _
      _ = _ := hR j u ⟨R j v, hRmem j v⟩
  let F (j : ℕ) : X →L[ℝ] X := 1 - R j
  have hF (x : X) : Tendsto (fun j => F j x) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let L := ‖a‖ / c
    have hL : 0 ≤ L := by positivity
    have hL' : 0 < L + 1 := by linarith
    filter_upwards [hK x (δ / (L + 1)) (div_pos hδ hL')] with j hj
    obtain ⟨y, hy, hxy⟩ := hj
    have hbnd : a.IsBoundedWith ‖a‖ := fun u v =>
      ((a u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (a.le_opNorm u) (norm_nonneg v))
    have hsol : IsGalerkinSolution a (a x) (K j) (R j x) :=
      ⟨hRmem j x, fun v hv => hR j x ⟨v, hv⟩⟩
    rw [dist_zero_right]
    change ‖x - R j x‖ < δ
    calc
      _ ≤ L * ‖x - y‖ := hsol.norm_sub_le hc hbnd ha (fun _ => rfl) hy
      _ ≤ (L + 1) * ‖x - y‖ := by gcongr; linarith
      _ < δ := by rw [mul_comm, ← lt_div_iff₀ hL']; exact hxy
  have hcF := tendsto_opNorm_comp_of_isCompactOperator hF hcH
  have ht : Tendsto (fun j => ‖a‖ * ‖F j ∘L H‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hcF.const_mul ‖a‖
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro j
  apply opNorm_le_bound _ (by positivity)
  intro u
  apply opNorm_le_bound _ (by positivity)
  intro v
  have he : (b ∘L F j) u v = a ((F j ∘L H) v) u := by
    change b (u - R j u) v = a (H v - R j (H v)) u
    rw [← hH, map_sub (a (H v)), map_sub a, sub_apply, hD j (H v) u]
  rw [he]
  calc
    _ ≤ ‖a ((F j ∘L H) v)‖ * ‖u‖ := (a ((F j ∘L H) v)).le_opNorm u
    _ ≤ (‖a‖ * ‖(F j ∘L H) v‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (a.le_opNorm _) (norm_nonneg _)
    _ ≤ (‖a‖ * (‖F j ∘L H‖ * ‖v‖)) * ‖u‖ := by
      gcongr
      exact (F j ∘L H).le_opNorm v
    _ = _ := by ring

set_option maxHeartbeats 2300000 in
-- Choose the fine Galerkin inverse using the eventual uniform inf–sup bound.
/-- The exact perturbed coarse corrections approach the symmetric Galerkin
projections uniformly in operator norm on sufficiently fine conforming
spaces, even when the full perturbed form has only a trivial kernel. -/
theorem exists_eventually_galerkinProjection_close_of_isCompactOperator
    (a b : SesqForm ℝ X) {c : ℝ} (hc : 0 < c) (ha : a.IsCoerciveWith c)
    (hsym : ∀ u v, a u v = a v u) (hb : IsCompactOperator b)
    (hker : ∀ u : X, (∀ v : X, (a + b) u v = 0) → u = 0)
    (K : ℕ → Submodule ℝ X) [∀ j, FiniteDimensional ℝ (K j)]
    (hK : ∀ (x : X) (δ : ℝ), 0 < δ → ∀ᶠ j in atTop, ∃ y ∈ K j, ‖x - y‖ < δ) :
    ∃ R : ℕ → X →L[ℝ] X, (∀ j x, R j x ∈ K j) ∧
      (∀ (j : ℕ) (x : X) (v : K j), a (R j x) v = a x v) ∧
      ∀ δ > 0, ∀ᶠ j in atTop, ∃ P : X →L[ℝ] X,
        (∀ x, P x ∈ K j) ∧ (∀ (x : X) (v : K j), (a + b) (P x) v = (a + b) x v) ∧
          ‖P - R j‖ < δ := by
  let (j : ℕ) : CompleteSpace (K j) := FiniteDimensional.complete ℝ (K j)
  choose R hRmem hR using fun j => exists_coercive_galerkinProjection a hc ha (K j)
  obtain ⟨β, hβ, hstab⟩ :=
    exists_eventually_galerkin_infSup_of_isCompactOperator a b hc ha hb hker K hK
  have hd := tendsto_galerkinProjection_defect_of_isCompactOperator a b hc ha
    hsym hb K hK R hRmem hR
  refine ⟨R, hRmem, hR, fun δ hδ => ?_⟩
  rw [Metric.tendsto_nhds] at hd
  filter_upwards [hstab, hd (δ * β) (mul_pos hδ hβ)] with j hj hsmall
  let f := (a + b).restrict (K j)
  let g := f.toOperator
  have hgi : Function.Injective g := (injective_iff_map_eq_zero g).2 (by
    intro u hu
    have h := hj u
    change β * ‖u‖ ≤ ‖f u‖ at h
    rw [← norm_rieszRep, show rieszRep (f u) = 0 from hu, norm_zero] at h
    apply norm_eq_zero.mp
    nlinarith only [h, hβ, norm_nonneg u])
  have hgs : Function.Surjective g := LinearMap.injective_iff_surjective.mp hgi
  let e := ContinuousLinearEquiv.ofBijective g (LinearMap.ker_eq_bot.mpr hgi)
    (LinearMap.range_eq_top.mpr hgs)
  let D (x : X) : K j →L[ℝ] ℝ := ((a + b) x).comp (K j).subtypeL
  let r : (X →L[ℝ] ℝ) →L[ℝ] K j →L[ℝ] ℝ := (compL ℝ (K j) X ℝ).flip (K j).subtypeL
  let J := (InnerProductSpace.toDual ℝ (K j)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let P := (K j).subtypeL ∘L e.symm.toContinuousLinearMap ∘L J ∘L r ∘L (a + b)
  have he (x : X) : P x = (e.symm (rieszRep (D x)) : X) := rfl
  have hPmem (x : X) : P x ∈ K j := by rw [he]; exact (e.symm _).property
  have hP (x : X) (v : K j) : (a + b) (P x) v = (a + b) x v := by
    rw [he]
    change f (e.symm (rieszRep (D x))) v = D x v
    rw [← inner_toOperator, show f.toOperator (e.symm (rieszRep (D x))) =
      rieszRep (D x) from e.apply_symm_apply _, inner_rieszRep]
  have hsmall' : ‖b ∘L (1 - R j)‖ < δ * β := by
    simpa only [Real.dist_eq, sub_zero, abs_norm] using hsmall
  exact ⟨P, hPmem, hP, (norm_galerkinProjection_sub_le a b (K j) (R j) P
    (hRmem j) hPmem (hR j) hP hβ hj).trans_lt ((div_lt_iff₀ hβ).2 hsmall')⟩

end SesqForm
