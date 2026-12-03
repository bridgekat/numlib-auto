/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.RealInjective
import Numlib.Topology.Degree.RegularApproximation

/-!
# Multiplicativity of Brouwer degree
-/

open Bornology Metric Set
open scoped ContDiff Topology

namespace BrouwerDegree

section Admissibility

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- Admissible triples give an admissible product triple. -/
theorem Admissible.prodMap {f : X → X} {g : Y → Y} {U : Set X} {V : Set Y} {p : X} {q : Y}
    (hf : Admissible f U p) (hg : Admissible g V q) :
    Admissible (Prod.map f g) (U ×ˢ V) (p, q) := by
  refine ⟨hf.1.prod hg.1, hf.2.1.prod hg.2.1, ?_, ?_⟩
  · rw [closure_prod_eq]
    exact hf.2.2.1.prodMap hg.2.2.1
  · rintro ⟨x, hx, hxy⟩
    rw [frontier_prod_eq] at hx
    rcases hx with hx | hx
    · exact hg.2.2.2 ⟨x.2, hx.2, congrArg Prod.snd hxy⟩
    · exact hf.2.2.2 ⟨x.1, hx.1, congrArg Prod.fst hxy⟩

/-- An admissible triple has positive distance from its target to all boundary values. -/
theorem Admissible.exists_pos_le_dist_of_mem_frontier [ProperSpace X]
    {f : X → X} {U : Set X} {p : X} (h : Admissible f U p) :
    ∃ ε > 0, ∀ x ∈ frontier U, ε ≤ dist (f x) p := by
  have hfront : IsCompact (frontier U) :=
    h.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hc := hfront.image_of_continuousOn (h.2.2.1.mono frontier_subset_closure)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hc.isClosed.isOpen_compl p h.2.2.2
  refine ⟨ε, hε, fun x hx => le_of_not_gt fun hlt => ?_⟩
  exact (hb (mem_ball.mpr hlt)) (mem_image_of_mem f hx)

end Admissibility

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "E" => EuclideanSpace ℝ ι
local notation "F" => EuclideanSpace ℝ κ
local notation "W" => EuclideanSpace ℝ (ι ⊕ κ)
local notation "split" => (EuclideanSpace.sumEquivProd : W ≃L[ℝ] E × F)

/-- The product triple is admissible in the Euclidean coordinates on a disjoint sum. -/
theorem Admissible.euclideanProdMap {f : E → E} {g : F → F} {U : Set E} {V : Set F}
    {p : E} {q : F} (hf : Admissible f U p) (hg : Admissible g V q) :
    Admissible (fun x => (split).symm (Prod.map f g (split x)))
      (split ⁻¹' (U ×ˢ V)) ((split).symm (p, q)) := by
  have hp := hf.prodMap hg
  refine ⟨hp.1.preimage (split).continuous, ?_, ?_, ?_⟩
  · rw [← (split).image_symm_eq_preimage]
    exact (split).symm.toContinuousLinearMap.lipschitzWith.isBounded_image hp.2.1
  · change ContinuousOn _ (closure ((split).toHomeomorph ⁻¹' (U ×ˢ V)))
    rw [← (split).toHomeomorph.preimage_closure]
    exact (split).symm.continuous.comp_continuousOn
      (hp.2.2.1.comp (split).continuous.continuousOn fun _ hx => hx)
  · change (split).symm (p, q) ∉ _ '' frontier ((split).toHomeomorph ⁻¹' (U ×ˢ V))
    rw [← (split).toHomeomorph.preimage_frontier]
    rintro ⟨x, hx, he⟩
    exact hp.2.2.2 ⟨split x, hx, (split).symm.injective he⟩

private theorem det_fderiv_euclideanProdMap {f : E → E} {g : F → F} {x : W}
    (hf : DifferentiableAt ℝ f (split x).1) (hg : DifferentiableAt ℝ g (split x).2) :
    (fderiv ℝ (fun y => (split).symm (Prod.map f g (split y))) x).det =
      (fderiv ℝ f (split x).1).det * (fderiv ℝ g (split x).2).det := by
  let A := fderiv ℝ f (split x).1
  let B := fderiv ℝ g (split x).2
  have hd := (hf.hasFDerivAt.prodMap (split x) hg.hasFDerivAt).comp x
    (split).toContinuousLinearMap.hasFDerivAt
  have hd' : HasFDerivAt (fun y => (split).symm (Prod.map f g (split y)))
      ((split).symm.toContinuousLinearMap.comp
        ((A.prodMap B).comp (split).toContinuousLinearMap)) x :=
    (split).symm.toContinuousLinearMap.hasFDerivAt.comp x hd
  rw [hd'.fderiv]
  change ((((split).symm.toLinearEquiv : E × F →ₗ[ℝ] W) ∘ₗ
    (A.toLinearMap.prodMap B.toLinearMap)) ∘ₗ
    ((split).toLinearEquiv : W →ₗ[ℝ] E × F)).det = _
  let c : (E × F) ≃ₗ[ℝ] W := (split).symm.toLinearEquiv
  have hc := LinearMap.det_conj (A.toLinearMap.prodMap B.toLinearMap) c
  exact hc.trans (LinearMap.det_prodMap A.toLinearMap B.toLinearMap)

private theorem det_sign_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (if 0 < a * b then 1 else -1 : ℤ) =
      (if 0 < a then 1 else -1) * (if 0 < b then 1 else -1) := by
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · simp [ha.not_gt, hb.not_gt, mul_pos_of_neg_of_neg ha hb]
  · simp [ha.not_gt, hb, (mul_neg_of_neg_of_pos ha hb).not_gt]
  · simp [ha, hb.not_gt, (mul_neg_of_pos_of_neg ha hb).not_gt]
  · simp [ha, hb, mul_pos ha hb]

private theorem value_prodMap_of_regular (dE : BrouwerDegree E) (dF : BrouwerDegree F)
    (dW : BrouwerDegree W) {f : E → E} {g : F → F} {U : Set E} {V : Set F}
    {p : E} {q : F}
    (hf : Admissible f U p) (hg : Admissible g V q) (hfc : ContDiff ℝ 1 f) (hgc : ContDiff ℝ 1 g)
    (hfr : ∀ x ∈ U, f x = p → (fderiv ℝ f x).det ≠ 0)
    (hgr : ∀ y ∈ V, g y = q → (fderiv ℝ g y).det ≠ 0) :
    (dW.conjContinuousLinearEquiv (split).symm).value (Prod.map f g) (U ×ˢ V) (p, q) =
      dE.value f U p * dF.value g V q := by
  classical
  let H := fun x => (split).symm (Prod.map f g (split x))
  let D := split ⁻¹' (U ×ˢ V)
  let z := (split).symm (p, q)
  have hH : Admissible H D z := hf.euclideanProdMap hg
  have hHc : ContDiff ℝ 1 H :=
    (split).symm.toContinuousLinearMap.contDiff.comp
      ((hfc.prodMap hgc).comp (split).toContinuousLinearMap.contDiff)
  have hdet (x : W) : (fderiv ℝ H x).det =
      (fderiv ℝ f (split x).1).det * (fderiv ℝ g (split x).2).det :=
    det_fderiv_euclideanProdMap (hfc.differentiable one_ne_zero _)
      (hgc.differentiable one_ne_zero _)
  have hs {x : W} (hx : x ∈ D) (hxe : H x = z) :
      ((split x).1 ∈ U ∧ f (split x).1 = p) ∧ ((split x).2 ∈ V ∧ g (split x).2 = q) := by
    have hxy := (split).symm.injective hxe
    exact ⟨⟨hx.1, congrArg Prod.fst hxy⟩, ⟨hx.2, congrArg Prod.snd hxy⟩⟩
  have hHr : ∀ x ∈ D, H x = z → (fderiv ℝ H x).det ≠ 0 := by
    intro x hx he
    obtain ⟨⟨hxU, hxp⟩, ⟨hxV, hxq⟩⟩ := hs hx he
    rw [hdet]
    exact mul_ne_zero (hfr _ hxU hxp) (hgr _ hxV hxq)
  let S := (hf.finite_preimage_of_regular hfc hfr).toFinset
  let T := (hg.finite_preimage_of_regular hgc hgr).toFinset
  let R := (hH.finite_preimage_of_regular hHc hHr).toFinset
  have hR : R = (S ×ˢ T).map (split).symm.toEquiv.toEmbedding := by
    ext x
    simp only [R, S, T, Set.Finite.mem_toFinset, Finset.mem_map, Finset.mem_product]
    constructor
    · rintro ⟨hx, he⟩
      exact ⟨split x, hs hx he, (split).symm_apply_apply x⟩
    · rintro ⟨y, ⟨⟨hyU, hyp⟩, ⟨hyV, hyq⟩⟩, rfl⟩
      have hy : Prod.map f g y = (p, q) := Prod.ext hyp hyq
      refine ⟨?_, ?_⟩
      · change split ((split).symm y) ∈ U ×ˢ V
        rw [(split).apply_symm_apply]
        exact ⟨hyU, hyV⟩
      · change (split).symm (Prod.map f g (split ((split).symm y))) = (split).symm (p, q)
        rw [(split).apply_symm_apply, hy]
  change dW.value H D z = _
  rw [dW.value_eq_sum_det_sign_of_regular hH hHc hHr,
    dE.value_eq_sum_det_sign_of_regular hf hfc hfr, dF.value_eq_sum_det_sign_of_regular hg hgc hgr]
  change (∑ x ∈ R, _) = (∑ x ∈ S, _) * ∑ y ∈ T, _
  rw [hR, Finset.sum_map, Finset.sum_mul_sum, ← Finset.sum_product']
  apply Finset.sum_congr rfl
  intro y hy
  have hxy := Finset.mem_product.mp hy
  have hyS := (hf.finite_preimage_of_regular hfc hfr).mem_toFinset.mp hxy.1
  have hyT := (hg.finite_preimage_of_regular hgc hgr).mem_toFinset.mp hxy.2
  change (if 0 < (fderiv ℝ H ((split).symm y)).det then 1 else -1 : ℤ) = _
  rw [hdet, (split).apply_symm_apply]
  exact det_sign_mul (hfr _ hyS.1 hyS.2) (hgr _ hyT.1 hyT.2)

/-- The degree of a Cartesian product is the product of the factor degrees. -/
theorem value_prodMap (dE : BrouwerDegree E) (dF : BrouwerDegree F) (dW : BrouwerDegree W)
    {f : E → E} {g : F → F} {U : Set E} {V : Set F} {p : E} {q : F}
    (hf : Admissible f U p) (hg : Admissible g V q) :
    (dW.conjContinuousLinearEquiv (split).symm).value (Prod.map f g) (U ×ˢ V) (p, q) =
      dE.value f U p * dF.value g V q := by
  obtain ⟨ε, hε, hεf⟩ := hf.exists_pos_le_dist_of_mem_frontier
  obtain ⟨η, hη, hηg⟩ := hg.exists_pos_le_dist_of_mem_frontier
  obtain ⟨u, huc, hu, hur⟩ := exists_smooth_regularApproximation hf.2.1.isCompact_closure
    hf.2.2.1 p (lt_min hε hη)
  obtain ⟨v, hvc, hv, hvr⟩ := exists_smooth_regularApproximation hg.2.1.isCompact_closure
    hg.2.2.1 q (lt_min hε hη)
  obtain ⟨huAdm, huEq⟩ := dE.admissible_and_value_eq_of_boundary_close hf
    huc.continuous.continuousOn fun x hx =>
      ((hu x (frontier_subset_closure hx)).trans_le (min_le_left _ _)).trans_le (hεf x hx)
  obtain ⟨hvAdm, hvEq⟩ := dF.admissible_and_value_eq_of_boundary_close hg
    hvc.continuous.continuousOn fun y hy =>
      ((hv y (frontier_subset_closure hy)).trans_le (min_le_right _ _)).trans_le (hηg y hy)
  let d := dW.conjContinuousLinearEquiv (split).symm
  have hEq := (d.admissible_and_value_eq_of_boundary_close (hf.prodMap hg)
    (huc.continuous.prodMap hvc.continuous).continuousOn ?_).2
  · rw [hEq, huEq, hvEq]
    exact value_prodMap_of_regular dE dF dW huAdm hvAdm (huc.of_le (by simp))
      (hvc.of_le (by simp))
      (fun x _ => hur x) (fun y _ => hvr y)
  · intro x hx
    rw [frontier_prod_eq] at hx
    have hdist : dist (Prod.map u v x) (Prod.map f g x) < min ε η := by
      rw [Prod.dist_eq, max_lt_iff]
      have hxc : x ∈ closure U ×ˢ closure V := by
        rcases hx with hx | hx
        · exact ⟨hx.1, frontier_subset_closure hx.2⟩
        · exact ⟨frontier_subset_closure hx.1, hx.2⟩
      exact ⟨hu x.1 hxc.1, hv x.2 hxc.2⟩
    refine hdist.trans_le ?_
    rw [Prod.dist_eq, le_max_iff]
    rcases hx with hx | hx
    · exact Or.inr ((min_le_right _ _).trans (hηg _ hx.2))
    · exact Or.inl ((min_le_left _ _).trans (hεf _ hx.1))

/-- All degree assignments agree on every admissible Euclidean triple. -/
theorem value_eq_of_admissible (d₁ d₂ : BrouwerDegree E) {f : E → E} {U : Set E} {p : E}
    (h : Admissible f U p) : d₁.value f U p = d₂.value f U p := by
  obtain ⟨ε, hε, hclear⟩ := h.exists_pos_le_dist_of_mem_frontier
  obtain ⟨g, hgc, hg, hgr⟩ :=
    exists_smooth_regularApproximation h.2.1.isCompact_closure h.2.2.1 p hε
  have hnear : ∀ x ∈ frontier U, dist (g x) (f x) < dist (f x) p := fun x hx =>
    (hg x (frontier_subset_closure hx)).trans_le (hclear x hx)
  obtain ⟨hgAdm, h₁⟩ := d₁.admissible_and_value_eq_of_boundary_close h
    hgc.continuous.continuousOn hnear
  have h₂ := (d₂.admissible_and_value_eq_of_boundary_close h
    hgc.continuous.continuousOn hnear).2
  have hc : ContDiff ℝ 1 g := hgc.of_le (by simp)
  have hr (x : E) (_ : x ∈ U) := hgr x
  rw [h₁, h₂, d₁.value_eq_sum_det_sign_of_regular hgAdm hc hr,
    d₂.value_eq_sum_det_sign_of_regular hgAdm hc hr]

end BrouwerDegree
