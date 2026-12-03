/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.TietzeExtension
import Numlib.Topology.Degree.Derivative
import Numlib.Topology.Degree.Perturbation

/-!
# Smooth approximation and regular value formulas for local degree
-/

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace BrouwerDegree

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A continuous map on a compact subset of a finite-dimensional real
normed space has a uniform smooth approximation in Euclidean space. -/
theorem exists_smooth_compactApproximation {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {K : Set P} {f : P → E} (hK : IsCompact K)
    (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : P → E, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, dist (g x) (f x) < ε := by
  let : TietzeExtension E := TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : ι => ℝ))
  let fK : C(K, E) := ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨f', hf'⟩ := fK.exists_restrict_eq hK.isClosed
  have hExt : EqOn f' f K := fun x hx => by
    exact congrArg (fun G : C(K, E) => G ⟨x, hx⟩) hf'
  have hcl : f' ∈ closure {k : C(P, E) | ContDiff ℝ ∞ k} :=
    ContinuousMap.dense_setOfPred_contDiff f'
  rw [mem_closure_iff_nhds_basis
    (nhds_basis_uniformity uniformity_basis_dist.compactConvergenceUniformity)] at hcl
  simp only [Prod.forall, mem_ofPred_eq, and_imp] at hcl
  obtain ⟨g, hg, hnear⟩ := hcl K ε hK hε
  exact ⟨g, hg, fun x hx ↦ (hExt hx) ▸ hnear x hx⟩

/-- A continuous map on a compact set can be approximated uniformly by a
smooth map for which a prescribed target is a regular value. -/
theorem exists_smooth_regularApproximation {K : Set E} {f : E → E} (hK : IsCompact K)
    (hf : ContinuousOn f K) (p : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧
      (∀ x ∈ K, dist (g x) (f x) < ε) ∧
      ∀ x, g x = p → (fderiv ℝ g x).det ≠ 0 := by
  obtain ⟨g, hg, hnear⟩ := exists_smooth_compactApproximation hK hf (half_pos hε)
  let S := {x : E | (fderiv ℝ g x).det = 0}
  have hnull : volume (g '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x _ => ((hg.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt))
      (fun _ hx => hx)
  obtain ⟨q, hq, hqbad⟩ : ∃ q ∈ ball p (ε / 2), q ∉ g '' S := by
    by_contra! hnone
    have hqzero := (measure_mono hnone).trans_eq hnull
    exact (not_le_of_gt (measure_ball_pos volume p (half_pos hε))) hqzero
  let G (x : E) := g x + (p - q)
  refine ⟨G, hg.add contDiff_const, ?_, ?_⟩
  · intro x hx
    have he : dist (G x) (g x) = dist q p := by
      rw [dist_eq_norm, dist_eq_norm]
      change ‖g x + (p - q) - g x‖ = ‖q - p‖
      rw [add_sub_cancel_left, norm_sub_rev]
    calc
      dist (G x) (f x) ≤ dist (G x) (g x) + dist (g x) (f x) := dist_triangle _ _ _
      _ < ε := by
        rw [he]
        linarith only [hnear x hx, (mem_ball.mp hq)]
  · intro x hx
    have hxq : g x = q := by
      change g x + (p - q) = p at hx
      apply eq_of_sub_eq_zero
      calc
        g x - q = (g x + (p - q)) - p := by abel
        _ = 0 := sub_eq_zero.mpr hx
    rw [show fderiv ℝ G x = fderiv ℝ g x from fderiv_add_const _]
    exact fun hz => hqbad ⟨x, hz, hxq⟩

/-- The fiber of a regular target in a compact set is finite. -/
theorem finite_regular_fiber_inter_compact {g : E → E} {K : Set E} {p : E}
    (hK : IsCompact K) (hgc : ContDiff ℝ 1 g)
    (hreg : ∀ x ∈ K, g x = p → (fderiv ℝ g x).det ≠ 0) : (K ∩ g ⁻¹' {p}).Finite := by
  let S := K ∩ g ⁻¹' {p}
  have hC : IsCompact S := hK.inter_right (isClosed_singleton.preimage hgc.continuous)
  apply hC.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  have hInj : Function.Injective (fderiv ℝ g x) :=
    LinearMap.ker_eq_bot.mp (by
      by_contra hn
      exact hreg x hx.1 hx.2 (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn))
  let A := (LinearEquiv.ofInjectiveEndo (fderiv ℝ g x).toLinearMap hInj).toContinuousLinearEquiv
  have hd : HasFDerivAt g (A : E →L[ℝ] E) x :=
    (hgc.differentiable one_ne_zero x).hasFDerivAt
  let e := hgc.contDiffAt.toOpenPartialHomeomorph g hd one_ne_zero
  have hxE : x ∈ e.source := hgc.contDiffAt.mem_toOpenPartialHomeomorph_source hd one_ne_zero
  refine ⟨e.source, e.open_source, ?_⟩
  ext y
  exact ⟨fun hy => mem_singleton_iff.mpr (e.injOn hy.1 hxE (hy.2.2.trans hx.2.symm)),
    fun hy => (mem_singleton_iff.mp hy).symm ▸ ⟨hxE, hx⟩⟩

/-- A smooth admissible map has finitely many preimages of a regular target
in its degree domain. -/
theorem Admissible.finite_preimage_of_regular {g : E → E} {U : Set E} {p : E}
    (hg : Admissible g U p) (hgc : ContDiff ℝ 1 g)
    (hreg : ∀ x ∈ U, g x = p → (fderiv ℝ g x).det ≠ 0) : {x ∈ U | g x = p}.Finite := by
  let S : Set E := {x ∈ U | g x = p}
  have hEq : S = closure U ∩ g ⁻¹' {p} := by
    ext x
    refine ⟨fun hx => ⟨subset_closure hx.1, mem_singleton_iff.mpr hx.2⟩, ?_⟩
    rintro ⟨hx, hr⟩
    refine ⟨?_, mem_singleton_iff.mp hr⟩
    by_contra hnot
    apply hg.2.2.2
    refine ⟨x, ?_, mem_singleton_iff.mp hr⟩
    rw [frontier, hg.1.interior_eq]
    exact ⟨hx, hnot⟩
  rw [show {x ∈ U | g x = p} = S from rfl, hEq]
  refine finite_regular_fiber_inter_compact hg.2.1.isCompact_closure hgc fun x hx he => ?_
  have hx' : x ∈ S := hEq.symm ▸ ⟨hx, he⟩
  exact hreg x hx'.1 he

/-- The degree at a regular value of a smooth admissible map is the sum of
the signs of its Fréchet determinants at the finite preimage. -/
theorem value_eq_sum_det_sign_of_regular (d : BrouwerDegree E) {g : E → E}
    {U : Set E} {p : E} (hg : Admissible g U p) (hgc : ContDiff ℝ 1 g)
    (hreg : ∀ x ∈ U, g x = p → (fderiv ℝ g x).det ≠ 0) :
    d.value g U p =
      ∑ x ∈ (hg.finite_preimage_of_regular hgc hreg).toFinset,
        (if 0 < (fderiv ℝ g x).det then 1 else -1 : ℤ) := by
  classical
  rw [d.value_eq_sum_index hg (hg.finite_preimage_of_regular hgc hreg)]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' : x ∈ U ∧ g x = p := (hg.finite_preimage_of_regular hgc hreg).mem_toFinset.mp hx
  have hInj : Function.Injective (fderiv ℝ g x) :=
    LinearMap.ker_eq_bot.mp (by
      by_contra hn
      exact hreg x hx'.1 hx'.2 (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn))
  exact d.index_eq_det_sign_of_hasFDerivAt hg.1 hx'.1 hg.2.2.1
    (hgc.differentiable one_ne_zero x).hasFDerivAt hInj

end BrouwerDegree
