/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Numlib.Analysis.Calculus.FDeriv.Bouligand.Operations
import Numlib.Analysis.Variational.Inequality.NormalDescent
import Numlib.Analysis.Calculus.FDeriv.Bouligand.TangentDescent
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section05.VariationalPrinciple

/-!
# Weak sharp minima from tangent descent

Proposition 6.5.3 of [facchinei2003finite] obtains a linear objective
error bound from a uniform negative derivative in a feasible tangent
direction at every nonoptimal point.
-/

open ConvexAnalysis ErrorBound Filter Metric Set
open scoped Topology

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 6.5.3** of [facchinei2003finite]. The derivative bound
on a unit positive tangent direction at each nonoptimal feasible point
gives weak sharp minima with the same constant. -/
theorem proposition_6_5_3 {S U : Set E} {f : E → ℝ} (hS : IsClosed S) (hne : S.Nonempty)
    (hSU : S ⊆ U) (hB : ∀ x ∈ U, BouligandDifferentiableAt f x)
    (hb : BddBelow (f '' S)) {δ : ℝ} (hδ : 0 < δ)
    (hdes : ∀ x ∈ S, sInf (f '' S) < f x → ∃ d ∈ posTangentConeAt S x,
      ‖d‖ = 1 ∧ bouligandDerivative f x d ≤ -δ) :
    HasWeakSharpMinimaOn S f δ := by
  have hf : ContinuousOn f S := fun x hx ↦
    (hB x (hSU hx)).hasBouligandDerivativeAt.continuousAt.continuousWithinAt
  refine hasWeakSharpMinimaOn_of_descent_below hS hne hf hb hδ fun c hc x hx hxf ↦ ?_
  obtain ⟨d, hd, hunit, hder⟩ := hdes x hx hxf
  have h := (hB x (hSU hx)).hasBouligandDerivativeAt
  obtain ⟨y, hy, hyx, hstep⟩ :=
    h.exists_descent_of_unit_posTangent hd hunit (hder.trans_lt (neg_lt_neg hc.2))
  exact ⟨y, hy, hyx, by simpa only [dist_eq_norm] using hstep.le⟩

private theorem inf_rpow_gap_eq_zero {S : Set E} {f : E → ℝ} (hne : S.Nonempty)
    (hb : BddBelow (f '' S)) {γ : ℝ} (hγ : 0 < γ) :
    sInf ((fun x ↦ (f x - sInf (f '' S)) ^ γ) '' S) = 0 := by
  let m := sInf (f '' S)
  let g (x : E) := (f x - m) ^ γ
  have hnonneg : ∀ x ∈ S, 0 ≤ g x := fun x hx ↦
    Real.rpow_nonneg (sub_nonneg.mpr (csInf_le hb (mem_image_of_mem f hx))) _
  change sInf (g '' S) = 0
  refine le_antisymm ?_ (le_csInf (hne.image g) (by rintro _ ⟨x, hx, rfl⟩; exact hnonneg x hx))
  by_contra! hpos
  let ε := sInf (g '' S) ^ γ⁻¹
  have hε : 0 < ε := Real.rpow_pos_of_pos hpos _
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne.image f)
    (show m < m + ε by linarith only [hε])
  have hgap : 0 ≤ f x - m := sub_nonneg.mpr (csInf_le hb (mem_image_of_mem f hx))
  have hh := Real.rpow_lt_rpow hgap (show f x - m < ε by linarith only [hlt]) hγ
  have hpow : ε ^ γ = sInf (g '' S) := by
    dsimp only [ε]
    rw [← Real.rpow_mul hpos.le, inv_mul_cancel₀ hγ.ne', Real.rpow_one]
  rw [hpow] at hh
  have hbd : BddBelow (g '' S) :=
    ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact hnonneg z hz⟩
  exact (csInf_le hbd (mem_image_of_mem g hx)).not_gt hh

/-- **Corollary 6.5.4** of [facchinei2003finite]. A lower bound on the
normal residual by a power of the objective gap implies convergence
in value for asymptotically stationary sequences, attainment of the
infimum and a Hölder distance bound. -/
theorem corollary_6_5_4 {S U : Set E} {f : E → ℝ} (hS : IsClosed S) (hK : Convex ℝ S)
    (hne : S.Nonempty) (hU : IsOpen U) (hSU : S ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hb : BddBelow (f '' S)) {γ δ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hδ : 0 < δ)
    (hres : ∀ x ∈ S, sInf (f '' S) < f x →
      δ * (f x - sInf (f '' S)) ^ (1 - γ) ≤
        infDist (-gradient f x) (normalCone (innerₗ E) S x)) :
    let m := sInf (f '' S)
    (∀ x : ℕ → E, (∀ k, x k ∈ S) →
      Tendsto (fun k ↦ infDist (-gradient f (x k)) (normalCone (innerₗ E) S (x k))) atTop (𝓝 0) →
      Tendsto (f ∘ x) atTop (𝓝 m)) ∧
    (optimalSet S f).Nonempty ∧
    ∀ x ∈ S, infDist x (optimalSet S f) ≤ (γ * δ)⁻¹ * (f x - m) ^ γ := by
  let m := sInf (f '' S)
  have hgap (x : E) (hx : x ∈ S) : 0 ≤ f x - m :=
    sub_nonneg.mpr (csInf_le hb (mem_image_of_mem f hx))
  refine ⟨?_, ?_⟩
  · intro x hx hlim
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hp : 0 < δ * ε ^ (1 - γ) := mul_pos hδ (Real.rpow_pos_of_pos hε _)
    filter_upwards [hlim.eventually (gt_mem_nhds hp)] with k hk
    change dist (f (x k)) m < ε
    rw [Real.dist_eq, abs_of_nonneg (hgap (x k) (hx k))]
    by_contra! hk'
    have hpos : m < f (x k) := by linarith only [hε, hk']
    have hpow := Real.rpow_le_rpow hε.le hk' (sub_nonneg.mpr hγ₁)
    exact hk.not_ge ((mul_le_mul_of_nonneg_left hpow hδ.le).trans (hres (x k) (hx k) hpos))
  let g (x : E) := (f x - m) ^ γ
  have hgnonneg (x : E) (hx : x ∈ S) : 0 ≤ g x := Real.rpow_nonneg (hgap x hx) _
  have hg : ContinuousOn g S :=
    (Real.continuous_rpow_const hγ.le).comp_continuousOn
      ((hf.continuousOn.mono hSU).sub continuousOn_const)
  have hgb : BddBelow (g '' S) := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hgnonneg x hx⟩
  have hginf : sInf (g '' S) = 0 := inf_rpow_gap_eq_zero hne hb hγ
  have hopt : optimalSet S g = optimalSet S f := by
    ext x
    change (x ∈ S ∧ g x = sInf (g '' S)) ↔ (x ∈ S ∧ f x = m)
    rw [hginf]
    refine and_congr_right fun hx ↦ ⟨?_, ?_⟩
    · intro hgx
      by_contra hne'
      have hp : 0 < f x - m :=
        lt_of_le_of_ne (hgap x hx) (Ne.symm (sub_ne_zero.mpr hne'))
      exact (Real.rpow_pos_of_pos hp γ).ne' hgx
    · intro hfx
      simp only [g, hfx, sub_self, Real.zero_rpow hγ.ne']
  have hsharp : HasWeakSharpMinimaOn S g (γ * δ) := by
    refine hasWeakSharpMinimaOn_of_descent_below hS hne hg hgb (mul_pos hγ hδ)
      fun c hc x hx hpos ↦ ?_
    rw [hginf] at hpos
    have hfx : m < f x := by
      by_contra! hle
      have he : f x - m = 0 := le_antisymm (sub_nonpos.mpr hle) (hgap x hx)
      exact hpos.ne' (by simp only [g, he, Real.zero_rpow hγ.ne'])
    have hgap' : 0 < f x - m := sub_pos.mpr hfx
    have hR := hres x hx hfx
    have hRpos := (mul_pos hδ (Real.rpow_pos_of_pos hgap' (1 - γ))).trans_le hR
    obtain ⟨d, hd, hunit, hinner⟩ := exists_unit_posTangent_inner_eq_infDist_normalCone hK hx hRpos
    have hfAt : ContDiffAt ℝ 1 f x := (hf x (hSU hx)).contDiffAt (hU.mem_nhds (hSU hx))
    have hdf := (hfAt.differentiableAt one_ne_zero).hasFDerivAt
    let A := (γ * (f x - m) ^ (γ - 1)) • fderiv ℝ f x
    have hdg : HasFDerivAt g A x := (hdf.sub_const m).rpow_const (.inl hgap'.ne')
    have hgAt : ContDiffAt ℝ 1 g x := (hfAt.sub contDiffAt_const).rpow_const_of_ne hgap'.ne'
    obtain ⟨L, V, hV, hLip⟩ := hgAt.exists_lipschitzOnWith
    have hBD := hdg.hasBouligandDerivativeAt_of_lipschitzOnWith hV hLip
    have hdfd : fderiv ℝ f x d = -infDist (-gradient f x) (normalCone (innerₗ E) S x) := by
      rw [inner_neg_left, inner_gradient_left] at hinner
      linarith only [hinner]
    have hA : A d ≤ -(γ * δ) := by
      change (γ * (f x - m) ^ (γ - 1)) * fderiv ℝ f x d ≤ _
      rw [hdfd, mul_neg, neg_le_neg_iff]
      calc
        _ = γ * δ * ((f x - m) ^ (γ - 1) * (f x - m) ^ (1 - γ)) := by
          rw [← Real.rpow_add hgap']
          rw [show γ - 1 + (1 - γ) = 0 by ring, Real.rpow_zero, mul_one]
        _ = (γ * (f x - m) ^ (γ - 1)) * (δ * (f x - m) ^ (1 - γ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hR (mul_nonneg hγ.le (Real.rpow_nonneg hgap'.le _))
    obtain ⟨y, hy, hne, hdesc⟩ :=
      hBD.exists_descent_of_unit_posTangent hd hunit (hA.trans_lt (neg_lt_neg hc.2))
    exact ⟨y, hy, hne, by simpa only [dist_eq_norm] using hdesc.le⟩
  refine ⟨hopt ▸ hsharp.1, fun x hx ↦ ?_⟩
  have h := hsharp.2 x hx
  rw [hopt, hginf, sub_zero] at h
  change infDist x (optimalSet S f) ≤ (γ * δ)⁻¹ * g x
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (mul_pos hγ hδ)).mpr (by simpa only [mul_comm] using h)

end FacchineiPang.Chapter06
