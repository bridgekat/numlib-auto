/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.GalerkinApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.GalerkinBranch
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Algebra.Module.Submodule.Pointwise

/-!
# Elman, Silvester and Wathen, Chapter 8: Fixed-parameter Navier–Stokes error in physical pressure

At positive viscosity the normalized pressure and the physical pressure differ by a fixed positive
scalar. The separate velocity and pressure distances therefore give (8.55) in the physical norms.
Each sufficiently fine solution at the selected parameter belongs to a locally unique differentiable
discrete branch. This material accompanies Chapter 8 of [elman2014finite].
-/

open scoped Pointwise

namespace ElmanSilvesterWathen.Chapter08

variable {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Convert a normalized mixed best-approximation estimate to physical pressure. -/
theorem sum_approximation_error_unscale_pressure (V : Submodule ℝ U) (Q : Submodule ℝ P)
    {ν C : ℝ} (hν : 0 < ν) (hC : 0 ≤ C) (u uh : U) (p ph : P)
    (h : ‖u - uh‖ + ‖p - ph‖ ≤
      C * (Metric.infDist u (V : Set U) + Metric.infDist p (Q : Set P))) :
    ‖u - uh‖ + ‖ν • p - ν • ph‖ ≤
      max 1 ν * C * max 1 ν⁻¹ *
        (Metric.infDist u (V : Set U) + Metric.infDist (ν • p) (Q : Set P)) := by
  let c := max 1 ν
  let d := max 1 ν⁻¹
  have hc : 0 ≤ c := zero_le_one.trans (le_max_left _ _)
  have hd : 0 ≤ d := zero_le_one.trans (le_max_left _ _)
  have hsym : ν • p - ν • ph = ν • (p - ph) := (smul_sub _ _ _).symm
  have hdist : Metric.infDist (ν • p) (Q : Set P) = ν * Metric.infDist p (Q : Set P) := by
    have hs : ν • (Q : Set P) = (Q : Set P) := by
      rw [← Submodule.coe_pointwise_smul, Submodule.smul_eq_self_of_isUnit hν.ne'.isUnit]
    simpa only [hs, Real.norm_of_nonneg hν.le] using infDist_smul₀ hν.ne' (Q : Set P) p
  have hdi : Metric.infDist p (Q : Set P) = ν⁻¹ * Metric.infDist (ν • p) (Q : Set P) := by
    rw [hdist, ← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul]
  calc
    _ = ‖u - uh‖ + ν * ‖p - ph‖ := by rw [hsym, norm_smul, Real.norm_of_nonneg hν.le]
    _ ≤ c * (‖u - uh‖ + ‖p - ph‖) := by
      rw [mul_add]
      apply add_le_add
      · simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) ν) (norm_nonneg (u - uh))
      · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    _ ≤ c * (C * (Metric.infDist u (V : Set U) + Metric.infDist p (Q : Set P))) :=
      mul_le_mul_of_nonneg_left h hc
    _ ≤ c * (C * (d * (Metric.infDist u (V : Set U) + Metric.infDist (ν • p) (Q : Set P)))) := by
      apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC) hc
      rw [hdi, mul_add]
      apply add_le_add
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) ν⁻¹)
          (Metric.infDist_nonneg (x := u) (s := (V : Set U)))
      · exact mul_le_mul_of_nonneg_right (le_max_right _ _) Metric.infDist_nonneg
    _ = _ := by simp only [c, d, mul_assoc]

end ElmanSilvesterWathen.Chapter08

open Filter TopologicalSpace MeasureTheory Module
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ElmanSilvesterWathen.Chapter08

open Chapter03

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {d : ℕ} (Ω : Opens (FlowSpace d)) (E : NavierStokesL4Embedding Ω)
local notation "U" => (StokesVelocity Ω)
local notation "P" => (StokesPressure Ω)
local notation "Pair" => StokesDiscretePair Ω

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 200000 in
-- Synthesize the norm and scalar-action instances for the mixed Sobolev spaces.
set_option maxHeartbeats 7500000 in
-- The viscosity change of coordinates uses both Sobolev subspaces and their mixed norm.
/-- The fixed-parameter error bound (8.55) for the physical, unscaled
pressure. At each sufficiently fine discretization the nearby solution
lies on a locally unique continuously differentiable Reynolds branch. -/
theorem theorem_8_2_fixed_reynolds
    {X : Submodule ℝ U} {Q : Submodule ℝ P} [CompleteSpace X] [CompleteSpace Q]
    {σ : Measure (FlowSpace d)} {traceD : U →L[ℝ] StokesBoundaryValues σ}
    {g : StokesBoundaryValues σ} (hX : X ≤ homogeneousVelocitySpace Ω traceD)
    (ℓ : U →L[ℝ] ℝ) {ν : ℝ} (hν : 0 < ν) (lift : U) (x₀ : Pair X Q)
    (hexact : IsWeakNavierStokesForLoad Ω E traceD g ν ℓ
      (lift + (x₀.fst : U)) (ν • (x₀.snd : P)))
    (hE : IsCompactOperator E.toL4)
    (hNewton : (scaledNavierStokesMixedJacobian Ω E X Q ν (lift + x₀.fst)).IsInvertible)
    (Xh : ℕ → Submodule ℝ U) (Qh : ℕ → Submodule ℝ P)
    [∀ n, FiniteDimensional ℝ (Xh n)] [∀ n, FiniteDimensional ℝ (Qh n)]
    (hu : ∀ n, Xh n ≤ X) (hp : ∀ n, Qh n ≤ Q)
    (hdu : ∀ x : X, Tendsto (fun n => Metric.infDist x (Set.range (Submodule.inclusion (hu n))))
      atTop (𝓝 0))
    (hdp : ∀ p : Q, Tendsto (fun n => Metric.infDist p (Set.range (Submodule.inclusion (hp n))))
      atTop (𝓝 0))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hcoer : ∀ v : X, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (hinf : ∀ n, ∀ p : Qh n, β * ‖p‖ ≤ ‖(stokesPressureForm Ω p).comp (Xh n).subtypeL‖) :
    ∃ C > 0, ∀ᶠ n in atTop, ∃ z : Pair (Xh n) (Qh n),
      let y := stokesConformingPair Ω (hu n) (hp n) z
      IsDiscreteNavierStokes Ω E ℓ ν lift z.fst (ν • z.snd) ∧
      ‖x₀.fst - y.fst‖ + ‖ν • x₀.snd - ν • y.snd‖ ≤ C *
        (Metric.infDist x₀.fst (Set.range (Submodule.inclusion (hu n))) +
          Metric.infDist (ν • x₀.snd) (Set.range (Submodule.inclusion (hp n)))) ∧
      ∃ ψ : ℝ → Pair (Xh n) (Qh n), ψ ν⁻¹ = z ∧ ContDiffAt ℝ 1 ψ ν⁻¹ ∧
        ContDiffAt ℝ 1 (fun s => s⁻¹ • (ψ s).snd) ν⁻¹ ∧
        (∀ᶠ s in 𝓝 ν⁻¹, IsDiscreteNavierStokes Ω E ℓ s⁻¹ lift (ψ s).fst (s⁻¹ • (ψ s).snd)) ∧
        ∀ᶠ q : ℝ × Pair (Xh n) (Qh n) in 𝓝 (ν⁻¹, z),
          IsDiscreteNavierStokes Ω E ℓ q.1⁻¹ lift q.2.fst (q.1⁻¹ • q.2.snd) ↔ ψ q.1 = q.2 := by
  obtain ⟨C, hC, ρ, hρ, h⟩ := navierStokesGalerkin_fixedReynolds Ω E hX ℓ hν lift x₀
    hexact hE hNewton Xh Qh hu hp hdu hdp hα hβ hcoer hinf
  refine ⟨max 1 ν * C * max 1 ν⁻¹, by positivity, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨z, hz, herr, -, -, hJ⟩ := hn
  let y := stokesConformingPair Ω (hu n) (hp n) z
  let V := LinearMap.range (Submodule.inclusion (hu n))
  let W := LinearMap.range (Submodule.inclusion (hp n))
  have hnorm : ‖x₀.fst - y.fst‖ + ‖x₀.snd - y.snd‖ ≤
      C * (Metric.infDist x₀.fst (V : Set X) + Metric.infDist x₀.snd (W : Set Q)) := by
    have hh : ‖y - x₀‖ ≤
        C * (Metric.infDist x₀.fst (V : Set X) + Metric.infDist x₀.snd (W : Set Q)) := herr
    rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd] at hh
    exact (congrArg₂ (· + ·) (norm_sub_rev x₀.fst y.fst) (norm_sub_rev x₀.snd y.snd)).le.trans hh
  have hphysical := sum_approximation_error_unscale_pressure V W hν hC.le
    x₀.fst y.fst x₀.snd y.snd hnorm
  have hR : 0 < ν⁻¹ := inv_pos.mpr hν
  have hroot : IsDiscreteNavierStokes Ω E ℓ (ν⁻¹)⁻¹ lift z.fst ((ν⁻¹)⁻¹ • z.snd) := by
    simpa only [inv_inv] using hz
  have hderiv : (scaledNavierStokesMixedJacobian Ω E (Xh n) (Qh n)
      (ν⁻¹)⁻¹ (lift + z.fst)).IsInvertible := by
    simpa only [inv_inv] using hJ
  exact ⟨z, hz, hphysical, navierStokesGalerkin_exists_contDiff_branch Ω E (Xh n) (Qh n)
    lift ℓ hR z hroot hderiv⟩

end ElmanSilvesterWathen.Chapter08
end
