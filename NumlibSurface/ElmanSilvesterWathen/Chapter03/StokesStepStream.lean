/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Convex.Contractible
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepWeakRegularity

/-!
# A smooth interior stream function for the prescribed step flow

The actual fitted step is star shaped. The classical interior representative
of the physical weak solution therefore has a global stream function and
satisfies the interior stream-function and vorticity equations.

## Deviations from the source

* **Remark 3.10** of [elman2014finite]. Classical clamping at the essential
  rays and the corner expansion are separate boundary regularity questions.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 MeasureTheory Set SobolevMultiIndex
open scoped ContDiff Gradient Laplacian InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "Ω" => stokesStepOpenDomain
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω

/-- The physical backward-facing step is star shaped about the downstream
point with coordinates $(1/2,1/2)$. -/
theorem stepDomain_starConvex :
    StarConvex ℝ (planeVector (1 / 2) (1 / 2)) stepDomain := by
  let L : Set V := {x | x 0 ∈ Ioo (-1 : ℝ) 5 ∧ x 1 ∈ Ioo (0 : ℝ) 1}
  let R : Set V := {x | x 0 ∈ Ioo (0 : ℝ) 5 ∧ x 1 ∈ Ioo (-1 : ℝ) 1}
  have hLR : stepDomain = L ∪ R := by
    ext x
    change (x 0 ∈ Ioo (-1 : ℝ) 5 ∧ x 1 ∈ Ioo (-1 : ℝ) 1) ∧
      ¬ (x 0 ≤ 0 ∧ x 1 ≤ 0) ↔
      (x 0 ∈ Ioo (-1 : ℝ) 5 ∧ x 1 ∈ Ioo (0 : ℝ) 1) ∨
      (x 0 ∈ Ioo (0 : ℝ) 5 ∧ x 1 ∈ Ioo (-1 : ℝ) 1)
    simp only [mem_Ioo, not_and_or, not_le]
    constructor
    · rintro ⟨⟨hx, hy⟩, h⟩
      rcases h with h | h
      · exact Or.inr ⟨⟨h, hx.2⟩, hy⟩
      · exact Or.inl ⟨hx, ⟨h, hy.2⟩⟩
    · intro h
      rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨⟨hx, ⟨by linarith [hy.1], hy.2⟩⟩, Or.inr hy.1⟩
      · exact ⟨⟨⟨by linarith [hx.1], hx.2⟩, hy⟩, Or.inl hx.1⟩
  have hL : Convex ℝ L :=
    ((convex_Ioo (-1) 5).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo 0 1).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hR : Convex ℝ R :=
    ((convex_Ioo 0 5).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo (-1) 1).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  rw [hLR]
  exact (hL.starConvex (by norm_num [L, planeVector, PiLp.add_apply, PiLp.smul_apply]))
    |>.union (hR.starConvex (by norm_num [R, planeVector, PiLp.add_apply, PiLp.smul_apply]))

/-- The physical backward-facing step is simply connected. -/
theorem stepDomain_isSimplyConnected : IsSimplyConnected stepDomain := by
  have hmem : planeVector (1 / 2) (1 / 2) ∈ stepDomain := by
    norm_num [stepDomain, planeVector, PiLp.add_apply, PiLp.smul_apply]
  let : ContractibleSpace stepDomain := stepDomain_starConvex.contractibleSpace ⟨_, hmem⟩
  exact SimplyConnectedSpace.ofContractible stepDomain

/-- On the actual open step, a smooth pointwise Stokes solution has a stream
function with the book's clockwise velocity convention. The associated
vorticity is harmonic. -/
theorem stokesStep_exists_stream_of_classicalComponents {v : Fin 2 → V → ℝ}
    {p : V → ℝ} (hv : ∀ i, ContDiffOn ℝ ∞ (v i) stepDomain)
    (hp : ContDiffOn ℝ ∞ p stepDomain)
    (h : ∀ x ∈ stepDomain,
      (∀ i, Δ (v i) x = fderiv ℝ p x (EuclideanSpace.single i 1)) ∧
        ∑ i, fderiv ℝ (v i) x (EuclideanSpace.single i 1) = 0) :
    ∃ ψ zeta : V → ℝ, ContDiffOn ℝ ∞ ψ stepDomain ∧
      vorticityAndStreamFunction stepDomain (fun x ↦ WithLp.toLp 2 (fun i ↦ v i x)) zeta ψ ∧
      ∀ x ∈ stepDomain, Δ zeta x = 0 ∧ Δ ψ x + zeta x = 0 := by
  let u (x : V) : V := WithLp.toLp 2 (fun i ↦ v i x)
  have hu : ContDiffOn ℝ ∞ u stepDomain := (contDiffOn_piLp 2).2 hv
  have hdiv : EqOn (EuclideanSpace.div u) 0 stepDomain := by
    intro x hx
    have hd := (hu.contDiffAt (isOpen_stepDomain.mem_nhds hx)).differentiableAt (by simp)
    rw [planarDivergence_eq hd]
    simpa only [Fin.sum_univ_two, planarPartial, Pi.zero_apply] using (h x hx).2
  have hs : StokesEquations stepDomain u p 0 := by
    intro x hx
    refine ⟨?_, hdiv hx⟩
    ext i
    change -(Δ u x) i + (∇ p x) i = 0
    have hu₂ : ContDiffAt ℝ 2 u x := (hu.of_le (by simp)).contDiffAt
      (isOpen_stepDomain.mem_nhds hx)
    have h₂ : (Δ u x) i = Δ (v i) x :=
      (hu₂.laplacian_CLM_comp_left (l := EuclideanSpace.proj i)).symm
    have h₁ : (∇ p x) i = fderiv ℝ p x (EuclideanSpace.single i 1) := by
      calc
        _ = ⟪∇ p x, EuclideanSpace.single i 1⟫_ℝ := by
          simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
        _ = _ := inner_gradient_left
    rw [h₂, h₁, (h x hx).1 i, neg_add_cancel]
  obtain ⟨ψ, hψ, heq⟩ :=
    exists_planarStreamFunction isOpen_stepDomain stepDomain_isSimplyConnected
      (hu.of_le (by simp)) hdiv
  have hψSmooth : ContDiffOn ℝ ∞ ψ stepDomain := by
    apply (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_stepDomain).2
    refine ⟨hψ.differentiableOn (by simp), contDiffOn_clm_apply.2 fun e ↦ ?_⟩
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have H : ContDiffOn ℝ ∞ (fun x ↦ b.repr e 0 * (-v 1 x) + b.repr e 1 * v 0 x)
        stepDomain :=
      (contDiffOn_const.mul (hv 1).neg).add (contDiffOn_const.mul (hv 0))
    refine H.congr fun x hx ↦ ?_
    calc
      fderiv ℝ ψ x e = fderiv ℝ ψ x (∑ i, b.repr e i • b i) :=
        congrArg (fderiv ℝ ψ x) (b.sum_repr e).symm
      _ = b.repr e 0 * planarPartial 0 ψ x + b.repr e 1 * planarPartial 1 ψ x := by
        simp only [Fin.sum_univ_two, map_add, map_smul, smul_eq_mul, b,
          EuclideanSpace.basisFun_toBasis_apply, planarPartial]
      _ = _ := by
        obtain ⟨hy, hx', _⟩ := heq x hx
        change v 0 x = planarPartial 1 ψ x at hy
        change v 1 x = -planarPartial 0 ψ x at hx'
        rw [← hy, hx', neg_neg]
  exact ⟨ψ, _, hψSmooth, heq,
    stokesStreamVorticity isOpen_stepDomain (hu.of_le (by simp)) (hp.of_le (by simp)) hψ hs heq⟩

set_option maxHeartbeats 900000 in
-- The actual mixed trace kernel and the pressure class require Sobolev coercions.
/-- The actual parabolic-inlet weak flow admits a smooth interior stream
function. Its clockwise derivatives recover the smooth velocity representatives
of the same weak solution, and its vorticity is harmonic. -/
theorem example_3_1_2_exists_weakSolution_with_smoothStream (a : ℝ) :
    ∃ (u : U) (p : P),
      (∀ i : Fin 2,
        (stokesBoundaryTrace Ω stokesStepTraceFamily
          (StokesReferenceData.essentialBoundary (example_3_1_2 a)) u i : V → ℝ)
            =ᵐ[stokesStepBoundaryData.σ.restrict
              (StokesReferenceData.essentialBoundary (example_3_1_2 a))]
          fun x ↦ (example_3_1_2 a).wallVelocity x i) ∧
      stokesDivergence Ω u = 0 ∧
      (∀ v : (stokesBoundaryTrace Ω stokesStepTraceFamily
        (StokesReferenceData.essentialBoundary (example_3_1_2 a))).ker,
          stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0) ∧
      ∃ (v : Fin 2 → V → ℝ) (ψ zeta : V → ℝ),
        (∀ i, ContDiffOn ℝ ∞ (v i) Ω ∧ fn (u i) =ᵐ[volume.restrict stepDomain] v i) ∧
        ContDiffOn ℝ ∞ ψ stepDomain ∧
        vorticityAndStreamFunction stepDomain (fun x ↦ WithLp.toLp 2 (fun i ↦ v i x)) zeta ψ ∧
        ∀ x ∈ stepDomain, Δ zeta x = 0 ∧ Δ ψ x + zeta x = 0 := by
  obtain ⟨u, p, htrace, hdiv, hmom, v, p₀, hv, hp₀, _, heq⟩ :=
    example_3_1_2_exists_weakSolution_with_classicalInterior a
  obtain ⟨ψ, zeta, hψ, hstream, hΔ⟩ :=
    stokesStep_exists_stream_of_classicalComponents (fun i ↦ (hv i).1) hp₀ heq
  exact ⟨u, p, htrace, hdiv, hmom, v, ψ, zeta, hv, hψ, hstream, hΔ⟩

end

end ElmanSilvesterWathen.Chapter03
