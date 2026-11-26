/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTileAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementPressureSplit

/-! # Coarse and fluctuation pressure split on brick Taylor–Hood tiles -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Module Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3

/-- Stokes energy coercivity bounds the full Sobolev norm by the gradient norm. -/
theorem stokesBrickTaylorHood_norm_le_gradient_of_coercivity {Ω : Opens V} {α : ℝ} (hα : 0 < α)
    (v : StokesVelocity Ω) (hv : α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v) :
    ‖v‖ ≤ (Real.sqrt α)⁻¹ * stokesVelocityGradientNorm v := by
  have hs := (le_div_iff₀ hα).2 ((mul_comm _ _).trans_le hv)
  have hn : 0 ≤ stokesVelocityGradientNorm v := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) hn)).mp
  rw [mul_pow, inv_pow, Real.sq_sqrt hα.le, inv_mul_eq_div,
    ← stokesVelocityForm_self_eq_gradientNorm_sq]
  exact hs

set_option maxHeartbeats 2800000 in
-- Only physical coarse flux moments and a gradient estimate enter as input.
/-- **Equations (3.126)–(3.129)** of [elman2014finite]. A uniformly
energy-bounded conforming lift of the actual mean-zero tile fluxes
gives a mesh-uniform enclosed Taylor–Hood inf–sup constant on a fixed
bounded domain. The fluctuation test and the coarse pressure pairing
are consequences of the physical assembly. -/
theorem stokesBrickTaylorHood_uniformInfSup_of_tileFluxLift
    (Ω : Opens V) [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hb : Bornology.IsBounded (Ω : Set V)) {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L) :
    ∃ β > 0, ∀ {I A : Type*} [Finite I] [Fintype A]
      {M : PoissonBrickMesh Ω I} (T : StokesBrickTaylorHoodTilePartition (A := A) M)
      (h : A → ℝ), (∀ a, 0 < h a) →
      (∀ a c k, h a ≤ (T.plate a).cellWidths c k ∧ (T.plate a).cellWidths c k ≤ ρ * h a) →
      (∀ c : A → ℝ, (∑ a, (T.plate a).volumeReal * c a) = 0 →
        ∃ w : stokesBrickTaylorHoodVelocity M,
          stokesVelocityGradientNorm w.val ≤ L * ‖T.coarseExpansion c‖ ∧
          ∀ a, (∫ x in (T.tile a : Set V), stokesDivergence Ω w.val x) =
            (T.plate a).volumeReal * c a) →
      ∀ p : stokesBrickTaylorHoodMeanZero M,
        β * ‖p‖ ≤
          ‖(stokesPressureForm Ω p.val).comp (stokesBrickTaylorHoodVelocity M).subtypeL‖ := by
  obtain ⟨r, hr, hdom⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr.le hdom
  obtain ⟨γ, hγ, hlocal⟩ := stokesBrickTaylorHood_uniformTileFluctuation hρ
  let C := (Real.sqrt α)⁻¹
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨β, hβ, hsplit⟩ := macroelementInfSup_of_pressureSplit Ω hγ hC (mul_nonneg hC hL)
  refine ⟨β, hβ, ?_⟩
  intro I A _ _ M T h hh hshape hlift
  let X := stokesBrickTaylorHoodVelocity M
  have hnorm (v : X) : ‖v‖ ≤ C * stokesVelocityGradientNorm v.val :=
    stokesBrickTaylorHood_norm_le_gradient_of_coercivity hα v.val (hcoer v.val
      (stokesBrickTaylorHoodVelocity_le_zeroBoundary M v.property))
  refine hsplit X (stokesBrickTaylorHoodMeanZero M) T.coarseSpace ?_ ?_
  · intro p
    obtain ⟨q, hq⟩ := p.property.1
    obtain ⟨v, hv, hp, _⟩ := hlocal T h hh hshape q
    rw [hq] at hv hp
    exact ⟨v, (hnorm v).trans (mul_le_mul_of_nonneg_left hv hC), hp⟩
  · intro p
    let q := T.coarseSpace.starProjection p.val
    let c := T.pressureMean p.val
    have hq : q = T.coarseExpansion c := T.starProjection_eq_coarseExpansion p.val
    obtain ⟨w, hw, hflux⟩ := hlift c (T.pressureMean_sum_volume_eq_zero p.val p.property.2)
    refine ⟨w, ?_, ?_⟩
    · change ‖w‖ ≤ (C * L) * ‖q‖
      rw [hq, mul_assoc]
      exact (hnorm w).trans (mul_le_mul_of_nonneg_left hw hC)
    · change stokesPressureForm Ω q w.val = ‖q‖ ^ 2
      rw [hq, T.pressureForm_coarseExpansion, T.coarseExpansion_norm_sq]
      exact Finset.sum_congr rfl fun a _ => by rw [hflux]; ring

end
end ElmanSilvesterWathen.Chapter03
