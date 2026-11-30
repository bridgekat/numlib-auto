/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PoiseuilleOutletTest

/-!
# Elman, Silvester and Wathen, Chapter 3: Uniform full-pressure Taylor–Hood stability at the Poiseuille outlet

This module accompanies Chapter 3 of [elman2014finite]. The square Poiseuille mixed Taylor–Hood pair
has a uniform inf–sup constant on the full pressure space. The essential trace is on the inlet and
walls; the open right edge is natural.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "S" => squareStokesDomain
local notation "Γ" => poiseuilleOutletᶜ
local notation "T" => squareStokesTraceFamily
local notation "B" => squareStokesBoundaryData

local instance : IsFiniteMeasure (volume.restrict (S : Set V)) :=
  squareStokesBoundaryData.isFiniteMeasure_volume_restrict

private theorem poiseuilleSquare_convex : Convex ℝ (S : Set V) :=
  ((convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
    ((convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj 1).toLinearMap)

private theorem poiseuilleSquare_contains_ball : Metric.ball (0 : V) 1 ⊆ (S : Set V) := by
  intro x hx
  have hn := Metric.mem_ball.mp hx
  rw [dist_zero_right] at hn
  have h (i : Fin 2) : |x i| < 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans_lt hn
  exact ⟨abs_lt.mp (h 0), abs_lt.mp (h 1)⟩

private theorem poiseuilleSquare_regularOpen : interior (closure (S : Set V)) = (S : Set V) := by
  rw [poiseuilleSquare_convex.interior_closure_eq_interior_of_nonempty_interior,
    squareStokesDomain.isOpen.interior_eq]
  rw [squareStokesDomain.isOpen.interior_eq]
  exact ⟨0, poiseuilleSquare_contains_ball (Metric.mem_ball_self zero_lt_one)⟩

set_option maxHeartbeats 4000000 in
-- The square's projected flux row uses its physical trace and Sobolev norm.
/-- **Section 3.4.1** of [elman2014finite]. The square Poiseuille mixed
Taylor–Hood pair has a uniform inf–sup constant on the full pressure space.
The essential trace is on the inlet and walls; the open right edge is natural. -/
theorem poiseuilleOutletQ2Q1_uniform_infSup {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh S I) (_R : PoissonRectangleSideRefinement M)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (p : stokesRectangleQ1PressureSpace M),
      β * ‖p‖ ≤ ‖(stokesPressureForm S (p : StokesPressure S)).comp
        (stokesRectangleQ2MixedTestSpace M T Γ).subtypeL‖ := by
  obtain ⟨L, hL, hlift⟩ := @exists_uniform_stokesDivergenceLift_starShapedBall 0 S
    squareStokesBoundaryData.isFiniteMeasure_volume_restrict squareStokesBoundaryData.isBounded
    0 1 zero_lt_one poiseuilleSquare_contains_ball
    (fun _ hy => poiseuilleSquare_convex.starConvex (poiseuilleSquare_contains_ball hy))
  have hdiv (q : stokesMeanZeroPressure S) : ∃ v : stokesZeroBoundaryVelocity S,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm S (q : StokesPressure S) v := by
    obtain ⟨v, hv, hn⟩ := hlift q
    refine ⟨v, hn, ?_⟩
    change ‖q‖ ^ 2 ≤ ⟪(q : StokesPressure S), stokesDivergence S v⟫_ℝ
    rw [hv]
    exact (real_inner_self_eq_norm_sq (q : StokesPressure S)).ge
  obtain ⟨w, hw, hmesh⟩ := poiseuilleOutlet_exists_nodalTest
  obtain ⟨β, hβ, hInf⟩ := stokesRectQ2Q1MixedUniformInfSup_of_flux S T Γ
    poiseuilleSquare_regularOpen poiseuilleSquare_convex.isPreconnected hρ hL.le hw
    (norm_nonneg w) hdiv
  exact ⟨β, hβ, fun M R ha p =>
    hInf M R ha ⟨⟨w, (hmesh M).1⟩, le_rfl, le_rfl⟩ p⟩

set_option maxHeartbeats 3800000 in
-- The compact embedding and boundary trace have different restricted measures.
/-- Viscosity is uniformly coercive on the square's full homogeneous
essential trace kernel, hence on all fitted mixed velocity test spaces. -/
theorem poiseuilleOutlet_velocity_coercive :
    ∃ α > 0, ∀ v : (stokesBoundaryTrace S T Γ).ker,
      α * ‖v‖ ^ 2 ≤ stokesVelocityForm S v v := by
  have hμ : volume (S : Set V) ≠ ⊤ := squareStokesBoundaryData.isBounded.measure_lt_top.ne
  have hc := SobolevEuclidean.isCompactEmbedding_toLp_self_of_isSobolevExtensionDomain
    (p := (2 : NNReal)) (squareStokes_isSobolevExtensionDomainAll.isSobolevExtensionDomain 2) hμ
  rw [toLpₗ_self] at hc
  obtain ⟨C, hC, hP⟩ := proposition_1_6 T poiseuille_essential_pos.ne'
    poiseuilleSquare_convex.isPreconnected hc
  refine ⟨(C ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hC), fun v => ?_⟩
  have hz : stokesBoundaryTrace S T Γ (v : StokesVelocity S) = 0 := v.property
  have hnorm (a : Fin 2) : ‖(v : StokesVelocity S) a‖ ≤
      C * gradNorm ((v : StokesVelocity S) a) := by
    apply (hP _ ?_).2
    have ht := congrArg
      (fun w : StokesBoundaryValues (squareStokesBoundaryData.σ.restrict Γ) => w a) hz
    rwa [stokesBoundaryTrace_apply, PiLp.zero_apply] at ht
  have hsum : ‖v‖ ^ 2 ≤ C ^ 2 * stokesVelocityForm S v v := by
    rw [← Submodule.norm_coe, PiLp.norm_sq_eq_of_L2, stokesVelocityForm_apply, Finset.mul_sum]
    simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hnorm a) 2
  rwa [inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hC), mul_comm]

end
end ElmanSilvesterWathen.Chapter03
