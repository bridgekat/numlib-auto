/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.PressureGauge
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.StokesHomogeneousFirstOrder
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.EnclosedContinuousStokes
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.EnclosedQ1Velocity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementApproximation

/-!
# Elman, Silvester and Wathen, Chapter 8: Conforming spaces and norms for enclosed Navier–Stokes

This module accompanies Chapter 8 of [elman2014finite]. The physical enclosed rectangular
$Q_1$–$P_0$ pair is conforming in the full homogeneous velocity space and the mean-zero pressure
gauge. The velocity inclusion holds for every physical trace family on the enclosure.
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03

noncomputable section

/-- The physical enclosed rectangular $Q_1$–$P_0$ pair is conforming
in the full homogeneous velocity space and the mean-zero pressure gauge.
The velocity inclusion holds for every physical trace family on the enclosure. -/
theorem enclosedNavierStokes_concretePair_conforming
    {Ω : Opens (FlowSpace 2)} [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace 2)))]
    {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M) (hI : M.triangulation.InteriorEdgesSubset)
    (hcover : frontier (Ω : Set (FlowSpace 2)) ⊆
      M.essentialSides (poissonRectangleDirichletSides M R))
    {B : BoundaryData Ω} (T : B.TraceFamily) :
    stokesRectangleQ1VelocityTestSpace M R hI ≤ (stokesBoundaryTrace Ω T univ).ker ∧
    stokesRectanglePZeroMeanZero M ≤ stokesMeanZeroPressure Ω :=
  ⟨(stokesRectangleQ1VelocityTestSpace_le_zeroBoundary M R hI hcover).trans
      (stokesZeroBoundaryVelocity_le_ker_trace Ω T univ), inf_le_right⟩

variable {n : ℕ} (Ω : Opens (FlowSpace n))
variable [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))]

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "L" => ℝ ∙ stokesConstantPressure Ω

/-- A normalized pressure is the minimum-norm representative modulo constants. -/
theorem stokes_meanZero_pressure_quotient_norm {p : P} (hp : p ∈ Q) :
    ‖(Submodule.Quotient.mk p : P ⧸ L)‖ = ‖p‖ := by
  have ho : p ∈ Lᗮ := by
    rw [← stokesMeanZeroPressure_eq_orthogonal Ω]
    exact hp
  rw [← ((L).quotientEquivOrthogonal.norm_map (Submodule.Quotient.mk p)),
    (L).quotientEquivOrthogonal_mk p ho]
  rfl

set_option maxHeartbeats 2300000 in
-- The best approximation distances and error use two different velocity norms.
/-- The best-approximation estimate (8.55) in the Sobolev norm and the
normalized pressure norm implies the estimate in the gradient norm and
the pressure quotient norm. The quantitative constant uses one Poincaré
coercivity bound on the full homogeneous space. -/
theorem enclosedNavierStokes_gradient_quotient_error_le
    (X : Submodule ℝ U) (Vh : Submodule ℝ X) (Ph : Submodule ℝ Q)
    {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (ha : ∀ v : X, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (u uh : X) (p ph : Q)
    (hbest : ‖u - uh‖ + ‖p - ph‖ ≤
      C * (Metric.infDist u (Vh : Set X) + Metric.infDist p (Ph : Set Q))) :
    ∀ (v : Vh) (q : Ph),
      stokesVelocityGradientNorm ((u : U) - (uh : U)) +
        ‖(Submodule.Quotient.mk ((p : P) - (ph : P)) : P ⧸ L)‖ ≤
      (C * max 1 (Real.sqrt α)⁻¹) *
        (stokesVelocityGradientNorm ((u : U) - ((v : X) : U)) +
          ‖(Submodule.Quotient.mk ((p : P) - ((q : Q) : P)) : P ⧸ L)‖) := by
  intro v q
  let g := stokesVelocityGradientNorm (Ω := Ω)
  have hg (w : X) : ‖w‖ ≤ (Real.sqrt α)⁻¹ * g w := by
    have h := Real.sqrt_le_sqrt (ha w)
    rw [Real.sqrt_mul hα.le, Real.sqrt_sq (norm_nonneg _),
      stokesVelocityForm_apply] at h
    simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq] at h
    change Real.sqrt α * ‖w‖ ≤ g (w : U) at h
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀' (Real.sqrt_pos.2 hα)).2 h
  have hp₀ : (p : P) - (ph : P) ∈ Q := (Q).sub_mem p.property ph.property
  have hp₁ : (p : P) - ((q : Q) : P) ∈ Q := (Q).sub_mem p.property (q : Q).property
  have hdistU : Metric.infDist u (Vh : Set X) ≤ dist u (v : X) :=
    Metric.infDist_le_dist_of_mem v.property
  have hdistP : Metric.infDist p (Ph : Set Q) ≤ dist p (q : Q) :=
    Metric.infDist_le_dist_of_mem q.property
  rw [dist_eq_norm] at hdistU hdistP
  let K := max 1 (Real.sqrt α)⁻¹
  rw [stokes_meanZero_pressure_quotient_norm Ω hp₀, stokes_meanZero_pressure_quotient_norm Ω hp₁]
  change g ((u : U) - (uh : U)) + ‖p - ph‖ ≤ C * K * (g ((u : U) - ((v : X) : U)) + ‖p - q‖)
  calc
    _ ≤ ‖u - uh‖ + ‖p - ph‖ := add_le_add (stokesVelocityGradientNorm_le _) le_rfl
    _ ≤ _ := hbest
    _ ≤ C * (‖u - v‖ + ‖p - q‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hdistU hdistP) hC
    _ ≤ C * (K * g ((u : U) - ((v : X) : U)) + K * ‖p - q‖) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply add_le_add
      · exact (hg (u - v)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
      · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
    _ = _ := by ring

end
end ElmanSilvesterWathen.Chapter08
