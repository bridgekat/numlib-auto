/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Polygon.RegularOpenTriangulation
import NumlibSurface.ElmanSilvesterWathen.Chapter03.LocallyWeightedPressureTest
import NumlibSurface.ElmanSilvesterWathen.Chapter03.ProjectionStokesStability

/-!
# Elman, Silvester and Wathen, Chapter 3: Enclosed fitted projection stability with variable cell sizes

The continuous pressure test and the centered polynomial inverse estimate use the same locally
weighted gradient. Their combination gives the generalized inf-sup bound for (3.135) of
[elman2014finite] on fitted shape-regular meshes with arbitrary cell sizes.
-/

open ContinuousLinearMap EuclideanSpace MeasureTheory SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

/-- The cellwise weighted inverse estimate for the conforming physical
Q₁ pressure representative in (3.138). -/
theorem exists_stokesRectangleQ1Projection_inverse_locally_weighted :
    ∃ D > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (p : M.q1Space) {ρ : ℝ},
      1 ≤ ρ → (∀ i, (M.cells i).aspect ≤ ρ) →
      stokesRectangleWeightedPressureGradient M p ≤ D * ρ *
        ‖weakDeriv (p : H[Ω]) 0 - stokesRectanglePZeroProjection M (weakDeriv (p : H[Ω]) 0)‖ := by
  obtain ⟨D, hD, h⟩ := exists_stokesRectangleProjection_inverse_weighted 2
  refine ⟨D, hD, ?_⟩
  intro Ω I _ M p ρ hρ ha
  have hb := h M p hρ ha (poissonRectangleQ1_restrict_polynomial M p)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨mul_nonneg (mul_nonneg hD.le (zero_le_one.trans hρ)) (norm_nonneg _), ?_⟩
  simpa only [poissonRectangleRestrictH1, mul_pow] using hb

variable {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "X" => stokesZeroBoundaryVelocity Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Pair" => StokesDiscretePair Ω

set_option synthInstance.maxHeartbeats 200000 in
-- The family of discrete pressure and velocity spaces has level-dependent norms.
set_option maxHeartbeats 12000000 in
-- The locally weighted pressure gradient is computed on the Sobolev representative.
/-- **Remark 3.28** of [elman2014finite]. On an enclosed family of fitted
rectangular $Q_1$–$Q_1$ pairs, the locally weighted weak test and the
cell-average projection yield a mesh-uniform generalized inf–sup bound.
The meshes have a common aspect bound and matching whole sides. -/
theorem remark_3_28
    {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n))
    (R : ∀ n, PoissonRectangleSideRefinement (M n))
    (hI : ∀ n, (M n).triangulation.InteriorEdgesSubset)
    (hcover : ∀ n, frontier (Ω : Set V) ⊆
      (M n).essentialSides (poissonRectangleDirichletSides (M n) (R n)))
    (Xh : ℕ → Submodule ℝ U)
    (hY : ∀ n, stokesRectangleQ1VelocityTestSpace (M n) (R n) (hI n) ≤ Xh n)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ)
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 r)
    (hdiv : ∀ p : Q, ∃ u : X, ‖u‖ ≤ L * ‖p‖ ∧ ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : P) u) :
    definition_3_27
      (fun n => (stokesPressureForm Ω).bilinearComp
        (stokesRectangleQ1MeanZero (M n)).subtypeL (Xh n).subtypeL)
      (fun n => (stokesRectanglePressureProjectionForm (M n)).bilinearComp
        (stokesRectangleQ1MeanZero (M n)).subtypeL (stokesRectangleQ1MeanZero (M n)).subtypeL) := by
  let Qh (n : ℕ) := stokesRectangleQ1MeanZero (M n)
  let B (n : ℕ) := (stokesPressureForm Ω).bilinearComp (Qh n).subtypeL (Xh n).subtypeL
  let C (n : ℕ) := (stokesRectanglePressureProjectionForm (M n)).bilinearComp
    (Qh n).subtypeL (Qh n).subtypeL
  let err (n : ℕ) (p : Qh n) := ‖(p : P) - stokesRectanglePZeroProjection (M n) p‖
  obtain ⟨c₁, hc₁, c₂, hc₂, htest⟩ :=
    exists_lemma_3_15_dual_norm_locally_weighted ρ L r (zero_le_one.trans hρ) hL hr
  obtain ⟨D, hD, hinv⟩ := exists_stokesRectangleQ1Projection_inverse_locally_weighted
  have hweak (n : ℕ) (p : Qh n) : c₁ * ‖p‖ - (c₂ * (D * ρ)) * err n p ≤ ‖B n p‖ := by
    obtain ⟨w, hw, he⟩ := p.property.1
    let q : (M n).q1Space := ⟨w, hw⟩
    have heq : weakDeriv w 0 = (p : P) := he
    have hq : weakDeriv w 0 ∈ Q := heq.symm ▸ p.property.2
    have ht := htest (M n) (R n) (hI n) (Xh n) (hY n) (hcover n) (ha n) hΩ hdiv w hq
    have hi := hinv (M n) q hρ (ha n)
    change stokesRectangleWeightedPressureGradient (M n) w ≤
      D * ρ * ‖weakDeriv w 0 - stokesRectanglePZeroProjection (M n) (weakDeriv w 0)‖ at hi
    rw [heq] at ht hi
    change c₁ * ‖p‖ - c₂ * stokesRectangleWeightedPressureGradient (M n) w ≤ ‖B n p‖ at ht
    have ht' := (sub_le_sub_left (mul_le_mul_of_nonneg_left hi hc₂.le) (c₁ * ‖p‖)).trans ht
    simpa only [mul_assoc] using ht'
  have henergy (n : ℕ) (p : Qh n) : C n p p = err n p ^ 2 :=
    stokesRectanglePressureProjectionForm_self (M n) p
  have hdefect (n : ℕ) (p : Qh n) : err n p ≤ Real.sqrt (C n p p) := by
    rw [henergy, Real.sqrt_sq (norm_nonneg _)]
  exact stokesUniformStabilization_of_projection_bound B C err hc₁
    (mul_nonneg hc₂.le (mul_nonneg hD.le (zero_le_one.trans hρ))) hweak hdefect

set_option synthInstance.maxHeartbeats 200000 in
-- The mixed continuous bilinear maps use both gauged subspaces.
set_option maxHeartbeats 12000000 in
-- The physical Q₁ pressure representative is distinct from its L² value.
/-- Uniform mixed stability for the homogeneous fitted Q₁–Q₁ projection
method of Theorem 3.14, with a uniform aspect cap and whole-side matching.
The velocity space contains the homogeneous conforming fitted Q₁ tests. -/
theorem exists_stokesRectangleQ1Projection_bStable_locally_weighted
    {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n))
    (R : ∀ n, PoissonRectangleSideRefinement (M n))
    (hI : ∀ n, (M n).triangulation.InteriorEdgesSubset)
    (hcover : ∀ n, frontier (Ω : Set V) ⊆
      (M n).essentialSides (poissonRectangleDirichletSides (M n) (R n)))
    (Xh : ℕ → Submodule ℝ U) (hX : ∀ n, Xh n ≤ X)
    (hY : ∀ n, stokesRectangleQ1VelocityTestSpace (M n) (R n) (hI n) ≤ Xh n)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ)
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 r)
    (hdiv : ∀ p : Q, ∃ u : X, ‖u‖ ≤ L * ‖p‖ ∧ ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : P) u) :
    ∃ γ > 0, ∀ n (z : Pair (Xh n) (stokesRectangleQ1MeanZero (M n))),
      γ * ‖z‖ ≤ ‖(stokesDiscreteMixedForm Ω (Xh n) (stokesRectangleQ1MeanZero (M n)) -
        stokesRectanglePressureProjectionPenalty (M n) (Xh n)
          (stokesRectangleQ1MeanZero (M n))) z‖ := by
  let Qh (n : ℕ) := stokesRectangleQ1MeanZero (M n)
  let A (n : ℕ) := (stokesVelocityForm Ω).bilinearComp (Xh n).subtypeL (Xh n).subtypeL
  let B (n : ℕ) := (stokesPressureForm Ω).bilinearComp (Qh n).subtypeL (Xh n).subtypeL
  let C (n : ℕ) := (stokesRectanglePressureProjectionForm (M n)).bilinearComp
    (Qh n).subtypeL (Qh n).subtypeL
  obtain ⟨δ, hδ, hcontrol⟩ :=
    remark_3_28 M R hI hcover Xh hY hρ ha hL hr hΩ hdiv
  have henergy (n : ℕ) (p : Qh n) :
      C n p p = ‖(p : P) - stokesRectanglePZeroProjection (M n) p‖ ^ 2 :=
    stokesRectanglePressureProjectionForm_self (M n) p
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr hΩ
  obtain ⟨γ, hγ, hstab⟩ := NonlinearGalerkin.exists_mixed_bStable_of_pressure_control
    hα hδ (norm_nonneg (stokesVelocityForm Ω))
  refine ⟨γ, hγ, fun n z => ?_⟩
  have hA : ‖A n‖ ≤ ‖stokesVelocityForm Ω‖ := by
    apply opNorm_le_bound _ (norm_nonneg _)
    intro u
    apply opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro v
    exact (stokesVelocityForm Ω).le_opNorm₂ (u : U) (v : U)
  have hC (p : Qh n) : 0 ≤ C n p p := by rw [henergy]; exact sq_nonneg _
  have hγz := hstab (A n) (B n) (C n) hA
    (fun u => hcoer (u : U) (hX n u.property)) hC (hcontrol n) z
  let t := (WithLp.prodContinuousLinearEquiv 1 ℝ (Xh n) (Qh n)).toContinuousLinearMap
  have hform : (NonlinearGalerkin.stabilizedMixedForm (A n) (B n) (C n)).bilinearComp t t z =
      (stokesDiscreteMixedForm Ω (Xh n) (Qh n) -
        stokesRectanglePressureProjectionPenalty (M n) (Xh n) (Qh n)) z := by
    apply ContinuousLinearMap.ext
    intro w
    change NonlinearGalerkin.stabilizedMixedForm (A n) (B n) (C n) (z.fst, z.snd) (w.fst, w.snd) =
      stokesDiscreteMixedForm Ω (Xh n) (Qh n) z w -
        stokesRectanglePressureProjectionPenalty (M n) (Xh n) (Qh n) z w
    rw [NonlinearGalerkin.stabilizedMixedForm_apply, stokesDiscreteMixedForm_apply,
      stokesMixedForms_apply]
    change A n z.fst w.fst - B n z.snd w.fst - B n w.snd z.fst - C n z.snd w.snd =
      A n z.fst w.fst - B n w.snd z.fst - B n z.snd w.fst - C n z.snd w.snd
    ring
  change γ * ‖z‖ ≤ ‖(NonlinearGalerkin.stabilizedMixedForm (A n) (B n) (C n)).bilinearComp t t z‖
    at hγz
  exact hform ▸ hγz

/-- On a regular-open fitted domain the physical Q₁ velocity space
itself satisfies the graded projection stability estimate. -/
theorem exists_stokesRectangleQ1Projection_bStable_of_regularOpen
    {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n))
    (R : ∀ n, PoissonRectangleSideRefinement (M n))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ)
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 r)
    (hdiv : ∀ p : Q, ∃ u : X, ‖u‖ ≤ L * ‖p‖ ∧ ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : P) u) :
    let Xh (n : ℕ) := stokesRectangleQ1VelocityTestSpace (M n) (R n)
      ((M n).triangulation.interiorEdgesSubset_of_regularOpen hreg)
    ∃ γ > 0, ∀ n (z : Pair (Xh n) (stokesRectangleQ1MeanZero (M n))),
      γ * ‖z‖ ≤ ‖(stokesDiscreteMixedForm Ω (Xh n) (stokesRectangleQ1MeanZero (M n)) -
        stokesRectanglePressureProjectionPenalty (M n) (Xh n)
          (stokesRectangleQ1MeanZero (M n))) z‖ := by
  intro Xh
  let hI (n : ℕ) := (M n).triangulation.interiorEdgesSubset_of_regularOpen hreg
  have hcover (n : ℕ) : frontier (Ω : Set V) ⊆
      (M n).essentialSides (poissonRectangleDirichletSides (M n) (R n)) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      (M n).triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    rfl
  exact exists_stokesRectangleQ1Projection_bStable_locally_weighted M R hI hcover Xh
    (fun n => stokesRectangleQ1VelocityTestSpace_le_zeroBoundary (M n) (R n) (hI n) (hcover n))
    (fun _ => le_rfl) hρ ha hL hr hΩ hdiv

end
end ElmanSilvesterWathen.Chapter03
