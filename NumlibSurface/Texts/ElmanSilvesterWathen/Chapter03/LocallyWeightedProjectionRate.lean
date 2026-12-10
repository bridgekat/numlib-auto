/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleMixedVertexPaths
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.LocallyWeightedProjectionStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.ProjectionStokesRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.WeakFittedPressureApproximation

/-!
# Elman, Silvester and Wathen, Chapter 3: First-order convergence on fitted rectangular grids

This module accompanies Chapter 3 of [elman2014finite]. A nonpinched fitted vertex supplies the
all-free averaging chain used by the pressure approximation, including at exterior vertices.
-/

open MeasureTheory Module SobolevMultiIndex TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08
open scoped Chapter08

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "X" => stokesZeroBoundaryVelocity Ω
local notation "Pair" => StokesDiscretePair Ω

/-- A nonpinched fitted vertex supplies the all-free averaging chain used
by the pressure approximation, including at exterior vertices. -/
theorem stokesRectanglePressureVertexConnectivity_of_noPinchedVertices
    {D : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh D I)
    (R : PoissonRectangleSideRefinement M) (hM : PoissonRectangleNoPinchedVertices M) :
    PoissonRectangleAveragingVertexConnectivity M R := by
  intro i a
  let z : M.Vertex := ⟨(M.cells i).vertex a, ⟨(i, a), rfl⟩⟩
  obtain ⟨cells, m, hm, hstart, hend, hnodes, hsteps⟩ :=
    poissonRectangle_vertex_sideChain_of_noPinch M R hM z i (poissonRectangleAveragingCell M z)
      ⟨a, rfl⟩ (poissonRectangleAveragingCell_hasVertex M z)
  exact ⟨cells, m, hm.trans (by decide), hstart, hend, fun k _ => hnodes k, hsteps⟩

set_option maxHeartbeats 3000000 in
-- The homogeneous Sobolev estimate is combined over both velocity components.
omit [IsFiniteMeasure (volume.restrict (Ω : Set V))] in
/-- For an enclosed velocity and its conforming zero-trace interpolant,
Poincaré gives the full H¹ error directly from the gradient estimate. -/
theorem exists_stokesRectangleQ1VelocityInterpolant_error_le_of_zeroTrace
    {r : ℝ} (hr : 0 ≤ r) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 r) :
    ∃ C > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (u : Fin 2 → SobolevEuclidean 2 2 2 Ω)
      (f : Fin 2 → V → ℝ),
      (∀ a, fn (u a) =ᵐ[volume.restrict (Ω : Set V)] f a) →
      (∀ a, ContinuousOn (f a) (closure (Ω : Set V))) →
      stokesVelocityOfH2 Ω u - stokesRectangleQ1VelocityInterpolant M f ∈ X →
      ∀ ρ : ℝ, 0 ≤ ρ → (∀ i, (M.cells i).aspect ≤ ρ) →
        ‖stokesVelocityOfH2 Ω u - stokesRectangleQ1VelocityInterpolant M f‖ ≤
          C * ρ * M.meshSize * Real.sqrt (∑ a : Fin 2, poissonHessianSq (u a)) := by
  obtain ⟨A, hA, hgrad⟩ := poissonQ1Interpolation_gradNorm_le
  let L := Real.sqrt (1 + (2 * r) ^ 2)
  let C := L * A + 1
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro I _ _ M u f hf hcont he ρ hρ ha
  let e := stokesVelocityOfH2 Ω u - stokesRectangleQ1VelocityInterpolant M f
  have hh : 0 ≤ M.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)
  have hcomp (a : Fin 2) : ‖e a‖ ≤ C * ρ * M.meshSize * Real.sqrt (poissonHessianSq (u a)) := by
    let z : SobolevEuclideanZero 2 1 2 Ω := ⟨e a, he a⟩
    have hz := SobolevEuclideanZero.norm_le_gradNorm (p := 2) (d := 1)
      ENNReal.ofNat_ne_top hr hΩ z
    rw [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow] at hz
    have hg := hgrad M.toPoissonRectanglePartition (u a) (f a) (hf a) (hcont a)
      (M.q1Interp (f a)) (M.fn_q1Interp_on_cell (f a)) ρ M.meshSize hρ hh ha M.size_le_meshSize
    calc
      _ ≤ L * gradNorm (e a) := hz
      _ ≤ L * (A * ρ * M.meshSize * Real.sqrt (poissonHessianSq (u a))) :=
        mul_le_mul_of_nonneg_left hg hL
      _ = (L * A) * ρ * M.meshSize * Real.sqrt (poissonHessianSq (u a)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) hρ) hh) (Real.sqrt_nonneg _)
  change ‖e‖ ≤ C * ρ * M.meshSize * _
  have hH (a : Fin 2) : 0 ≤ poissonHessianSq (u a) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun a _ => hH a),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa only [mul_pow, Real.sq_sqrt (hH a)] using
    pow_le_pow_left₀ (norm_nonneg _) (hcomp a) 2

set_option maxHeartbeats 5500000 in
-- The graded stability, velocity approximation and pressure approximation use distinct carriers.
/-- The first-order error estimate (3.136) of [elman2014finite]
for enclosed fitted rectangular projection stabilization with variable cell
sizes. The all-free pressure averaging patches are side connected. -/
theorem theorem_3_14_enclosed_locally_weighted
    {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n)) (R : ∀ n, PoissonRectangleSideRefinement (M n))
    (Xh : ℕ → Submodule ℝ U) [∀ n, FiniteDimensional ℝ (Xh n)] (hX : ∀ n, Xh n ≤ X)
    (hInterior : ∀ n, (M n).triangulation.InteriorEdgesSubset)
    (hcover : ∀ n, frontier (Ω : Set V) ⊆
      (M n).essentialSides (poissonRectangleDirichletSides (M n) (R n)))
    (hY : ∀ n, stokesRectangleQ1VelocityTestSpace (M n) (R n) (hInterior n) ≤ Xh n)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ)
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 r)
    (hdiv : ∀ p : Q, ∃ u : X, ‖u‖ ≤ L * ‖p‖ ∧ ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : P) u)
    (u : Fin 2 → SobolevEuclidean 2 2 2 Ω) (p : SobolevEuclidean 2 1 2 Ω)
    (hu : stokesVelocityOfH2 Ω u ∈ X) (hp : weakDeriv p 0 ∈ Q)
    (f : Fin 2 → V → ℝ)
    (hf : ∀ k, fn (u k) =ᵐ[volume.restrict (Ω : Set V)] f k)
    (hcont : ∀ k, ContinuousOn (f k) (closure (Ω : Set V)))
    (hI : ∀ n, stokesRectangleQ1VelocityInterpolant (M n) f ∈ Xh n)
    (hpatch : ∀ n, PoissonRectangleAveragingVertexConnectivity (M n) (R n))
    (ℓ : U →L[ℝ] ℝ)
    (hweak : ∀ (v : X) (q : Q),
      stokesMixedForms Ω (stokesVelocityOfH2 Ω u, weakDeriv p 0) (v, q) = ℓ v) :
    ∃ C > 0, ∀ n, ∃ y : Pair (Xh n) (stokesRectangleQ1MeanZero (M n)),
      (∀ z : Pair (Xh n) (stokesRectangleQ1MeanZero (M n)),
        stabilizedStokesMixedForm Ω (stokesRectanglePressureProjectionForm (M n))
          (y.fst, y.snd) (z.fst, z.snd) = ℓ z.fst) ∧
      stokesVelocityGradientNorm (stokesVelocityOfH2 Ω u - y.fst.val) +
        ‖weakDeriv p 0 - (y.snd : P)‖ ≤ C * (M n).meshSize *
          (Real.sqrt (∑ a : Fin 2, poissonHessianSq (u a)) + gradNorm p) := by
  obtain ⟨γ, hγ, hB⟩ := exists_stokesRectangleQ1Projection_bStable_locally_weighted
    M R hInterior hcover Xh hX hY hρ ha hL hr hΩ hdiv
  obtain ⟨Cv, hCv, hV⟩ := exists_stokesRectangleQ1VelocityInterpolant_error_le_of_zeroTrace hr hΩ
  obtain ⟨Cp, _, hP⟩ := exists_stokesRectangleQ1MeanZero_error_le_of_sideChains ρ
    (zero_le_one.trans hρ)
  exact theorem_3_14_enclosed_of_bStable M R Xh hX hγ hB u p hu hp f hI
    (mul_pos hCv (zero_lt_one.trans_le hρ))
    (fun n => hV (M n) u f hf hcont ((stokesZeroBoundaryVelocity Ω).sub_mem hu (hX n (hI n)))
      ρ (zero_le_one.trans hρ) (ha n))
    (fun n => hP (M n) (R n) (hInterior n) (hpatch n) (ha n) p hp) ℓ hweak

end
end ElmanSilvesterWathen.Chapter03
