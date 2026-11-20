/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealPairBestApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StokesHomogeneousFirstOrder
import Numlib.Analysis.Sobolev.Zero

/-! # Density of the enclosed velocity and coarse pressure trial spaces -/

open EuclideanSpace Filter MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace ElmanSilvesterWathen.Chapter08

noncomputable section

open Chapter03

/-- Approximation on a dense set implies approximation everywhere,
since the distance to each trial space is 1-Lipschitz. -/
theorem tendsto_infDist_zero_of_dense {X : Type*} [PseudoMetricSpace X]
    {D : Set X} (hD : Dense D) (S : ℕ → Set X)
    (hd : ∀ x ∈ D, Tendsto (fun n => Metric.infDist x (S n)) atTop (𝓝 0)) (x : X) :
    Tendsto (fun n => Metric.infDist x (S n)) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨y, hy, hyD⟩ := Metric.dense_iff.mp hD x (ε / 2) (half_pos hε)
  have hxy : dist x y < ε / 2 := by rw [dist_comm]; exact Metric.mem_ball.mp hy
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hd y hyD) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hyS := hN n hn
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hyS ⊢
  have h := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := S n)
  linarith only [h, hyS, hxy]

local notation "V" => FlowSpace 2

/-- On a bounded domain every mean-zero pressure can be approximated by
pressures with an (H^1) representative and the same mean-zero gauge. -/
theorem dense_stokesMeanZeroPressure_H1
    {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hΩ : Bornology.IsBounded (Ω : Set V)) :
    Dense {p : stokesMeanZeroPressure Ω | ∃ w : SobolevEuclidean 2 1 2 Ω,
      weakDeriv w 0 = (p : StokesPressure Ω)} := by
  let Q := stokesMeanZeroPressure Ω
  let P := StokesPressure Ω
  let c := stokesConstantPressure Ω
  let F := fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume
  have hSmooth : ContDiff ℝ 1 (fun _ : V => (1 : ℝ)) := contDiff_const
  have hSob : MemSobolev (fun _ : V => (1 : ℝ)) 1 2 Ω volume :=
    hSmooth.memSobolev_of_isBounded hΩ 2
  obtain ⟨oneH, hone⟩ := (hSob.memSobolevMultiIndex
    (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  have hOne : F oneH = c := Lp.ext (hone.trans (memLp_const (1 : ℝ)).coeFn_toLp.symm)
  refine Metric.dense_iff.mpr fun p ε hε => ?_
  have hd := Metric.denseRange_iff.mp (SobolevEuclideanZero.denseRange_fnL (N := 2) (Ω := Ω))
  obtain ⟨w, hw⟩ := hd (p : P) ε hε
  let w₀ := (w : SobolevEuclidean 2 1 2 Ω)
  let q₀ : P := F w₀
  let m := ⟪c, q₀⟫_ℝ / ⟪c, c⟫_ℝ
  let q := stokesPressureMeanZeroProjection Ω q₀
  let z : Q := ⟨q, stokesPressureMeanZeroProjection_mem Ω q₀⟩
  have hmean : ⟪c, (p : P)⟫_ℝ = 0 := p.property
  have hproj : q - (p : P) = stokesPressureMeanZeroProjection Ω (q₀ - (p : P)) := by
    change q₀ - m • c - (p : P) =
      q₀ - (p : P) - ((⟪c, q₀ - (p : P)⟫_ℝ / ⟪c, c⟫_ℝ) • c)
    rw [inner_sub_right, hmean, sub_zero]
    dsimp only [m]
    abel
  have hle : dist z p ≤ dist (p : P) q₀ := by
    rw [dist_comm (p : P), dist_eq_norm, dist_eq_norm]
    change ‖q - (p : P)‖ ≤ ‖q₀ - (p : P)‖
    rw [hproj]
    have h := (stokesPressureMeanZeroProjection_isLeast Ω (q₀ - (p : P))).2
      (Set.mem_range_self (f := fun t : ℝ => ‖q₀ - (p : P) - t • c‖) 0)
    simpa only [zero_smul, sub_zero] using h
  refine ⟨z, Metric.mem_ball.mpr (hle.trans_lt hw), ?_⟩
  refine ⟨w₀ - m • oneH, ?_⟩
  change F (w₀ - m • oneH) = q
  rw [map_sub, map_smul, hOne]
  rfl

open Chapter01

section MeshDensity

variable {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]
  {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
  (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n)) (R : ∀ n, PoissonRectangleSideRefinement (M n))

/-- The mean-zero macroelement constants approximate all mean-zero
pressures if the maximum fine edge tends to zero. -/
theorem tendsto_stokesRectangleCoarseMeanZero_infDist
    (hΩ : Bornology.IsBounded (Ω : Set V))
    {J : ℕ → Type*} [∀ n, Fintype (J n)]
    (A : ∀ n, StokesRectangleMacroelementPartition (J := J n) (M n) (R n))
    (G : ∀ n, StokesRectangleMacroelementGeometry (A n))
    (hcard : ∀ n j, (stokesRectangleMacroelementCells (A n) j).card ≤ 4)
    (hmesh : Tendsto (fun n => (M n).meshSize) atTop (𝓝 0))
    (q : stokesMeanZeroPressure Ω) :
    Tendsto (fun n => Metric.infDist q (Set.range (Submodule.inclusion
      (show stokesRectangleCoarseMeanZero (A n) ≤ stokesMeanZeroPressure Ω from inf_le_right))))
      atTop (𝓝 0) := by
  refine tendsto_infDist_zero_of_dense (dense_stokesMeanZeroPressure_H1 hΩ) _ ?_ q
  intro p hp
  obtain ⟨w, hw⟩ := hp
  obtain ⟨C, _, hC⟩ := exists_stokesRectangleMacroelementProjection_fine_error_le
  refine squeeze_zero (g := fun n => C * (M n).meshSize * gradNorm w)
    (fun _ => Metric.infDist_nonneg) (fun n => ?_) ?_
  · refine (stokesRectangleCoarseMeanZero_infDist_le (A n) p).trans ?_
    rw [← hw]
    exact hC (A n) (G n) (hcard n) w
  · simpa only [mul_zero, zero_mul] using (hmesh.const_mul C).mul_const (gradNorm w)

omit [IsFiniteMeasure (volume.restrict (Ω : Set V))] in
/-- The conforming, homogeneous rectangular velocity spaces approximate
every enclosed velocity as the maximum edge tends to zero. -/
theorem tendsto_stokesRectangleZeroBoundaryVelocity_infDist
    (hΩ : Bornology.IsBounded (Ω : Set V))
    (Xh : ℕ → Submodule ℝ (StokesVelocity Ω))
    (hX : ∀ n, Xh n ≤ stokesZeroBoundaryVelocity Ω)
    {B : BoundaryData Ω} (tr : B.TraceFamily)
    (hmem : ∀ n (v : StokesVelocity Ω),
      (∀ a, v a ∈ (M n).q1TestSpace tr (poissonRectangleDirichletSides (M n) (R n))) → v ∈ Xh n)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ)
    (hh : ∀ n, (M n).meshSize ≤ 1)
    (hmesh : Tendsto (fun n => (M n).meshSize) atTop (𝓝 0))
    (v : stokesZeroBoundaryVelocity Ω) :
    Tendsto (fun n => Metric.infDist v (Set.range (Submodule.inclusion (hX n)))) atTop (𝓝 0) := by
  refine tendsto_infDist_zero_of_dense (dense_stokesSmoothZeroBoundaryVelocities Ω) _ ?_ v
  intro u hu
  obtain ⟨g, hg, hrep, hz⟩ := stokesSmoothZeroBoundaryVelocities_hasRepresentative Ω u hu
  obtain ⟨φ, hφ⟩ := hu
  have hH2 (a : Fin 2) : ∃ w : SobolevEuclidean 2 2 2 Ω,
      fn w =ᵐ[volume.restrict (Ω : Set V)] (φ a : V → ℝ) := by
    have hs : ContDiff ℝ 2 (φ a : V → ℝ) := (φ a).contDiff.of_le (by simp)
    have hSob : MemSobolev (φ a : V → ℝ) 2 2 Ω volume := hs.memSobolev_of_isBounded hΩ 2
    exact (hSob.memSobolevMultiIndex
      (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  choose w hw using hH2
  have he : stokesVelocityOfH2 Ω w = (u : StokesVelocity Ω) := by
    apply PiLp.ext
    intro a
    apply SobolevMultiIndex.ext_of_fn_ae_eq
    rw [stokesVelocityOfH2_fn]
    exact (hw a).trans (hφ a).symm
  have hW : stokesVelocityOfH2 Ω w ∈ stokesZeroBoundaryVelocity Ω := he ▸ u.property
  have huW : (⟨stokesVelocityOfH2 Ω w, hW⟩ : stokesZeroBoundaryVelocity Ω) = u :=
    Subtype.ext he
  have hwg (a : Fin 2) : fn (w a) =ᵐ[volume.restrict (Ω : Set V)] g a :=
    (hw a).trans ((hφ a).symm.trans (hrep a))
  have hSides (n : ℕ) : (M n).essentialSides (poissonRectangleDirichletSides (M n) (R n)) ⊆
      frontier (Ω : Set V) := by
    apply poissonRectangleEssentialSides_subset_frontier
    intro e he'
    simpa only [poissonRectangleDirichletSides, Finset.mem_filter, Finset.mem_univ, true_and] using he'
  have hI (n : ℕ) : stokesRectangleQ1VelocityInterpolant (M n) g ∈ Xh n :=
    hmem n _ fun a => stokesRectangleQ1VelocityInterpolant_component_mem_of_zero (M n) tr _ g
      (fun b => (hz b).mono (hSides n)) a
  obtain ⟨C, _, hC⟩ := exists_stokesRectangleVelocity_inclusion_infDist_le
  let H := Real.sqrt (∑ a : Fin 2, poissonHessianSq (w a))
  refine squeeze_zero (g := fun n => C * ρ * (M n).meshSize * H)
    (fun _ => Metric.infDist_nonneg) (fun n => ?_) ?_
  · rw [← huW]
    exact hC (M n) (hX n) w hW g (hI n) hwg
      (fun a => (hg a).continuous.continuousOn) hρ (hh n) (ha n)
  · simpa only [mul_zero, zero_mul] using (hmesh.const_mul (C * ρ)).mul_const H

end MeshDensity

end
end ElmanSilvesterWathen.Chapter08
