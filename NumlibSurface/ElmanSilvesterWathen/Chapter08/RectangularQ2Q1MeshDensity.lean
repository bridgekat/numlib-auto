/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.RectangularQ2Q1Approximation
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealMeshDensity

/-!
# Density of the enclosed rectangular Q₂–Q₁ pair

As the longest edge tends to zero, smooth compactly supported test
velocities and smooth pressures give approximation in both carriers.
The orthogonal pressure projection preserves the physical mean-zero gauge.
-/

open EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" j "," D "]" => SobolevEuclidean 2 j 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "basis" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)
local notation "H3to1" => navierStokesVelocityToH1 _ (by decide : 1 ≤ 3)

variable {Ω : Opens V}
  {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
  (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n))

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "X" => stokesZeroBoundaryVelocity Ω

set_option maxHeartbeats 5000000 in
-- Elaborate both the homogeneous carrier coercivity and the componentwise H³ inclusions.
/-- The assembled homogeneous rectangular Q₂ velocity spaces approximate
every enclosed Sobolev velocity as the longest edge tends to zero. -/
theorem tendsto_stokesRectangleQ2ZeroBoundary_infDist
    (R : ∀ n, PoissonRectangleSideRefinement (M n))
    (hΩ : Bornology.IsBounded (Ω : Set V))
    (hcover : ∀ n, frontier (Ω : Set V) ⊆
      (M n).essentialSides (poissonRectangleDirichletSides (M n) (R n)))
    {α ρ : ℝ} (hα : 0 < α) (hρ : 0 ≤ ρ)
    (hcoer : ∀ v : X, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ)
    (hmesh : Tendsto (fun n => (M n).meshSize) atTop (𝓝 0)) (u : X) :
    Tendsto (fun n => Metric.infDist u (range (Submodule.inclusion
      (stokesRectangleQ2ZeroBoundarySpace_le (M n))))) atTop (𝓝 0) := by
  refine tendsto_infDist_zero_of_dense (dense_stokesSmoothZeroBoundaryVelocities Ω) _ ?_ u
  intro v hv
  obtain ⟨f, hf, hrep, hz⟩ := stokesSmoothZeroBoundaryVelocities_hasRepresentative Ω v hv
  obtain ⟨φ, hφ⟩ := hv
  have hH (a : Fin 2) : ∃ w : H[3,Ω], fn w =ᵐ[μ[Ω]] (φ a : V → ℝ) := by
    have hφs : ContDiff ℝ 3 (φ a : V → ℝ) := (φ a).contDiff.of_le (by simp)
    have hsob : MemSobolev (φ a : V → ℝ) 3 2 Ω volume := hφs.memSobolev_of_isBounded hΩ 2
    exact (hsob.memSobolevMultiIndex (b := basis)).exists_sobolevMultiIndex
  choose w hw using hH
  have hvw : H3to1 (WithLp.toLp 2 w) = (v : U) := by
    apply PiLp.ext
    intro a
    apply SobolevMultiIndex.ext_of_fn_ae_eq
    exact (hw a).trans (hφ a).symm
  have hmem : H3to1 (WithLp.toLp 2 w) ∈ X := hvw ▸ v.property
  have hve : (⟨H3to1 (WithLp.toLp 2 w), hmem⟩ : X) = v := Subtype.ext hvw
  have hfw (a : Fin 2) : fn (w a) =ᵐ[μ[Ω]] f a :=
    (hw a).trans ((hφ a).symm.trans (hrep a))
  obtain ⟨A, _, hA⟩ := exists_stokesRectangleQ2Velocity_secondOrder_infDist_le
  let C := A * ρ / Real.sqrt α
  let D := Real.sqrt (∑ a, poissonTopDerivativeSq (w a))
  refine squeeze_zero (g := fun n => C * (M n).meshSize ^ 2 * D)
    (fun _ => Metric.infDist_nonneg) (fun n => ?_) ?_
  · rw [← hve]
    exact hA (M n) (R n) (hcover n) hα hcoer w hmem f hfw
      (fun a => (hf a).continuous.continuousOn) hz ρ hρ (ha n)
  · simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] using
      ((hmesh.pow 2).const_mul C).mul_const D

section Pressure

variable [IsFiniteMeasure μ[Ω]]

local notation "Q" => stokesMeanZeroPressure Ω
local notation "Qh(" n ")" => stokesRectangleQ1MeanZero (M n)
local notation "pIncl(" n ")" => (inf_le_right : Qh(n) ≤ Q)

set_option maxHeartbeats 5500000 in
-- Both the interpolated Sobolev representative and its gauged volume projection enter the norm.
/-- The assembled continuous bilinear pressure spaces are dense along
refining rectangular meshes in the physical mean-zero gauge. -/
theorem tendsto_stokesRectangleQ1MeanZero_infDist
    (hΩ : Bornology.IsBounded (Ω : Set V))
    (hmesh : Tendsto (fun n => (M n).meshSize) atTop (𝓝 0)) (q : Q) :
    Tendsto (fun n => Metric.infDist q (range (Submodule.inclusion pIncl(n)))) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hdense := Lp.dense_contDiff_tsupport_subset (F := ℝ) (μ := volume) (p := 2)
    Ω.isOpen ENNReal.ofNat_ne_top
  obtain ⟨y, hy, f, hyae, _, hfs, _⟩ := Metric.dense_iff.mp hdense (q : P) _ (half_pos hε)
  have hfs' : ContDiff ℝ 2 f := hfs.of_le (by simp)
  have hs : MemSobolev f 2 2 Ω volume := hfs'.memSobolev_of_isBounded hΩ 2
  obtain ⟨p, hp⟩ := (hs.memSobolevMultiIndex (b := basis)).exists_sobolevMultiIndex
  have h₀ : weakDeriv p 0 = y := Lp.ext (hp.trans hyae.symm)
  have hnear : ‖(q : P) - weakDeriv p 0‖ < ε / 2 := by
    rw [h₀, norm_sub_rev, ← dist_eq_norm]
    exact Metric.mem_ball.mp hy
  obtain ⟨C, hC₀, hC⟩ := poissonQ1Interpolation_L2_le
  let D := Real.sqrt (poissonHessianSq p)
  have hr : Tendsto (fun n => C * (M n).meshSize ^ 2 * D) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] using
      ((hmesh.pow 2).const_mul C).mul_const D
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr _ (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  let F := fnL ℝ basis 1 2 Ω volume
  let v := (M n).q1Interp f
  obtain ⟨z, hz⟩ := exists_stokesRectangleQ1MeanZero_bestApproximation (M n) q
  have hv := hz v ((M n).q1Interp_mem f)
  have hI := Metric.infDist_le_dist_of_mem (x := q)
    (Set.mem_range_self (f := Submodule.inclusion pIncl(n)) z)
  rw [dist_eq_norm] at hI
  have hA := hC (M n).toPoissonRectanglePartition p f hp hfs'.continuous.continuousOn v
    ((M n).fn_q1Interp_on_cell f) (M n).meshSize (M n).size_le_meshSize
  change ‖F (poissonH2ToH1 p - v)‖ ≤ C * (M n).meshSize ^ 2 * D at hA
  rw [map_sub] at hA
  have hB : ‖weakDeriv p 0 - F v‖ < ε / 2 := by
    have hN' := hN n hn
    have hnn : 0 ≤ C * (M n).meshSize ^ 2 * D :=
      mul_nonneg (mul_nonneg hC₀ (sq_nonneg _)) (Real.sqrt_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hN'
    exact hA.trans_lt hN'
  have htri := norm_sub_le_norm_sub_add_norm_sub (q : P) (weakDeriv p 0) (F v)
  have herror := hI.trans (hv.trans htri)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  linarith only [herror, hnear, hB]

end Pressure
end
end ElmanSilvesterWathen.Chapter08
