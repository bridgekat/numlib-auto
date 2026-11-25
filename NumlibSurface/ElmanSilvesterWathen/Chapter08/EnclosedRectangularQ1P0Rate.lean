/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.RegularOpenTriangulation
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedNavierStokesRate
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedNewtonDivergence
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedQ1Velocity
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleH2Continuity
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PoissonRectangleExtension

/-!
# Proposition 8.8 for the assembled enclosed Q₁–P₀ method

The physical scalar embedding is compact on a fitted rectangular mesh.
The exact H² velocity supplies its closure-continuous representative and
the exterior trace gives its boundary values. The macroelement interfaces
supply stability for the actual assembled pair.
-/

open EuclideanSpace Filter MeasureTheory Module Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03
open scoped Chapter08

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "L4[" D "]" => Lp ℝ 4 μ[D]
local notation "basis" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {Ω : Opens V}

private theorem eLpNorm_four_pow {μ : Measure V} {f : V → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 4 μ ^ (4 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ (4 : ℕ) ∂μ := by
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 4),
    ENNReal.rpow_natCast] using
      (eLpNorm_nnreal_pow_eq_lintegral (p := (4 : ℝ≥0)) (by norm_num) hf)

set_option maxHeartbeats 2500000 in
-- Compare the on-cell norms using the partition equality of volume measures.
/-- A finite physical rectangular partition gives compactness of the $H^1$
to $L^4$ velocity embedding by compactness on its cells. -/
theorem NavierStokesL4Embedding.isCompactOperator_of_rectanglePartition
    {I : Type*} [Finite I] (M : PoissonRectangleQ1Mesh Ω I)
    (E : NavierStokesL4Embedding Ω) : IsCompactOperator E.toL4 := by
  let : Fintype I := Fintype.ofFinite I
  let hle (i : I) : μ[(M.cells i).cell] ≤ μ[Ω] := Measure.restrict_mono (M.cell_le i) le_rfl
  let R : L4[Ω] →L[ℝ] (∀ i, L4[(M.cells i).cell]) :=
    ContinuousLinearMap.pi (fun i => Lp.monoMeasureL (hle i))
  let Ecell (i : I) := NavierStokesL4Embedding.ofExtensionTwo
    ((M.cells i).isSobolevExtensionDomainAll.isSobolevExtensionDomain 2)
  let L (i : I) : H[Ω] →L[ℝ] L4[(M.cells i).cell] :=
    (Ecell i).toL4.comp (restrictL ℝ basis 1 2 volume (M.cell_le i))
  have hE (u : H[Ω]) (i : I) : R (E.toL4 u) i = L i u := by
    apply Lp.ext
    have hg := (E.ae_eq u).filter_mono (ae_mono (hle i))
    have hr := ((Ecell i).ae_eq _).trans (fn_restrictL (M.cell_le i) u)
    exact ((Lp.coeFn_monoMeasureL (hle i) _).trans hg).trans hr.symm
  have hlocal (i : I) : IsCompactOperator (L i) := by
    have hfinite : volume ((M.cells i).cell : Set V) ≠ ⊤ :=
      ((M.triangulation.isBounded.subset (M.cell_le i)).measure_lt_top (μ := volume)).ne
    have hc := (Ecell i).isCompactOperator_two (M.cells i).isSobolevExtensionDomainAll hfinite
    exact hc.comp_clm _
  have hμ : μ[Ω] = ∑ i, μ[(M.cells i).cell] := by
    have h := (Measure.restrict_congr_set M.ae_union).symm.trans
      (Measure.restrict_iUnion_ae (fun _ _ hij => (M.pairwise_disjoint hij).aedisjoint)
        (fun i => (M.cells i).cell.isOpen.measurableSet.nullMeasurableSet))
    rwa [Measure.sum_fintype] at h
  have hpow (f : L4[Ω]) : ‖f‖ ^ 4 = ∑ i, ‖R f i‖ ^ 4 := by
    have hm₀ := Lp.aestronglyMeasurable f
    have he : eLpNorm (f : V → ℝ) 4 μ[Ω] ^ (4 : ℕ) =
        ∑ i, eLpNorm (R f i : V → ℝ) 4 μ[(M.cells i).cell] ^ (4 : ℕ) := by
      calc
        _ = ∫⁻ x, ‖f x‖ₑ ^ (4 : ℕ) ∂μ[Ω] := eLpNorm_four_pow hm₀
        _ = ∫⁻ x, ‖f x‖ₑ ^ (4 : ℕ) ∂(∑ i, μ[(M.cells i).cell]) :=
          congrArg (fun μ => ∫⁻ x, ‖f x‖ₑ ^ (4 : ℕ) ∂μ) hμ
        _ = _ := by
          rw [lintegral_finsetSum_measure]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hr : (R f i : V → ℝ) =ᵐ[μ[(M.cells i).cell]] (f : V → ℝ) :=
            Lp.coeFn_monoMeasureL (hle i) f
          rw [← eLpNorm_four_pow (hm₀.mono_measure (hle i)), eLpNorm_congr_ae hr]
    simp only [Lp.norm_def, ← ENNReal.toReal_pow]
    rw [he, ENNReal.toReal_sum (fun i _ => ENNReal.pow_ne_top (Lp.memLp (R f i)).eLpNorm_ne_top)]
  let K : ℝ≥0 := ⟨(Fintype.card I : ℝ) + 1, by positivity⟩
  have hK : (Fintype.card I : ℝ) ≤ (K : ℝ) ^ 4 :=
    (le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (n := 4) (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by decide))
  have hbound (f : L4[Ω]) : ‖f‖ ≤ (K : ℝ) * ‖R f‖ := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (mul_nonneg K.coe_nonneg (norm_nonneg _))
    rw [hpow, mul_pow]
    calc
      _ ≤ ∑ _ : I, ‖R f‖ ^ 4 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (R f) i) 4
      _ = (Fintype.card I : ℝ) * ‖R f‖ ^ 4 := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)
  have hanti : AntilipschitzWith K R := AntilipschitzWith.of_le_mul_dist fun f g => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hbound (f - g)
  have hclosed := hanti.isClosedEmbedding R.uniformContinuous
  choose C hC hsub using fun i => (hlocal i).image_closedBall_subset_compact (1 : ℝ)
  apply (isCompactOperator_iff_image_closedBall_subset_compact E.toL4.toLinearMap zero_lt_one).2
  refine ⟨R ⁻¹' Set.pi univ C, hclosed.isCompact_preimage (isCompact_univ_pi hC), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  intro i _
  change R (E.toL4 u) i ∈ C i
  rw [hE]
  exact hsub i ⟨u, hu, rfl⟩

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "X" => stokesZeroBoundaryVelocity Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Pair" => StokesDiscretePair Ω

variable {I J : ℕ → Type*} [∀ n, Fintype (I n)]
  [∀ n, Fintype (J n)] [∀ n, LinearOrder (J n)]
  (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n))
  (R : ∀ n, PoissonRectangleSideRefinement (M n))
  (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))

local notation "iEdge[" n "]" =>
  Triangulation.interiorEdgesSubset_of_regularOpen (PoissonRectangleQ1Mesh.triangulation (M n)) hreg
local notation "tr₀" =>
  Triangulation.traceFamily (PoissonRectangleQ1Mesh.triangulation (M 0)) iEdge[0]
local notation "Γ[" n "]" =>
  PoissonRectangleQ1Mesh.essentialSides (M n) (poissonRectangleDirichletSides (M n) (R n))
local notation "Xh[" n "]" => stokesRectangleQ1VelocityTestSpace (M n) (R n) iEdge[n]
local notation "Qh[" n "]" => stokesRectanglePZeroMeanZero (M n)

include hreg in
private theorem full_boundary (n : ℕ) : frontier (Ω : Set V) = Γ[n] := by
  rw [poissonRectangleDirichletSides_essential_eq_triangular,
    (M n).triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
  rfl

set_option maxHeartbeats 2500000 in
-- Use the physical boundary values of one closure-continuous function on both meshes.
private theorem q1_mem_of_base_trace (n : ℕ) (v : U)
    (hv : ∀ a, v a ∈ (M n).q1TestSpace tr₀ (poissonRectangleDirichletSides (M n) (R n))) :
    v ∈ Xh[n] := by
  intro a
  obtain ⟨hQ, ht⟩ := hv a
  obtain ⟨g, hg⟩ := hQ
  have hrep : fn (v a) =ᵐ[μ[Ω]] (M n).glued g := by
    rw [← hg]
    exact (M n).fn_q1Interp g
  have hc := (M n).continuousOn_glued g
  have ht₀ : poissonBoundaryTrace tr₀ Γ[0] (v a) = 0 := by
    rw [← full_boundary M R hreg 0, full_boundary M R hreg n]
    exact ht
  have hz := poissonRectangle_eq_zero_on_frontier_of_trace (M 0) (R 0) iEdge[0]
    (full_boundary M R hreg 0).le (v a) _ hrep hc ht₀
  have hzero : v a ∈ SobolevEuclideanZero 2 1 2 Ω :=
    SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier
      ENNReal.ofNat_ne_top _ hrep hc hz
  refine ⟨⟨g, hg⟩, ?_⟩
  let tr := (M n).triangulation.traceFamily iEdge[n]
  change Lp.monoMeasureL Measure.restrict_le_self (tr.traceL 2 ENNReal.ofNat_ne_top (v a)) = 0
  rw [tr.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top hzero, map_zero]

variable [IsFiniteMeasure μ[Ω]] [∀ n, Nonempty (I n)]

set_option synthInstance.maxHeartbeats 220000 in
-- The macroelement partitions and the assembled trace space depend on the mesh level.
set_option maxHeartbeats 8500000 in
-- Apply the first-order rate on the fine tail and retain the original physical trace.
/-- **Proposition 8.8** of [elman2014finite], at a fixed nonsingular Reynolds
parameter on a fitted, regularly open enclosure. The assembled Q₁–P₀ method
uses the ideal pressure jump of (8.57). Four-cell macroelements with the
physical interface-node condition give the first-order error in (8.58). -/
theorem proposition_8_8_enclosed_rectangular_q1p0
    (A : ∀ n, StokesRectangleMacroelementPartition (J := J n) (M n) (R n))
    (G : ∀ n, StokesRectangleMacroelementGeometry (A n))
    (conn : ∀ n, StokesRectangleMacroelementConnectivity (G n))
    (refs : ∀ n (j : J n), StokesRectangleMacroelementReference
      (id : Fin 4 → Fin 4) (fun a => a + 1) (A n) j)
    (hno : PoissonRectangleNoPinchedVertices (M 0))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ)
    (hmesh : Tendsto (fun n => (M n).meshSize) atTop (𝓝 0))
    (E : NavierStokesL4Embedding Ω) (ℓ : U →L[ℝ] ℝ) {ν : ℝ} (hν : 0 < ν)
    (u : Fin 2 → SobolevEuclidean 2 2 2 Ω) (p : H[Ω])
    (hp : weakDeriv p 0 ∈ Q)
    (hexact : IsWeakNavierStokesForLoad Ω E (stokesBoundaryTrace Ω tr₀ univ) 0 ν ℓ
      (stokesVelocityOfH2 Ω u) (weakDeriv p 0))
    (hNewton :
      (scaledNavierStokesMixedJacobian Ω E X Q ν (stokesVelocityOfH2 Ω u)).IsInvertible) :
    ∃ C > 0, ∀ᶠ n in atTop, ∃ y : Pair Xh[n] Qh[n],
      IsIdeallyStabilizedNavierStokes Ω E Xh[n] Qh[n] (A n) ν 0 ℓ y.fst (ν • y.snd) ∧
      stokesVelocityGradientNorm (stokesVelocityOfH2 Ω u - y.fst.val) +
        ‖weakDeriv p 0 - ν • (y.snd : P)‖ ≤ C * (M n).meshSize *
          (Real.sqrt (∑ a : Fin 2, poissonHessianSq (u a)) + gradNorm p) := by
  have hK := E.isCompactOperator_of_rectanglePartition (M 0)
  obtain ⟨L, hL, hdiv⟩ :=
    exists_stokesDivergenceTest_of_scaledNewton_isInvertible E ν _ hNewton
  obtain ⟨rad, hr, hb⟩ := (M 0).triangulation.isBounded.subset_ball_lt 0 (0 : V)
  choose f hf hc using fun a =>
    poissonRectangle_H2_exists_continuous_representative_of_noPinch (M 0) (R 0) iEdge[0] hno (u a)
  have htrace : stokesBoundaryTrace Ω tr₀ univ (stokesVelocityOfH2 Ω u) = 0 := hexact.1
  have hz (a : Fin 2) : EqOn (f a) 0 (frontier (Ω : Set V)) := by
    have ht := (stokesFullTrace_eq_zero_iff Ω tr₀ _).mp htrace a
    refine poissonRectangle_eq_zero_on_frontier_of_trace (M 0) (R 0) iEdge[0]
      (full_boundary M R hreg 0).le (stokesVelocityOfH2 Ω u a) (f a) (hf a) (hc a) ?_
    change Lp.monoMeasureL Measure.restrict_le_self
      ((tr₀).traceL 2 ENNReal.ofNat_ne_top (stokesVelocityOfH2 Ω u a)) = 0
    rw [ht, map_zero]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmesh.eventually_le_const (by norm_num : (0 : ℝ) < 1))
  let : ∀ n, FiniteDimensional ℝ (Xh[n + N]) := fun n =>
    finiteDimensional_stokesRectangleQ1VelocityTestSpace (M (n + N)) (R (n + N)) iEdge[n + N]
  obtain ⟨C, hC, hrate⟩ := proposition_8_8_enclosed_of_compact hr.le hb tr₀ E hK
    ℓ hν u p hp hexact hNewton hL hdiv
    (fun n => M (n + N)) (fun n => R (n + N)) (fun n => A (n + N)) (fun n => G (n + N))
    (fun n => conn (n + N)) (fun n => refs (n + N)) hρ (fun n => ha (n + N))
    (fun n => hN (n + N) (Nat.le_add_left _ _)) (hmesh.comp (tendsto_add_atTop_nat N))
    (fun n => Xh[n + N])
    (fun n => stokesRectangleQ1VelocityTestSpace_le_zeroBoundary (M (n + N)) (R (n + N))
      iEdge[n + N] (full_boundary M R hreg (n + N)).le)
    (fun n => q1_mem_of_base_trace M R hreg (n + N)) f hf hc hz
  refine ⟨C, hC, ?_⟩
  rw [← map_add_atTop_eq_nat N, eventually_map]
  exact hrate

end
end ElmanSilvesterWathen.Chapter08
