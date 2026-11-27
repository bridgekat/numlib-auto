/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.MeasureTheory.Integral.Bochner.Involution
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearLocalDensity
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BilinearQuadrilateralEdgeTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter03.QuadrilateralStokesBases
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section04

/-! # The physical Navier–Stokes cell residual on fitted bilinear quadrilaterals -/

namespace ElmanSilvesterWathen.Chapter08

open Approximation Chapter01 Chapter03 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "Basis2" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "S" => axisBox (fun _ : Fin 2 => -1) (fun _ => 1)

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonConvexQuadrilateralMesh Ω I)

local notation "K[" i "]" => quadrilateralOpenCell (M.vertex i)
local notation "P" => stokesQuadrilateralPartition M

local notation "Q₁pressure" =>
  LinearMap.range (LinearMap.comp (ContinuousLinearMap.toLinearMap (fnL ℝ Basis2 1 2 Ω volume))
    (M.q1Assembly.sobolevInterpolate (by decide) 2))

/-- An actual mapped nodal interpolant on a fitted convex bilinear cell has a
smooth extension of any positive finite order that agrees on the closed cell. -/
theorem exists_navierStokesBilinearNodalCellExtension {k : ℕ}
    (G : PoissonRectangleNodalGrid k) (hrev : ∀ b, G.axis b.rev = -G.axis b)
    (i : I) (g : V → ℝ) (n : ℕ) (hn : n ≠ 0) :
    ∃ u : V → ℝ, ContDiff ℝ n u ∧
      EqOn u ((M.assembly G hrev).interpolate g) (quadrilateralCell (M.vertex i)) := by
  obtain ⟨j, hj, hrep⟩ := exists_contDiff_quadrilateralReferenceCoords_order
    (M.strictConvex i) n hn
  have hq : ContDiff ℝ n (M.referenceInterpolate G i g) := by
    unfold PoissonConvexQuadrilateralMesh.referenceInterpolate poissonReferenceTensor nodalInterp
    exact ContDiff.sum fun a _ => (referenceTensorShape_contDiff G.axis a n).smul contDiff_const
  refine ⟨M.referenceInterpolate G i g ∘ j, hq.comp hj, fun x hx => ?_⟩
  exact (congrArg (M.referenceInterpolate G i g) (hrep hx)).trans
    (M.referenceInterpolate_on_cell G hrev i g hx).symm

private theorem exists_sobolevCell_of_nodalInterpolate {k : ℕ}
    (G : PoissonRectangleNodalGrid k) (hrev : ∀ b, G.axis b.rev = -G.axis b)
    (i : I) (g : V → ℝ) (n : ℕ) (hn : n ≠ 0) :
    ∃ (z : H[n,K[i]]) (u : V → ℝ), ContDiff ℝ n u ∧
      EqOn u ((M.assembly G hrev).interpolate g) (quadrilateralCell (M.vertex i)) ∧
      fn z =ᵐ[μ[K[i]]] u := by
  obtain ⟨u, hu, heq⟩ := exists_navierStokesBilinearNodalCellExtension M G hrev i g n hn
  have hb : Bornology.IsBounded (K[i] : Set V) :=
    (compact_quadrilateralCell _).isBounded.subset interior_subset
  obtain ⟨z, hz⟩ := ((hu.memSobolev_of_isBounded (μ := volume) hb 2).memSobolevMultiIndex
    (b := Basis2)).exists_sobolevMultiIndex
  exact ⟨z, u, hu, heq, hz⟩

/-- The actual assembled mapped Q₂ velocity and conforming mapped Q₁ pressure
have broken physical H² and H¹ representatives respectively. -/
theorem exists_navierStokesBilinearQ2Q1CellData
    (uh : StokesVelocity Ω) (ph : StokesPressure Ω)
    (hw : ∀ k, uh k ∈ LinearMap.range (M.q2Assembly.sobolevInterpolate (by decide) 2))
    (hp : ph ∈ Q₁pressure) :
    ∃ (w : ∀ i, Fin 2 → H[2,K[i]]) (p : ∀ i, H[1,K[i]]),
      (∀ i k, stokesVelocityOfH2 K[i] (w i) k = navierStokesPartitionCellTest P i (uh k)) ∧
      ∀ i, weakDeriv (p i) 0 = navierStokesPartitionCellL2 P i ph := by
  classical
  choose g hg using hw
  obtain ⟨b, hb⟩ := hp
  let G₂ := PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)
  let G₁ := PoissonRectangleNodalGrid.evenlySpaced (k := 1) (by decide)
  have hrev₂ := PoissonRectangleNodalGrid.evenlySpaced_axis_rev (k := 2) (by decide)
  have hrev₁ := PoissonRectangleNodalGrid.evenlySpaced_axis_rev (k := 1) (by decide)
  choose w u _ hwu hwf using fun i k =>
    exists_sobolevCell_of_nodalInterpolate M G₂ hrev₂ i (g k) 2 (by decide)
  choose p r _ hpr hpf using fun i =>
    exists_sobolevCell_of_nodalInterpolate M G₁ hrev₁ i b 1 (by decide)
  have hle (i : I) : μ[K[i]] ≤ μ[Ω] := Measure.restrict_mono (M.cell_le i) le_rfl
  have hv (i : I) (k : Fin 2) :
      fn (w i k) =ᵐ[μ[K[i]]] fn (uh k) := by
    have hdata := M.q2Assembly.fn_sobolevInterpolate (by decide) 2 (g k)
    rw [hg k] at hdata
    refine (hwf i k).trans ?_
    filter_upwards [ae_restrict_mem (K[i]).isOpen.measurableSet,
      hdata.filter_mono (ae_mono (hle i))] with x hx he
    exact (hwu i k (interior_subset hx)).trans he.symm
  have hp' (i : I) : fn (p i) =ᵐ[μ[K[i]]] (ph : V → ℝ) := by
    have hdata : (ph : V → ℝ) =ᵐ[μ[Ω]] M.q1Assembly.interpolate b := by
      rw [← hb]
      exact M.q1Assembly.fn_sobolevInterpolate (by decide) 2 b
    refine (hpf i).trans ?_
    filter_upwards [ae_restrict_mem (K[i]).isOpen.measurableSet,
      hdata.filter_mono (ae_mono (hle i))] with x hx he
    exact (hpr i (interior_subset hx)).trans he.symm
  refine ⟨w, p, ?_, ?_⟩
  · intro i k
    apply ext_of_fn_ae_eq
    rw [stokesVelocityOfH2_fn]
    exact (hv i k).trans (fn_restrictL (M.cell_le i) (uh k)).symm
  · intro i
    apply Lp.ext
    exact (hp' i).trans (Lp.coeFn_monoMeasureL (hle i) ph).symm

omit [Finite I] in
private theorem nonempty_bilinearCellEmbedding (i : I) :
    Nonempty (NavierStokesL4Embedding K[i]) := by
  obtain ⟨G, c, _, _, h⟩ := exists_quadrilateralCell_diffeo (M.strictConvex i)
  obtain ⟨D, _, hD⟩ := h.symm.exists_abs_det_fderiv_invFun_le
  let refEmbedding := NavierStokesL4Embedding.ofExtensionTwo
    ((isSobolevExtensionDomainAll_axisBox (d := 2) (fun _ => -1) (fun _ => 1)
      (fun _ => by norm_num)).isSobolevExtensionDomain 2)
  let Q : H[1,K[i]] →L[ℝ] H[1,S] := compDiffeoL ℝ Basis2 2 volume h
  let L : H[1,K[i]] →L[ℝ] Lp ℝ 4 μ[S] := refEmbedding.toL4.comp Q
  have hrep (u : H[1,K[i]]) : (fun x => L u (G x)) =ᵐ[μ[K[i]]] fn u := by
    have ht : (L u : V → ℝ) =ᵐ[μ[S]] fun y => fn u (quadrilateralElementMap (M.vertex i) y) :=
      (refEmbedding.ae_eq (Q u)).trans (fn_compDiffeoL h u)
    filter_upwards [h.symm.ae_comp_restrict ht, ae_restrict_mem (K[i]).isOpen.measurableSet]
      with x hx hcell
    exact hx.trans (congrArg (fn u) (h.invOn.2 hcell))
  have href (u : H[1,K[i]]) : MemLp (L u : V → ℝ) 4
      (volume.restrict (G '' (K[i] : Set V))) := by
    rw [h.symm.bijOn.image_eq]
    exact Lp.memLp (L u)
  have hmem (u : H[1,K[i]]) : MemLp (fn u) 4 μ[K[i]] :=
    (h.symm.memLp_comp hD (K[i]).isOpen subset_rfl (href u)).ae_eq (hrep u)
  let C : ℝ≥0∞ := ENNReal.ofReal D ^ (1 / (4 : ℝ≥0∞).toReal)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  let A := toLpₗ ℝ Basis2 1 2 K[i] volume hmem
  have hb (u : H[1,K[i]]) : ‖A u‖ ≤ (C.toReal * ‖L‖) * ‖u‖ := by
    have hx := h.symm.eLpNorm_comp_le hD (K[i]).isOpen subset_rfl
      (href u).aestronglyMeasurable 4
    rw [h.symm.bijOn.image_eq, eLpNorm_congr_ae (hrep u)] at hx
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hC (Lp.eLpNorm_ne_top (L u))) hx
    rw [ENNReal.toReal_mul, ← Lp.norm_def] at ht
    change ‖(hmem u).toLp (fn u)‖ ≤ _
    rw [Lp.norm_toLp]
    exact ht.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (L.le_opNorm u) ENNReal.toReal_nonneg)
  exact ⟨A.mkContinuous _ hb, fun u => (hmem u).coeFn_toLp⟩

/-- The physical bilinear cell has the Sobolev embedding used in the strong
convection term, obtained by transport from the actual reference square. -/
def navierStokesBilinearCellEmbedding (i : I) : NavierStokesL4Embedding K[i] :=
  Classical.choice (nonempty_bilinearCellEmbedding M i)


set_option maxHeartbeats 2000000 in
-- The same physical restrictions enter the assembled volume and traction rows.
/-- **Equation (8.63)** of [elman2014finite] in broken cell form on a fitted
strictly convex bilinear quadrilateral mesh with physical Q₂–Q₁ trial fields.
The supplied trace families are on the physical open cells. -/
theorem equation_8_63_bilinear_quadrilateral_cells [Fintype I]
    (A : NavierStokesL4Embedding Ω) {ν : ℝ} (f : Fin 2 → StokesPressure Ω)
    {σ : Measure V} (D : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ)
    {gD : StokesBoundaryValues σ} (ℓN : StokesVelocity Ω →L[ℝ] ℝ)
    {u : StokesVelocity Ω} {p : StokesPressure Ω}
    (hu : IsWeakNavierStokesForLoad Ω A D gD ν (navierStokesLoad Ω f + ℓN) u p)
    {BT : ∀ i, BoundaryData K[i]} (T : ∀ i, (BT i).TraceFamily)
    (uh : StokesVelocity Ω) (ph : StokesPressure Ω)
    (hw : ∀ k, uh k ∈ LinearMap.range (M.q2Assembly.sobolevInterpolate (by decide) 2))
    (hp : ph ∈ Q₁pressure) :
    ∃ (wT : ∀ i, Fin 2 → H[2,K[i]]) (pT : ∀ i, H[1,K[i]]),
      (∀ i k, stokesVelocityOfH2 K[i] (wT i) k = navierStokesPartitionCellTest P i (uh k)) ∧
      (∀ i, weakDeriv (pT i) 0 = navierStokesPartitionCellL2 P i ph) ∧
      ∀ (v : StokesVelocity Ω) (q : StokesPressure Ω), D v = 0 →
        navierStokesStokesForm Ω ν (u - uh) (p - ph) v q +
          convectionDifference Ω A uh (u - uh) v =
          navierStokesPartitionResidual P (navierStokesBilinearCellEmbedding M) T ν f wT pT v q +
            ℓN v := by
  obtain ⟨wT, pT, hwt, hpt⟩ := exists_navierStokesBilinearQ2Q1CellData M uh ph hw hp
  refine ⟨wT, pT, hwt, hpt, ?_⟩
  intro v q hv
  rw [← navierStokesPartitionResidual_eq_weak P (navierStokesBilinearCellEmbedding M) T
    A ν f uh v ph q wT pT hwt hpt]
  have hvel : ν * stokesVelocityForm Ω u v + navierStokesConvection Ω A u u v -
      stokesPressureForm Ω p v = navierStokesLoad Ω f v + ℓN v := hu.2.1 ⟨v, hv⟩
  have hpres := hu.2.2 q
  simp only [navierStokesStokesForm_apply, convectionDifference, add_sub_cancel, map_sub, sub_apply]
  linarith only [hvel, hpres]

/-- The numerical outward traction on an actual side of a strictly convex
bilinear cell, using the weak edge traces of physical velocity derivatives
and pressure. -/
def navierStokesBilinearSideTraction {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (a : Fin 4) (ν : ℝ)
    (w : Fin 2 → H[2,quadrilateralOpenCell v]) (r : H[1,quadrilateralOpenCell v]) (k : Fin 2) :
    Lp ℝ 2 (BilinearQuadrilateral.sideMeasure v a) :=
  ν • (∑ j : Fin 2, (BilinearQuadrilateral.sideNormal v a j) •
    BilinearQuadrilateral.sideTraceL hv a
      (partialDeriv ℝ Basis2 2 (quadrilateralOpenCell v) volume j (w k))) -
    (BilinearQuadrilateral.sideNormal v a k) • BilinearQuadrilateral.sideTraceL hv a r

set_option maxHeartbeats 2500000 in
-- Work in the two actual arclength measures and use the established average-pairing identity.
/-- On one whole shared physical side, the sum of the two half-jump
pairings equals the sum of the two outward traction pairings. -/
theorem navierStokesBilinearSharedSideHalfJump_pairing
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    {i j : I} {a b : Fin 4} (h : M.IsSharedSide i j a b) (ν : ℝ)
    (w : ∀ i, Fin 2 → H[2,K[i]]) (r : ∀ i, H[1,K[i]])
    (k : Fin 2) (z : H[1,Ω]) :
    let μi := BilinearQuadrilateral.sideMeasure (M.vertex i) a
    let μj := BilinearQuadrilateral.sideMeasure (M.vertex j) b
    let ti := navierStokesBilinearSideTraction (M.strictConvex i) a ν (w i) (r i) k
    let tj := navierStokesBilinearSideTraction (M.strictConvex j) b ν (w j) (r j) k
    let zi := BilinearQuadrilateral.sideTraceL (M.strictConvex i) a
      (navierStokesPartitionCellTest P i z)
    let zj := BilinearQuadrilateral.sideTraceL (M.strictConvex j) b
      (navierStokesPartitionCellTest P j z)
    (∫ x, ((ti x + tj x) / 2) * zi x ∂μi) + (∫ x, ((tj x + ti x) / 2) * zj x ∂μj) =
      (∫ x, ti x * zi x ∂μi) + (∫ x, tj x * zj x ∂μj) := by
  dsimp only
  let μi := BilinearQuadrilateral.sideMeasure (M.vertex i) a
  let μj := BilinearQuadrilateral.sideMeasure (M.vertex j) b
  let ti := navierStokesBilinearSideTraction (M.strictConvex i) a ν (w i) (r i) k
  let tj := navierStokesBilinearSideTraction (M.strictConvex j) b ν (w j) (r j) k
  let zi := BilinearQuadrilateral.sideTraceL (M.strictConvex i) a
    (navierStokesPartitionCellTest P i z)
  let zj := BilinearQuadrilateral.sideTraceL (M.strictConvex j) b
    (navierStokesPartitionCellTest P j z)
  let μ (e : Bool) : Measure V := if e then μi else μj
  let t (e : Bool) : V → ℝ := if e then ti else tj
  let s (e : Bool) : V → ℝ := if e then zi else zj
  let flip : Bool ≃ Bool :=
    ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  have hm : μi = μj := BilinearQuadrilateral.sideMeasure_eq_of_shared M h
  have hz : (zi : V → ℝ) =ᵐ[μi] zj :=
    BilinearQuadrilateral.sideTraceL_ae_eq_of_shared M hd h z
  have hz' : (zi : V → ℝ) =ᵐ[μj] zj := by rwa [← hm]
  have hμ (e : Bool) : μ (flip e) = μ e := by
    cases e
    · exact hm
    · exact hm.symm
  have hs (e : Bool) : s (flip e) =ᵐ[μ e] s e := by
    cases e
    · exact hz'
    · exact hz.symm
  have ht (e : Bool) : MemLp (t e) 2 (μ e) := by
    cases e
    · exact Lp.memLp tj
    · exact Lp.memLp ti
  have htest (e : Bool) : MemLp (s e) 2 (μ e) := by
    cases e
    · exact Lp.memLp zj
    · exact Lp.memLp zi
  simpa [Fintype.sum_bool, flip, μ, t, s] using
    sum_integral_average_mul_eq flip μ t s hμ hs ht htest

end

end ElmanSilvesterWathen.Chapter08
