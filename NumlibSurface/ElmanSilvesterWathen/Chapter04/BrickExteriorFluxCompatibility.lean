/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.TraceComparison
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickKnotExteriorArea
import NumlibSurface.ElmanSilvesterWathen.Chapter04.BrickDiscontinuousAffineSchur

/-! # Compatibility of the enclosed brick Stokes load with the physical exterior flux -/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 EuclideanSpace Filter Matrix MeasureTheory Module Set SobolevMultiIndex
  TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I} {nx ny nz : ℕ}
variable (G : StokesBrickTaylorHoodTensorGrid M nx ny nz)

local notation "E" => StokesBrickExteriorIncidence nx ny nz
local notation "cnt" => stokesBrickFineTensorCount nx ny nz
local notation "C[" i "]" => G.cartesianCell i rfl
local notation "B" => G.boxBoundaryData
local notation "T" => G.boxTraceFamily
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)
local notation "basis" => OrthonormalBasis.toBasis (basisFun (Fin 3) ℝ)
local notation "a[" e "]" => G.incidenceFaceMeasure (Subtype.val e)

private abbrev cellTest (e : E) (v : SobolevEuclidean 3 1 2 Ω) :=
  restrictL ℝ basis 1 2 volume (M.cell_le (G.cells e.val.1)) v

/-- The sum of the oriented flux integrals on the actual exterior fine
brick facets, using the trace and normal of each incident physical cell. -/
def stokesBrickExteriorFlux (u : StokesVelocity Ω) : ℝ :=
  ∑ k : Fin 3, ∑ e : E, ∫ x,
    ((C[e.val.1]).traceFamily.traceL 2 p₂ (cellTest G e (u k))) x *
      ((C[e.val.1]).outwardNormal x) k ∂a[e]

set_option maxHeartbeats 3000000 in
-- Identify the scalar cell trace and box trace on each physical exterior area measure.
/-- The exterior fine-facet flux equals the net outward flux on the physical whole box. -/
theorem stokesBrickExteriorFlux_eq_boundaryFlux (hn : ∀ k, 0 < cnt k)
    (u : StokesVelocity Ω) :
    stokesBrickExteriorFlux G u = stokesBoundaryFlux Ω (B hn) (T hn) u := by
  have hd : SobolevEuclidean.HasSmoothDensity 3 2 Ω := by
    rw [G.domain_eq]
    exact (isSobolevExtensionDomainAll_axisBox _ _
      (fun k => G.knot_lt k (hn k) le_rfl) 2).hasSmoothDensity p₂
  have hσ := G.boxBoundaryMeasure_eq_sum_exterior hn
  have hle (e : E) : a[e] ≤ (B hn).σ := by
    rw [hσ, ← Measure.sum_fintype]
    exact Measure.le_sum (fun e : E => a[e]) e
  unfold stokesBrickExteriorFlux stokesBoundaryFlux
  refine Finset.sum_congr rfl fun k _ => ?_
  let f (x : V) := ((T hn).traceL 2 p₂ (u k)) x * (B hn).ν x k
  have hi : Integrable f (B hn).σ :=
    (B hn).integrable_mul_ν_apply ((Lp.memLp ((T hn).traceL 2 p₂ (u k))).integrable (by norm_num)) k
  have hs : (∫ x, f x ∂(B hn).σ) = ∑ e : E, ∫ x, f x ∂a[e] :=
    (congrArg (fun m : Measure V => ∫ x, f x ∂m) hσ).trans
      (integral_finsetSum_measure fun e _ => hi.mono_measure (hle e))
  change _ = ∫ x, f x ∂(B hn).σ
  rw [hs]
  refine Finset.sum_congr rfl fun e _ => integral_congr_ae ?_
  have ht := BoundaryData.TraceFamily.traces_match_of_smoothDensity hd
    (M.cell_le (G.cells e.val.1)) (le_refl Ω) (C[e.val.1]).traceFamily (T hn)
    ((C[e.val.1]).faceMeasure_le_surfaceMeasure e.val.2) (hle e) (u k)
  dsimp only at ht
  have hrefl : restrictL ℝ basis 1 2 volume (le_refl Ω) (u k) = u k :=
    ext_of_fn_ae_eq (fn_restrictL (le_refl Ω) (u k))
  rw [hrefl] at ht
  have hnormal : (fun x => (B hn).ν x k) =ᵐ[a[e]]
      (fun x => ((C[e.val.1]).outwardNormal x) k) :=
    (G.ae_boxBoundaryNormal_eq_exterior hn e).mono fun _ hx => congrArg (fun w : V => w k) hx
  exact ht.mul hnormal.symm

variable {lo hi : Fin 3 → ℝ}

set_option maxHeartbeats 3500000 in
-- Apply the actual box trace in the established physical pressure-kernel criterion.
open scoped Classical in
/-- The enclosed Q₂–P₋₁ saddle system on an arbitrary Cartesian knot grid
is consistent exactly when the sum of the physical exterior facet fluxes
of the prescribed lift vanishes. -/
theorem stokesBrickQ2PMinusOne_load_iff_zeroExteriorFlux
    (hbox : ∀ k, lo k < hi k) {σ : ℝ} (hσ : 0 < σ)
    {J : Type*} [Finite J] {N : PoissonBrickMesh (axisBox lo hi) J}
    (F : StokesBrickTaylorHoodTensorGrid N nx ny nz)
    (hn : ∀ k, 0 < cnt k) (hshape : ∀ i k l, F.width i k ≤ σ * F.width i l)
    {v p : Type*} [Fintype v] [Fintype p]
    (φ : Basis v ℝ (stokesBrickTaylorHoodVelocity N)) (ψ : Basis p ℝ (stokesBrickPMinusOne N))
    (ℓ : StokesVelocity (axisBox lo hi) →L[ℝ] ℝ) (lift : StokesVelocity (axisBox lo hi)) :
    let K := stokesMatrixForms (axisBox lo hi) φ ψ 0
    WithLp.toLp 2 (mixedStokesLoad (axisBox lo hi) φ ψ ℓ lift) ∈
      (discreteStokesMatrix K.velocity K.divergence 0).toEuclideanLin.range ↔
      stokesBrickExteriorFlux F lift = 0 := by
  let _ := Fintype.ofFinite J
  obtain ⟨_, _, h⟩ := stokesBrickQ2PMinusOne_schur_load_inertia hbox (F.boxTraceFamily hn) hσ
  have he := (h F hshape φ ψ).2.2.2.2.2.2.1 ℓ lift
  simpa only [stokesBrickExteriorFlux_eq_boundaryFlux F hn] using he

end

end ElmanSilvesterWathen.Chapter04
