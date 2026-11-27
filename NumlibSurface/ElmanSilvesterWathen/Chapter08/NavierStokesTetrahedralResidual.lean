/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralCellBoundary
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodSpaces
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section04

/-! # The physical mixed Navier–Stokes residual on tetrahedral meshes -/

namespace ElmanSilvesterWathen.Chapter08

open Approximation Chapter01 Chapter03 EuclideanSpace Filter MeasureTheory MvPolynomial Set
open SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
local notation "H[" k "," G "]" => SobolevEuclidean 3 k 2 G
local notation "μ[" G "]" => volume.restrict (G : Set V)

variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)
local notation "K[" i "]" => M.partition.cell i

/-- The physical open tetrahedra cover the domain up to a volume-null skeleton. -/
def navierStokesTetrahedronPartition [Finite I] : StokesElementPartition Ω I where
  cell := M.partition.cell
  cell_le := M.partition.cell_le
  cover := M.partition.iUnion_cell_ae_eq
  disjoint := fun _ _ h => (M.partition.cell_disjoint h).aedisjoint

local notation "P" => navierStokesTetrahedronPartition M

/-- The physical affine tetrahedron has the Sobolev embedding required by
the square-integrable cell convection product. -/
def navierStokesTetrahedronCellEmbedding (i : I) : NavierStokesL4Embedding K[i] := by
  apply NavierStokesL4Embedding.ofExtensionThree
  change IsSobolevExtensionDomain 3 2 (poissonAffineTetrahedron (M.linear i) (M.origin i))
  unfold poissonAffineTetrahedron
  exact isSobolevExtensionDomainAll_referenceTetrahedron.affinePreimage
    (M.linear i).symm (-(M.linear i).symm (M.origin i)) 2

private theorem nodalInterpolate_contDiff {J : Type*} [Fintype J] (i : I)
    (node : J → Fin 3 → ℝ) (shape : J → MvPolynomial (Fin 3) ℝ)
    (g : V → ℝ) (k : ℕ) :
    ContDiff ℝ k (poissonTetrahedronNodalInterpolate node shape (M.linear i) (M.origin i) g) := by
  let L := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  have hc : ContDiff ℝ k (fun x : V => L ((M.linear i).symm (x - M.origin i))) :=
    L.contDiff.comp ((M.linear i).symm.contDiff.comp (contDiff_id.sub contDiff_const))
  unfold poissonTetrahedronNodalInterpolate nodalInterp
  refine ContDiff.sum fun j _ => ?_
  exact (((MvPolynomial.contDiff_eval (shape j)).of_le (by simp)).comp hc).smul contDiff_const

set_option maxHeartbeats 2200000 in
-- The actual interpolants give both broken Sobolev representatives on each cell.
/-- Physical quadratic velocity and continuous affine pressure have the broken
Sobolev representatives used by the tetrahedral strong residual. -/
theorem exists_navierStokesTetrahedronP2P1CellData [Finite I]
    (uh : StokesVelocity Ω) (ph : StokesPressure Ω)
    (hw : ∀ k, ∃ g : V → ℝ, fn (uh k) =ᵐ[μ[Ω]] M.p2Interpolate g)
    (hp : ∃ g : V → ℝ, (ph : V → ℝ) =ᵐ[μ[Ω]] M.p1Interpolate g) :
    ∃ (w : ∀ i, Fin 3 → H[2,K[i]]) (r : ∀ i, H[1,K[i]]),
      (∀ i k, stokesVelocityOfH2 K[i] (w i) k = navierStokesPartitionCellTest P i (uh k)) ∧
      ∀ i, weakDeriv (r i) 0 = navierStokesPartitionCellL2 P i ph := by
  classical
  choose g hg using hw
  obtain ⟨a, ha⟩ := hp
  let u (i : I) (k : Fin 3) := poissonTetrahedronP2Interpolate (M.linear i) (M.origin i) (g k)
  let p (i : I) := poissonTetrahedronP1Interpolate (M.linear i) (M.origin i) a
  have hb (i : I) : Bornology.IsBounded (K[i] : Set V) := M.bounded.subset (M.cell_le i)
  have hv (i : I) (k : Fin 3) : ∃ z : H[2,K[i]], fn z =ᵐ[μ[K[i]]] u i k := by
    have hs : ContDiff ℝ 2 (u i k) :=
      nodalInterpolate_contDiff M i SimplexLagrange.p2Node SimplexLagrange.p2Shape (g k) 2
    exact ((hs.memSobolev_of_isBounded (hb i) 2).memSobolevMultiIndex
      (b := (basisFun (Fin 3) ℝ).toBasis)).exists_sobolevMultiIndex
  have hq (i : I) : ∃ z : H[1,K[i]], fn z =ᵐ[μ[K[i]]] p i := by
    have hs : ContDiff ℝ 1 (p i) :=
      nodalInterpolate_contDiff M i SimplexLagrange.p1Node SimplexLagrange.bary a 1
    exact ((hs.memSobolev_of_isBounded (hb i) 2).memSobolevMultiIndex
      (b := (basisFun (Fin 3) ℝ).toBasis)).exists_sobolevMultiIndex
  choose w hw using hv
  choose r hr using hq
  have hmem (i : I) : μ[K[i]] ≤ μ[Ω] := Measure.restrict_mono (M.cell_le i) le_rfl
  refine ⟨w, r, ?_, ?_⟩
  · intro i k
    apply ext_of_fn_ae_eq
    rw [stokesVelocityOfH2_fn]
    have hcell : M.p2Interpolate (g k) =ᵐ[μ[K[i]]] u i k :=
      (ae_restrict_mem (K[i]).isOpen.measurableSet).mono
        fun _ hx => M.p2Interpolate_eqOn (g k) i (subset_closure hx)
    exact (hw i k).trans (hcell.symm.trans
      (((hg k).filter_mono (ae_mono (hmem i))).symm.trans
        (fn_restrictL (M.cell_le i) (uh k)).symm))
  · intro i
    apply Lp.ext
    have hcell : M.p1Interpolate a =ᵐ[μ[K[i]]] p i :=
      (ae_restrict_mem (K[i]).isOpen.measurableSet).mono
        fun _ hx => M.p1Interpolate_eqOn a i (subset_closure hx)
    exact (hr i).trans (hcell.symm.trans
      ((ha.filter_mono (ae_mono (hmem i))).symm.trans
        (Lp.coeFn_monoMeasureL (hmem i) ph).symm))

local notation "T[" i "]" => stokesTetrahedronCellTraceFamily M i
local notation "B[" i "]" => stokesTetrahedronCellBoundaryData M i
local notation "a[" i "," r "]" => stokesTetrahedronFaceMeasure M i r
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

private theorem boundaryPairing_eq_sum_facets (i : I) (t v : Lp ℝ 2 B[i].σ) :
    ⟪t, v⟫_ℝ = ∑ r : Fin 4, ∫ x, t x * v x ∂a[i,r] := by
  have hσ : B[i].σ = ∑ r : Fin 4, a[i,r] := rfl
  rw [L2.inner_eq_integral_mul]
  refine (congrArg (fun m : Measure V => ∫ x, t x * v x ∂m) hσ).trans ?_
  exact integral_finsetSum_measure fun r _ =>
    ((Lp.memLp t).mono_measure (stokesTetrahedronFaceMeasure_le_cellBoundary M i r)).integrable_mul
      ((Lp.memLp v).mono_measure (stokesTetrahedronFaceMeasure_le_cellBoundary M i r))

variable [Fintype I]

/-- The two volume residuals and the outward traction on each physical
facet of the tetrahedral mesh. -/
def navierStokesTetrahedronFacetResidual (ν : ℝ) (f : Fin 3 → StokesPressure Ω)
    (w : ∀ i, Fin 3 → H[2,K[i]]) (p : ∀ i, H[1,K[i]])
    (v : StokesVelocity Ω) (q : StokesPressure Ω) : ℝ :=
  ∑ i, (
    let R := navierStokesCellResiduals (navierStokesTetrahedronCellEmbedding M i) ν
      (fun k => navierStokesPartitionCellL2 P i (f k)) (w i) (p i)
    (∑ k, (
      let s := navierStokesPartitionCellTest P i (v k)
      let t := navierStokesOutwardTraction T[i] ν (w i) (p i) k
      Elliptic.load K[i] (R.1 k) s -
        ∑ r : Fin 4, ∫ x, t x * (T[i].traceL 2 p₂ s) x ∂a[i,r])) +
      ⟪R.2, navierStokesPartitionCellL2 P i q⟫_ℝ)

set_option maxHeartbeats 1600000 in
-- The same cell test occurs in the boundary pairing and all four facet pairings.
/-- The tetrahedral facet assembly equals the finite partition residual. -/
theorem navierStokesTetrahedronFacetResidual_eq (ν : ℝ) (f : Fin 3 → StokesPressure Ω)
    (w : ∀ i, Fin 3 → H[2,K[i]]) (p : ∀ i, H[1,K[i]])
    (v : StokesVelocity Ω) (q : StokesPressure Ω) :
    navierStokesTetrahedronFacetResidual M ν f w p v q =
      navierStokesPartitionResidual P (navierStokesTetrahedronCellEmbedding M)
        (stokesTetrahedronCellTraceFamily M) ν f w p v q := by
  unfold navierStokesTetrahedronFacetResidual navierStokesPartitionResidual
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  refine congrArg (fun z : ℝ => z + _) (Finset.sum_congr rfl fun k _ => ?_)
  let s := navierStokesPartitionCellTest P i (v k)
  let t := navierStokesOutwardTraction T[i] ν (w i) (p i) k
  change _ - (∑ r : Fin 4, ∫ x, t x * (T[i].traceL 2 p₂ s) x ∂a[i,r]) =
    _ - ⟪t, T[i].traceL 2 p₂ s⟫_ℝ
  rw [boundaryPairing_eq_sum_facets M i]
  rfl

set_option maxHeartbeats 2400000 in
-- Use each tetrahedron's constructed trace family in the shared weak residual identity.
/-- Equation (8.63) on fitted affine tetrahedra for physical quadratic
velocity and continuous affine pressure. The cell contributions use the
actual four-facet physical traces and outward normals. -/
theorem equation_8_63_tetrahedral_p2p1
    (A : NavierStokesL4Embedding Ω) {ν : ℝ} (f : Fin 3 → StokesPressure Ω)
    {σ : Measure V} (D : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ)
    {gD : StokesBoundaryValues σ} (ℓN : StokesVelocity Ω →L[ℝ] ℝ)
    {u : StokesVelocity Ω} {p : StokesPressure Ω}
    (hu : IsWeakNavierStokesForLoad Ω A D gD ν (navierStokesLoad Ω f + ℓN) u p)
    (uh : StokesVelocity Ω) (ph : StokesPressure Ω)
    (hw : ∀ k, ∃ g : V → ℝ, fn (uh k) =ᵐ[μ[Ω]] M.p2Interpolate g)
    (hp : ∃ g : V → ℝ, (ph : V → ℝ) =ᵐ[μ[Ω]] M.p1Interpolate g) :
    ∃ (w : ∀ i, Fin 3 → H[2,K[i]]) (r : ∀ i, H[1,K[i]]),
      (∀ i k, stokesVelocityOfH2 K[i] (w i) k = navierStokesPartitionCellTest P i (uh k)) ∧
      (∀ i, weakDeriv (r i) 0 = navierStokesPartitionCellL2 P i ph) ∧
      ∀ (v : StokesVelocity Ω) (q : StokesPressure Ω), D v = 0 →
        navierStokesStokesForm Ω ν (u - uh) (p - ph) v q +
          convectionDifference Ω A uh (u - uh) v =
          navierStokesTetrahedronFacetResidual M ν f w r v q + ℓN v := by
  obtain ⟨w, r, hwt, hpt⟩ := exists_navierStokesTetrahedronP2P1CellData M uh ph hw hp
  refine ⟨w, r, hwt, hpt, ?_⟩
  intro v q hv
  rw [navierStokesTetrahedronFacetResidual_eq M,
    ← navierStokesPartitionResidual_eq_weak P (navierStokesTetrahedronCellEmbedding M)
    (stokesTetrahedronCellTraceFamily M) A ν f uh v ph q w r hwt hpt]
  have hvel : ν * stokesVelocityForm Ω u v + navierStokesConvection Ω A u u v -
      stokesPressureForm Ω p v = navierStokesLoad Ω f v + ℓN v := hu.2.1 ⟨v, hv⟩
  have hpres := hu.2.2 q
  simp only [navierStokesStokesForm_apply, convectionDifference, add_sub_cancel, map_sub, sub_apply]
  linarith only [hvel, hpres]

end

end ElmanSilvesterWathen.Chapter08
