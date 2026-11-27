/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.FiniteElement.AffineNodalSobolev
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section04
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickDiscontinuousAffineCenter

/-! # The physical mixed Navier–Stokes residual on affine brick meshes -/

namespace ElmanSilvesterWathen.Chapter08

open Approximation Chapter01 Chapter03 EuclideanSpace Filter MeasureTheory Set
open SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3
local notation "H[" k "," G "]" => SobolevEuclidean 3 k 2 G
local notation "μ[" G "]" => volume.restrict (G : Set V)

variable {Ω : Opens (FlowSpace 3)} {I : Type*} (M : PoissonBrickMesh Ω I)
local notation "K[" i "]" => M.partition.cell i

/-- The physical open bricks cover their domain up to the negligible mesh skeleton. -/
def navierStokesBrickPartition [Finite I] : StokesElementPartition Ω I where
  cell := M.partition.cell
  cell_le := M.partition.cell_le
  cover := M.partition.iUnion_cell_ae_eq
  disjoint := fun _ _ h => (M.partition.cell_disjoint h).aedisjoint

local notation "P" => navierStokesBrickPartition M

/-- An affine image of the reference cube has the scalar Sobolev embedding
needed for the square-integrable convection product on the physical cell. -/
def navierStokesBrickCellEmbedding (i : I) : NavierStokesL4Embedding K[i] := by
  apply NavierStokesL4Embedding.ofExtensionThree
  refine (EuclideanSpace.isSobolevExtensionDomainAll_axisBox (d := 3)
    (fun _ => -1) (fun _ => 1) (fun _ => by norm_num)).of_image_affine
      (M.linear i) (M.origin i) (poissonAffineBrick_image (M.linear i) (M.origin i)) 2

private theorem brickShape_contDiff (i : I) (a : Fin 3 → Fin 3) :
    ContDiff ℝ 2 ((M.nodalAssembly poissonQ2BrickFamily).shape i a) := by
  change ContDiff ℝ 2 (poissonQ2BrickFamily.shape (M.linear i) (M.origin i) a)
  unfold PoissonBrickNodalFamily.shape TensorLagrange.shape
  exact contDiff_prod fun j _ =>
    (Polynomial.contDiff_eval _ _).comp ((EuclideanSpace.proj j : V →L[ℝ] ℝ).contDiff.comp
      ((M.linear i).symm.contDiff.comp (contDiff_id.sub contDiff_const)))

private theorem brickPressure_contDiff (i : I) (c : Option (Fin 3) → ℝ) :
    ContDiff ℝ 1 (stokesBrickAffinePressure M i c) := by
  unfold stokesBrickAffinePressure
  apply ContDiff.sum
  intro d _
  cases d with
  | none =>
    change ContDiff ℝ 1 (fun _ : V => c none * 1)
    exact contDiff_const
  | some j =>
    exact (show ContDiff ℝ 1 (fun _ : V => c (some j)) from contDiff_const).mul
      ((EuclideanSpace.proj j : V →L[ℝ] ℝ).contDiff.comp
        ((M.linear i).symm.contDiff.comp (contDiff_id.sub contDiff_const)))

set_option maxHeartbeats 2100000 in
-- The cellwise representatives belong to independent H² and H¹ spaces.
/-- The physical triquadratic velocity and discontinuous affine pressure have
the broken Sobolev representatives used in the local strong residuals. -/
theorem exists_navierStokesBrickQ2PMinusOneCellData [Finite I]
    (uh : StokesVelocity Ω) (ph : StokesPressure Ω)
    (hw : ∀ k, uh k ∈ LinearMap.range
      ((M.nodalAssembly poissonQ2BrickFamily).sobolevInterpolate (by decide) 2))
    (hp : ph ∈ stokesBrickPMinusOne M) :
    ∃ (w : ∀ i, Fin 3 → H[2,K[i]]) (p : ∀ i, H[1,K[i]]),
      (∀ i k, stokesVelocityOfH2 K[i] (w i) k = navierStokesPartitionCellTest P i (uh k)) ∧
      ∀ i, weakDeriv (p i) 0 = navierStokesPartitionCellL2 P i ph := by
  classical
  choose g hg using hw
  choose c hc using (mem_stokesBrickPMinusOne_iff M ph).mp hp
  let E := M.nodalAssembly poissonQ2BrickFamily
  let u (i : I) (k : Fin 3) := nodalInterp (E.node i) (E.shape i) (g k)
  have hs (i : I) (k : Fin 3) : ContDiff ℝ 2 (u i k) := by
    unfold u nodalInterp
    exact ContDiff.sum fun a _ => (brickShape_contDiff M i a).smul contDiff_const
  have hb (i : I) : Bornology.IsBounded (K[i] : Set V) := M.bounded.subset (M.cell_le i)
  have hv (i : I) (k : Fin 3) : ∃ z : H[2,K[i]], fn z =ᵐ[μ[K[i]]] u i k :=
    (((hs i k).memSobolev_of_isBounded (hb i) 2).memSobolevMultiIndex
      (b := (basisFun (Fin 3) ℝ).toBasis)).exists_sobolevMultiIndex
  have hq (i : I) : ∃ z : H[1,K[i]], fn z =ᵐ[μ[K[i]]] stokesBrickAffinePressure M i (c i) :=
    (((brickPressure_contDiff M i (c i)).memSobolev_of_isBounded (hb i) 2).memSobolevMultiIndex
      (b := (basisFun (Fin 3) ℝ).toBasis)).exists_sobolevMultiIndex
  choose wT hwT using hv
  choose pT hpT using hq
  refine ⟨wT, pT, ?_, ?_⟩
  · intro i k
    apply ext_of_fn_ae_eq
    rw [stokesVelocityOfH2_fn]
    have ha := E.fn_sobolevInterpolate (by decide) 2 (g k)
    rw [hg k] at ha
    have hmem : μ[K[i]] ≤ μ[Ω] := Measure.restrict_mono (M.cell_le i) le_rfl
    have hcell : E.interpolate (g k) =ᵐ[μ[K[i]]] u i k := by
      filter_upwards [ae_restrict_mem (K[i]).isOpen.measurableSet] with x hx
      exact E.interpolate_eqOn (g k) i (subset_closure hx)
    exact (hwT i k).trans (hcell.symm.trans
      ((ha.filter_mono (ae_mono hmem)).symm.trans (fn_restrictL (M.cell_le i) (uh k)).symm))
  · intro i
    apply Lp.ext
    exact (hpT i).trans ((hc i).symm.trans
      (Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) ph).symm)

variable [Fintype I]

set_option maxHeartbeats 2200000 in
-- Retain both weak rows and the natural load on the physical global test space.
/-- Equation (8.63) on fitted affine bricks for the physical Q₂–P₋₁
trial fields. Each open cell contributes its volume residual and outward
traction. The prescribed natural load remains on the ambient trace class. -/
theorem equation_8_63_affine_bricks
    (A : NavierStokesL4Embedding Ω) {ν : ℝ} (f : Fin 3 → StokesPressure Ω)
    {σ : Measure V} (D : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ)
    {gD : StokesBoundaryValues σ} (ℓN : StokesVelocity Ω →L[ℝ] ℝ)
    {u : StokesVelocity Ω} {p : StokesPressure Ω}
    (hu : IsWeakNavierStokesForLoad Ω A D gD ν (navierStokesLoad Ω f + ℓN) u p)
    {BT : ∀ i, BoundaryData K[i]} (T : ∀ i, (BT i).TraceFamily)
    (uh : StokesVelocity Ω) (ph : StokesPressure Ω)
    (hw : ∀ k, uh k ∈ LinearMap.range
      ((M.nodalAssembly poissonQ2BrickFamily).sobolevInterpolate (by decide) 2))
    (hp : ph ∈ stokesBrickPMinusOne M) :
    ∃ (wT : ∀ i, Fin 3 → H[2,K[i]]) (pT : ∀ i, H[1,K[i]]),
      (∀ i k, stokesVelocityOfH2 K[i] (wT i) k = navierStokesPartitionCellTest P i (uh k)) ∧
      (∀ i, weakDeriv (pT i) 0 = navierStokesPartitionCellL2 P i ph) ∧
      ∀ (v : StokesVelocity Ω) (q : StokesPressure Ω), D v = 0 →
        navierStokesStokesForm Ω ν (u - uh) (p - ph) v q +
          convectionDifference Ω A uh (u - uh) v =
          navierStokesPartitionResidual P (navierStokesBrickCellEmbedding M) T ν f wT pT v q +
            ℓN v := by
  obtain ⟨wT, pT, hwt, hpt⟩ := exists_navierStokesBrickQ2PMinusOneCellData M uh ph hw hp
  refine ⟨wT, pT, hwt, hpt, ?_⟩
  intro v q hv
  rw [← navierStokesPartitionResidual_eq_weak P (navierStokesBrickCellEmbedding M) T
    A ν f uh v ph q wT pT hwt hpt]
  have hvel : ν * stokesVelocityForm Ω u v + navierStokesConvection Ω A u u v -
      stokesPressureForm Ω p v = navierStokesLoad Ω f v + ℓN v := hu.2.1 ⟨v, hv⟩
  have hpres := hu.2.2 q
  simp only [navierStokesStokesForm_apply, convectionDifference, add_sub_cancel, map_sub, sub_apply]
  linarith only [hvel, hpres]

end

end ElmanSilvesterWathen.Chapter08
