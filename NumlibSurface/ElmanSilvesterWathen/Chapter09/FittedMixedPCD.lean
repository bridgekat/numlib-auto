/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.MMatrix
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedMixedPCDBasis
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedPCDOutletGeometry

/-!
# Mixed rectangular pressure convection–diffusion matrices

The auxiliary pressure takes homogeneous Dirichlet data on the open
velocity outlet. The complementary boundary is Neumann for diffusion
and conservative Robin for convection–diffusion. The underlying
Taylor–Hood pressure coefficients retain all the physical nodal indices.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 EuclideanSpace Matrix MeasureTheory Module Set
  SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" R "]" => SobolevEuclidean 2 1 2 (PoissonRectangle.cell R)
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)

local instance fittedMixedPCDMatrixMeasureFinite (R : PoissonRectangle) : IsFiniteMeasure μ[R] :=
  (B[R]).isFiniteMeasure_volume_restrict

/-- Fit the closure of the fixed open outlet by whole fine sides. The
physical open and closed versions give the same essential trace. -/
theorem fittedPCDOutlet_subinterval (R : PoissonRectangle) {I : Type*}
    (M : PoissonRectangleQ1Mesh R.cell I) (k : Fin 2) (upper : Bool)
    {a b : ℝ} (ha : R.coordLower (k + 1) ≤ a) (hab : a < b)
    (hb : b ≤ R.coordUpper (k + 1))
    (hfit : stokesRectangleEssentialBoundaryFitted M
      (closure (stokesRectangleOutletSubinterval R k upper a b))) :
    FittedPCDOutlet M (stokesRectangleOutletSubinterval R k upper a b) := by
  obtain ⟨hfrontier, hpos, hae⟩ :=
    stokesRectangleOutletSubinterval_surfaceFitting R k upper ha hab hb
  exact ⟨measurableSet_stokesRectangleOutletSubinterval R k upper a b,
    hfrontier, hpos.ne', hae, hfit⟩

private theorem rectangle_compactVolumeInclusion (R : PoissonRectangle) :
    IsCompactEmbedding (poissonVolumeValue : H[R] →L[ℝ] poissonL2 R.cell).toLinearMap := by
  have hb := (B[R]).isBounded
  have hc := SobolevEuclidean.isCompactEmbedding_toLp_self_of_isSobolevExtensionDomain
    (p := (2 : NNReal)) (R.isLipschitzDomain_cell.isSobolevExtensionDomain_two hb)
    hb.measure_lt_top.ne
  rw [toLpₗ_self] at hc
  exact hc

/-- The fixed outlet gives a pressure Poincaré constant uniform over all
discrete meshes. It controls the full Sobolev norm by the gradient norm. -/
theorem exists_fittedMixedPCD_pressure_poincare (R : PoissonRectangle) {Γ : Set V}
    (hΓ : (B[R]).σ Γ ≠ 0) :
    ∃ C > 0, ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u := by
  obtain ⟨C, hC, hP⟩ := proposition_1_6 T[R] hΓ R.convex_cell.isPreconnected
    (rectangle_compactVolumeInclusion R)
  exact ⟨C, hC, fun u hu => (hP u hu).2⟩

section Assembly

variable {R : PoissonRectangle} {I : Type*} [Fintype I]
  {M : PoissonRectangleQ1Mesh R.cell I} {Γ : Set V} (hfit : FittedPCDOutlet M Γ)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local instance fittedMixedPCDFreeDecidable :
    DecidablePred (fun i : M.Vertex => i.val ∉ closure Γ) :=
  Classical.decPred _

local instance fittedMixedPCDVertexDecidableEq : DecidableEq M.Vertex := Classical.decEq _

local notation "J" => fittedMixedPCDFreeVertex M Γ
local notation "φ" => fittedMixedPCDPressureBasis M Γ hfit
local notation "W" => Lp V ⊤ μ[R]

private def fittedMixedPCDShape (i : J) : pcdPressureTestSpace T[R] Γ :=
  ⟨φ i, (φ i).property.2⟩

/-- The auxiliary pressure mass is the physical volume Gram matrix. -/
def fittedMixedPCDMass : Matrix J J ℝ :=
  poissonMassMatrix φ

set_option maxHeartbeats 1500000 in
-- The assembled mass pairs volume carriers of the Sobolev basis functions.
/-- The auxiliary mass is the principal compression of the original
ungauged Taylor–Hood pressure mass, in the inherited nodal ordering. -/
theorem fittedMixedPCDMass_eq_submatrix :
    fittedMixedPCDMass hfit =
      (stokesPressureMass (fun i =>
        (stokesFittedTaylorHoodFullPressureBasis M i : StokesPressure R.cell))).submatrix
          Subtype.val Subtype.val := by
  ext i j
  simp only [fittedMixedPCDMass, poissonMassMatrix, SesqForm.gramMatrix_apply,
    innerSL_apply_apply, Matrix.submatrix_apply, stokesPressureMass, Matrix.of_apply,
    fittedMixedPCDPressureBasis_volume]
  exact real_inner_comm _ _

/-- The pressure Laplacian of (9.17) has the same outlet essential
test space, with homogeneous Neumann data on the complement. -/
def fittedMixedPCDLaplacian : Matrix J J ℝ :=
  pcdMixedLaplacianMatrix T[R] Γ (fittedMixedPCDShape hfit)

/-- The pressure Oseen block of (9.36)–(9.37) uses conservative Robin
flux on the complement through its weak conservative form. -/
def fittedMixedPCDOseen (ν : ℝ) (w : W) : Matrix J J ℝ :=
  pcdMixedOseenMatrix T[R] Γ ν w (fittedMixedPCDShape hfit)

/-- Physical row-test, column-trial entries. The derivative in the
conservative convection term acts on the row test. -/
theorem fittedMixedPCDOseen_apply (ν : ℝ) (w : W) (i j : J) :
    fittedMixedPCDOseen hfit ν w i j =
      ν * fittedMixedPCDLaplacian hfit i j -
        ∫ x, ⟪w x, gradFn (φ i : H[R]) x⟫_ℝ * fn (φ j : H[R]) x ∂μ[R] :=
  pcdMixedOseenMatrix_apply T[R] Γ ν w (fittedMixedPCDShape hfit) i j

set_option maxHeartbeats 2500000 in
-- Convert the finite sums of basis vectors into the physical pressure expansion.
/-- Coefficient contraction gives the exact physical mixed Oseen pairing. -/
theorem fittedMixedPCDOseen_bilinear (ν : ℝ) (w : W) (p q : J → ℝ) :
    q ⬝ᵥ (fittedMixedPCDOseen hfit ν w *ᵥ p) =
      pcdPressureConservativeForm R.cell ν w
        ((φ).equivFun.symm p : H[R]) ((φ).equivFun.symm q : H[R]) := by
  have hsum (v : J → ℝ) : (∑ i, v i • (φ i : H[R])) = ((φ).equivFun.symm v : H[R]) := by
    have h := congrArg Subtype.val ((φ).sum_equivFun ((φ).equivFun.symm v))
    simpa only [Submodule.coe_sum, Submodule.coe_smul, LinearEquiv.apply_symm_apply] using h
  rw [fittedMixedPCDOseen, pcdMixedOseenMatrix_bilinear]
  change pcdPressureConservativeForm R.cell ν w
    (∑ i, p i • (φ i : H[R])) (∑ i, q i • (φ i : H[R])) = _
  rw [hsum p, hsum q]

/-- The mixed Laplacian is positive definite once the physical
positive-measure outlet removes the constant. -/
theorem fittedMixedPCDLaplacian_posDef : (fittedMixedPCDLaplacian hfit).PosDef :=
  pcdMixedLaplacianMatrix_posDef T[R] hfit.measure_ne_zero R.convex_cell.isPreconnected
    (rectangle_compactVolumeInclusion R) inf_le_right φ

set_option maxHeartbeats 3000000 in
-- Apply the continuous convection estimate to the inherited Sobolev shape.
/-- For a wind bounded in physical volume, the exact matrix energy is
bounded below with coefficient $\nu-C\|w\|_\infty$ in the gradient seminorm. -/
theorem fittedMixedPCDOseen_energy {C : ℝ}
    (hC : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u)
    (ν : ℝ) (w : W) (p : J → ℝ) :
    (ν - C * ‖w‖) * gradNorm ((φ).equivFun.symm p : H[R]) ^ 2 ≤
      p ⬝ᵥ (fittedMixedPCDOseen hfit ν w *ᵥ p) := by
  let u : H[R] := (φ).equivFun.symm p
  have hu : u ∈ pcdPressureTestSpace T[R] Γ := ((φ).equivFun.symm p).property.2
  have hV : ‖poissonVolumeValue u‖ ≤ C * gradNorm u :=
    (norm_fnL_apply_le u).trans (hC u hu)
  have hconv : Chapter06.convectionForm R.cell w u u ≤ C * ‖w‖ * gradNorm u ^ 2 := calc
    _ ≤ |Chapter06.convectionForm R.cell w u u| := le_abs_self _
    _ ≤ ‖w‖ * gradNorm u * ‖poissonVolumeValue u‖ := Chapter06.abs_convectionForm_le _ _ _ _
    _ ≤ ‖w‖ * gradNorm u * (C * gradNorm u) :=
      mul_le_mul_of_nonneg_left hV (mul_nonneg (norm_nonneg _) (gradNorm_nonneg _))
    _ = _ := by ring
  rw [fittedMixedPCDOseen_bilinear, pcdPressureConservativeForm_apply]
  change (ν - C * ‖w‖) * gradNorm u ^ 2 ≤ ν * Elliptic.dirichletForm R.cell u u -
    Chapter06.convectionForm R.cell w u u
  rw [Elliptic.dirichletForm_self_eq_gradNorm_sq, sub_mul]
  exact sub_le_sub_left hconv _

set_option maxHeartbeats 3200000 in
-- Nonzero coefficients give positive Sobolev norm and hence positive gradient norm.
/-- For a fixed outlet and viscosity, the condition $C\|w\|_\infty<\nu$
ensures strict accretivity and invertibility on every fitted mesh. -/
theorem fittedMixedPCDOseen_isUnit {C ν : ℝ}
    (hC : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u)
    (w : W) (hw : C * ‖w‖ < ν) : IsUnit (fittedMixedPCDOseen hfit ν w) := by
  classical
  apply isUnit_of_forall_dotProduct_mulVec_pos
  intro p hp
  let q := (φ).equivFun.symm p
  have hq : q ≠ 0 := fun h => hp ((φ).equivFun.symm.injective (h.trans (map_zero _).symm))
  have hnorm : 0 < ‖(q : H[R])‖ := norm_pos_iff.mpr fun h => hq (Subtype.ext h)
  have hgrad : 0 < gradNorm (q : H[R]) := by
    have h₀ := gradNorm_nonneg (q : H[R])
    by_contra! h
    have hz := le_antisymm h h₀
    have hh := hC (q : H[R]) q.property.2
    rw [hz, mul_zero] at hh
    exact (not_lt_of_ge hh) hnorm
  exact (mul_pos (sub_pos.mpr hw) (sq_pos_of_pos hgrad)).trans_le
    (fittedMixedPCDOseen_energy hfit hC ν w p)

end Assembly

section FullIndex

variable {R : PoissonRectangle} {I : Type*} [Finite I]
  {M : PoissonRectangleQ1Mesh R.cell I} {Γ : Set V}

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

open Classical in
/-- A full pressure action that consists solely of restriction, auxiliary
application, and extension through the free index cannot be invertible. -/
theorem fittedMixedPCD_factor_through_free_not_isUnit (hfit : FittedPCDOutlet M Γ)
    (L : Matrix M.Vertex (fittedMixedPCDFreeVertex M Γ) ℝ)
    (S : Matrix (fittedMixedPCDFreeVertex M Γ) M.Vertex ℝ) : ¬ IsUnit (L * S) := by
  classical
  intro h
  have hr : (L * S).rank ≤ Fintype.card (fittedMixedPCDFreeVertex M Γ) :=
    (rank_mul_le_left L S).trans (rank_le_card_width L)
  exact (not_le_of_gt (fittedMixedPCD_freeVertex_card_lt M Γ hfit))
    ((rank_of_isUnit (L * S) h).symm ▸ hr)

end FullIndex

end
end ElmanSilvesterWathen.Chapter09
