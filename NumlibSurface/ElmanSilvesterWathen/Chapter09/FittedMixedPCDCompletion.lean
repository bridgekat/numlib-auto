/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedEnclosedPCDPressure
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedMixedPCD

/-!
# Full pressure coordinates for the fitted mixed PCD factors

The auxiliary blocks occupy the free principal blocks. A separate
diagonal action on the eliminated pressure vertices produces a full
invertible preconditioner using the original physical pressure mass.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 EuclideanSpace Matrix MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" R "]" => SobolevEuclidean 2 1 2 (PoissonRectangle.cell R)
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)

local instance mixedPCDCompletionMeasureFinite (R : PoissonRectangle) : IsFiniteMeasure μ[R] :=
  (B[R]).isFiniteMeasure_volume_restrict

variable {R : PoissonRectangle} {I : Type*}
  (M : PoissonRectangleQ1Mesh R.cell I) (Γ : Set V)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local instance fittedMixedPCDCompletionFreeDecidable :
    DecidablePred (fun i : M.Vertex => i.val ∉ closure Γ) :=
  Classical.decPred _

local instance fittedMixedPCDCompletionVertexDecidableEq : DecidableEq M.Vertex := Classical.decEq _

local notation "J" => fittedMixedPCDFreeVertex M Γ

/-- The complementary full pressure coordinates are precisely the
vertices eliminated by the auxiliary essential condition. -/
abbrev fittedMixedPCDOutletVertex := {i : M.Vertex // ¬ (i.val ∉ closure Γ)}

local notation "J₀" => fittedMixedPCDOutletVertex M Γ

private def fittedMixedPCDIndexEquiv : J ⊕ J₀ ≃ M.Vertex := by
  exact Equiv.sumCompl fun i : M.Vertex => i.val ∉ closure Γ

@[simp] private theorem fittedMixedPCDIndexEquiv_inl (i : J) :
    fittedMixedPCDIndexEquiv M Γ (.inl i) = i.val := by
  rfl

@[simp] private theorem fittedMixedPCDIndexEquiv_inr (i : J₀) :
    fittedMixedPCDIndexEquiv M Γ (.inr i) = i.val := by
  rfl

private abbrev fullIndex : J ⊕ J₀ ≃ M.Vertex := fittedMixedPCDIndexEquiv M Γ

/-- Extend an auxiliary coefficient array into the original pressure
ordering by keeping the free entries and setting the outlet entries to zero. -/
def fittedMixedPCDZeroExtend (p : J → ℝ) (i : M.Vertex) : ℝ :=
  if h : i.val ∉ closure Γ then p ⟨i, h⟩ else 0

/-- A full-coordinate completion of an auxiliary pressure factor.
The complementary block is a separately prescribed scalar multiple
of the identity, and both cross blocks are zero. -/
def fittedMixedPCDComplete (A : Matrix J J ℝ) (s : ℝ) : Matrix M.Vertex M.Vertex ℝ := by
  exact Matrix.reindex (fullIndex M Γ) (fullIndex M Γ) (fromBlocks A 0 0 (s • 1))

/-- The free principal block is the assembled auxiliary factor. -/
theorem fittedMixedPCDComplete_submatrix (A : Matrix J J ℝ) (s : ℝ) :
    (fittedMixedPCDComplete M Γ A s).submatrix Subtype.val Subtype.val = A := by
  ext i j
  change fromBlocks A 0 0 (s • 1) ((fullIndex M Γ).symm i.val) ((fullIndex M Γ).symm j.val) = _
  have h (v : J) : (fullIndex M Γ).symm v.val = .inl v :=
    (Equiv.symm_apply_eq _).mpr (fittedMixedPCDIndexEquiv_inl M Γ v).symm
  rw [h i, h j]
  rfl

/-- The outlet principal block is exactly the prescribed diagonal action. -/
theorem fittedMixedPCDComplete_outlet_submatrix (A : Matrix J J ℝ) (s : ℝ) :
    (fittedMixedPCDComplete M Γ A s).submatrix
      (fun i : J₀ => i.val) (fun j : J₀ => j.val) = s • 1 := by
  ext i j
  change fromBlocks A 0 0 (s • 1) ((fullIndex M Γ).symm i.val) ((fullIndex M Γ).symm j.val) = _
  have h (v : J₀) : (fullIndex M Γ).symm v.val = .inr v :=
    (Equiv.symm_apply_eq _).mpr (fittedMixedPCDIndexEquiv_inr M Γ v).symm
  rw [h i, h j]
  rfl

/-- An invertible free pressure factor and a strictly positive outlet
diagonal give an invertible matrix in the full ordering. -/
theorem fittedMixedPCDComplete_isUnit [Finite I] (A : Matrix J J ℝ) (hA : IsUnit A)
    {s : ℝ} (hs : 0 < s) : IsUnit (fittedMixedPCDComplete M Γ A s) := by
  have hD : (s • (1 : Matrix J₀ J₀ ℝ)).PosDef := Matrix.PosDef.one.smul hs
  exact ((isUnit_fromBlocks_zero₂₁ (B := (0 : Matrix J J₀ ℝ))).mpr ⟨hA, hD.isUnit⟩).map
    (Matrix.reindexRingEquiv ℝ (fullIndex M Γ))

private theorem fittedMixedPCDComplete_smul (A : Matrix J J ℝ) (s t : ℝ) :
    fittedMixedPCDComplete M Γ (s • A) (s * t) = s • fittedMixedPCDComplete M Γ A t := by
  ext i j
  let e := (fullIndex M Γ).symm
  change fromBlocks (s • A) 0 0 ((s * t) • 1) (e i) (e j) =
    s * fromBlocks A 0 0 (t • 1) (e i) (e j)
  cases e i <;> cases e j <;> simp [Matrix.fromBlocks, Matrix.smul_apply, mul_assoc]

set_option maxHeartbeats 2400000 in
-- Transport the coefficient action through the free and outlet index equivalence.
/-- The completed block acts by the auxiliary matrix on the free
coordinates and by the prescribed scalar on the outlet coordinates. -/
theorem fittedMixedPCDComplete_mulVec [Finite I] (A : Matrix J J ℝ) (c : ℝ) (x : M.Vertex → ℝ) :
    (∀ i : J, (fittedMixedPCDComplete M Γ A c *ᵥ x) i.val = (A *ᵥ fun j => x j.val) i) ∧
    ∀ i : J₀, (fittedMixedPCDComplete M Γ A c *ᵥ x) i.val = c * x i.val := by
  let e := fullIndex M Γ
  let G := fromBlocks A 0 0 (c • (1 : Matrix J₀ J₀ ℝ))
  have hre (i : J ⊕ J₀) :
      (fittedMixedPCDComplete M Γ A c *ᵥ x) (e i) = (G *ᵥ (x ∘ e)) i := by
    unfold Matrix.mulVec dotProduct
    change (∑ j, G (e.symm (e i)) (e.symm j) * x j) = _
    rw [e.symm_apply_apply]
    exact (Fintype.sum_equiv e _ _ fun j => by rw [e.symm_apply_apply]; rfl).symm
  have hsum : x ∘ e = Sum.elim (fun i : J => x i.val) (fun i : J₀ => x i.val) := by
    funext i
    cases i <;> rfl
  constructor
  · intro i
    have h := hre (Sum.inl i)
    rw [hsum, show G = _ from rfl, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      zero_mulVec, add_zero] at h
    exact h
  · intro i
    have h := hre (Sum.inr i)
    rw [hsum, show G = _ from rfl, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr] at h
    rw [show e (Sum.inr i) = i.val from fittedMixedPCDIndexEquiv_inr M Γ i] at h
    simpa only [zero_mulVec, zero_add, smul_mulVec, one_mulVec, Sum.elim_inr, Pi.smul_apply,
      smul_eq_mul] using h

set_option maxHeartbeats 2900000 in
-- The eliminated outlet block is exactly viscosity times the completed diffusion.
/-- The completed transport correction is the zero extension of the free
diffusion solve with the conservative pressure transport row. -/
theorem fittedMixedPCDComplete_transport_mulVec [Finite I]
    (A F : Matrix J J ℝ) (hA : IsUnit A) (ν : ℝ) (x : M.Vertex → ℝ) :
    let L := fittedMixedPCDComplete M Γ A 1
    let G := fittedMixedPCDComplete M Γ F ν
    (L⁻¹ * (G - ν • L)) *ᵥ x =
      fittedMixedPCDZeroExtend M Γ (A⁻¹ *ᵥ ((F - ν • A) *ᵥ fun i => x i.val)) := by
  intro L G
  let r : J → ℝ := fun i => x i.val
  let z := A⁻¹ *ᵥ ((F - ν • A) *ᵥ r)
  let y := fittedMixedPCDZeroExtend M Γ z
  have hz : A *ᵥ z = (F - ν • A) *ᵥ r := mulVec_nonsing_inv_mulVec hA _
  have hL := fittedMixedPCDComplete_isUnit M Γ A hA zero_lt_one
  have hrow (i : M.Vertex) :
      ((G - ν • L) *ᵥ x) i = (G *ᵥ x) i - ν * (L *ᵥ x) i := by
    rw [sub_mulVec, smul_mulVec]
    rfl
  change (L⁻¹ * (G - ν • L)) *ᵥ x = y
  rw [← mulVec_mulVec]
  apply nonsing_inv_mulVec_eq hL
  have hAx := fittedMixedPCDComplete_mulVec M Γ A 1 x
  have hAy := fittedMixedPCDComplete_mulVec M Γ A 1 y
  have hFx := fittedMixedPCDComplete_mulVec M Γ F ν x
  have hy (i : J) : y i.val = z i := dite_eq_left i.property
  funext i
  by_cases hi : i.val ∉ closure Γ
  · let j : J := ⟨i, hi⟩
    change (L *ᵥ y) j.val = ((G - ν • L) *ᵥ x) j.val
    rw [hrow j.val]
    rw [hAy.1 j, show (fun i : J => y i.val) = z from funext hy, hFx.1 j, hAx.1 j, hz,
      sub_mulVec, smul_mulVec]
    rfl
  · let j : J₀ := ⟨i, hi⟩
    change (L *ᵥ y) j.val = ((G - ν • L) *ᵥ x) j.val
    rw [hrow j.val]
    rw [hAy.2 j, hFx.2 j, hAx.2 j, show y j.val = 0 from dite_eq_right hi]
    ring

variable [Fintype I] {M Γ} (hfit : FittedPCDOutlet M Γ)

set_option maxHeartbeats 3000000 in
-- The auxiliary Sobolev and full volume bases use different ambient submodules.
/-- The zero extension gives exactly the auxiliary Sobolev pressure's
volume value in the original Taylor–Hood coordinates. -/
theorem fittedMixedPCDZeroExtend_volume (p : J → ℝ) :
    let b := fittedMixedPCDPressureBasis M Γ hfit
    let ψ := stokesFittedTaylorHoodFullPressureBasis M
    (ψ.equivFun.symm (fittedMixedPCDZeroExtend M Γ p) : StokesPressure R.cell) =
      poissonVolumeValue (b.equivFun.symm p : H[R]) := by
  intro b ψ
  let z := fittedMixedPCDZeroExtend M Γ p
  have hfull : (∑ i, z i • (ψ i : StokesPressure R.cell)) =
      (ψ.equivFun.symm z : StokesPressure R.cell) := by
    have h := congrArg Subtype.val (ψ.sum_equivFun (ψ.equivFun.symm z))
    simpa only [Submodule.coe_sum, Submodule.coe_smul, LinearEquiv.apply_symm_apply] using h
  have haux : (∑ i : J, p i • (ψ i.val : StokesPressure R.cell)) =
      poissonVolumeValue (b.equivFun.symm p : H[R]) := by
    have h := congrArg (fun u : fittedMixedPCDPressureSpace M Γ => poissonVolumeValue (u : H[R]))
      (b.sum_equivFun (b.equivFun.symm p))
    simpa only [Submodule.coe_sum, Submodule.coe_smul, LinearEquiv.apply_symm_apply,
      map_sum, map_smul, b, ψ, fittedMixedPCDPressureBasis_volume] using h
  have hind : (∑ i : J ⊕ J₀, z (fullIndex M Γ i) •
      (ψ (fullIndex M Γ i) : StokesPressure R.cell)) =
      ∑ i, z i • (ψ i : StokesPressure R.cell) :=
    Fintype.sum_equiv (fullIndex M Γ) _ _ fun _ => rfl
  rw [← hfull, ← hind, Fintype.sum_sum_type]
  simp only [fittedMixedPCDIndexEquiv_inl, fittedMixedPCDIndexEquiv_inr]
  have h₁ (i : J) : z i.val = p i := dite_eq_left i.property
  have h₂ (i : J₀) : z i.val = 0 := dite_eq_right i.property
  simpa only [h₁, h₂, zero_smul, Finset.sum_const_zero, add_zero] using haux

local notation "W" => Lp V ⊤ μ[R]

/-- A full pressure PCD action with the original Taylor–Hood volume
mass. The diffusion and Oseen factors use the actual auxiliary blocks
with outlet diagonals one and viscosity, respectively. -/
def fittedMixedPCDFullPreconditioner (ν : ℝ) (w : W) : Matrix M.Vertex M.Vertex ℝ := by
  exact pressureConvectionDiffusionPreconditioner
    (pcdPressureMass R.cell (poissonQ1MassBasis M))
    (fittedMixedPCDComplete M Γ (fittedMixedPCDOseen hfit ν w) ν)
    (fittedMixedPCDComplete M Γ (fittedMixedPCDLaplacian hfit) 1)

local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R

/-- This completed pressure action is invertible on all original
coefficients under the viscosity-relative bounded wind condition. -/
theorem fittedMixedPCDFullPreconditioner_isUnit {C ν : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u)
    (w : W) (hw : C * ‖w‖ < ν) : IsUnit (fittedMixedPCDFullPreconditioner hfit ν w) := by
  have hν := (mul_nonneg hC₀ (norm_nonneg w)).trans_lt hw
  have hQ := (pcdPressureMass_posDef (poissonQ1MassBasis M)).isUnit
  have hF := fittedMixedPCDComplete_isUnit M Γ (fittedMixedPCDOseen hfit ν w)
    (fittedMixedPCDOseen_isUnit hfit hC w hw) hν
  have hA := fittedMixedPCDComplete_isUnit M Γ (fittedMixedPCDLaplacian hfit)
    (fittedMixedPCDLaplacian_posDef hfit).isUnit zero_lt_one
  exact (hQ.mul (Matrix.isUnit_nonsing_inv_iff.mpr hF)).mul hA

private theorem fittedMixedPCDOseen_zeroWind (ν : ℝ) :
    fittedMixedPCDOseen hfit ν (0 : W) = ν • fittedMixedPCDLaplacian hfit := by
  ext i j
  rw [fittedMixedPCDOseen_apply, Matrix.smul_apply, smul_eq_mul]
  have h : (∫ x, ⟪(0 : W) x, gradFn
      (fittedMixedPCDPressureBasis M Γ hfit i : H[R]) x⟫_ℝ *
      fn (fittedMixedPCDPressureBasis M Γ hfit j : H[R]) x ∂μ[R]) = 0 := by
    rw [← integral_zero (μ := μ[R]) (α := V) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero (E := V) (p := ⊤) (μ := μ[R])] with x hx
    change (0 : W) x = 0 at hx
    change ⟪(0 : W) x, gradFn _ x⟫_ℝ * fn _ x = (0 : ℝ)
    rw [hx, inner_zero_left, zero_mul]
  rw [h, sub_zero]

/-- At zero wind the full completion is the physical Taylor–Hood
pressure mass scaled by the reciprocal of viscosity. -/
theorem fittedMixedPCDFullPreconditioner_zeroWind {ν : ℝ} (hν : 0 < ν) :
    fittedMixedPCDFullPreconditioner hfit ν (0 : W) =
      ν⁻¹ • (stokesFittedTaylorHoodFullMatrices M).pressureMass := by
  let A := fittedMixedPCDComplete M Γ (fittedMixedPCDLaplacian hfit) 1
  have hA : IsUnit A := fittedMixedPCDComplete_isUnit M Γ _
    (fittedMixedPCDLaplacian_posDef hfit).isUnit zero_lt_one
  have hF : fittedMixedPCDComplete M Γ (fittedMixedPCDOseen hfit ν (0 : W)) ν = ν • A := by
    rw [fittedMixedPCDOseen_zeroWind]
    simpa only [mul_one] using fittedMixedPCDComplete_smul M Γ (fittedMixedPCDLaplacian hfit) ν 1
  have hAd := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hinv : (ν • A)⁻¹ = ν⁻¹ • A⁻¹ :=
    Matrix.inv_smul' A (Units.mk0 ν hν.ne') hAd
  rw [fittedMixedPCDFullPreconditioner, pressureConvectionDiffusionPreconditioner, hF,
    hinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hAd, Matrix.mul_one, fittedPCD_pressure_mass_eq_stokes]

end
end ElmanSilvesterWathen.Chapter09
