/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityLSCWindMomentum
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityInexactGMRES

/-! # A mesh-uniform nodal LSC contraction for bounded cavity winds -/

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter04 Chapter08 Chapter09 Chapter10 Matrix MeasureTheory Module
  Set SobolevMultiIndex TopologicalSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

local notation "V" => FlowSpace 2
local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))


section GMRES

variable {i : Type*} [Fintype i] [DecidableEq i]

/-- A full right preconditioner with an invertible change of residual
coordinates and a contraction of the relaxed operator. -/
def BoussinesqRelaxedRightContraction (K P : Matrix i i ℝ) (ω q : ℝ) : Prop :=
  ∃ Z : Matrix i i ℝ, IsUnit Z ∧ IsUnit P ∧
    ‖1 - ω • boussinesqScaledRightMatrix K P⁻¹ Z‖ ≤ q

/-- The relaxed contraction gives a geometric weighted residual bound for
GMRES applied to the full right-preconditioned operator. -/
theorem BoussinesqRelaxedRightContraction.gmres {K P : Matrix i i ℝ} {ω q : ℝ}
    (h : BoussinesqRelaxedRightContraction K P ω q) :
    ∃ Z : Matrix i i ℝ, IsUnit Z ∧ IsUnit P ∧
      ∀ (b z₀ z : EuclideanSpace ℝ i) (m : ℕ),
        Krylov.IsMinResidualIterate (toEuclideanLin (boussinesqScaledRightMatrix K P⁻¹ Z))
          (toEuclideanLin Z b) z₀ m z →
        let r (x : EuclideanSpace ℝ i) :=
          b - toEuclideanLin K (toEuclideanLin P⁻¹ (toEuclideanLin Z⁻¹ x))
        ‖toEuclideanLin Z (r z)‖ ≤ q ^ m * ‖toEuclideanLin Z (r z₀)‖ := by
  obtain ⟨Z, hZ, hP, hn⟩ := h
  exact ⟨Z, hZ, hP, boussinesq_scaledRight_gmres_relaxed K P⁻¹ Z hn⟩

end GMRES

section Fitted

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
local notation "G" => rectangularCavity L H
local notation "E" => cavityL4Embedding hL hH

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype
attribute [local instance] cavityQ2FreeNodeFintype cavityQ2FreeNodeDecidableEq

private theorem cavityWind_bounded (L H : ℝ) :
    Bornology.IsBounded (rectangularCavity L H : Set V) :=
  (rectangularCavityBoundaryData
    (lt_max_of_lt_right zero_lt_one : 0 < max L 1)
    (lt_max_of_lt_right zero_lt_one : 0 < max H 1)).isBounded.subset
    (fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans_le (le_max_left _ _)⟩,
      ⟨hx.2.1, hx.2.2.trans_le (le_max_left _ _)⟩⟩)

local instance cavityWindVolumeFinite :
    IsFiniteMeasure (volume.restrict (G : Set V)) :=
  isFiniteMeasure_restrict.mpr (cavityWind_bounded L H).measure_lt_top.ne

local instance cavityWindVertexDecidableEq {I : Type}
    (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I) : DecidableEq M.Vertex :=
  Classical.decEq _

section FixedMesh

variable {I : Type} [Finite I] [Nontrivial I]
variable (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I)
  (R : PoissonRectangleSideRefinement M)
  (heating : CavityHeating) (anchor : M.Vertex)

local notation "Xv" => stokesRectangleQ2VelocitySpace M
local notation "Qp" => stokesRectangleQ1MeanZero M
local notation "Xt" => cavityFittedTemperatureSpace M hL hH heating
local notation "φ" => cavityQ2NodalVelocityBasis (I := I) hL hH M R
local notation "ψ" => stokesFittedTaylorHoodPressureBasis M anchor
local notation "χ" => cavityFittedTemperatureBasis M hL hH heating
local notation "υ" => CavityQ2FreeNode M × Fin 2
local notation "τF" => Fin (finrank ℝ Xt)
local notation "B" => mixedStokesDivergence G φ ψ
local notation "T" => cavityQ2NodalLSCWeight hL hH M R

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 600000 in
-- Resolve the three independent block carriers.
set_option maxHeartbeats 8000000 in
-- Use the exact physical mass, no-slip coercivity and both matched wind forms.
/-- The fitted nodal LSC right operator contracts in a sheared residual
norm whenever the physical wind meets the reference momentum bound. -/
theorem cavityQ2Nodal_lsc_boundedWind_of_stiffness_le
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hshape : ∀ i, (M.cells i).aspect ≤ ρ)
    (D : BoussinesqStepData G) (W : EnclosedPCDWind (rectangularCavityBoundaryData hL hH))
    (hw : ∀ i : Fin 2, fn (D.wind i) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x i)
    (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) (hε : 0 ≤ D.diffusivity)
    {a κ : ℝ} (ha : 0 ≤ a) (hκ : 1 ≤ κ)
    (hinv :
      let basis := cavityQ2NodalVelocityBasis (I := I) hL hH M R
      let S := mixedStokesStiffness G basis
      let Q := unsteadyVelocityMass G basis
      ∀ x : CavityQ2FreeNode M × Fin 2 → ℝ, energy S x ≤ a ^ 2 * energy Q x)
    (hstep : D.viscosity * D.step * ((25 / 16) * a ^ 2) ≤ κ / 2 - 25 / 8)
    (hwindBound : D.step * ‖W.toLp‖ * a ≤ (16 * κ)⁻¹) :
    BoussinesqRelaxedRightContraction
      (cavityQ2NodalBoussinesqMatrix hL hH M R heating anchor D)
      (cavityQ2NodalLSCPreconditioner hL hH M R heating anchor D)
      κ⁻¹ (1 - (1 / 2) * κ⁻¹) := by
  let F : Matrix υ υ ℝ := boussinesqVelocityMatrix E D Xv φ
  let Ht : Matrix τF τF ℝ := boussinesqTemperatureMatrix E D Xt χ
  let U : Matrix υ τF ℝ := (D.step / 2) • equation_11_29 Xv Xt φ χ D
  let K := cavityQ2NodalBoussinesqMatrix hL hH M R heating anchor D
  let D₀ : BoussinesqStepData G := { D with wind := 0 }
  let F₀ := boussinesqVelocityMatrix E D₀ Xv φ
  have hF₀ : F₀.PosDef :=
    (boussinesq_zeroWind_blocks_posDef φ χ E D₀ rfl hk hν hε).1
  let tr := rectangularCavity_traceFamily hL hH
  have hd := rectangularCavity_hasSmoothDensity hL hH
  have hFenergy (x : υ → ℝ) (hx : x ≠ 0) : 0 < energy F x :=
    boussinesqVelocityMatrix_quadratic_pos_of_convection_self_eq_zero φ E D hk hν
      (fun u => boussinesqVelocityConvection_enclosed_self E D.wind W tr hd hw u) hx
  have hHt : IsUnit Ht := boussinesqTemperatureMatrix_isUnit Xt χ E D hε hk (fun x => by
    change 0 ≤ x ⬝ᵥ (Matrix.of (fun i k =>
      boussinesqTemperatureConvection G E D.wind (χ k) (χ i)) *ᵥ x)
    rw [boussinesq_basis_form_pair χ (boussinesqTemperatureConvection G E D.wind) x x,
      boussinesqTemperatureConvection_enclosed_self E D.wind W tr hd hw])
  have hB : Function.Injective Bᵀ.mulVec :=
    cavityQ2NodalDivergence_transpose_injective hL hH M R anchor hρ hshape
  have hT : (T).PosDef := posDef_diagonal_iff.mpr fun i =>
    (unsteadyVelocityMass_posDef G φ).diag_pos (i := i)
  have hdiag (x : υ → ℝ) : energy (mixedStokesStiffness G φ) x ≤
      ((25 / 16) * a ^ 2) * energy T x := by
    calc
      _ ≤ a ^ 2 * energy (unsteadyVelocityMass G φ) x := hinv x
      _ ≤ a ^ 2 * ((25 / 16 : ℝ) * energy T x) := mul_le_mul_of_nonneg_left
        (cavityQ2NodalVelocityMass_diagonalBounds hL hH M R x).2 (sq_nonneg _)
      _ = _ := by ring
  obtain ⟨hlo, hhi⟩ := cavityQ2Nodal_zeroWind_momentum_comparison hL hH M R
    D₀ rfl hk hν hdiag hstep
  have hwind (V₀ : Matrix υ υ ℝ) (hV₀ : V₀ᵀ * V₀ = F₀⁻¹) :
      ‖V₀ * (F - F₀) * V₀ᵀ‖ ≤ (16 * κ)⁻¹ :=
    (boussinesqVelocityMatrix_normalizedWind φ E D W hw hk hν ha hinv hF₀ V₀ hV₀).trans
      hwindBound
  obtain ⟨V₀, Q₀, Jt, _, _, hW₀, hP, hnorm⟩ :=
    boussinesq_nodalLSC_shearedRate_of_relativeMomentum F₀ F T B U Ht
      hF₀ hT hHt hB hFenergy (η := 1 / 2) (by norm_num) hκ hlo hhi hwind
  have hK : K = boussinesqSystemMatrix F B U Ht :=
    boussinesqBlockMatrix_eq_systemMatrix E D Xv Qp Xt φ ψ χ
  let Z := boussinesqShearedResidualCoordinates V₀ Q₀ Jt U Ht
  refine ⟨Z, hW₀, hP, ?_⟩
  change ‖1 - κ⁻¹ • boussinesqScaledRightMatrix K _ Z‖ ≤ 1 - (1 / 2) * κ⁻¹
  rw [hK]
  exact hnorm

end FixedMesh

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 600000 in
-- The fitted pressure, velocity and heat indices have independent finite carriers.
set_option maxHeartbeats 14000000 in
-- The same inverse bound controls both the viscous reference and the normalized wind.
/-- **Section 11.3** of [elman2014finite]. On sufficiently fine fitted
shape-regular quasi-uniform cavity meshes, timesteps bounded by a fixed
multiple of the squared mesh size give a common right-GMRES residual
contraction for the actual diagonal-mass LSC preconditioner. The physical
conservative tangential wind may vary with the mesh up to a fixed norm
bound. The heat and buoyancy actions are exact. -/
theorem cavityQ2Nodal_lsc_boundedWind_quadraticStep
    {J : Type} {I : J → Type} [∀ j, Fintype (I j)] [∀ j, Nontrivial (I j)]
    (N : ∀ j, PoissonRectangleQ1Mesh G (I j))
    (R : ∀ j, PoissonRectangleSideRefinement (N j))
    (hshape : definition_1_18 (fun j => (N j).cells)) {δ : ℝ} (hδ : 0 < δ)
    (hquasi : ∀ j i, δ * (N j).meshSize ≤ ((N j).cells i).size)
    {νmax σ ω : ℝ} (hνmax : 0 ≤ νmax) (hσ : 0 ≤ σ) (hω : 0 ≤ ω) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∃ h₀ > 0, ∀ j (heating : CavityHeating) (anchor : (N j).Vertex),
      (N j).meshSize ≤ h₀ →
      ∀ (D : BoussinesqStepData G) (W : EnclosedPCDWind (rectangularCavityBoundaryData hL hH)),
      (∀ i, fn (D.wind i) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x i) →
      ‖W.toLp‖ ≤ ω →
      0 ≤ D.step → D.step ≤ σ * (N j).meshSize ^ 2 →
      0 ≤ D.viscosity → D.viscosity ≤ νmax → 0 ≤ D.diffusivity →
      BoussinesqRelaxedRightContraction
        (cavityQ2NodalBoussinesqMatrix hL hH (N j) (R j) heating anchor D)
        (cavityQ2NodalLSCPreconditioner hL hH (N j) (R j) heating anchor D)
        κ⁻¹ (1 - (1 / 2) * κ⁻¹) := by
  obtain ⟨C, hC, hinv⟩ := cavityQ2NodalVelocity_inverse_family hL hH N R hshape hδ hquasi
  obtain ⟨ρ, hρ⟩ := hshape
  let κ := 25 / 4 + (25 / 8) * (νmax * σ * C ^ 2)
  have hκ : 1 ≤ κ := by
    dsimp only [κ]
    linarith only [show 0 ≤ (25 / 8 : ℝ) * (νmax * σ * C ^ 2) by positivity]
  have hκ₀ : 0 < κ := zero_lt_one.trans_le hκ
  let b := 16 * κ * σ * ω * C
  let h₀ := (1 + b)⁻¹
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hb₀ : 0 < 1 + b := by positivity
  refine ⟨κ, hκ, h₀, inv_pos.mpr hb₀, ?_⟩
  intro j heating anchor hj D W hw hW hk hkMesh hν hνb hε
  let h := (N j).meshSize
  have hh : 0 < h := poissonRectangleMeshSize_pos (N j)
  let a := (25 / 16) * (C / h) ^ 2
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hhSq : h ^ 2 * (C / h) ^ 2 = C ^ 2 := by field_simp
  have hstep : D.viscosity * D.step * a ≤ κ / 2 - 25 / 8 := by
    calc
      _ ≤ (νmax * (σ * h ^ 2)) * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul hνb hkMesh hk hνmax) ha
      _ = (25 / 16) * (νmax * σ * (h ^ 2 * (C / h) ^ 2)) := by dsimp only [a]; ring
      _ = _ := by rw [hhSq]; dsimp only [κ]; ring
  have hwindBound : D.step * ‖W.toLp‖ * (C / h) ≤ (16 * κ)⁻¹ := by
    have hprod : b * h ≤ 1 := by
      calc
        _ ≤ b * h₀ := mul_le_mul_of_nonneg_left hj hb
        _ = b / (1 + b) := by rw [div_eq_mul_inv]
        _ ≤ 1 := (div_le_one hb₀).mpr (le_add_of_nonneg_left zero_le_one)
    have hmatch : (16 * κ) * (σ * ω * C * h) = b * h := by dsimp only [b]; ring
    have hden : 0 < 16 * κ := by positivity
    calc
      _ ≤ ((σ * h ^ 2) * ω) * (C / h) := mul_le_mul_of_nonneg_right
        (mul_le_mul hkMesh hW (norm_nonneg _) (by positivity)) (by positivity)
      _ = σ * ω * C * h := by field_simp [hh.ne']
      _ ≤ _ := by
        have hmul : (16 * κ) * (σ * ω * C * h) ≤ 1 := hmatch.symm ▸ hprod
        simpa only [mul_one] using (le_inv_mul_iff₀ hden).mpr hmul
  exact cavityQ2Nodal_lsc_boundedWind_of_stiffness_le hL hH (N j) (R j) heating anchor
    (show 1 ≤ max 1 ρ from le_max_left _ _)
    (fun i => (hρ j i).2.trans (le_max_right _ _)) D W hw hk hν hε
    (div_nonneg hC hh.le) hκ (fun x => (hinv j x).1) hstep hwindBound

end Fitted

end

end ElmanSilvesterWathen.Chapter11
