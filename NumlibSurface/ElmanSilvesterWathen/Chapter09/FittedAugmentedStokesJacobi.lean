/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedAugmentedStokes
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleVertexPaths

/-!
# Nodal Jacobi pressure augmentation on the physical mean-zero gauge

The diagonal is taken in full physical vertex coordinates. Its restriction
to the mean-zero subspace supplies the pressure form in the gauged
coordinates, with the same uniform mass-comparison constants.
-/

open Matrix Module MeasureTheory TopologicalSpace
open scoped Matrix

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

private theorem rectangleQ1Mass_diagonalBounds (T : PoissonRectangle) :
    MassDiagonalBounds (1 / 4) (9 / 4) (rectangleQ1Mass T) := by
  have hd (i : Fin 4) : rectangleQ1Mass T i i = T.width * T.height / 9 := by
    rw [rectangleQ1Mass_eq]
    fin_cases i <;> norm_num <;> ring
  have he : diagonal (rectangleQ1Mass T).diag =
      (T.width * T.height / 9) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [hd]
    · simp [h]
  intro x
  rw [he, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  obtain ⟨hl, hu⟩ := rectangleQ1Mass_scaling T x
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

section Mesh

variable {Ω : Opens V} {I : Type*} [Fintype I]
variable [IsFiniteMeasure (volume.restrict (Ω : Set V))]
variable (M : PoissonRectangleQ1Mesh Ω I)

omit [IsFiniteMeasure (volume.restrict (Ω : Set V))] in
/-- The full consistent bilinear mass is uniformly comparable to its
nodal diagonal on whole-side matching physical rectangles. -/
theorem fittedFullNodalMass_diagonalBounds :
    MassDiagonalBounds (1 / 4) (9 / 4) (poissonMassMatrix (poissonQ1MassBasis M)) := by
  classical
  rw [poissonQ1Mass_assembly]
  apply assembledMass_diagonalBounds (poissonQ1MassNode M)
  · intro i a b hab
    exact poissonRectangle_corner_injective (M.cells i) (congrArg Subtype.val hab)
  · exact fun i => rectangleQ1Mass_diagonalBounds (M.cells i)

private def pressureVolumeMap : M.q1Space →ₗ[ℝ] StokesPressure Ω :=
  (poissonVolumeValue : H[Ω] →L[ℝ] StokesPressure Ω).toLinearMap.comp M.q1Space.subtype

private def gaugeToFullNodal : stokesRectangleQ1MeanZero M →ₗ[ℝ] M.Vertex → ℝ :=
  let F := pressureVolumeMap M
  let E := LinearEquiv.ofInjective F (SobolevMultiIndex.fnL_injective.comp Subtype.val_injective)
  let P : stokesRectangleQ1MeanZero M →ₗ[ℝ] LinearMap.range F :=
    (stokesRectangleQ1MeanZero M).subtype.codRestrict (LinearMap.range F) (fun q => by
      obtain ⟨w, hw, he⟩ := q.property.1
      exact ⟨⟨w, hw⟩, he⟩)
  M.q1NodalInterpolation.symm.toLinearMap.comp (E.symm.toLinearMap.comp P)

omit [Fintype I] in
private theorem gaugeToFullNodal_rep (q : stokesRectangleQ1MeanZero M) :
    (poissonVolumeValue : H[Ω] →L[ℝ] StokesPressure Ω)
      (M.q1NodalInterpolation (gaugeToFullNodal M q)).val = q.val := by
  unfold gaugeToFullNodal
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact congrArg Subtype.val ((LinearEquiv.ofInjective (pressureVolumeMap M)
    (SobolevMultiIndex.fnL_injective.comp Subtype.val_injective)).apply_symm_apply _)

/-- The coordinate matrix of the physical mean-zero pressure functions
in the full physical vertex basis. -/
private def gaugeToFullNodalMatrix (anchor : M.Vertex) :
    Matrix M.Vertex {v : M.Vertex // v ≠ anchor} ℝ :=
  ((gaugeToFullNodal M).comp
    (Chapter04.stokesFittedTaylorHoodPressureBasis M anchor).equivFun.symm.toLinearMap).toMatrix'

/-- The diagonal of the full physical vertex mass form, restricted to the
actual mean-zero pressure space and represented in its gauged vertex basis. -/
def fittedTaylorHoodGaugeRestrictedJacobiMass (anchor : M.Vertex) :
    Matrix {v : M.Vertex // v ≠ anchor} {v : M.Vertex // v ≠ anchor} ℝ :=
  let D := diagonal (poissonMassMatrix (poissonQ1MassBasis M)).diag
  let J := gaugeToFullNodalMatrix M anchor
  Jᵀ * D * J

set_option maxHeartbeats 850000 in
-- The two coefficient spaces use different finite instances and conforming carriers.
/-- Uniform local Q₁ diagonal bounds pass to the assembled pressure
form and then to the same physical mean-zero pressure coordinates. -/
theorem fittedTaylorHoodGaugeRestrictedJacobiMass_bounds (anchor : M.Vertex) :
    let Q := (Chapter04.stokesFittedTaylorHoodMatrices M anchor).pressureMass
    let T := fittedTaylorHoodGaugeRestrictedJacobiMass M anchor
    T.PosDef ∧ ∀ q, (1 / 4) * (q ⬝ᵥ (T *ᵥ q)) ≤ q ⬝ᵥ (Q *ᵥ q) ∧
      q ⬝ᵥ (Q *ᵥ q) ≤ (9 / 4) * (q ⬝ᵥ (T *ᵥ q)) := by
  classical
  let φ := Chapter04.stokesFittedTaylorHoodVelocityBasis M
  let ψ := Chapter04.stokesFittedTaylorHoodPressureBasis M anchor
  let Q := (Chapter04.stokesFittedTaylorHoodMatrices M anchor).pressureMass
  let Q₀ := poissonMassMatrix (poissonQ1MassBasis M)
  let D := diagonal Q₀.diag
  let T := fittedTaylorHoodGaugeRestrictedJacobiMass M anchor
  let J := gaugeToFullNodalMatrix M anchor
  have hQ : Q.PosDef := stokesMatrixForms_pressureMass_posDef Ω φ ψ 0
  have hD : D.PosDef := posDef_diagonal_iff.mpr
    (fun i => (poissonMassMatrix_posDef (poissonQ1MassBasis M)).diag_pos)
  have hpull (q : {v : M.Vertex // v ≠ anchor} → ℝ) :
      q ⬝ᵥ (T *ᵥ q) = (J *ᵥ q) ⬝ᵥ (D *ᵥ (J *ᵥ q)) := by
    change q ⬝ᵥ ((Jᵀ * D * J) *ᵥ q) = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hmass (q : {v : M.Vertex // v ≠ anchor} → ℝ) :
      q ⬝ᵥ (Q *ᵥ q) = (J *ᵥ q) ⬝ᵥ (Q₀ *ᵥ (J *ᵥ q)) := by
    let z := ψ.equivFun.symm q
    let d := gaugeToFullNodal M z
    have hj : J *ᵥ q = d := by
      change (((gaugeToFullNodal M).comp ψ.equivFun.symm.toLinearMap).toMatrix' *ᵥ q) = d
      rw [LinearMap.toMatrix'_mulVec]
      rfl
    change q ⬝ᵥ ((stokesMatrixForms Ω φ ψ 0).pressureMass *ᵥ q) = _
    rw [(stokesMatrixForms_quadratic Ω φ ψ 0 0 q).2, hj]
    change ‖z.val‖ ^ 2 = d ⬝ᵥ (poissonMassMatrix (poissonQ1MassBasis M) *ᵥ d)
    rw [poissonMassMatrix_quadratic]
    have hsum : (M.q1NodalInterpolation d).val =
        ∑ i, d i • ((poissonQ1MassBasis M) i : H[Ω]) := by
      let Φ := poissonQ1MassBasis M
      have hd : Φ.equivFun.symm d = M.q1NodalInterpolation d := by
        change (Basis.ofEquivFun M.q1NodalInterpolation.symm).equivFun.symm d = _
        rw [Basis.equivFun_ofEquivFun, LinearEquiv.symm_symm]
      rw [← hd]
      change M.q1Space.subtype (Φ.equivFun.symm d) = _
      rw [Φ.equivFun_symm_apply, map_sum]
      simp [Φ]
    rw [← hsum, gaugeToFullNodal_rep M z]
  have hforms (q : {v : M.Vertex // v ≠ anchor} → ℝ) :
      (1 / 4) * (q ⬝ᵥ (T *ᵥ q)) ≤ q ⬝ᵥ (Q *ᵥ q) ∧
        q ⬝ᵥ (Q *ᵥ q) ≤ (9 / 4) * (q ⬝ᵥ (T *ᵥ q)) := by
    rw [hpull, hmass]
    exact fittedFullNodalMass_diagonalBounds M (J *ᵥ q)
  have hT : T.PosDef := by
    apply PosDef.of_dotProduct_mulVec_pos
    · simpa only [T, fittedTaylorHoodGaugeRestrictedJacobiMass,
        conjTranspose_eq_transpose_of_trivial] using hD.posSemidef.conjTranspose_mul_mul_same J |>.1
    · intro q hq
      have hp : 0 < q ⬝ᵥ (Q *ᵥ q) := by simpa using hQ.dotProduct_mulVec_pos hq
      have hh := hp.trans_le (hforms q).2
      simp only [star_trivial]
      linarith only [hh]
  exact ⟨hT, hforms⟩

end Mesh

set_option maxHeartbeats 850000 in
-- The physical pressure restriction and the two mesh basis indices specialize together.
/-- **Section 9.4**, following (9.80) of [elman2014finite], for the
fitted zero-wind family using the restriction of the physical nodal mass
diagonal. The pressure spectrum lies in the displayed viscosity-dependent
interval and in the common interval `[a, 9/4]`. -/
theorem fittedTaylorHoodAugmentedStokesJacobi_spectrum
    (Ω : Opens V) [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hbounded : Bornology.IsBounded (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hconnected : IsConnected (Ω : Set V)) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ a ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_R : PoissonRectangleSideRefinement M)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (anchor : M.Vertex),
      let K := Chapter04.stokesFittedTaylorHoodMatrices M anchor
      let T := fittedTaylorHoodGaugeRestrictedJacobiMass M anchor
      ∀ {ν γ : ℝ}, 0 < ν → 0 ≤ γ →
      let S := augmentedNavierStokesSchurComplement (ν • K.velocity) K.divergence T γ
      let μ := spectrum ℂ (complexify (augmentedNavierStokesInverseMassModel T ν γ * S))
      μ ⊆ Complex.ofReal '' Set.Icc ((ν + γ) / (ν / a + γ)) ((ν + γ) / (ν / (9 / 4) + γ)) ∧
      μ ⊆ Complex.ofReal '' Set.Icc a (9 / 4) := by
  obtain ⟨β, hβ, hstable⟩ :=
    Chapter04.stokesFittedTaylorHoodSchur Ω hLipschitz hbounded hreg hconnected hρ
  let a := min (β ^ 2) 1 / 4
  have ha : 0 < a := div_pos (lt_min (pow_pos hβ 2) zero_lt_one) (by norm_num)
  have ha₁ : a ≤ 1 / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  refine ⟨a, ⟨ha, ha₁⟩, ?_⟩
  intro I _ _ M R hshape anchor K T ν γ hν hγ S μ
  classical
  let Q := K.pressureMass
  obtain ⟨hA, hQ, hs⟩ := hstable M R hshape (Chapter04.stokesFittedTaylorHoodVelocityBasis M)
    (Chapter04.stokesFittedTaylorHoodPressureBasis M anchor)
  change K.velocity.PosDef at hA
  change Q.PosDef at hQ
  obtain ⟨hT, hdiag⟩ := fittedTaylorHoodGaugeRestrictedJacobiMass_bounds M anchor
  change T.PosDef at hT
  have hform (q : {v : M.Vertex // v ≠ anchor} → ℝ) :
      a * (q ⬝ᵥ (T *ᵥ q)) ≤ q ⬝ᵥ (Chapter04.stokesPressureSchur K.velocity K.divergence 0 *ᵥ q) ∧
        q ⬝ᵥ (Chapter04.stokesPressureSchur K.velocity K.divergence 0 *ᵥ q) ≤
          (9 / 4) * (q ⬝ᵥ (T *ᵥ q)) := by
    obtain ⟨hl, hu⟩ := hdiag q
    obtain ⟨hsl, hsu⟩ := hs q
    have hq : 0 ≤ q ⬝ᵥ (Q *ᵥ q) := by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg q
    refine ⟨?_, hsu.trans hu⟩
    calc
      _ = min (β ^ 2) 1 * ((1 / 4) * (q ⬝ᵥ (T *ᵥ q))) := by dsimp only [a]; ring
      _ ≤ min (β ^ 2) 1 * (q ⬝ᵥ (Q *ᵥ q)) :=
        mul_le_mul_of_nonneg_left hl (le_min (sq_nonneg β) zero_le_one)
      _ ≤ β ^ 2 * (q ⬝ᵥ (Q *ᵥ q)) := mul_le_mul_of_nonneg_right (min_le_left _ _) hq
      _ ≤ _ := hsl
  have hspec := augmentedStokesPressureMass_spectrum hA hT ha (by norm_num) hform hν hγ
  refine ⟨hspec, ?_⟩
  apply hspec.trans
  apply Set.image_mono
  intro r hr
  have hlo := (augmentedStokesPressure_lowerEndpoint_bounds ha (ha₁.trans (by norm_num)) hν hγ).1
  have hden : 0 < ν / (9 / 4) + γ := by positivity
  have hhi : (ν + γ) / (ν / (9 / 4) + γ) ≤ (9 / 4 : ℝ) := by
    rw [div_le_iff₀ hden, mul_add, mul_div_cancel₀ _ (by norm_num : (9 / 4 : ℝ) ≠ 0)]
    exact add_le_add le_rfl (le_mul_of_one_le_left hγ (by norm_num))
  exact ⟨hlo.trans hr.1, hr.2.trans hhi⟩


end

end ElmanSilvesterWathen.Chapter09
