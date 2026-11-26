/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1RectangularOutletFlux
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedQ1ProjectionMatrix
import NumlibSurface.ElmanSilvesterWathen.Chapter04.PhysicalStokesSchurControls
import NumlibSurface.ElmanSilvesterWathen.Chapter04.Section02

/-! # Mesh-uniform full pressure Schur interval with a fitted outlet

For a prescribed outlet subinterval the projection-stabilized Q₁–Q₁
matrix has a uniform positive lower bound on the entire pressure space.
The physical stiffness uses the homogeneous essential trace on the
complement of that outlet.
-/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 Matrix MeasureTheory Module Set TopologicalSpace
open scoped InnerProductSpace Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R

local instance rectangularOutletProjectionSchurMeasureFinite (R : PoissonRectangle) :
    IsFiniteMeasure (volume.restrict (R.cell : Set V)) :=
  (B[R]).isFiniteMeasure_volume_restrict

set_option maxHeartbeats 7000000 in
-- The mixed trace, projection control and assembled pressure matrices share the fitted geometry.
/-- The actual full-pressure quadratic bounds on aspect-bounded meshes of
a rectangle resolving the fixed outlet subinterval. -/
theorem stokesRectangularOutletSubintervalQ1Q1_uniform_schurForm
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    ∃ ε > 0, ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∀ {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
        (φ : Basis v ℝ (stokesRectangleQ1MixedTestSpace M T[R] Γ))
        (ψ : Basis p ℝ (stokesRectangleQ1PressureSpace M)),
        let K := stokesFittedQ1Q1Matrices M φ ψ
        let S := Chapter04.stokesPressureSchur K.velocity K.divergence K.stabilization
        K.velocity.PosDef ∧ K.pressureMass.PosDef ∧ K.stabilization.PosSemidef ∧ S.PosDef ∧
          ∀ q, (β ^ 2 / 2) * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) ∧
            q ⬝ᵥ (S *ᵥ q) ≤ 3 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) := by
  let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
  obtain ⟨ε, hε, -, K, hK, δ, hδ, hflux⟩ :=
    stokesRectangleOutletSubintervalQ1_exists_uniform_fluxLift R k upper ha hab hb hρ
  have hpos : 0 < (B[R]).σ Γ :=
    (stokesRectangleOutlet_compl_measure_pos R k upper).trans_le
      (measure_mono (compl_subset_compl.mpr inter_subset_left))
  obtain ⟨α, hα, hcoer⟩ := stokesRectangleEnclosure_mixedVelocity_coercive R hpos.ne'
  have hbounded := (B[R]).isBounded
  obtain ⟨r, hr, hball⟩ := hbounded.subset_ball_lt 0 (0 : V)
  have hconnected : IsConnected (R.cell : Set V) := by
    refine ⟨⟨R.center, ?_⟩, R.convex_cell.isPreconnected⟩
    rw [R.mem_cell_iff_coords]
    intro i
    fin_cases i <;>
      dsimp [PoissonRectangle.coordLower, PoissonRectangle.coordUpper, mem_Ioo] <;>
      constructor <;> linarith [R.width_pos, R.height_pos]
  obtain ⟨L, hL, G, hGnorm, hG⟩ := exists_stokesDivergenceRightInverse_lipschitzDomain
    R.isLipschitzDomain_cell hbounded hconnected
  have hdiv (p : stokesMeanZeroPressure R.cell) : ∃ v : stokesZeroBoundaryVelocity R.cell,
      ‖v‖ ≤ L * ‖p‖ ∧ ‖p‖ ^ 2 ≤ stokesPressureForm R.cell (p : StokesPressure R.cell) v := by
    refine ⟨G p, (G.le_opNorm p).trans (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg _)), ?_⟩
    change ‖p‖ ^ 2 ≤ ⟪(p : StokesPressure R.cell), stokesDivergence R.cell (G p)⟫_ℝ
    rw [show stokesDivergence R.cell (G p) = (p : StokesPressure R.cell) from
      congrArg Subtype.val (hG p)]
    exact (real_inner_self_eq_norm_sq (p : StokesPressure R.cell)).ge
  obtain ⟨β, hβ, hcontrol⟩ := exists_stokesRectangleQ1Projection_fullPressureControl_uniform_of_flux
    T[R] Γ R.regularOpen_cell hρ hL.le hr.le hball hK hδ hdiv
  refine ⟨ε, hε, β, hβ, ?_⟩
  intro I _ _ M E hshape hfit hsize v p _ _ _ _ φ ψ
  let X := stokesRectangleQ1MixedTestSpace M T[R] Γ
  let C := stokesFittedQ1Q1ProjectionMatrix M ψ
  let K := stokesFittedQ1Q1Matrices M φ ψ
  let S := Chapter04.stokesPressureSchur K.velocity K.divergence C
  have hA : K.velocity.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) ?_
    · ext i j
      exact stokesVelocityForm_symmetric R.cell (φ i) (φ j)
    · intro x hx
      change 0 < x ⬝ᵥ (K.velocity *ᵥ x)
      rw [show x ⬝ᵥ (K.velocity *ᵥ x) =
        stokesVelocityForm R.cell (φ.equivFun.symm x) (φ.equivFun.symm x) from
        (stokesMatrixForms_quadratic R.cell φ ψ C x 0).1]
      have h := norm_pos_iff.mpr (show φ.equivFun.symm x ≠ 0 from fun he =>
        hx (φ.equivFun.symm.injective (by simpa using he)))
      exact (mul_pos hα (sq_pos_of_pos h)).trans_le (hcoer ⟨_, (φ.equivFun.symm x).property.2⟩)
  have hQ : K.pressureMass.PosDef := stokesMatrixForms_pressureMass_posDef R.cell φ ψ C
  have hC : C.PosSemidef := stokesFittedQ1Q1ProjectionMatrix_posSemidef M ψ
  have hCq := stokesFittedQ1Q1ProjectionMatrix_le_mass M φ ψ
  have hlo (q : p → ℝ) : β ^ 2 / 2 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) := by
    have hstab : β * ‖(ψ.equivFun.symm q : StokesPressure R.cell)‖ ≤
        ‖(stokesPressureForm R.cell (ψ.equivFun.symm q : StokesPressure R.cell)).comp X.subtypeL‖ +
          Real.sqrt (q ⬝ᵥ (C *ᵥ q)) := by
      rw [show q ⬝ᵥ (C *ᵥ q) = _ from stokesFittedQ1Q1ProjectionMatrix_pairing M ψ q q]
      exact hcontrol M E hshape (hflux M hshape hfit hsize) (ψ.equivFun.symm q)
    exact stokesMatrixForms_schur_lower_of_pressureControl φ ψ C hA hC hβ.le q hstab
  have hhi (q : p → ℝ) : q ⬝ᵥ (S *ᵥ q) ≤ 3 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) := by
    have hS := stokesMatrixForms_schur_upper_planar R.cell φ ψ C hA q
    have hc := hCq.dotProduct_mulVec_nonneg q
    rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at hc
    change q ⬝ᵥ ((Chapter03.stokesPressureSchur K.velocity K.divergence + C) *ᵥ q) ≤ _
    rw [add_mulVec, dotProduct_add, show (3 : ℝ) = 2 + 1 by norm_num, add_mul, one_mul]
    exact add_le_add hS hc
  have hS : S.PosDef := by
    have hS : S.PosSemidef := by
      simpa only [S, Chapter04.stokesPressureSchur, add_zero] using
        (Chapter04.stokesPressureSchur_posSemidef hA K.divergence).add hC
    refine PosDef.of_dotProduct_mulVec_pos hS.1 fun q hq => ?_
    have hw : 0 < q ⬝ᵥ (K.pressureMass *ᵥ q) := by simpa using hQ.dotProduct_mulVec_pos hq
    exact (mul_pos (div_pos (sq_pos_of_pos hβ) (by norm_num)) hw).trans_le (hlo q)
  exact ⟨hA, hQ, hC, hS, fun q => ⟨hlo q, hhi q⟩⟩

set_option maxHeartbeats 900000 in
-- Transport the established quadratic inequalities to each pencil eigenvector.
/-- **Equations (4.9)–(4.11)** of [elman2014finite] for the rectangular mixed
projection pair. The positive spectral interval is uniform on sufficiently
fine aspect-bounded meshes resolving the fixed outlet endpoints. -/
theorem stokesRectangularOutletSubintervalQ1Q1_uniform_schur
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    ∃ ε > 0, ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∀ {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
        (φ : Basis v ℝ (stokesRectangleQ1MixedTestSpace M T[R] Γ))
        (ψ : Basis p ℝ (stokesRectangleQ1PressureSpace M)),
        let K := stokesFittedQ1Q1Matrices M φ ψ
        let S := Chapter04.stokesPressureSchur K.velocity K.divergence K.stabilization
        K.velocity.PosDef ∧ K.pressureMass.PosDef ∧ S.PosDef ∧
          pencilSpectrum S K.pressureMass ⊆ Icc (β ^ 2 / 2) 3 := by
  obtain ⟨ε, hε, β, hβ, hForm⟩ :=
    stokesRectangularOutletSubintervalQ1Q1_uniform_schurForm R k upper ha hab hb hρ
  refine ⟨ε, hε, β, hβ, ?_⟩
  intro I _ _ M E hshape hfit hsize v p _ _ _ _ φ ψ K S
  obtain ⟨hA, hQ, _, hS, hForm'⟩ := hForm M E hshape hfit hsize φ ψ
  refine ⟨hA, hQ, hS, ?_⟩
  intro μ hμ
  obtain ⟨q, hq, he⟩ := (mem_pencilSpectrum_iff_exists S K.pressureMass μ).mp hμ
  have hw : 0 < q ⬝ᵥ (K.pressureMass *ᵥ q) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hq
  obtain ⟨hl, hu⟩ := hForm' q
  change (β ^ 2 / 2) * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) at hl
  change q ⬝ᵥ (S *ᵥ q) ≤ 3 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) at hu
  rw [he, dotProduct_smul, smul_eq_mul] at hl hu
  exact ⟨le_of_mul_le_mul_right hl hw, le_of_mul_le_mul_right hu hw⟩


end

end ElmanSilvesterWathen.Chapter04
