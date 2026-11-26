/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1PZeroOutletStability
import NumlibSurface.ElmanSilvesterWathen.Chapter04.PhysicalStokesSchurControls
import NumlibSurface.ElmanSilvesterWathen.Chapter04.Section02

/-! # Pressure Schur bounds for fitted four-cell jump stabilization at an outlet -/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 Matrix MeasureTheory Module Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "Q[" M "]" => LinearMap.range (stokesRectanglePZeroExpansion M)
local macro "energy" ppSpace A:term:max ppSpace x:term:max : term => `($x ⬝ᵥ ($A *ᵥ $x))

local instance outletJumpMeasureFinite (R : PoissonRectangle) :
    IsFiniteMeasure (volume.restrict (R.cell : Set V)) :=
  (B[R]).isFiniteMeasure_volume_restrict

set_option maxHeartbeats 6200000 in
-- Use the same physical pressure test and jump in the weak and coefficient formulations.
/-- **Equations (4.9)–(4.11) and (4.28)** of [elman2014finite] for the
$Q_1$–$P_0$ pair with four-cell jump stabilization and a fixed fitted
rectangular outlet subinterval. The Schur bounds use the full volume
pressure mass and are uniform over sufficiently fine, aspect-bounded
meshes with admissible macroelements. -/
theorem stokesRectangularOutletSubintervalQ1P0_uniform_schurForm
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    ∃ ε > 0, ∃ β > 0, ∀ {I J : Type*}
      [Fintype I] [Fintype J] [LinearOrder J] [Nonempty I]
      {M : PoissonRectangleQ1Mesh R.cell I} {S : PoissonRectangleSideRefinement M}
      (D : StokesRectangleMacroelementPartition (J := J) M S)
      (G : StokesRectangleMacroelementGeometry D), StokesRectangleMacroelementConnectivity G →
      (∀ j, StokesRectangleMacroelementReference
        (id : Fin 4 → Fin 4) (fun i => i + 1) D j) →
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∀ {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
        (φ : Basis v ℝ (stokesRectangleQ1MixedTestSpace M T[R] Γ))
        (ψ : Basis p ℝ Q[M]),
        let C := stokesRectangleQ1P0JumpMatrix D ψ
        let K := stokesMatrixForms R.cell φ ψ C
        let L := Chapter04.stokesPressureSchur K.velocity K.divergence C
        K.velocity.PosDef ∧ K.pressureMass.PosDef ∧ C.PosSemidef ∧ L.PosDef ∧
          (∀ q, (β ^ 2 / 2) * energy K.pressureMass q ≤ energy L q ∧
            energy L q ≤ (2 + ρ ^ 8) * energy K.pressureMass q) ∧
          pencilSpectrum L K.pressureMass ⊆ Icc (β ^ 2 / 2) (2 + ρ ^ 8) := by
  let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
  have hpos : 0 < (B[R]).σ Γ :=
    (stokesRectangleOutlet_compl_measure_pos R k upper).trans_le
      (measure_mono (compl_subset_compl.mpr inter_subset_left))
  obtain ⟨α, hα, hcoer⟩ := stokesRectangleEnclosure_mixedVelocity_coercive R hpos.ne'
  obtain ⟨ε, hε, _, β, hβ, hcontrol⟩ :=
    stokesRectangleOutletSubintervalQ1PZero_uniform_pressureControl R k upper ha hab hb hρ
  refine ⟨ε, hε, β, hβ, ?_⟩
  intro I J _ _ _ _ M S D G hc refs hshape hfit hfine v p _ _ _ _ φ ψ C K L
  let X := stokesRectangleQ1MixedTestSpace M T[R] Γ
  have hA : K.velocity.PosDef := mixedStokesStiffness_posDef R.cell φ fun u hu => by
    have hnorm : 0 < ‖(u : StokesVelocity R.cell)‖ :=
      norm_pos_iff.mpr fun he => hu (Subtype.ext he)
    exact (mul_pos hα (sq_pos_of_pos hnorm)).trans_le (hcoer ⟨_, u.property.2⟩)
  have hQ : K.pressureMass.PosDef := stokesMatrixForms_pressureMass_posDef R.cell φ ψ C
  have hC : C.PosSemidef := stokesRectangleQ1P0JumpMatrix_posSemidef D ψ
  have hlo (q : p → ℝ) : (β ^ 2 / 2) * energy K.pressureMass q ≤ energy L q := by
    have hp : β * ‖(ψ.equivFun.symm q : StokesPressure R.cell)‖ ≤
        ‖(stokesPressureForm R.cell (ψ.equivFun.symm q : StokesPressure R.cell)).comp X.subtypeL‖ +
          Real.sqrt (energy C q) := by
      rw [show energy C q = _ from stokesRectangleQ1P0JumpMatrix_pairing D ψ q q]
      exact hcontrol D G hc refs hshape hfit hfine (ψ.equivFun.symm q)
    exact stokesMatrixForms_schur_lower_of_pressureControl φ ψ C hA hC hβ.le q hp
  have hhi (q : p → ℝ) : energy L q ≤ (2 + ρ ^ 8) * energy K.pressureMass q := by
    have hdiv := stokesMatrixForms_schur_upper_planar R.cell φ ψ C hA q
    have hjump : energy C q ≤ ρ ^ 8 * energy K.pressureMass q := by
      rw [show energy C q = _ from stokesRectangleQ1P0JumpMatrix_pairing D ψ q q,
        show energy K.pressureMass q = _ from (stokesMatrixForms_quadratic R.cell φ ψ C 0 q).2]
      exact stokesRectangleQ1P0_jump_upper D refs
        (fun j => stokesRectangleMacroelementMeanArea_le_cellArea D j (refs j) hρ hshape)
        (ψ.equivFun.symm q)
    change energy (Chapter03.stokesPressureSchur K.velocity K.divergence + C) q ≤ _
    rw [add_mulVec, dotProduct_add, add_mul]
    exact add_le_add hdiv hjump
  have hL : L.PosDef := by
    have hs : L.PosSemidef := by
      simpa only [L, Chapter04.stokesPressureSchur, add_zero] using
        (Chapter04.stokesPressureSchur_posSemidef hA K.divergence).add hC
    refine PosDef.of_dotProduct_mulVec_pos hs.1 fun q hq => ?_
    have hw : 0 < energy K.pressureMass q := by
      simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hq
    exact (mul_pos (div_pos (sq_pos_of_pos hβ) (by norm_num)) hw).trans_le (hlo q)
  refine ⟨hA, hQ, hC, hL, fun q => ⟨hlo q, hhi q⟩, ?_⟩
  intro μ hμ
  obtain ⟨q, hq, he⟩ := (mem_pencilSpectrum_iff_exists L K.pressureMass μ).mp hμ
  have hw : 0 < energy K.pressureMass q := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hq
  have h₁ := hlo q
  have h₂ := hhi q
  rw [he, dotProduct_smul, smul_eq_mul] at h₁ h₂
  exact ⟨le_of_mul_le_mul_right h₁ hw, le_of_mul_le_mul_right h₂ hw⟩

end

end ElmanSilvesterWathen.Chapter04
