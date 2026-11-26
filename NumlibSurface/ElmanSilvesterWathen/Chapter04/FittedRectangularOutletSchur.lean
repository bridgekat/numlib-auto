/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PoiseuilleOutletSchur
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularOutletSubinterval

/-! # Physical Taylor–Hood Schur bounds on fitted rectangular outlets -/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 Matrix MeasureTheory Module Set TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2

set_option maxHeartbeats 1300000 in
-- The pressure and mixed velocity carriers are both realized in their physical Sobolev spaces.
/-- **Equations (4.9) and (4.11)** of [elman2014finite]. On a fixed
rectangle and a fixed fitted outlet subinterval, the entire physical
Taylor–Hood pressure space has a mesh-uniform positive Schur lower bound
on sufficiently fine aspect-bounded meshes. The upper constant is two. -/
theorem stokesRectangularOutletSubintervalQ2Q1_uniform_schur
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    let T := stokesRectangleEnclosureTraceFamily R
    ∃ ε > 0, ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∀ {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
        (φ : Basis v ℝ (stokesRectangleQ2MixedTestSpace M T Γ))
        (ψ : Basis p ℝ (stokesRectangleQ1PressureSpace M)),
        let K := stokesMatrixForms R.cell φ ψ 0
        let S := Chapter04.stokesPressureSchur K.velocity K.divergence 0
        K.velocity.PosDef ∧ K.pressureMass.PosDef ∧ S.PosDef ∧
          pencilSpectrum S K.pressureMass ⊆ Icc (β ^ 2) 2 := by
  let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
  have hpos : 0 < (stokesRectangleEnclosureBoundaryData R).σ Γ :=
    (stokesRectangleOutlet_compl_measure_pos R k upper).trans_le
      (measure_mono (compl_subset_compl.mpr inter_subset_left))
  obtain ⟨α, hα, hcoer⟩ := stokesRectangleEnclosure_mixedVelocity_coercive R hpos.ne'
  obtain ⟨ε, hε, β, hβ, hinf⟩ :=
    stokesRectangleOutletSubintervalQ2Q1_uniform_infSup R k upper ha hab hb hρ
  refine ⟨ε, hε, β, hβ, ?_⟩
  intro I _ _ M S hshape hfit hsize v p _ _ _ _ φ ψ
  obtain ⟨hA, hQ, hS, hform⟩ := stokesMatrixForms_schur_bounds_of_dual_infSup R.cell φ ψ hα hβ
    (fun u => hcoer ⟨u, u.property.2⟩) (hinf M S hshape hfit hsize)
  refine ⟨hA, hQ, hS, ?_⟩
  intro μ hμ
  obtain ⟨q, hq, he⟩ := (mem_pencilSpectrum_iff_exists _ _ μ).mp hμ
  have hmass := hQ.dotProduct_mulVec_pos hq
  rw [star_trivial] at hmass
  obtain ⟨hl, hu⟩ := hform q
  rw [he, dotProduct_smul, smul_eq_mul] at hl hu
  exact ⟨le_of_mul_le_mul_right hl hmass, le_of_mul_le_mul_right hu hmass⟩

end

end ElmanSilvesterWathen.Chapter04
