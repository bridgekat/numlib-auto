/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.LocallyWeightedProjectionStability
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedQ1ProjectionUngauged
import NumlibSurface.ElmanSilvesterWathen.Chapter04.PhysicalStokesSchurControls

/-! # Uniform Schur bounds for the actual enclosed Q₁–Q₁ projection matrices

The physical cell projection is ideally bounded by the pressure mass.
The locally weighted pressure control gives one lower bound across the
family on the mass-orthogonal complement of the hydrostatic coefficient.
-/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 Matrix MeasureTheory Module Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace Matrix

noncomputable section

local notation "V" => FlowSpace 2

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

set_option maxHeartbeats 4200000 in
-- The physical pressure family is transported through the full basis on each mesh.
open scoped Classical in
/-- **Equations (4.9)–(4.11)** of [elman2014finite] for enclosed projection
stabilization. The mass-relative lower bound is common to every level
of an aspect-bounded graded fitted rectangular family. The upper
constant is two. -/
theorem stokesFittedQ1Q1FullSchur_uniform
    {D : Opens V} [IsFiniteMeasure (volume.restrict (D : Set V))]
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (M : ∀ n, PoissonRectangleQ1Mesh D (I n))
    (R : ∀ n, PoissonRectangleSideRefinement (M n))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ) :
    ∃ δ > 0, ∀ n,
      let hI := (M n).triangulation.interiorEdgesSubset_of_regularOpen hD.interior_closure_eq
      let K := stokesFittedQ1Q1FullMatrices (M n) (R n) hI
      let C := K.stabilization
      let S := Chapter04.stokesPressureSchur K.velocity K.divergence C
      K.velocity.PosDef ∧ K.pressureMass.PosDef ∧
        (∀ q ∈ stokesSchurGauge S K.pressureMass,
          δ ^ 2 / 2 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q)) ∧
        (∀ q, q ⬝ᵥ (S *ᵥ q) ≤ 2 * (q ⬝ᵥ (K.pressureMass *ᵥ q))) ∧
        pencilSpectrum S K.pressureMass ⊆ {0} ∪ Icc (δ ^ 2 / 2) 2 := by
  classical
  let hI (n : ℕ) := (M n).triangulation.interiorEdgesSubset_of_regularOpen hD.interior_closure_eq
  let X (n : ℕ) := stokesRectangleQ1VelocityTestSpace (M n) (R n) (hI n)
  have hcover (n : ℕ) : frontier (D : Set V) ⊆
      (M n).essentialSides (poissonRectangleDirichletSides (M n) (R n)) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      (M n).triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hD.interior_closure_eq]
    rfl
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨L, hL, G, hGnorm, hG⟩ := exists_stokesDivergenceRightInverse_lipschitzDomain hD hb hc
  have hdiv (q : stokesMeanZeroPressure D) : ∃ u : stokesZeroBoundaryVelocity D,
      ‖u‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm D (q : StokesPressure D) u := by
    refine ⟨G q, (G.le_opNorm q).trans (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg _)), ?_⟩
    change ‖q‖ ^ 2 ≤ ⟪(q : StokesPressure D), stokesDivergence D (G q)⟫_ℝ
    have he : stokesDivergence D (G q) = (q : StokesPressure D) := congrArg Subtype.val (hG q)
    rw [he, real_inner_self_eq_norm_sq]
    rfl
  obtain ⟨δ, hδ, hcontrol⟩ :=
    remark_3_28 M R hI hcover X (fun _ => le_rfl) hρ ha hL.le hr.le hball hdiv
  refine ⟨δ, hδ, ?_⟩
  intro n
  let φ := stokesFittedQ1Q1FullVelocityBasis (M n) (R n) (hI n)
  let ψ := stokesFittedTaylorHoodFullPressureBasis (M n)
  let K := stokesFittedQ1Q1FullMatrices (M n) (R n) (hI n)
  let C := stokesFittedQ1Q1ProjectionMatrix (M n) ψ
  let S := Chapter04.stokesPressureSchur K.velocity K.divergence C
  obtain ⟨hA, hKer⟩ := stokesFittedQ1Q1FullSchur_kernel (M n) (R n) (hI n) hD hb hc
  have hQ : K.pressureMass.PosDef := stokesMatrixForms_pressureMass_posDef D φ ψ C
  have hC : C.PosSemidef := stokesFittedQ1Q1ProjectionMatrix_posSemidef (M n) ψ
  have hCq := stokesFittedQ1Q1ProjectionMatrix_le_mass (M n) φ ψ
  have hlo (q : _ → ℝ) (hq : q ∈ stokesSchurGauge S K.pressureMass) :
      δ ^ 2 / 2 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) := by
    have hmean := stokesMatrixForms_gauge_mem_meanZero φ ψ C S 1 hKer
      (stokesFittedTaylorHoodFullPressureBasis_one (M n)) q hq
    let p : stokesRectangleQ1MeanZero (M n) := ⟨(ψ.equivFun.symm q).val,
      (ψ.equivFun.symm q).property, hmean⟩
    have hs := hcontrol n p
    have he := stokesFittedQ1Q1ProjectionMatrix_pairing (M n) ψ q q
    have hphys : δ * ‖(ψ.equivFun.symm q : StokesPressure D)‖ ≤
        ‖(stokesPressureForm D (ψ.equivFun.symm q : StokesPressure D)).comp (X n).subtypeL‖ +
          Real.sqrt (q ⬝ᵥ (C *ᵥ q)) := by
      rw [he]
      exact hs
    exact stokesMatrixForms_schur_lower_of_pressureControl φ ψ C hA hC hδ.le q hphys
  have hhi (q : _ → ℝ) : q ⬝ᵥ (S *ᵥ q) ≤ 2 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) := by
    exact stokesMatrixForms_stabilizedSchur_upper_dirichlet_dimension D φ ψ C
      (fun u => stokesRectangleQ1VelocityTestSpace_le_zeroBoundary
        (M n) (R n) (hI n) (hcover n) u.property) hA hCq q
  have hS : S.PosSemidef := by
    simpa only [S, Chapter04.stokesPressureSchur, add_zero] using
      (Chapter04.stokesPressureSchur_posSemidef hA K.divergence).add hC
  exact ⟨hA, hQ, hlo, hhi,
    stokesSchurGauge_pencilSpectrum_subset_zero_union hS.isSymm hQ hlo (fun q _ => hhi q)⟩

end

end ElmanSilvesterWathen.Chapter04
