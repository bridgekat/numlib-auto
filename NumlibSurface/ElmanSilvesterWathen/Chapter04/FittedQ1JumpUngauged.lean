/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter04.PhysicalStokesSchurControls
import NumlibSurface.ElmanSilvesterWathen.Chapter04.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedIdealStokesStability

/-! # Hydrostatic pressure in the full jump-stabilized rectangular pair -/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 Chapter08 ContinuousLinearMap EuclideanSpace Matrix MeasureTheory Module
  Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "Q[" M "]" => LinearMap.range (stokesRectanglePZeroExpansion M)

variable {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]

/-- The hydrostatic pressure is in the physical cell-constant pressure space. -/
theorem stokesConstantPressure_mem_rectanglePZero {I J : Type*} [Fintype I] [Finite J]
    {M : PoissonRectangleQ1Mesh Ω I} {S : PoissonRectangleSideRefinement M}
    (D : StokesRectangleMacroelementPartition (J := J) M S) :
    stokesConstantPressure Ω ∈ Q[M] := by
  let := Fintype.ofFinite J
  exact stokesRectangleMacroelementPressureSpace_le D
    (stokesRectangleMacroelementPressureSpace_one D)

set_option maxHeartbeats 10000000 in
-- Subtract the physical constant before applying the bound for the gauged mixed operator.
/-- Gauged B-stability for the physical ideal jump leaves exactly the
hydrostatic pressure line in the full Schur kernel. -/
theorem stokesFittedQ1P0FullSchur_kernel_of_gaugedStability
    {I J : Type*} [Fintype I] [Fintype J]
    {M : PoissonRectangleQ1Mesh Ω I} {S : PoissonRectangleSideRefinement M}
    (D : StokesRectangleMacroelementPartition (J := J) M S)
    {X : Submodule ℝ (StokesVelocity Ω)}
    {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v]
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Q[M])
    {B : BoundaryData Ω} (T : B.TraceFamily) (hX : X ≤ stokesZeroBoundaryVelocity Ω)
    (hA : (stokesMatrixForms Ω φ ψ (stokesRectangleQ1P0JumpMatrix D ψ)).velocity.PosDef)
    {γ : ℝ} (hγ : 0 < γ)
    (hstab : ∀ z : StokesDiscretePair Ω X (stokesRectanglePZeroMeanZero M),
      γ * ‖z‖ ≤ ‖(stokesDiscreteMixedForm Ω X (stokesRectanglePZeroMeanZero M) -
        scaledIdealNavierStokesPressurePenalty Ω X (stokesRectanglePZeroMeanZero M) D) z‖) :
    let C := stokesRectangleQ1P0JumpMatrix D ψ
    let K := stokesMatrixForms Ω φ ψ C
    let c := ψ.equivFun ⟨stokesConstantPressure Ω, stokesConstantPressure_mem_rectanglePZero D⟩
    (Chapter04.stokesPressureSchur K.velocity K.divergence C).mulVecLin.ker = ℝ ∙ c := by
  classical
  intro C K c
  let c₀ := stokesConstantPressure Ω
  have hrep : (ψ.equivFun.symm c : StokesPressure Ω) = c₀ := by simp [c, c₀]
  have hc₀ (u : X) : stokesPressureForm Ω c₀ u = 0 := by
    change ⟪stokesConstantPressure Ω, stokesDivergence Ω (u : StokesVelocity Ω)⟫_ℝ = 0
    rw [stokesConstantPressure_inner]
    exact stokesDivergence_integral_eq_zero_of_fullTrace Ω T
      (stokesZeroBoundaryVelocity_le_ker_trace Ω T univ (hX u.property))
  have hpen₀ (r : StokesPressure Ω) :
      stokesRectangleMacroelementPressureForm D (1 / 4) c₀ r = 0 := by
    rw [show c₀ = stokesConstantPressure Ω from rfl,
      stokesRectangleMacroelementPressureForm_eq_zero_of_mem D (1 / 4)
        (stokesRectangleMacroelementPressureSpace_one D), zero_apply]
  have hC : C.PosSemidef := stokesRectangleQ1P0JumpMatrix_posSemidef D ψ
  have hC₀ : C *ᵥ c = 0 := by
    apply hC.dotProduct_mulVec_zero_iff.mp
    rw [star_trivial, stokesRectangleQ1P0JumpMatrix_pairing D ψ c c, hrep]
    exact hpen₀ c₀
  have hB₀ : K.divergenceᵀ *ᵥ c = 0 := by
    change (mixedStokesDivergence Ω φ ψ)ᵀ *ᵥ c = 0
    rw [← discretePressureKernel_iff_transpose_mulVec Ω φ ψ, mem_discretePressureKernel_iff, hrep]
    exact hc₀
  ext q
  change (Chapter04.stokesPressureSchur K.velocity K.divergence C *ᵥ q = 0) ↔ q ∈ ℝ ∙ c
  rw [stokesStabilizedPressureSchur_mulVec_eq_zero_iff hA K.divergence hC,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hBq, hCq⟩
    let p₀ : StokesPressure Ω := ψ.equivFun.symm q
    have hpair (u : X) : stokesPressureForm Ω p₀ u = 0 := by
      change (mixedStokesDivergence Ω φ ψ)ᵀ *ᵥ q = 0 at hBq
      rw [← discretePressureKernel_iff_transpose_mulVec Ω φ ψ,
        mem_discretePressureKernel_iff] at hBq
      exact hBq u
    have hpen (r : Q[M]) : stokesRectangleMacroelementPressureForm D (1 / 4) p₀ r = 0 := by
      let s := ψ.equivFun r
      have he := stokesRectangleQ1P0JumpMatrix_pairing D ψ q s
      change s ⬝ᵥ (C *ᵥ q) = stokesRectangleMacroelementPressureForm D (1 / 4) p₀
        (ψ.equivFun.symm s) at he
      rw [hCq, dotProduct_zero, show ψ.equivFun.symm s = r by simp [s]] at he
      exact he.symm
    let a : ℝ := ⟪c₀, p₀⟫_ℝ / ⟪c₀, c₀⟫_ℝ
    let r := p₀ - a • c₀
    let Q := stokesRectanglePZeroMeanZero M
    have hrFull : r ∈ Q[M] := Submodule.sub_mem _ (ψ.equivFun.symm q).property
      (Submodule.smul_mem _ a (stokesConstantPressure_mem_rectanglePZero D))
    let rq : Q := ⟨r, hrFull, stokesPressureMeanZeroProjection_mem Ω p₀⟩
    have hPr (u : X) : stokesPressureForm Ω r u = 0 := by
      change stokesPressureForm Ω (p₀ - a • c₀) u = 0
      rw [map_sub, map_smul, sub_apply, smul_apply, hpair u, hc₀ u, smul_zero, sub_zero]
    have hCr (t : Q[M]) : stokesRectangleMacroelementPressureForm D (1 / 4) r t = 0 := by
      change stokesRectangleMacroelementPressureForm D (1 / 4) (p₀ - a • c₀) t = 0
      rw [map_sub, map_smul, sub_apply, smul_apply, hpen t, hpen₀ t, smul_zero, sub_zero]
    let z : StokesDiscretePair Ω X Q := WithLp.toLp 1 (0, rq)
    have hz : (stokesDiscreteMixedForm Ω X Q -
        scaledIdealNavierStokesPressurePenalty Ω X Q D) z = 0 := by
      apply ContinuousLinearMap.ext
      intro t
      rw [sub_apply, sub_apply, stokesDiscreteMixedForm_apply, stokesMixedForms_apply, zero_apply]
      change stokesVelocityForm Ω 0 t.fst - stokesPressureForm Ω t.snd 0 -
        stokesPressureForm Ω r t.fst - stokesRectangleMacroelementPressureForm D (1 / 4) r t.snd = 0
      simp only [hPr t.fst, hCr ⟨t.snd, t.snd.property.1⟩, map_zero, zero_apply, sub_zero]
    have hn := hstab z
    rw [hz, norm_zero] at hn
    have hz₀ : z = 0 := norm_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hn hγ) (norm_nonneg _))
    have hr₀ := congrArg (fun t : StokesDiscretePair Ω X Q => (t.snd : StokesPressure Ω)) hz₀
    change p₀ - a • c₀ = 0 at hr₀
    refine ⟨a, ψ.equivFun.symm.injective (Subtype.ext ?_)⟩
    rw [map_smul]
    change a • (ψ.equivFun.symm c : StokesPressure Ω) = p₀
    rw [hrep]
    exact (sub_eq_zero.mp hr₀).symm
  · rintro ⟨a, rfl⟩
    simp only [mulVec_smul, hB₀, hC₀, smul_zero, and_self]

end

end ElmanSilvesterWathen.Chapter04
