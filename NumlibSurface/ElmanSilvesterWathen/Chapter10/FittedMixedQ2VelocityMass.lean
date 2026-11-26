/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.HausdorffBoundaryMeasure
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularOutletSubinterval
import NumlibSurface.ElmanSilvesterWathen.Chapter10.RectangularQ2VelocityMass

/-! # Fitted mixed biquadratic nodal velocity and its diagonal mass bounds -/

namespace ElmanSilvesterWathen.Chapter10

open Chapter01 Chapter03 Chapter08 EuclideanSpace Matrix MeasureTheory Module Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D

attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype

private theorem arclength_restrict_segment (a b : V) :
    (μH[1] : Measure V).restrict (segment ℝ a b) = edgeMeasure a b := by
  ext A hA
  rw [Measure.restrict_apply hA, segment_eq_image_lineMap, inter_comm A, ← image_inter_preimage,
    hausdorffMeasure_lineMap_image, hausdorffMeasure_real, edgeMeasure_apply a b hA]
  rw [inter_comm (Icc (0 : ℝ) 1), nndist_comm, nndist_eq_nnnorm_sub]
  simp only [ENNReal.smul_def, smul_eq_mul, ENNReal.ofReal, norm_toNNReal]

private theorem fittedRectangle_vertex_injective (T : PoissonRectangle) :
    Function.Injective T.vertex := by
  intro i j h
  change T.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex i)) + T.center =
    T.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex j)) + T.center at h
  have hv := T.linearPart.injective (add_right_cancel h)
  apply (show Function.Injective quadrilateralVertexIndex from by decide)
  funext k
  exact q1Axis_injective (congrArg (fun x : V => x k) hv)

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
  {Γ : Set V}

/-- A continuous Sobolev representative with zero restricted trace vanishes
on every fitted whole side of the physical essential frontier. -/
theorem eqOn_zero_of_fittedBoundaryTrace_zero
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hΓ : MeasurableSet Γ) (hfit : stokesRectangleEssentialBoundaryFitted M Γ)
    (u : H[Ω]) (f : V → ℝ) (hf : fn u =ᵐ[volume.restrict (Ω : Set V)] f)
    (hc : ContinuousOn f (closure (Ω : Set V)))
    (hu : poissonBoundaryTrace (hΩ.traceFamily hb) Γ u = 0) :
    EqOn f 0 (frontier (Ω : Set V) ∩ Γ) := by
  obtain ⟨sides, hsides⟩ := hfit
  let tr := hΩ.traceFamily hb
  have hTrace := (poissonBoundaryTrace_ae_eq tr Γ u).trans
    (ae_restrict_of_ae (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top u f hf hc))
  have hf₀ := hTrace.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hu)
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp (hsides.symm ▸ hx)
  let K := M.cells e.1
  let a := K.vertex (PoissonRectangle.edgeStart e.2)
  let b := K.vertex (PoissonRectangle.edgeEnd e.2)
  have hEnds : ∀ j : Fin 4, PoissonRectangle.edgeStart j ≠ PoissonRectangle.edgeEnd j :=
    by decide
  have hab : a ≠ b := (fittedRectangle_vertex_injective K).ne (hEnds e.2)
  have hs : segment ℝ a b ⊆ frontier (Ω : Set V) ∩ Γ := by
    intro y hy
    exact hsides ▸ mem_iUnion₂.mpr ⟨e, he, hy⟩
  have hmeasure : edgeMeasure a b ≤ (hΩ.boundaryData hb).σ.restrict Γ := by
    rw [← arclength_restrict_segment, hΩ.boundaryData_σ_eq_restrict_hausdorffArclength hb,
      Measure.restrict_restrict hΓ, inter_comm Γ]
    exact Measure.restrict_mono_set _ hs
  exact eqOn_segment_of_ae_eq hab
    (hc.mono (hs.trans (inter_subset_left.trans frontier_subset_closure)))
    continuousOn_const (ae_mono hmeasure hf₀) hxe

set_option maxHeartbeats 7600000 in
-- The comparison is between physical pressure traces and canonical glued tensor data.
private theorem fittedQ2_trace_zero_iff
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hΓ : MeasurableSet Γ) (hfit : stokesRectangleEssentialBoundaryFitted M Γ)
    (a : M.TensorNode G₂ → ℝ) :
    poissonBoundaryTrace (hΩ.traceFamily hb) Γ (M.tensorNodalInterpolation G₂ a).val = 0 ↔
      ∀ i : M.TensorNode G₂, i.val ∈ frontier (Ω : Set V) ∩ Γ → a i = 0 := by
  let tr := hΩ.traceFamily hb
  let f := M.tensorNodalData G₂ a
  change poissonBoundaryTrace tr Γ (M.tensorInterp G₂ f) = 0 ↔ _
  constructor
  · intro h i hi
    have hp := eqOn_zero_of_fittedBoundaryTrace_zero M hΩ hb hΓ hfit _
      (M.tensorGlued G₂ f) (M.fn_tensorInterp G₂ f) (M.continuousOn_tensorGlued G₂ f) h hi
    obtain ⟨⟨e, j⟩, hj⟩ := i.property
    change (M.cells e).tensorNode G₂ j = i.val at hj
    rw [← hj, M.tensorGlued_node, hj] at hp
    exact (M.tensorNodalData_apply G₂ a i).symm.trans hp
  · intro h
    have hz : EqOn f 0 (frontier (Ω : Set V) ∩ Γ) := by
      classical
      intro x hx
      by_cases hn : x ∈ M.tensorNodeSet G₂
      · simpa [f, PoissonRectangleQ1Mesh.tensorNodalData, hn] using h ⟨x, hn⟩ hx
      · simp [f, PoissonRectangleQ1Mesh.tensorNodalData, hn]
    have htest := stokesRectangleQ2VelocityInterpolant_mem_mixed_of_fitted M tr hΓ hfit
      (fun _ => f) (fun _ => hz)
    have he := congrArg (fun z : StokesBoundaryValues ((hΩ.boundaryData hb).σ.restrict Γ) =>
      z (0 : Fin 2)) (show stokesBoundaryTrace Ω tr Γ (stokesRectangleQ2VelocityInterpolant M
        (fun _ => f)) = 0 from htest.2)
    simpa only [stokesBoundaryTrace_apply, PiLp.zero_apply,
      stokesRectangleQ2VelocityInterpolant, WithLp.ofLp_toLp] using he

/-- A physical biquadratic degree of freedom is free exactly when its
node lies outside the essential frontier. -/
abbrev FittedMixedQ2FreeNode (Γ : Set V) :=
  {i : M.TensorNode G₂ // i.val ∉ frontier (Ω : Set V) ∩ Γ}

/-- The free physical nodes retain their positions in the full tensor numbering. -/
def fittedMixedQ2FreeNodes (Γ : Set V) : FittedMixedQ2FreeNode M Γ ↪ M.TensorNode G₂ :=
  ⟨Subtype.val, Subtype.val_injective⟩

variable [Finite I]

set_option maxHeartbeats 7000000 in
-- Nodal representation of the scalar space realizes the exact trace kernel.
private theorem fittedQ2FreeScalar_mem_iff
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hΓ : MeasurableSet Γ) (hfit : stokesRectangleEssentialBoundaryFitted M Γ) (u : H[Ω]) :
    u ∈ rectangularQ2FreeScalarSpace M (fittedMixedQ2FreeNodes M Γ) ↔
      u ∈ M.tensorSpace G₂ ∧ poissonBoundaryTrace (hΩ.traceFamily hb) Γ u = 0 := by
  classical
  let X := M.tensorSpace G₂
  let Y := rectangularQ2FreeScalarSpace M (fittedMixedQ2FreeNodes M Γ)
  let φ := M.tensorNodalBasis G₂
  have hCoords : φ.equivFun.symm = M.tensorNodalInterpolation G₂ := by
    change (M.tensorNodalBasis G₂).equivFun.symm = _
    rw [PoissonRectangleQ1Mesh.tensorNodalBasis, Basis.equivFun_ofEquivFun, LinearEquiv.symm_symm]
  constructor
  · have hSpan : Y ≤ X ⊓ (poissonBoundaryTrace (hΩ.traceFamily hb) Γ).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      refine ⟨(φ i.val).property, ?_⟩
      change poissonBoundaryTrace (hΩ.traceFamily hb) Γ (φ i.val).val = 0
      have hBasis : φ i.val = M.tensorNodalInterpolation G₂ (Pi.single i.val 1) := by
        change M.tensorNodalBasis G₂ i.val = _
        rw [PoissonRectangleQ1Mesh.tensorNodalBasis, Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
      rw [hBasis, fittedQ2_trace_zero_iff M hΩ hb hΓ hfit]
      intro j hj
      apply Pi.single_eq_of_ne
      intro h
      exact i.property (by rwa [← h])
    exact fun h => hSpan h
  · rintro ⟨hu, htu⟩
    let w : X := ⟨u, hu⟩
    let a := φ.equivFun w
    have hInterp : M.tensorNodalInterpolation G₂ a = w := by
      rw [← hCoords, LinearEquiv.symm_apply_apply]
    have ha := (fittedQ2_trace_zero_iff M hΩ hb hΓ hfit a).mp (hInterp.symm ▸ htu)
    have hsum : (∑ i, a i • (φ i : H[Ω])) = u := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg X.subtype (φ.sum_equivFun w)
    change u ∈ Y
    rw [← hsum]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.val ∈ frontier (Ω : Set V) ∩ Γ
    · rw [ha i hi, zero_smul]
      exact Y.zero_mem
    · exact Y.smul_mem _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)

/-- The free physical biquadratic nodal fields are exactly the fitted
mixed velocity space in the weak restricted trace. -/
theorem fittedMixedQ2ComponentSpace_eq
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hΓ : MeasurableSet Γ) (hfit : stokesRectangleEssentialBoundaryFitted M Γ) :
    unsteadyComponentVelocitySpace Ω
        (rectangularQ2FreeScalarSpace M (fittedMixedQ2FreeNodes M Γ)) =
      stokesRectangleQ2MixedTestSpace M (hΩ.traceFamily hb) Γ := by
  ext u
  change (∀ a, u a ∈ rectangularQ2FreeScalarSpace M (fittedMixedQ2FreeNodes M Γ)) ↔
    (∀ a, u a ∈ M.tensorSpace G₂) ∧ stokesBoundaryTrace Ω (hΩ.traceFamily hb) Γ u = 0
  simp only [fittedQ2FreeScalar_mem_iff M hΩ hb hΓ hfit]
  constructor
  · intro h
    refine ⟨fun a => (h a).1, ?_⟩
    apply PiLp.ext
    intro a
    simpa only [stokesBoundaryTrace_apply, PiLp.zero_apply] using (h a).2
  · rintro ⟨hu, ht⟩ a
    refine ⟨hu a, ?_⟩
    have h := congrArg
      (fun v : StokesBoundaryValues ((hΩ.boundaryData hb).σ.restrict Γ) => v a) ht
    simpa only [stokesBoundaryTrace_apply, PiLp.zero_apply] using h

/-- The actual fitted mixed biquadratic velocity basis has one function
for every free physical node and coordinate component. -/
def fittedMixedQ2VelocityBasis
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hΓ : MeasurableSet Γ) (hfit : stokesRectangleEssentialBoundaryFitted M Γ) :
    Basis (FittedMixedQ2FreeNode M Γ × Fin 2) ℝ
      (stokesRectangleQ2MixedTestSpace M (hΩ.traceFamily hb) Γ) :=
  (unsteadyComponentVelocityBasis Ω
    (rectangularQ2FreeScalarBasis M (fittedMixedQ2FreeNodes M Γ))).map
    (LinearEquiv.ofEq _ _ (fittedMixedQ2ComponentSpace_eq M hΩ hb hΓ hfit))

set_option maxHeartbeats 3400000 in
-- The basis transport is definitionally the same physical vector family.
open scoped Classical in
/-- The fitted mixed biquadratic velocity mass has the physical
mesh-uniform comparison with its diagonal. -/
theorem fittedMixedQ2VelocityMass_diagonalBounds
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hΓ : MeasurableSet Γ) (hfit : stokesRectangleEssentialBoundaryFitted M Γ) :
    MassDiagonalBounds (1 / 4) (25 / 16)
      (unsteadyVelocityMass Ω (fittedMixedQ2VelocityBasis M hΩ hb hΓ hfit)) :=
  rectangularQ2VelocityMass_diagonalBounds M (fittedMixedQ2FreeNodes M Γ)

end

end ElmanSilvesterWathen.Chapter10
