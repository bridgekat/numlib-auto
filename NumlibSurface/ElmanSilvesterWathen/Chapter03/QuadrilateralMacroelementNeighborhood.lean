/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TrapezoidPairMacroelement
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesBogovskiiRightInverse
import Mathlib.Topology.Maps.Proper.Basic

/-! # Openness of physical enclosed quadrilateral macroelement stability -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 ContinuousLinearMap EuclideanSpace MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace Topology

noncomputable section

private theorem stable_iff_gauged {D : Opens (FlowSpace 2)}
    [IsFiniteMeasure (volume.restrict (D : Set (FlowSpace 2)))]
    (X : Submodule ℝ (StokesVelocity D)) (Q : Submodule ℝ (StokesPressure D))
    (hQ : stokesConstantPressure D ∈ Q)
    (hX : ∀ v : X, stokesPressureForm D (stokesConstantPressure D) v = 0) :
    macroelementStability D X Q ↔
      ∀ p : Q, (p : StokesPressure D) ∈ stokesMeanZeroPressure D →
        (∀ v : X, stokesPressureForm D (p : StokesPressure D) v = 0) → p = 0 := by
  rw [macroelementStability_iff]
  constructor
  · intro h p hp hv
    obtain ⟨c, hc⟩ := (h p).mp ⟨p.property, hv⟩
    have hmean := (mem_stokesMeanZeroPressure_iff_inner D p).mp hp
    rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq] at hmean
    apply Subtype.ext
    change (p : StokesPressure D) = 0
    rcases mul_eq_zero.mp hmean with hz | hz
    · rw [← hc, hz, zero_smul]
    · have ho : stokesConstantPressure D = 0 := norm_eq_zero.mp (by nlinarith [hz])
      rw [← hc, ho, smul_zero]
  · intro h p
    constructor
    · rintro ⟨hp, hv⟩
      let a : ℝ := ⟪stokesConstantPressure D, p⟫_ℝ /
        ⟪stokesConstantPressure D, stokesConstantPressure D⟫_ℝ
      let r := stokesPressureMeanZeroProjection D p
      have hr : r = p - a • stokesConstantPressure D := rfl
      have hrQ : r ∈ Q := hr ▸ Q.sub_mem hp (Q.smul_mem a hQ)
      have hr0 : (⟨r, hrQ⟩ : Q) = 0 := h ⟨r, hrQ⟩
        (stokesPressureMeanZeroProjection_mem D p) (fun v => by
          change stokesPressureForm D r v = 0
          rw [hr, map_sub, map_smul, sub_apply,
            smul_apply, hv v, hX v, smul_zero, sub_zero])
      refine ⟨a, ?_⟩
      have he := congrArg (fun q : Q => (q : StokesPressure D)) hr0
      change r = 0 at he
      rw [hr] at he
      exact (sub_eq_zero.mp he).symm
    · rintro ⟨c, rfl⟩
      exact ⟨Q.smul_mem c hQ, fun v => by
        rw [map_smul, smul_apply, hX v, smul_zero]⟩

private theorem isOpen_gaugedKernel {J P K : Type*} [TopologicalSpace J]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (g : J → P →L[ℝ] ℝ) (b : J → K → P →L[ℝ] ℝ)
    (hg : Continuous g) (hb : ∀ k, Continuous fun j => b j k) :
    IsOpen {j | ∀ p, g j p = 0 → (∀ k, b j k p = 0) → p = 0} := by
  let : ProperSpace P := FiniteDimensional.proper ℝ P
  let C := Metric.sphere (0 : P) 1
  let : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let A : Set (J × C) := {x | g x.1 x.2 = 0} ∩ ⋂ k, {x | b x.1 k x.2 = 0}
  have hA : IsClosed A := by
    refine (isClosed_eq ((hg.comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)) continuous_const).inter ?_
    exact isClosed_iInter fun k => isClosed_eq (((hb k).comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)) continuous_const
  rw [show {j | ∀ p, g j p = 0 → (∀ k, b j k p = 0) → p = 0} =
      (Prod.fst '' A)ᶜ by
    ext j
    constructor
    · intro h
      rintro ⟨⟨_, p⟩, hp, rfl⟩
      have hnorm : ‖(p : P)‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using
          (show (p : P) ∈ Metric.sphere (0 : P) 1 from p.property)
      have h0 := h (p : P) hp.1 (fun k => mem_iInter.mp hp.2 k)
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    · intro hj p hgp hbp
      by_contra hp
      have hn := norm_pos_iff.mpr hp
      let w : P := ‖p‖⁻¹ • p
      have hw : w ∈ C := by
        change dist w 0 = 1
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
          inv_mul_cancel₀ hn.ne']
      apply hj
      refine ⟨(j, ⟨w, hw⟩), ⟨?_, mem_iInter.mpr (fun k => ?_)⟩, rfl⟩
      · change g j w = 0
        rw [map_smul, hgp, smul_zero]
      · change b j k w = 0
        rw [map_smul, hbp k, smul_zero]]
  exact (isClosedMap_fst_of_compactSpace A hA).isOpen_compl

local notation "V" => FlowSpace 2
local notation "LP" => Fin 2 → Fin 2
local notation "LV" => Fin 2 → Fin 3

set_option maxHeartbeats 800000 in
-- The weak divergence lemma is indexed by the spatial dimension minus two.
private theorem constant_annihilates {D : Opens V}
    [IsFiniteMeasure (volume.restrict (D : Set V))]
    (v : stokesZeroBoundaryVelocity D) :
    stokesPressureForm D (stokesConstantPressure D) v = 0 := by
  have hm := stokesDivergence_mem_meanZero_of_zeroBoundary (d := 0) (Ω := D) v
  exact (mem_stokesMeanZeroPressure_iff_inner D _).mp hm

section Fitted

variable {J I ι κ : Type*} [TopologicalSpace J] [Finite I] [Finite ι]
  {D : J → Opens V} (M : ∀ j, PoissonConvexQuadrilateralMesh (D j) I)
  [∀ j, IsFiniteMeasure (volume.restrict (D j : Set V))]
  {π : I → LP → ι} {adjacent : I → κ → LV → Prop}
  (B : ∀ j, StokesQuadrilateralMacroelementBasis π adjacent (M j))

omit [TopologicalSpace J] in
private theorem constant_mem_fitted (j : J) :
    stokesConstantPressure (D j) ∈ (B j).pressureSpace := by
  let : Fintype ι := Fintype.ofFinite _
  let : Fintype (M j).q1Assembly.nodes := Fintype.ofFinite _
  have h : ∑ i, ((B j).pressureBasis i : StokesPressure (D j)) = stokesConstantPressure (D j) := by
    simp only [(B j).pressureBasis_eq]
    rw [(B j).pressureNode.sum_comp, stokesQuadrilateralQ1NodalPressure_sum]
  rw [← h]
  exact Submodule.sum_mem _ fun i _ => ((B j).pressureBasis i).property

private theorem coeff_sum {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (basis : Module.Basis ι ℝ E) (p : EuclideanSpace ℝ ι) :
    basis.equivFun.symm p.ofLp = ∑ i, p i • basis i :=
  basis.equivFun_symm_apply _

set_option maxHeartbeats 1400000 in
-- Use a common coefficient sphere to detect loss of the actual physical pressure kernel.
/-- With fixed nodal incidence and homogeneous velocity spaces, physical quadrilateral
macroelement stability is open in the continuous vertex data. Only the stable center of a
neighborhood needs a kernel proof. -/
theorem stokesBilinearMacroelement_isOpen_stable
    (hvertex : ∀ e, Continuous (fun j => (M j).vertex e))
    (hzero : ∀ j, (B j).velocitySpace ≤ stokesZeroBoundaryVelocity (D j)) :
    IsOpen {j | macroelementStability (D j) (B j).velocitySpace (B j).pressureSpace} := by
  let : Fintype I := Fintype.ofFinite _
  let : Fintype ι := Fintype.ofFinite _
  let P := EuclideanSpace ℝ ι
  let mean (j : J) (i : ι) :=
    ⟪stokesConstantPressure (D j), ((B j).pressureBasis i : StokesPressure (D j))⟫_ℝ
  let row (j : J) (k : Fin 2 × κ) (i : ι) :=
    stokesPressureForm (D j) ((B j).pressureBasis i) ((B j).velocityBasis k)
  let F (m : ι → ℝ) : P →L[ℝ] ℝ := ∑ i, m i • EuclideanSpace.proj i
  obtain ⟨w, z, hw, hz⟩ := exists_stokesMacroelement_twoPointLegendreRule
  have hm (i : ι) : Continuous fun j => mean j i := continuousOn_univ.mp (by
    simpa only [mean, (fun j => (B j).pressureBasis_eq)] using
      stokesBilinearMacroelement_continuousOn_pressureMean M (fun j => (B j).pressureNode)
        π hw hz (S := univ) (fun e => (hvertex e).continuousOn)
        (fun j => (B j).pressureIncidence) i)
  have hb (k : Fin 2 × κ) (i : ι) : Continuous fun j => row j k i := by
    rcases k with ⟨a, k⟩
    apply continuousOn_univ.mp
    simpa only [row, (fun j => (B j).pressureBasis_eq), (fun j => (B j).velocityBasis_eq)]
      using stokesBilinearMacroelement_continuousOn_pressureDivergence M
        (fun j => (B j).pressureNode) (fun j => (B j).velocityNode) π adjacent hw hz
        (S := univ) (fun e => (hvertex e).continuousOn) (fun j => (B j).pressureIncidence)
        (fun j => (B j).velocityIncidence) a i k
  have hF (m : J → ι → ℝ) (hc : ∀ i, Continuous fun j => m j i) :
      Continuous (fun j => F (m j)) :=
    continuous_finsetSum _ fun i _ => (hc i).smul continuous_const
  let Q (j : J) : P ≃ₗ[ℝ] (B j).pressureSpace :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).trans (B j).pressureBasis.equivFun.symm
  have hQ (j : J) (p : P) : Q j p = ∑ i, p i • (B j).pressureBasis i :=
    coeff_sum (B j).pressureBasis p
  have hmean (j : J) (p : P) : F (mean j) p = 0 ↔
      (Q j p : StokesPressure (D j)) ∈ stokesMeanZeroPressure (D j) := by
    rw [mem_stokesMeanZeroPressure_iff_inner, hQ]
    simp only [F, sum_apply, smul_apply, smul_eq_mul,
      Submodule.coe_sum, Submodule.coe_smul, inner_sum, real_inner_smul_right, mean,
      mul_comm]
    rfl
  have hrow (j : J) (p : P) (k : Fin 2 × κ) :
      F (row j k) p = stokesPressureForm (D j) (Q j p) ((B j).velocityBasis k) := by
    let f : StokesPressure (D j) →L[ℝ] ℝ :=
      (stokesPressureForm (D j)).flip ((B j).velocityBasis k)
    change F (row j k) p = f (Q j p)
    rw [hQ]
    simp only [F, sum_apply, smul_apply, smul_eq_mul,
      Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, row,
      mul_comm, f, ContinuousLinearMap.flip_apply]
    rfl
  convert isOpen_gaugedKernel (fun j => F (mean j)) (fun j k => F (row j k))
    (hF mean hm) (fun k => hF (fun j => row j k) (hb k)) using 1
  ext j
  change macroelementStability (D j) (B j).velocitySpace (B j).pressureSpace ↔ _
  rw [stable_iff_gauged _ _ (constant_mem_fitted M B j) (fun v =>
    constant_annihilates (⟨v, hzero j v.property⟩ : stokesZeroBoundaryVelocity (D j)))]
  constructor
  · intro hs p hp hv
    apply (Q j).injective
    rw [map_zero]
    apply hs _ ((hmean j p).mp hp)
    intro v
    let f := ((stokesPressureForm (D j) (Q j p)).comp (B j).velocitySpace.subtypeL).toLinearMap
    have hf : f = 0 := (B j).velocityBasis.ext (fun k => by
      change stokesPressureForm (D j) (Q j p) ((B j).velocityBasis k) = 0
      exact (hrow j p k).symm.trans (hv k))
    exact LinearMap.congr_fun hf v
  · intro hs p hp hv
    have hp' := hs ((Q j).symm p) (by rw [hmean, LinearEquiv.apply_symm_apply]; exact hp)
      (fun k => by rw [hrow, LinearEquiv.apply_symm_apply]; exact hv ((B j).velocityBasis k))
    calc
      p = Q j ((Q j).symm p) := ((Q j).apply_symm_apply p).symm
      _ = Q j 0 := congrArg (Q j) hp'
      _ = 0 := map_zero (Q j)

end Fitted


/-- A fitted quadrilateral shape with fixed pressure and velocity labels and homogeneous
physical velocity space. The domain and Sobolev spaces may vary between shapes. -/
structure EnclosedQuadrilateralMacroelement {I ι κ : Type*} [Finite I]
    (π : I → LP → ι) (adjacent : I → κ → LV → Prop) where
  domain : Opens V
  finiteVolume : IsFiniteMeasure (volume.restrict (domain : Set V))
  mesh : PoissonConvexQuadrilateralMesh domain I
  basis : StokesQuadrilateralMacroelementBasis π adjacent mesh
  homogeneous : basis.velocitySpace ≤ stokesZeroBoundaryVelocity domain

/-- Around any stable fitted enclosed patch, there is an open ball in the full vertex
coordinate space in which every actual fitted enclosed patch with the same labeled
incidence is stable. The nearby patches may change their physical domains. -/
theorem EnclosedQuadrilateralMacroelement.exists_vertexBall_stable
    {I ι κ : Type*} [Fintype I] [Finite ι]
    {π : I → LP → ι} {adjacent : I → κ → LV → Prop}
    (C : EnclosedQuadrilateralMacroelement π adjacent)
    (hC : let _ := C.finiteVolume
      macroelementStability C.domain C.basis.velocitySpace C.basis.pressureSpace) :
    ∃ r > 0, ∀ N : EnclosedQuadrilateralMacroelement π adjacent,
      dist N.mesh.vertex C.mesh.vertex < r →
        let _ := N.finiteVolume
        macroelementStability N.domain N.basis.velocitySpace N.basis.pressureSpace := by
  let S := EnclosedQuadrilateralMacroelement π adjacent
  let coord (A : S) := A.mesh.vertex
  let : TopologicalSpace S := TopologicalSpace.induced coord inferInstance
  let : ∀ A : S, IsFiniteMeasure (volume.restrict (A.domain : Set V)) := fun A => A.finiteVolume
  have hc : Continuous coord := continuous_induced_dom
  have hs := stokesBilinearMacroelement_isOpen_stable (fun A : S => A.mesh) (fun A => A.basis)
    (fun e => (continuous_apply e).comp hc) (fun A => A.homogeneous)
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp hs
  have hCU : coord C ∈ U := by
    change C ∈ coord ⁻¹' U
    rw [hUeq]
    exact hC
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (coord C) hCU
  refine ⟨r, hr, fun N hN => ?_⟩
  have hm : N ∈ coord ⁻¹' U := hball hN
  rw [hUeq] at hm
  exact hm

/-- A stable parameter of a proper metric fitted family has a closed ball with one
physical mean-zero inf–sup constant. The pressure mass, pressure mean, divergence
and velocity gradient-energy forms are the actual fitted forms on that ball. -/
theorem stokesBilinearMacroelement_uniform_localDivergenceTest_near
    {J I ι κ : Type*} [MetricSpace J] [ProperSpace J] [Finite I] [Finite ι] [Finite κ]
    {D : J → Opens V} (M : ∀ j, PoissonConvexQuadrilateralMesh (D j) I)
    [∀ j, IsFiniteMeasure (volume.restrict (D j : Set V))]
    {π : I → LP → ι} {adjacent : I → κ → LV → Prop}
    (B : ∀ j, StokesQuadrilateralMacroelementBasis π adjacent (M j))
    (hvertex : ∀ e, Continuous fun j => (M j).vertex e)
    (hzero : ∀ j, (B j).velocitySpace ≤ stokesZeroBoundaryVelocity (D j))
    (j₀ : J) (h₀ : macroelementStability (D j₀) (B j₀).velocitySpace (B j₀).pressureSpace) :
    ∃ r > 0, ∃ β > 0, ∀ j ∈ Metric.closedBall j₀ r,
      ∀ p : ↥((B j).pressureSpace ⊓ stokesMeanZeroPressure (D j)), ∃ v : (B j).velocitySpace,
        stokesVelocityGradientNorm (v : StokesVelocity (D j)) ≤ ‖p‖ ∧
          β * ‖p‖ ^ 2 ≤ stokesPressureForm (D j) (p : StokesPressure (D j)) v := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (stokesBilinearMacroelement_isOpen_stable M B hvertex hzero) j₀ h₀
  have hstable (j : J) (hj : j ∈ Metric.closedBall j₀ (r / 2)) :
      macroelementStability (D j) (B j).velocitySpace (B j).pressureSpace :=
    hball ((Metric.closedBall_subset_ball (half_lt_self hr)) hj)
  obtain ⟨β, hβ, htest⟩ := stokesBilinearMacroelement_uniform_localDivergenceTest M
    (fun j => (B j).pressureNode) (fun j => (B j).velocityNode) π adjacent
    (isCompact_closedBall j₀ (r / 2)) (fun e => (hvertex e).continuousOn)
    (fun j => (B j).pressureIncidence) (fun j => (B j).velocityIncidence)
    (fun j => (B j).velocitySpace) (fun j => (B j).pressureSpace)
    (fun j => (B j).velocityBasis) (fun j => (B j).pressureBasis)
    (fun j => (B j).pressureBasis_eq) (fun j => (B j).velocityBasis_eq) hstable
  exact ⟨r / 2, half_pos hr, β, hβ, htest⟩



/-- On a first-countable fitted parameter space, all four physical coefficient forms
are continuous in the vertices. The energy proof uses the compact trace of each
convergent sequence of shapes. -/
theorem stokesBilinearMacroelement_continuous_forms
    {J I ι κ : Type*} [TopologicalSpace J] [T2Space J] [FirstCountableTopology J]
    [Finite I] [Finite ι] {D : J → Opens V} (M : ∀ j, PoissonConvexQuadrilateralMesh (D j) I)
    [∀ j, IsFiniteMeasure (volume.restrict (D j : Set V))]
    {π : I → LP → ι} {adjacent : I → κ → LV → Prop}
    (B : ∀ j, StokesQuadrilateralMacroelementBasis π adjacent (M j))
    (hvertex : ∀ e, Continuous fun j => (M j).vertex e) :
    (∀ i, Continuous fun j =>
      ⟪stokesConstantPressure (D j), ((B j).pressureBasis i : StokesPressure (D j))⟫_ℝ) ∧
    (∀ i k, Continuous fun j =>
      stokesPressureForm (D j) ((B j).pressureBasis i) ((B j).velocityBasis k)) ∧
    (∀ i l, Continuous fun j =>
      ⟪((B j).pressureBasis i : StokesPressure (D j)), ((B j).pressureBasis l)⟫_ℝ) ∧
    (∀ k l, Continuous fun j =>
      stokesVelocityForm (D j) ((B j).velocityBasis k) ((B j).velocityBasis l)) := by
  let : Fintype I := Fintype.ofFinite _
  obtain ⟨w, z, hw, hz⟩ := exists_stokesMacroelement_twoPointLegendreRule
  refine ⟨fun i => ?_, ?_, fun i l => ?_, ?_⟩
  · apply continuousOn_univ.mp
    simpa only [fun j => (B j).pressureBasis_eq] using
      stokesBilinearMacroelement_continuousOn_pressureMean M (fun j => (B j).pressureNode)
        π hw hz (S := univ) (fun e => (hvertex e).continuousOn)
        (fun j => (B j).pressureIncidence) i
  · rintro i ⟨a, k⟩
    apply continuousOn_univ.mp
    simpa only [fun j => (B j).pressureBasis_eq, fun j => (B j).velocityBasis_eq] using
      stokesBilinearMacroelement_continuousOn_pressureDivergence M
        (fun j => (B j).pressureNode) (fun j => (B j).velocityNode) π adjacent hw hz
        (S := univ) (fun e => (hvertex e).continuousOn) (fun j => (B j).pressureIncidence)
        (fun j => (B j).velocityIncidence) a i k
  · apply continuousOn_univ.mp
    simpa only [fun j => (B j).pressureBasis_eq] using
      stokesBilinearMacroelement_continuousOn_pressureMass M (fun j => (B j).pressureNode)
        π hw hz (S := univ) (fun e => (hvertex e).continuousOn)
        (fun j => (B j).pressureIncidence) i l
  · rintro ⟨a, k⟩ ⟨b, l⟩
    apply continuous_iff_seqContinuous.mpr
    intro seq j hseq
    let S := insert j (range seq)
    have hS : IsCompact S := hseq.isCompact_insert_range
    have hc : ContinuousOn (fun j =>
        stokesVelocityForm (D j) ((B j).velocityBasis (a, k)) ((B j).velocityBasis (b, l))) S := by
      simp only [fun j => (B j).velocityBasis_eq, stokesVelocityForm_single]
      by_cases hab : a = b
      · simpa only [ite_eq_left hab] using
          stokesBilinearMacroelement_continuousOn_velocityEnergy hS M
            (fun j => (B j).velocityNode) adjacent (fun e => (hvertex e).continuousOn)
            (fun j => (B j).velocityIncidence) k l
      · simpa only [ite_eq_right hab] using (continuousOn_const (c := (0 : ℝ)) (s := S))
    have he : Filter.Tendsto seq Filter.atTop (𝓝[S] j) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq, Filter.Eventually.of_forall fun n =>
        mem_insert_of_mem _ (mem_range_self n)⟩
    exact (hc j (mem_insert _ _)).tendsto.comp he

/-- The physical trapezoid pair supplies a fitted enclosed shape for the vertex
neighborhood theorem. Its zero-boundary space uses the actual free nodal basis. -/
def trapezoidPair_enclosedMacroelement
    {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    EnclosedQuadrilateralMacroelement trapezoidPairPressureLabel
      trapezoidPairVelocityIncidence where
  domain := trapezoidPairDomain t
  finiteVolume := trapezoidPair_finiteMeasure ht
  mesh := trapezoidPairMesh ht
  basis := trapezoidPairBasis ht
  homogeneous := by
    intro v hv
    let B := trapezoidPairBasis ht
    let u : B.velocitySpace := ⟨v, hv⟩
    have he := congrArg (fun z : B.velocitySpace => (z : StokesVelocity (trapezoidPairDomain t)))
      (B.velocityBasis.sum_equivFun u)
    push_cast [Submodule.coe_sum, Submodule.coe_smul] at he
    rw [← show _ = v from he]
    apply Submodule.sum_mem
    rintro ⟨a, k⟩ -
    apply Submodule.smul_mem
    rw [show (B.velocityBasis (a, k) : StokesVelocity (trapezoidPairDomain t)) =
        _ from trapezoidPair_velocityBasis_eq_freeBasis ht a k]
    intro i
    by_cases hi : i = a
    · subst i
      rw [PiLp.single_eq_same]
      exact ((trapezoidPairMesh ht).q2Assembly.basis (by decide)
        (trapezoidPairFreeNodes ht k)).val.property
    · rw [PiLp.single_eq_of_ne 2 hi]
      exact Submodule.zero_mem _

/-- Every slope of the constructed trapezoid family, including a nonzero slope
and either endpoint, has a stable open vertex neighborhood among all fitted
enclosed patches with its incidence. Fittedness and the labeled spaces specify
the admissible neighboring shapes. -/
theorem trapezoidPair_exists_vertexBall_stable
    {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    ∃ r > 0, ∀ N : EnclosedQuadrilateralMacroelement trapezoidPairPressureLabel
        trapezoidPairVelocityIncidence,
      dist N.mesh.vertex (trapezoidPairVertex t) < r →
        let _ := N.finiteVolume
        macroelementStability N.domain N.basis.velocitySpace N.basis.pressureSpace := by
  let C := trapezoidPair_enclosedMacroelement ht
  let : IsFiniteMeasure (volume.restrict (trapezoidPairDomain t : Set V)) :=
    trapezoidPair_finiteMeasure ht
  exact C.exists_vertexBall_stable
    (trapezoidPair_macroelementStability (trapezoidPairBasis ht) ht rfl)

end
end ElmanSilvesterWathen.Chapter03
