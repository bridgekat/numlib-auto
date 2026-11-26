/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PlanarStiffness
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1RectangularOutletData
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedTaylorHoodUngauged
import NumlibSurface.ElmanSilvesterWathen.Chapter09.MixedPCD

/-! # The conforming auxiliary pressure basis on a fitted rectangular outlet -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 EuclideanSpace MeasureTheory Module Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" R "]" => SobolevEuclidean 2 1 2 (PoissonRectangle.cell R)
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)

local instance fittedMixedPCDMeasureFinite (R : PoissonRectangle) : IsFiniteMeasure μ[R] :=
  (B[R]).isFiniteMeasure_volume_restrict

/-- The open pressure Dirichlet outlet has positive arclength. Its closure
is the union of fitted boundary sides and differs only on an arclength-null set. -/
structure FittedPCDOutlet {R : PoissonRectangle} {I : Type*}
    (M : PoissonRectangleQ1Mesh R.cell I) (Γ : Set V) : Prop where
  measurable : MeasurableSet Γ
  subset_frontier : Γ ⊆ frontier (R.cell : Set V)
  measure_ne_zero : (B[R]).σ Γ ≠ 0
  closure_ae_eq : closure Γ =ᵐ[(B[R]).σ] Γ
  fitted : stokesRectangleEssentialBoundaryFitted M (closure Γ)

variable {R : PoissonRectangle} {I : Type*} (M : PoissonRectangleQ1Mesh R.cell I) (Γ : Set V)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

/-- Continuous bilinear pressures having the physical zero outlet trace. -/
def fittedMixedPCDPressureSpace : Submodule ℝ H[R] :=
  M.q1Space ⊓ pcdPressureTestSpace T[R] Γ

/-- The auxiliary pressure indices omit the closed outlet vertices,
including the endpoints forced by the continuity of the pressure. -/
abbrev fittedMixedPCDFreeVertex := {i : M.Vertex // i.val ∉ closure Γ}

set_option maxHeartbeats 3800000 in
-- The same trace is represented on the open outlet and its fitted closure.
/-- A continuous bilinear interpolant has zero outlet trace exactly when its
nodal values on the closed outlet vanish. -/
theorem fittedMixedPCD_nodal_mem_iff (hfit : FittedPCDOutlet M Γ) (a : M.Vertex → ℝ) :
    (M.q1NodalInterpolation a : H[R]) ∈ fittedMixedPCDPressureSpace M Γ ↔
      ∀ i : M.Vertex, i.val ∈ closure Γ → a i = 0 := by
  let u := (M.q1NodalInterpolation a : H[R])
  obtain ⟨f, hc, hf, hnodal⟩ := M.q1NodalInterpolation_hasRepresentative a
  have hcl : closure Γ ⊆ frontier (R.cell : Set V) :=
    closure_minimal hfit.subset_frontier isClosed_frontier
  have hμ : (B[R]).σ.restrict (closure Γ) = (B[R]).σ.restrict Γ :=
    Measure.restrict_congr_set hfit.closure_ae_eq
  change (u ∈ M.q1Space ∧ poissonBoundaryTrace T[R] Γ u = 0) ↔ _
  constructor
  · rintro ⟨_, hz⟩
    have htrace := (poissonBoundaryTrace_ae_eq T[R] Γ u).trans
      (ae_restrict_of_ae ((T[R]).traceL_ae_eq 2 ENNReal.ofNat_ne_top u _ hf hc))
    have hz' := htrace.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hz)
    rw [← hμ] at hz'
    have hzero := stokesRectangle_eqOn_fittedEssential_of_ae_eq R M
      isClosed_closure.measurableSet hfit.fitted hc continuousOn_const hz'
    intro i hi
    exact (hnodal i).symm.trans (hzero ⟨hcl hi, hi⟩)
  · intro hz
    obtain ⟨g, hg⟩ := (M.q1NodalInterpolation a).property
    change M.q1Interp g = u at hg
    have hrep : M.glued g =ᵐ[μ[R]] f := (M.fn_q1Interp g).symm.trans (hg.symm ▸ hf)
    have hsame := (M.continuousOn_glued g).eqOn_closure_of_ae_eq R.cell.isOpen hc hrep
    obtain ⟨sides, hsides⟩ := hfit.fitted
    have hSides : M.essentialSides sides = closure Γ := by
      rw [hsides, inter_eq_right.mpr hcl]
    have hn (e : I × Fin 4) (he : e ∈ sides) (j : Fin 4)
        (hj : (M.cells e.1).vertex j ∈ (M.cells e.1).edge e.2) :
        g ((M.cells e.1).vertex j) = 0 := by
      let v : M.Vertex := ⟨_, ⟨(e.1, j), rfl⟩⟩
      change g v.val = 0
      have hv : v.val ∈ closure (R.cell : Set V) :=
        closure_mono (M.cell_le e.1) ((M.cells e.1).vertex_mem_closure_cell j)
      exact (M.glued_vertex g e.1 j).symm.trans
        ((hsame hv).trans ((hnodal v).trans (hz v (hSides ▸ mem_iUnion₂.mpr ⟨e, he, hj⟩))))
    have ha : M.AgreeOnSideVertices sides g 0 :=
      fun e he => ⟨hn e he _ (left_mem_segment ℝ _ _), hn e he _ (right_mem_segment ℝ _ _)⟩
    have hside₀ : poissonBoundaryTrace T[R] (M.essentialSides sides) (M.q1Interp g) = 0 := by
      simpa only [show M.q1Interp (0 : V → ℝ) = 0 from map_zero M.q1InterpLinear, map_zero]
        using M.q1Interp_trace_eq_of_agree T[R] sides ha
    have hside : poissonBoundaryTrace T[R] (M.essentialSides sides) u = 0 :=
      hg ▸ hside₀
    rw [hSides] at hside
    have htrace := (poissonBoundaryTrace_ae_eq T[R] (closure Γ) u).trans
      (ae_restrict_of_ae ((T[R]).traceL_ae_eq 2 ENNReal.ofNat_ne_top u _ hf hc))
    have hz' := htrace.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hside)
    rw [hμ] at hz'
    have htraceΓ : (poissonBoundaryTrace T[R] Γ u : V → ℝ) =ᵐ[(B[R]).σ.restrict Γ] f :=
      (poissonBoundaryTrace_ae_eq T[R] Γ u).trans
        (ae_restrict_of_ae ((T[R]).traceL_ae_eq 2 ENNReal.ofNat_ne_top u _ hf hc))
    exact ⟨(M.q1NodalInterpolation a).property,
      Lp.eq_zero_iff_ae_eq_zero.mpr (htraceΓ.trans hz')⟩

open Classical in
private theorem q1MassBasis_eq_nodal [Fintype I] (i : M.Vertex) :
    poissonQ1MassBasis M i = M.q1NodalInterpolation (Pi.single i 1) := by
  rw [poissonQ1MassBasis, Basis.coe_ofEquivFun, LinearEquiv.symm_symm]

private abbrev freeInclusion : fittedMixedPCDFreeVertex M Γ ↪ M.Vertex :=
  Function.Embedding.subtype fun i : M.Vertex => i.val ∉ closure Γ

set_option maxHeartbeats 1300000 in
-- The coefficient reconstruction is transported from the full nodal equivalence.
private theorem fittedMixedPCD_span_eq [Fintype I] (hfit : FittedPCDOutlet M Γ) :
    Submodule.span ℝ (Set.range fun i => (poissonQ1MassBasis M (freeInclusion M Γ i) : H[R])) =
      fittedMixedPCDPressureSpace M Γ := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change (poissonQ1MassBasis M i.val : H[R]) ∈ fittedMixedPCDPressureSpace M Γ
    rw [q1MassBasis_eq_nodal]
    apply (fittedMixedPCD_nodal_mem_iff M Γ hfit _).mpr
    intro j hj
    apply Pi.single_eq_of_ne
    intro h
    subst j
    exact i.property hj
  · intro u hu
    let q : M.q1Space := ⟨u, hu.1⟩
    let a := (M.q1NodalInterpolation).symm q
    have ha : ∀ i : M.Vertex, i.val ∈ closure Γ → a i = 0 :=
      (fittedMixedPCD_nodal_mem_iff M Γ hfit a).mp (by
        simpa only [a, LinearEquiv.apply_symm_apply] using hu)
    have hsum := congrArg Subtype.val ((poissonQ1MassBasis M).sum_equivFun q)
    simp only [Submodule.coe_sum, Submodule.coe_smul, poissonQ1MassBasis, Basis.equivFun_ofEquivFun]
      at hsum
    change (∑ i, a i • (poissonQ1MassBasis M i : H[R])) = u at hsum
    rw [← hsum]
    apply Submodule.sum_mem
    intro i _
    by_cases h : i.val ∈ closure Γ
    · rw [ha i h, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, h⟩, rfl⟩)

/-- The auxiliary basis consists of the original physical pressure hats at
the nodes left free by the outlet condition. -/
def fittedMixedPCDPressureBasis [Fintype I] (hfit : FittedPCDOutlet M Γ) :
    Basis (fittedMixedPCDFreeVertex M Γ) ℝ (fittedMixedPCDPressureSpace M Γ) :=
  (poissonFreeNodalBasis (poissonQ1MassBasis M) (freeInclusion M Γ)).map
    (LinearEquiv.ofEq _ _ (fittedMixedPCD_span_eq M Γ hfit))

set_option maxHeartbeats 1500000 in
-- Transport of a basis vector compares the ambient Sobolev elements.
/-- A free auxiliary basis vector is the corresponding full Q₁ pressure hat. -/
theorem fittedMixedPCDPressureBasis_apply [Fintype I] (hfit : FittedPCDOutlet M Γ)
    (i : fittedMixedPCDFreeVertex M Γ) :
    (fittedMixedPCDPressureBasis M Γ hfit i : H[R]) = (poissonQ1MassBasis M i.val : H[R]) := by
  rw [fittedMixedPCDPressureBasis, Basis.map_apply, LinearEquiv.coe_ofEq_apply]
  have h : LinearIndependent ℝ (fun j : fittedMixedPCDFreeVertex M Γ =>
      (poissonQ1MassBasis M (freeInclusion M Γ j) : H[R])) :=
    ((poissonQ1MassBasis M).linearIndependent.map' M.q1Space.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).comp
        (freeInclusion M Γ) (freeInclusion M Γ).injective
  exact Basis.coe_span_apply h i

set_option maxHeartbeats 1500000 in
-- The assembled pressure and Sobolev hat use different ambient carriers.
/-- The auxiliary hats have exactly the volume coordinates inherited from the
unconstrained Taylor–Hood pressure basis. -/
theorem fittedMixedPCDPressureBasis_volume [Fintype I] (hfit : FittedPCDOutlet M Γ)
    (i : fittedMixedPCDFreeVertex M Γ) :
    poissonVolumeValue (fittedMixedPCDPressureBasis M Γ hfit i : H[R]) =
      (stokesFittedTaylorHoodFullPressureBasis M i.val : StokesPressure R.cell) := by
  classical
  rw [fittedMixedPCDPressureBasis_apply, q1MassBasis_eq_nodal,
    stokesFittedTaylorHoodFullPressureBasis, Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  rfl

open Classical in
/-- Positive outlet arclength and side fitting eliminate at least one
physical vertex from the full pressure index. -/
theorem fittedMixedPCD_freeVertex_card_lt [Finite I] (hfit : FittedPCDOutlet M Γ) :
    Fintype.card (fittedMixedPCDFreeVertex M Γ) < Fintype.card M.Vertex := by
  have hne : Γ.Nonempty := nonempty_iff_ne_empty.mpr fun he => hfit.measure_ne_zero
    (by rw [he, measure_empty])
  obtain ⟨x, hx⟩ := hne
  obtain ⟨sides, hsides⟩ := hfit.fitted
  have hx' : x ∈ M.essentialSides sides :=
    hsides.symm ▸ ⟨hfit.subset_frontier hx, subset_closure hx⟩
  obtain ⟨e, he, _⟩ := mem_iUnion₂.mp hx'
  let j : M.Vertex := ⟨_, ⟨(e.1, PoissonRectangle.edgeStart e.2), rfl⟩⟩
  have hj : j.val ∈ closure Γ :=
    (show j.val ∈ frontier (R.cell : Set V) ∩ closure Γ from
      hsides ▸ mem_iUnion₂.mpr ⟨e, he, left_mem_segment ℝ _ _⟩).2
  refine Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := j) ?_
  rintro ⟨v, hv⟩
  exact v.property ((congrArg (fun i : M.Vertex => i.val) hv).symm ▸ hj)

end
end ElmanSilvesterWathen.Chapter09
