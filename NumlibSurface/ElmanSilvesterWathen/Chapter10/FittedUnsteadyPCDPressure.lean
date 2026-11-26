/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.MixedPCD
import NumlibSurface.ElmanSilvesterWathen.Chapter10.FittedMixedQ2VelocityMass

/-! # The fitted auxiliary pressure trace space on planar Lipschitz outlets -/

namespace ElmanSilvesterWathen.Chapter10

open Chapter01 Chapter03 Chapter09 EuclideanSpace MeasureTheory Module Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D

/-- The closure of the open pressure Dirichlet outlet is a union of fitted
boundary sides and differs from the outlet on an arclength-null set. -/
structure FittedUnsteadyPCDOutlet {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (Γ : Set V)
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V)) : Prop where
  measurable : MeasurableSet Γ
  subset_frontier : Γ ⊆ frontier (Ω : Set V)
  closure_ae_eq : closure Γ =ᵐ[(hΩ.boundaryData hb).σ] Γ
  fitted : stokesRectangleEssentialBoundaryFitted M (closure Γ)

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I) (Γ : Set V)
  {hΩ : IsLipschitzDomain (Ω : Set V)} {hb : Bornology.IsBounded (Ω : Set V)}

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

/-- Continuous bilinear pressures having the physical zero outlet trace. -/
def fittedUnsteadyPCDPressureSpace
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V)) :
    Submodule ℝ H[Ω] :=
  M.q1Space ⊓ pcdPressureTestSpace (hΩ.traceFamily hb) Γ

/-- The auxiliary pressure indices omit the closed outlet vertices,
including the endpoints forced by the continuity of the pressure. -/
abbrev fittedUnsteadyPCDFreeVertex := {i : M.Vertex // i.val ∉ closure Γ}

set_option maxHeartbeats 3800000 in
-- The same trace is represented on the open outlet and its fitted closure.
/-- A continuous bilinear interpolant has zero physical outlet trace exactly
when its nodal values on the fitted closed outlet vanish. -/
theorem fittedUnsteadyPCD_nodal_mem_iff (hfit : FittedUnsteadyPCDOutlet M Γ hΩ hb)
    (a : M.Vertex → ℝ) :
    (M.q1NodalInterpolation a : H[Ω]) ∈ fittedUnsteadyPCDPressureSpace M Γ hΩ hb ↔
      ∀ i : M.Vertex, i.val ∈ closure Γ → a i = 0 := by
  let tr := hΩ.traceFamily hb
  let u := (M.q1NodalInterpolation a : H[Ω])
  obtain ⟨f, hc, hf, hnodal⟩ := M.q1NodalInterpolation_hasRepresentative a
  have hcl : closure Γ ⊆ frontier (Ω : Set V) :=
    closure_minimal hfit.subset_frontier isClosed_frontier
  have hμ : (hΩ.boundaryData hb).σ.restrict (closure Γ) = (hΩ.boundaryData hb).σ.restrict Γ :=
    Measure.restrict_congr_set hfit.closure_ae_eq
  change (u ∈ M.q1Space ∧ poissonBoundaryTrace tr Γ u = 0) ↔ _
  constructor
  · rintro ⟨_, hz⟩
    have htrace := (poissonBoundaryTrace_ae_eq tr Γ u).trans
      (ae_restrict_of_ae (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top u _ hf hc))
    have hz' := htrace.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hz)
    rw [← hμ] at hz'
    have htraceClosure := (poissonBoundaryTrace_ae_eq tr (closure Γ) u).trans
      (ae_restrict_of_ae (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top u _ hf hc))
    have hzClosure := Lp.eq_zero_iff_ae_eq_zero.mpr (htraceClosure.trans hz')
    have hzero := eqOn_zero_of_fittedBoundaryTrace_zero M hΩ hb
      isClosed_closure.measurableSet hfit.fitted u f hf hc hzClosure
    intro i hi
    exact (hnodal i).symm.trans (hzero ⟨hcl hi, hi⟩)
  · intro hz
    obtain ⟨g, hg⟩ := (M.q1NodalInterpolation a).property
    change M.q1Interp g = u at hg
    have hrep : M.glued g =ᵐ[volume.restrict (Ω : Set V)] f :=
      (M.fn_q1Interp g).symm.trans (hg.symm ▸ hf)
    have hsame := (M.continuousOn_glued g).eqOn_closure_of_ae_eq Ω.isOpen hc hrep
    obtain ⟨sides, hsides⟩ := hfit.fitted
    have hSides : M.essentialSides sides = closure Γ := by
      rw [hsides, inter_eq_right.mpr hcl]
    have hn (e : I × Fin 4) (he : e ∈ sides) (j : Fin 4)
        (hj : (M.cells e.1).vertex j ∈ (M.cells e.1).edge e.2) :
        g ((M.cells e.1).vertex j) = 0 := by
      let v : M.Vertex := ⟨_, ⟨(e.1, j), rfl⟩⟩
      change g v.val = 0
      have hv : v.val ∈ closure (Ω : Set V) :=
        closure_mono (M.cell_le e.1) ((M.cells e.1).vertex_mem_closure_cell j)
      exact (M.glued_vertex g e.1 j).symm.trans
        ((hsame hv).trans ((hnodal v).trans (hz v (hSides ▸ mem_iUnion₂.mpr ⟨e, he, hj⟩))))
    have ha : M.AgreeOnSideVertices sides g 0 :=
      fun e he => ⟨hn e he _ (left_mem_segment ℝ _ _), hn e he _ (right_mem_segment ℝ _ _)⟩
    have hside₀ : poissonBoundaryTrace tr (M.essentialSides sides) (M.q1Interp g) = 0 := by
      simpa only [show M.q1Interp (0 : V → ℝ) = 0 from map_zero M.q1InterpLinear, map_zero]
        using M.q1Interp_trace_eq_of_agree tr sides ha
    have hside : poissonBoundaryTrace tr (M.essentialSides sides) u = 0 :=
      hg ▸ hside₀
    rw [hSides] at hside
    have htrace := (poissonBoundaryTrace_ae_eq tr (closure Γ) u).trans
      (ae_restrict_of_ae (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top u _ hf hc))
    have hz' := htrace.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hside)
    rw [hμ] at hz'
    have htraceΓ :
        (poissonBoundaryTrace tr Γ u : V → ℝ) =ᵐ[(hΩ.boundaryData hb).σ.restrict Γ] f :=
      (poissonBoundaryTrace_ae_eq tr Γ u).trans
        (ae_restrict_of_ae (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top u _ hf hc))
    exact ⟨(M.q1NodalInterpolation a).property,
      Lp.eq_zero_iff_ae_eq_zero.mpr (htraceΓ.trans hz')⟩

open Classical in
private theorem q1MassBasis_eq_nodal [Fintype I] (i : M.Vertex) :
    poissonQ1MassBasis M i = M.q1NodalInterpolation (Pi.single i 1) := by
  rw [poissonQ1MassBasis, Basis.coe_ofEquivFun, LinearEquiv.symm_symm]

private abbrev freeInclusion : fittedUnsteadyPCDFreeVertex M Γ ↪ M.Vertex :=
  Function.Embedding.subtype fun i : M.Vertex => i.val ∉ closure Γ

set_option maxHeartbeats 1300000 in
-- The coefficient reconstruction is transported from the full nodal equivalence.
private theorem fittedUnsteadyPCD_span_eq [Fintype I] (hfit : FittedUnsteadyPCDOutlet M Γ hΩ hb) :
    Submodule.span ℝ (Set.range fun i => (poissonQ1MassBasis M (freeInclusion M Γ i) : H[Ω])) =
      fittedUnsteadyPCDPressureSpace M Γ hΩ hb := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change (poissonQ1MassBasis M i.val : H[Ω]) ∈ fittedUnsteadyPCDPressureSpace M Γ hΩ hb
    rw [q1MassBasis_eq_nodal]
    apply (fittedUnsteadyPCD_nodal_mem_iff M Γ hfit _).mpr
    intro j hj
    apply Pi.single_eq_of_ne
    intro h
    subst j
    exact i.property hj
  · intro u hu
    let q : M.q1Space := ⟨u, hu.1⟩
    let a := (M.q1NodalInterpolation).symm q
    have ha : ∀ i : M.Vertex, i.val ∈ closure Γ → a i = 0 :=
      (fittedUnsteadyPCD_nodal_mem_iff M Γ hfit a).mp (by
        simpa only [a, LinearEquiv.apply_symm_apply] using hu)
    have hsum := congrArg Subtype.val ((poissonQ1MassBasis M).sum_equivFun q)
    simp only [Submodule.coe_sum, Submodule.coe_smul, poissonQ1MassBasis, Basis.equivFun_ofEquivFun]
      at hsum
    change (∑ i, a i • (poissonQ1MassBasis M i : H[Ω])) = u at hsum
    rw [← hsum]
    apply Submodule.sum_mem
    intro i _
    by_cases h : i.val ∈ closure Γ
    · rw [ha i h, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, h⟩, rfl⟩)

/-- The auxiliary basis consists of the original physical pressure hats at
the nodes left free by the outlet condition. -/
def fittedUnsteadyPCDPressureBasis [Fintype I] (hfit : FittedUnsteadyPCDOutlet M Γ hΩ hb) :
    Basis (fittedUnsteadyPCDFreeVertex M Γ) ℝ (fittedUnsteadyPCDPressureSpace M Γ hΩ hb) :=
  (poissonFreeNodalBasis (poissonQ1MassBasis M) (freeInclusion M Γ)).map
    (LinearEquiv.ofEq _ _ (fittedUnsteadyPCD_span_eq M Γ hfit))

set_option maxHeartbeats 1500000 in
-- Transport of a basis vector compares the ambient Sobolev elements.
/-- A free auxiliary basis vector is the corresponding full Q₁ pressure hat. -/
theorem fittedUnsteadyPCDPressureBasis_apply [Fintype I] (hfit : FittedUnsteadyPCDOutlet M Γ hΩ hb)
    (i : fittedUnsteadyPCDFreeVertex M Γ) :
    (fittedUnsteadyPCDPressureBasis M Γ hfit i : H[Ω]) = (poissonQ1MassBasis M i.val : H[Ω]) := by
  rw [fittedUnsteadyPCDPressureBasis, Basis.map_apply, LinearEquiv.coe_ofEq_apply]
  have h : LinearIndependent ℝ (fun j : fittedUnsteadyPCDFreeVertex M Γ =>
      (poissonQ1MassBasis M (freeInclusion M Γ j) : H[Ω])) :=
    ((poissonQ1MassBasis M).linearIndependent.map' M.q1Space.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).comp
        (freeInclusion M Γ) (freeInclusion M Γ).injective
  exact Basis.coe_span_apply h i

end

end ElmanSilvesterWathen.Chapter10
