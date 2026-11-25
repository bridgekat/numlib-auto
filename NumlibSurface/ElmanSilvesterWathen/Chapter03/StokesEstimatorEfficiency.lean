/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorMomentsCore
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLocalizedResidual
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousSideRows

/-! # Local efficiency of the fitted rectangular Stokes estimator -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T
local notation "μ[" T "]" => volume.restrict (T : Set V)
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

variable {Ω : Opens V} {I : Type*} {M : PoissonRectangleQ1Mesh Ω I}
  (R : PoissonRectangleSideRefinement M)
  (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
  (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell])

local notation "λ[" e "]" => poissonRectangleSideMeasure M e

private theorem sideMeasure_eq_of_endpoints (e f : I × Fin 4)
    (h : poissonRectangleSideEndpoints M e = poissonRectangleSideEndpoints M f) :
    λ[e] = λ[f] := by
  change edgeMeasure (poissonRectangleSideEndpoints M e).1 (poissonRectangleSideEndpoints M e).2 =
    edgeMeasure (poissonRectangleSideEndpoints M f).1 (poissonRectangleSideEndpoints M f).2
  rw [h]

private theorem edgeBubble_eq_of_endpoints (e f : I × Fin 4)
    (h : poissonRectangleSideEndpoints M e = poissonRectangleSideEndpoints M f) :
    poissonRectangleBubble (M.cells e.1) (some e.2) =ᵐ[λ[e]]
      poissonRectangleBubble (M.cells f.1) (some f.2) := by
  apply (ae_mem_segment (poissonRectangleSideEndpoints M e).1
    (poissonRectangleSideEndpoints M e).2).mono
  intro x hx
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  have he := poissonRectangleBubble_on_side (M.cells e.1) (some e.2) e.2 t
  have hf := poissonRectangleBubble_on_side (M.cells f.1) (some f.2) f.2 t
  rw [ite_eq_left rfl] at he hf
  change poissonRectangleBubble (M.cells e.1) (some e.2)
    (AffineMap.lineMap (poissonRectangleSideEndpoints M e).1
      (poissonRectangleSideEndpoints M e).2 t) = _ at he
  change poissonRectangleBubble (M.cells f.1) (some f.2)
    (AffineMap.lineMap (poissonRectangleSideEndpoints M f).1
      (poissonRectangleSideEndpoints M f).2 t) = _ at hf
  rw [he, h]
  exact hf.symm

/-- The two incidences of a shared side give the same midpoint stress moment. -/
theorem stokesRectangleStressMoment_partner (D : Finset (I × Fin 4))
    (s : (I × Fin 4) → Fin 2 → V → ℝ) (e : I × Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide M R e) (k : Fin 2) :
    stokesRectangleStressMoment R B tr wT pT D s (poissonRectanglePartner M R e he) k =
      stokesRectangleStressMoment R B tr wT pT D s e k := by
  let f := poissonRectanglePartner M R e he
  have hf := poissonRectanglePartner_not_boundary M R e he
  have hend := (poissonRectanglePartner_endpoints M R e he).1
  unfold stokesRectangleStressMoment
  change (∫ x, stokesRectangleSubtractedStressResidual R B tr wT pT D s f k x *
    poissonRectangleBubble (M.cells f.1) (some f.2) x ∂λ[f]) = _
  rw [sideMeasure_eq_of_endpoints f e hend]
  have hl : stokesRectangleSubtractedStressResidual R B tr wT pT D s f k =
      stokesRectangleStressResidual R B tr wT pT D s f k :=
    ite_eq_right hf
  have hr : stokesRectangleSubtractedStressResidual R B tr wT pT D s e k =
      stokesRectangleStressResidual R B tr wT pT D s e k :=
    ite_eq_right he
  rw [hl, hr]
  rw [stokesRectangleStressResidual_partner R B tr wT pT D s e he k]
  exact integral_congr_ae (Filter.EventuallyEq.rfl.mul
    (edgeBubble_eq_of_endpoints e f hend.symm).symm)

private theorem bubble_zero_on_other_side (T : PoissonRectangle) {a b : Fin 4} (h : a ≠ b) :
    EqOn (poissonRectangleBubble T (some a)) 0 (T.edge b) := by
  intro x hx
  rw [PoissonRectangle.edge, segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  rw [poissonRectangleBubble_on_side, ite_eq_right (fun hh => h (Option.some.inj hh))]
  rfl

/-- Restricting a velocity with one active component restricts that scalar component. -/
theorem stokesRectangleRestrictVelocity_single (i : I) (u : H[Ω]) (k : Fin 2) :
    stokesRectangleRestrictVelocity M i (PiLp.single 2 k u) =
      PiLp.single 2 k (poissonRectangleRestrictH1 M i u) := by
  apply PiLp.ext
  intro j
  change poissonRectangleRestrictH1 M i ((PiLp.single 2 k u : StokesVelocity Ω) j) = _
  by_cases h : j = k
  · subst j
    rw [PiLp.single_eq_same, PiLp.single_eq_same]
  · rw [PiLp.single_eq_of_ne 2 h, PiLp.single_eq_of_ne 2 h]
    exact (restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.cell_le i)).map_zero

private theorem viscous_single {T : Opens V} (u : StokesVelocity T) (v : H[T]) (k : Fin 2) :
    stokesVelocityForm T u (PiLp.single 2 k v) = Elliptic.dirichletForm T (u k) v := by
  rw [stokesVelocityForm_apply, Finset.sum_eq_single k]
  · rw [PiLp.single_eq_same]
  · intro j _ hj
    rw [PiLp.single_eq_of_ne 2 hj, map_zero]
  · simp

/-- The momentum error against a single-component test is bounded by that
component's gradient error and the pressure error. -/
theorem stokesCellMomentum_single_abs_le {T : Opens V}
    (e : StokesVelocity T) (q : StokesPressure T) (v : H[T]) (k : Fin 2) :
    |stokesVelocityForm T e (PiLp.single 2 k v) -
      stokesPressureForm T q (PiLp.single 2 k v)| ≤
      (gradNorm (e k) + ‖q‖) * gradNorm v := by
  rw [viscous_single]
  change |Elliptic.dirichletForm T (e k) v -
    ⟪q, stokesDivergence T (PiLp.single 2 k v)⟫_ℝ| ≤ _
  rw [stokesDivergence_single, add_mul]
  exact (abs_sub _ _).trans (add_le_add (Elliptic.abs_dirichletForm_le T _ _)
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_weakDeriv_single_le_gradNorm v k) (norm_nonneg _))))

private theorem trace_comp_single {T : Opens V} {Bd : BoundaryData T} (t : Bd.TraceFamily)
    (v : H[T]) (F : V → ℝ) {m : Measure V} (hm : m ≤ Bd.σ)
    (hF : t.traceL 2 ENNReal.ofNat_ne_top v =ᵐ[m] F) (j k : Fin 2) :
    t.traceL 2 ENNReal.ofNat_ne_top ((PiLp.single 2 k v : StokesVelocity T) j)
      =ᵐ[m] (if j = k then F else 0) := by
  by_cases h : j = k
  · subst j
    rw [PiLp.single_eq_same, ite_eq_left rfl]
    exact hF
  · rw [PiLp.single_eq_of_ne 2 h, ite_eq_right h, map_zero]
    exact (Lp.coeFn_zero ℝ 2 Bd.σ).filter_mono (ae_mono hm)

variable [Fintype I]

local notation "D" => poissonRectangleDirichletSides M R
local notation "m[" e "," k "]" => stokesRectangleStressMoment R B tr wT pT D 0 e k

set_option maxHeartbeats 6500000 in
-- The weak momentum row uses a global test and physical traces on each incidence.
/-- An interior stress moment is controlled by the weak momentum error on
the two adjacent cells. The test is an actual assembled midpoint function
with zero exterior trace. No polynomial restriction on the stress itself
is needed because the correction uses its weighted moment. -/
theorem stokesRectangle_stressMoment_efficiency
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hσ : ∀ i, (B i).σ = ∑ a : Fin 4, λ[(i, a)])
    (hσs : ∀ e : I × Fin 4, (B e.1).σ.restrict ((M.cells e.1).edge e.2) = λ[e])
    (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
    (hw : ∀ i, stokesRectangleRestrictVelocity M i w =
      stokesVelocityOfH2 (M.cells i).cell (wT i))
    (hp : ∀ i, stokesRectangleRestrictPressure M i ph = weakDeriv (pT i) 0)
    (hvol : ∀ i k, (stokesAposterioriResiduals (wT i) (pT i)).1 k = 0)
    (hMom : ∀ v ∈ stokesZeroBoundaryVelocity Ω,
      stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0)
    (e : I × Fin 4) (he : ¬ poissonRectangleIsBoundarySide M R e) (k : Fin 2) :
    let f := poissonRectanglePartner M R e he
    let err (i : I) := gradNorm (stokesRectangleRestrictVelocity M i (u - w) k) +
      ‖stokesRectangleRestrictPressure M i (p - ph)‖
    |m[e,k]| ≤ Real.sqrt (M.cells e.1).aspect * err e.1 +
      Real.sqrt (M.cells f.1).aspect * err f.1 := by
  classical
  let f := poissonRectanglePartner M R e he
  have hf : ¬ poissonRectangleIsBoundarySide M R f := poissonRectanglePartner_not_boundary M R e he
  have hne : f.1 ≠ e.1 := (poissonRectanglePartner_endpoints M R e he).2
  have hef : e ≠ f := fun h => hne (congrArg Prod.fst h.symm)
  let b := M.tensorInterp G₂ (stokesRectSideMidpointNodalData M e)
  obtain ⟨F, hb, _, hFb, hleft, hright, hrest⟩ := stokesRectSharedSideMidpoint M R hreg e he
  let z (i : I) := poissonRectangleRestrictH1 M i b
  let v : StokesVelocity Ω := PiLp.single 2 k b
  have hv : v ∈ stokesZeroBoundaryVelocity Ω := by
    intro j
    by_cases h : j = k
    · subst j
      simpa only [v, PiLp.single_eq_same] using hb
    · simpa only [v, PiLp.single_eq_of_ne 2 h] using
        (SobolevEuclideanZero 2 1 2 Ω).zero_mem
  have hrestriction (i : I) : stokesRectangleRestrictVelocity M i v = PiLp.single 2 k (z i) :=
    stokesRectangleRestrictVelocity_single i b k
  have hfn (i : I) : fn (z i) =ᵐ[μ[(M.cells i).cell]] F :=
    (fn_restrictL (M.cell_le i) b).trans (ae_restrict_of_ae_restrict_of_subset (M.cell_le i) hFb)
  have hcont (i : I) : ContinuousOn F (closure ((M.cells i).cell : Set V)) := by
    by_cases hi : i = e.1
    · subst i
      exact (continuous_stokesEstimatorBubble _ _).continuousOn.congr hleft
    by_cases hj : i = f.1
    · subst i
      exact (continuous_stokesEstimatorBubble _ _).continuousOn.congr hright
    exact continuousOn_const.congr (hrest i hi hj)
  have hboundary (g : I × Fin 4) (hg : g ≠ e) (hg' : g ≠ f) :
      EqOn F 0 ((M.cells g.1).edge g.2) := by
    have hsubset := (M.cells g.1).edge_subset_closure_cell g.2
    by_cases h : g.1 = e.1
    · have ha : e.2 ≠ g.2 := fun h' => hg (Prod.ext h h'.symm)
      cases g with
      | mk i a =>
        change i = e.1 at h
        subst i
        exact (hleft.mono hsubset).trans (bubble_zero_on_other_side _ ha)
    by_cases h' : g.1 = f.1
    · have ha : f.2 ≠ g.2 := fun h'' => hg' (Prod.ext h' h''.symm)
      cases g with
      | mk i a =>
        change i = f.1 at h'
        subst i
        exact (hright.mono hsubset).trans (bubble_zero_on_other_side _ ha)
    exact (hrest g.1 h h').mono hsubset
  have htrace (g : I × Fin 4) (j : Fin 2) :
      (tr g.1).traceL 2 ENNReal.ofNat_ne_top
        (stokesRectangleRestrictVelocity M g.1 v j) =ᵐ[λ[g]]
        (if j = k then F else 0) := by
    rw [hrestriction]
    have hm : λ[g] ≤ (B g.1).σ := hσs g ▸ Measure.restrict_le_self
    exact trace_comp_single (tr g.1) (z g.1) F hm
      (((tr g.1).traceL_ae_eq 2 ENNReal.ofNat_ne_top (z g.1) F
        (hfn g.1) (hcont g.1)).filter_mono (ae_mono hm)) j k
  have hmatch (g : I × Fin 4) (hg : ¬ poissonRectangleIsBoundarySide M R g) (j : Fin 2) :
      (tr g.1).traceL 2 ENNReal.ofNat_ne_top (stokesRectangleRestrictVelocity M g.1 v j)
        =ᵐ[λ[g]]
        (tr (poissonRectanglePartner M R g hg).1).traceL 2 ENNReal.ofNat_ne_top
          (stokesRectangleRestrictVelocity M (poissonRectanglePartner M R g hg).1 v j) := by
    have hm := sideMeasure_eq_of_endpoints _ _
      (poissonRectanglePartner_endpoints M R g hg).1
    exact (htrace g j).trans ((hm ▸ htrace (poissonRectanglePartner M R g hg) j).symm)
  have hzero (g : I × Fin 4) (hg : g ∈ D) (j : Fin 2) :
      (tr g.1).traceL 2 ENNReal.ofNat_ne_top (stokesRectangleRestrictVelocity M g.1 v j)
        =ᵐ[λ[g]] fun _ => 0 := by
    have hgB : poissonRectangleIsBoundarySide M R g := by
      simpa only [poissonRectangleDirichletSides, Finset.mem_filter, Finset.mem_univ,
        true_and] using hg
    have hfg := hboundary g (fun h => he (h ▸ hgB)) (fun h => hf (h ▸ hgB))
    refine (htrace g j).trans ((ae_mem_segment _ _).mono fun x hx => ?_)
    by_cases hj : j = k
    · rw [ite_eq_left hj]
      exact hfg hx
    · rw [ite_eq_right hj]
      rfl
  have hs : ∀ (g : I × Fin 4) (j : Fin 2),
      MemLp ((0 : (I × Fin 4) → Fin 2 → V → ℝ) g j) 2 λ[g] := fun _ _ => MemLp.zero
  have hload : stokesVelocityForm Ω u v - stokesPressureForm Ω p v =
      ∑ j : Fin 2, ∑ g, stokesRectangleNaturalTractionMoment R B tr D 0
        (fun i => stokesRectangleRestrictVelocity M i v j) j g := by
    rw [hMom v hv]
    symm
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun g _ => ?_
    simp [stokesRectangleNaturalTractionMoment]
  have hrow := (stokesLocalizedResidualIdentity R B tr u w p ph wT pT hw hp D 0 v 0
    hσ hs hmatch hzero hload (by simp only [map_zero, zero_apply])).1
  let J (g : I × Fin 4) (j : Fin 2) :=
    stokesRectangleSubtractedStressResidual R B tr wT pT D 0 g j
  let E (g : I × Fin 4) (j : Fin 2) := ∫ x, J g j x *
    (tr g.1).traceL 2 ENNReal.ofNat_ne_top (stokesRectangleRestrictVelocity M g.1 v j) x ∂λ[g]
  have hsumEdge : (∑ j : Fin 2, ∑ g, E g j) = 2 * m[e,k] := by
    rw [Finset.sum_eq_single k]
    · have hF (g : I × Fin 4) : E g k = ∫ x, J g k x * F x ∂λ[g] := by
        apply integral_congr_ae (Filter.EventuallyEq.rfl.mul _)
        simpa only [ite_true] using htrace g k
      have hm₁ : E e k = m[e,k] := by
        rw [hF]
        exact integral_congr_ae (Filter.EventuallyEq.rfl.mul
          ((ae_mem_segment _ _).mono fun _ hx =>
            hleft ((M.cells e.1).edge_subset_closure_cell e.2 hx)))
      have hm₂ : E f k = m[e,k] := by
        rw [hF, ← stokesRectangleStressMoment_partner R B tr wT pT D 0 e he k]
        exact integral_congr_ae (Filter.EventuallyEq.rfl.mul
          ((ae_mem_segment _ _).mono fun _ hx =>
            hright ((M.cells f.1).edge_subset_closure_cell f.2 hx)))
      have hh (g : I × Fin 4) : E g k =
          (if g = e then m[e,k] else 0) + (if g = f then m[e,k] else 0) := by
        by_cases h : g = e
        · subst g
          simp only [hm₁, ite_true, ite_eq_right hef, add_zero]
        by_cases h' : g = f
        · subst g
          simp only [hm₂, ite_true, ite_eq_right hef.symm, zero_add]
        rw [hF]
        simp only [ite_eq_right h, ite_eq_right h', add_zero]
        exact integral_eq_zero_of_ae ((ae_mem_segment _ _).mono fun x hx => by
          change J g k x * F x = 0
          have hF₀ : F x = 0 := hboundary g h h' hx
          rw [hF₀, mul_zero])
      simp only [hh, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    · intro j _ hj
      refine Finset.sum_eq_zero fun g _ => integral_eq_zero_of_ae ?_
      exact (htrace g j).mono fun x hx => by
        simp only [ite_eq_right hj, Pi.zero_apply] at hx
        change J g j x * (tr g.1).traceL 2 ENNReal.ofNat_ne_top
          (stokesRectangleRestrictVelocity M g.1 v j) x = 0
        rw [hx, mul_zero]
    · simp
  have hrow' : stokesVelocityForm Ω (u - w) v - stokesPressureForm Ω (p - ph) v =
      -(2 * m[e,k]) := by
    dsimp only [E, J] at hsumEdge
    simpa only [hvol, Elliptic.load_apply_inner, inner_zero_left,
      Finset.sum_const_zero, zero_sub, hsumEdge] using hrow
  let L (i : I) := stokesVelocityForm (M.cells i).cell
      (stokesRectangleRestrictVelocity M i (u - w)) (PiLp.single 2 k (z i)) -
    stokesPressureForm (M.cells i).cell
      (stokesRectangleRestrictPressure M i (p - ph)) (PiLp.single 2 k (z i))
  have hLoc : ∑ i, L i = -(2 * m[e,k]) := by
    rw [stokesVelocityForm_eq_sum_rectangles M, stokesPressureForm_eq_sum_rectangles M,
      ← Finset.sum_sub_distrib] at hrow'
    simpa only [hrestriction, L] using hrow'
  have hz (i : I) (hi : i ≠ e.1) (hi' : i ≠ f.1) : z i = 0 := by
    apply ext_of_fn_ae_eq
    have h : F =ᵐ[μ[(M.cells i).cell]] (0 : V → ℝ) :=
      (ae_restrict_mem (M.cells i).cell.isOpen.measurableSet).mono fun _ hx =>
        hrest i hi hi' (subset_closure hx)
    exact (hfn i).trans (h.trans fn_zero.symm)
  have htwo (i : I) : L i = (if i = e.1 then L e.1 else 0) + (if i = f.1 then L f.1 else 0) := by
    by_cases hi : i = e.1
    · subst i
      simp only [ite_true, ite_eq_right hne.symm, add_zero]
    by_cases hi' : i = f.1
    · subst i
      simp only [ite_true, ite_eq_right hne, zero_add]
    simp only [ite_eq_right hi, ite_eq_right hi', add_zero]
    have hzv : (PiLp.single 2 k (z i) : StokesVelocity (M.cells i).cell) = 0 := by
      rw [hz i hi hi']
      apply PiLp.ext
      intro j
      by_cases h : j = k
      · subst j
        rw [PiLp.single_eq_same]
        rfl
      · rw [PiLp.single_eq_of_ne 2 h]
        rfl
    simp only [L, hzv, map_zero, sub_zero]
  have hEq : L e.1 + L f.1 = -(2 * m[e,k]) := calc
    _ = ∑ i, ((if i = e.1 then L e.1 else 0) +
        (if i = f.1 then L f.1 else 0)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = ∑ i, L i := (Finset.sum_congr rfl fun i _ => htwo i).symm
    _ = _ := hLoc
  let err (i : I) := gradNorm (stokesRectangleRestrictVelocity M i (u - w) k) +
    ‖stokesRectangleRestrictPressure M i (p - ph)‖
  have hbound (i : I) (a : Fin 4)
      (hi : EqOn F (poissonRectangleBubble (M.cells i) (some a))
        (closure ((M.cells i).cell : Set V))) :
      |L i| ≤ 2 * (Real.sqrt (M.cells i).aspect * err i) := by
    have he : 0 ≤ err i := add_nonneg (gradNorm_nonneg _) (norm_nonneg _)
    have hzrep := (hfn i).trans ((ae_restrict_mem (M.cells i).cell.isOpen.measurableSet).mono
      fun _ hx => hi (subset_closure hx))
    calc
      _ ≤ err i * gradNorm (z i) := stokesCellMomentum_single_abs_le _ _ _ _
      _ ≤ err i * (2 * Real.sqrt (M.cells i).aspect) :=
        mul_le_mul_of_nonneg_left (poissonRectangleEdgeBubble_gradNorm_le _ _ _ hzrep) he
      _ = _ := by ring
  have hAbs : 2 * |m[e,k]| ≤
      2 * (Real.sqrt (M.cells e.1).aspect * err e.1 +
        Real.sqrt (M.cells f.1).aspect * err f.1) := calc
    _ = |L e.1 + L f.1| := by rw [hEq, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ |L e.1| + |L f.1| := abs_add_le _ _
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (hbound _ _ hleft) (hbound _ _ hright)
  exact le_of_mul_le_mul_left hAbs (by norm_num)

end

end ElmanSilvesterWathen.Chapter03
