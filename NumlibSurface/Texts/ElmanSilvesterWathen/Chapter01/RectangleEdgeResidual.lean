/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleEdgeBubbleBounds

/-!
# Elman, Silvester and Wathen, Chapter 1: Physical rectangular edge residual moments

The midpoint residual moment is the same from the two incidences of an interior side. The whole-side
refinement supplies their partner relation. This material accompanies Chapter 1 of
[elman2014finite].
-/

open Approximation EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => (SobolevEuclidean 2 1 2 T)
local notation "L²[" T "]" => (Lp ℝ 2 (volume.restrict (T : Set V)))

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M)

/-- The neighboring incidence of an interior side is interior as well. -/
theorem poissonRectanglePartner_not_boundary (e : I × Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide M R e) :
    ¬ poissonRectangleIsBoundarySide M R (poissonRectanglePartner M R e he) := by
  let s := (R.side e).val
  have h : (R.side (poissonRectanglePartner M R e he)).val =
      M.triangulation.partner s.1 s.2 he := by
    unfold poissonRectanglePartner
    exact congrArg Subtype.val (R.side.apply_symm_apply _)
  change ¬ M.triangulation.IsBoundaryEdge (R.side (poissonRectanglePartner M R e he)).val.1
    (R.side (poissonRectanglePartner M R e he)).val.2
  rw [h]
  exact (M.triangulation.isPartner_partner s.1 s.2 he).symm.not_isBoundaryEdge

/-- Applying the physical side partner twice recovers the original incidence. -/
theorem poissonRectanglePartner_partner (e : I × Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide M R e) :
    poissonRectanglePartner M R (poissonRectanglePartner M R e he)
      (poissonRectanglePartner_not_boundary M R e he) = e := by
  obtain ⟨hm, hn⟩ := poissonRectanglePartner_endpoints M R e he
  rcases poissonRectangleSide_eq_or_partner_of_endpoints M R
    (poissonRectanglePartner M R e he) e hm with h | ⟨_, h⟩
  · exact (hn (congrArg Prod.fst h.symm)).elim
  · exact h.symm

variable (D : Finset (I × Fin 4))

local notation "ΓD" => M.essentialSides D
local notation "ΓN" => (frontier (Ω : Set V) \ ΓD)
local notation "λ[" e "]" => poissonRectangleSideMeasure M e

/-- With a fitted split, each selected essential side lies on the domain boundary. -/
theorem poissonRectangleEssentialSides_subset_frontier
    (hD : PoissonRectangleEssentialBoundary M R D) : ΓD ⊆ frontier (Ω : Set V) := by
  intro x hx
  obtain ⟨e, hx⟩ := mem_iUnion.mp hx
  obtain ⟨he, hx⟩ := mem_iUnion.mp hx
  let s := (R.side e).val
  have hb : M.triangulation.IsBoundaryEdge s.1 s.2 := hD e he
  apply M.triangulation.segment_subset_frontier_of_isBoundaryEdge hb
  change x ∈ (M.cells e.1).edge e.2 at hx
  rw [PoissonRectangle.edge] at hx
  rcases R.endpoints e with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · change s.1.val s.2 = _ at h₀
    change s.1.val (s.2 + 1) = _ at h₁
    rwa [h₀, h₁]
  · change s.1.val s.2 = _ at h₀
    change s.1.val (s.2 + 1) = _ at h₁
    rwa [h₀, h₁, segment_symm]

/-- The residual moment used by the midpoint test in the local equation (1.94). -/
def poissonRectangleEdgeMoment [Fintype I]
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (uh : M.q1Space) (e : I × Fin 4) : ℝ :=
  ∫ x, poissonRectangleEdgeResidual M R ΓD gN uh e x *
    poissonRectangleBubble (M.cells e.1) (some e.2) x ∂λ[e]

private theorem sideMeasure_eq_of_matching (e f : I × Fin 4)
    (h : poissonRectangleSideEndpoints M e = poissonRectangleSideEndpoints M f) :
    λ[e] = λ[f] := by
  change edgeMeasure (poissonRectangleSideEndpoints M e).1 (poissonRectangleSideEndpoints M e).2 =
    edgeMeasure (poissonRectangleSideEndpoints M f).1 (poissonRectangleSideEndpoints M f).2
  rw [h]

private theorem edgeBubble_eq_ae_of_matching (e f : I × Fin 4)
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
      (poissonRectangleSideEndpoints M e).2 t) = 4 * t * (1 - t) at he
  change poissonRectangleBubble (M.cells f.1) (some f.2)
    (AffineMap.lineMap (poissonRectangleSideEndpoints M f).1
      (poissonRectangleSideEndpoints M f).2 t) = 4 * t * (1 - t) at hf
  rw [he, h]
  exact hf.symm

variable [Fintype I]

/-- The same half-jump moment is seen from both rectangular incidences. -/
theorem poissonRectangleEdgeMoment_partner
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (uh : M.q1Space) (e : I × Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide M R e) :
    poissonRectangleEdgeMoment M R D gN uh (poissonRectanglePartner M R e he) =
      poissonRectangleEdgeMoment M R D gN uh e := by
  let f := poissonRectanglePartner M R e he
  have hf : ¬ poissonRectangleIsBoundarySide M R f :=
    poissonRectanglePartner_not_boundary M R e he
  have hm : poissonRectangleSideEndpoints M f = poissonRectangleSideEndpoints M e :=
    (poissonRectanglePartner_endpoints M R e he).1
  have hr : poissonRectangleEdgeResidual M R ΓD gN uh f =
      poissonRectangleEdgeResidual M R ΓD gN uh e := by
    unfold poissonRectangleEdgeResidual
    simp only [dite_eq_right he, dite_eq_right hf]
    have hp : poissonRectanglePartner M R f hf = e := poissonRectanglePartner_partner M R e he
    funext x
    rw [hp, add_comm]
  change (∫ x, poissonRectangleEdgeResidual M R ΓD gN uh f x *
    poissonRectangleBubble (M.cells f.1) (some f.2) x ∂λ[f]) = _
  rw [hr, sideMeasure_eq_of_matching M f e hm]
  exact integral_congr_ae
    (Filter.EventuallyEq.rfl.mul (edgeBubble_eq_ae_of_matching M e f hm.symm).symm)

/-- Rectangles incident to the physical side, counted once each. -/
def poissonRectangleIncidentCells (e : I × Fin 4) : Finset I := by
  classical
  exact Finset.univ.filter fun i => ∃ a : Fin 4,
    poissonRectangleSideEndpoints M (i, a) = poissonRectangleSideEndpoints M e

/-- The side moment is controlled by the local energy error and volume
oscillation on the incident rectangles. The midpoint test has zero mean
on each of these rectangles and zero trace on every other physical side. -/
theorem poissonRectangle_edge_residual_efficiency
    (hI : M.triangulation.InteriorEdgesSubset) (hD : PoissonRectangleEssentialBoundary M R D)
    (f : L²[Ω]) (C : ℝ) (hC : 0 ≤ C)
    (hdefect : ∀ (i : I) (v : H[(M.cells i).cell]),
      |Elliptic.load (M.cells i).cell (poissonRectangleResidualDefect M f i) v| ≤
        C * (M.cells i).size * poissonRectangleResidualOscillation M f i * gradNorm v)
    {gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓD)}
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    {u : H[Ω]} (hu : isWeakPoissonSolution Ω
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓD)
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓN) gD gN f u)
    (uh : M.q1Space) :
    ∀ e : I × Fin 4, e ∉ D →
      |poissonRectangleEdgeMoment M R D gN uh e| ≤
        ∑ i ∈ poissonRectangleIncidentCells M e, 3 * Real.sqrt (M.cells i).aspect *
          (gradNorm (poissonRectangleRestrictH1 M i (u - (uh : H[Ω]))) +
            C * (M.cells i).size * poissonRectangleResidualOscillation M f i) := by
  classical
  intro e heD
  let same (k : I × Fin 4) := poissonRectangleSideEndpoints M k = poissonRectangleSideEndpoints M e
  let S := poissonRectangleIncidentCells M e
  let E := Finset.univ.filter same
  have hS (i : I) : i ∈ S ↔ ∃ a, same (i, a) := by
    simp [S, poissonRectangleIncidentCells, same]
  obtain ⟨v, F, hF, hv, htrace, hpiece, hz⟩ :=
    exists_poissonRectangleAdjustedEdgeBubbleLift M e 1 0 (-(1 / 4))
  have htrace (k : I × Fin 4) : EqOn F
      (if same k then poissonRectangleBubble (M.cells k.1) (some k.2) else 0)
      ((M.cells k.1).edge k.2) := by
    intro x hx
    rw [PoissonRectangle.edge, segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have h := htrace k t ht
    simp only [zero_apply, add_zero, one_mul] at h
    have hb := poissonRectangleBubble_on_side (M.cells k.1) (some k.2) k.2 t
    rw [ite_eq_left rfl] at hb
    change poissonRectangleBubble (M.cells k.1) (some k.2)
      (AffineMap.lineMap (poissonRectangleSideEndpoints M k).1
        (poissonRectangleSideEndpoints M k).2 t) = _ at hb
    change F (AffineMap.lineMap (poissonRectangleSideEndpoints M k).1
      (poissonRectangleSideEndpoints M k).2 t) = (if same k then 4 * t * (1 - t) else 0) at h
    change F (AffineMap.lineMap (poissonRectangleSideEndpoints M k).1
      (poissonRectangleSideEndpoints M k).2 t) = (if same k then
        poissonRectangleBubble (M.cells k.1) (some k.2) else 0)
          (AffineMap.lineMap (poissonRectangleSideEndpoints M k).1
            (poissonRectangleSideEndpoints M k).2 t)
    by_cases hk : same k
    · simpa only [ite_eq_left hk, hb] using h
    · simpa only [ite_eq_right hk, Pi.zero_apply] using h
  let tr := M.triangulation.traceFamily hI
  have hDir : poissonBoundaryTrace tr ΓD v = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have ht := poissonBoundaryTrace_ae_eq tr ΓD v
    have hfull := tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top v F hv hF
    refine ht.trans ((hfull.filter_mono (ae_mono Measure.restrict_le_self)).trans ?_)
    apply (ae_restrict_mem (M.measurableSet_essentialSides D)).mono
    intro x hx
    obtain ⟨k, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hkD, hxk⟩ := mem_iUnion.mp hx
    have hn : ¬ same k := by
      intro hk
      rcases poissonRectangleSide_eq_or_partner_of_endpoints M R e k hk.symm with hk | ⟨h, hk⟩
      · exact heD (hk.symm ▸ hkD)
      · exact (poissonRectanglePartner_not_boundary M R e h) (hk ▸ hD k hkD)
    simpa only [ite_eq_right hn, Pi.zero_apply] using htrace k hxk
  let v₀ : poissonHomogeneousTraceSpace Ω (poissonBoundaryTrace tr ΓD) := ⟨v, hDir⟩
  let w (i : I) := poissonRectangleRestrictH1 M i v
  have hfn (i : I) : fn (w i) =ᵐ[volume.restrict ((M.cells i).cell : Set V)] F :=
    (fn_restrictL (M.cell_le i) v).trans (ae_restrict_of_ae_restrict_of_subset (M.cell_le i) hv)
  have hwzero (i : I) (hi : i ∉ S) : w i = 0 := by
    apply ext_of_fn_ae_eq
    refine (hfn i).trans (.trans ?_ (fn_zero (E := V) (F := ℝ)).symm)
    exact (ae_restrict_mem (M.cells i).cell.isOpen.measurableSet).mono
      (fun x hx => hz i (fun a ha => hi ((hS i).mpr ⟨a, ha⟩)) (subset_closure hx))
  have hw (i : I) (hi : i ∈ S) :
      (∫ x in ((M.cells i).cell : Set V), fn (w i) x) = 0 ∧
      gradNorm (w i) ≤ 3 * Real.sqrt (M.cells i).aspect := by
    obtain ⟨a, ha⟩ := (hS i).mp hi
    let T := M.cells i
    let b := poissonRectangleBubbleH1 T (some a)
    let c := poissonRectangleBubbleH1 T none
    have hb := fn_poissonRectangleBubbleH1 T (some a)
    have hc := fn_poissonRectangleBubbleH1 T none
    have hbc : w i = b - (1 / 4 : ℝ) • c := by
      apply ext_of_fn_ae_eq
      refine (hfn i).trans (.trans ?_ ((fn_sub b ((1 / 4 : ℝ) • c)).trans
        (hb.sub ((fn_smul (1 / 4 : ℝ) c).trans ((Filter.EventuallyEq.rfl).mul hc)))).symm)
      apply (ae_restrict_mem T.cell.isOpen.measurableSet).mono
      intro x hx
      have h := hpiece (i, a) ha (subset_closure hx)
      change F x = poissonRectangleBubble (M.cells i) (some a) x -
        (1 / 4) * poissonRectangleBubble (M.cells i) none x
      simpa only [poissonRectangleAffineEdgeBubble, zero_apply,
        add_zero, one_mul, neg_mul, sub_eq_add_neg] using h
    rw [hbc]
    exact poissonRectangle_meanZeroEdgeBubble T a b c hb hc
  let B (i : I) := Elliptic.load (M.cells i).cell (poissonRectangleResidualDefect M f i) (w i)
  let A (i : I) := Elliptic.dirichletForm (M.cells i).cell
    (poissonRectangleRestrictH1 M i (u - (uh : H[Ω]))) (w i)
  have hvolume (i : I) :
      ⟪poissonRectangleCellResidual M f i, weakDeriv (w i) 0⟫_ℝ = B i := by
    let T := M.cells i
    let μ := volume.restrict (T.cell : Set V)
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
      (Metric.isBounded_closedBall.subset
        (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne
    change _ = Elliptic.load T.cell (poissonRectangleResidualDefect M f i) (w i)
    rw [Elliptic.load_apply_inner]
    unfold poissonRectangleResidualDefect
    rw [inner_sub_left]
    suffices h : ⟪Lp.const 2 μ (poissonRectangleResidualMean M f i), weakDeriv (w i) 0⟫_ℝ = 0 by
      rw [h, sub_zero]
    by_cases hi : i ∈ S
    · rw [L2.inner_eq_integral_mul]
      calc
        _ = ∫ x, poissonRectangleResidualMean M f i * fn (w i) x ∂μ :=
          integral_congr_ae ((Lp.coeFn_const _ _ _).mul
            (by simp only [weakDeriv_zero]; exact Filter.EventuallyEq.rfl))
        _ = 0 := by rw [integral_const_mul, (hw i hi).1, mul_zero]
    · rw [hwzero i hi]
      change ⟪_, (weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 T.cell volume 0) 0⟫_ℝ = 0
      rw [map_zero, inner_zero_right]
  let m := poissonRectangleEdgeMoment M R D gN uh e
  have hequal (k : I × Fin 4) (hk : same k) : poissonRectangleEdgeMoment M R D gN uh k = m := by
    rcases poissonRectangleSide_eq_or_partner_of_endpoints M R e k hk.symm with h | ⟨h, rfl⟩
    · rw [h]
    · exact poissonRectangleEdgeMoment_partner M R D gN uh e h
  have hside (k : I × Fin 4) :
      (∫ x, poissonRectangleEdgeResidual M R ΓD gN uh k x *
        poissonRectangleSideTrace M R k v x ∂λ[k]) = if same k then m else 0 := by
    have ht := poissonRectangleSideTrace_of_representative M R k v hF hv
    have ht' : poissonRectangleSideTrace M R k v =ᵐ[λ[k]]
        (if same k then poissonRectangleBubble (M.cells k.1) (some k.2) else 0) :=
      ht.trans ((ae_mem_segment _ _).mono fun x hx => htrace k hx)
    by_cases hk : same k
    · rw [ite_eq_left hk] at ht' ⊢
      rw [← hequal k hk]
      exact integral_congr_ae (Filter.EventuallyEq.rfl.mul ht')
    · rw [ite_eq_right hk] at ht' ⊢
      rw [← integral_zero (μ := λ[k]) (G := ℝ)]
      exact integral_congr_ae (ht'.mono fun x hx => by
        change poissonRectangleSideTrace M R k v x = 0 at hx
        change _ * poissonRectangleSideTrace M R k v x = 0
        rw [hx, mul_zero])
  have hrow := poissonRectangularResidualLocalization_cellwise M R hI
    (M.measurableSet_essentialSides D) f gN hu uh v₀
  change (∑ i, A i) = poissonRectangleResidualAction M R ΓD f gN uh v at hrow
  unfold poissonRectangleResidualAction at hrow
  simp only [Finset.sum_sub_distrib, ← Fintype.sum_prod_type', hside] at hrow
  have hvol : (∑ i, ⟪poissonRectangleCellResidual M f i, weakDeriv (w i) 0⟫_ℝ) =
      ∑ i, B i := Finset.sum_congr rfl (fun i _ => hvolume i)
  change (∑ i, A i) =
    (∑ i, ⟪poissonRectangleCellResidual M f i, weakDeriv (w i) 0⟫_ℝ) -
      ∑ k : I × Fin 4, if same k then m else 0 at hrow
  rw [hvol, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hrow
  have hrow' : (∑ i, A i) = (∑ i, B i) - (E.card : ℝ) * m := hrow
  have heq : (E.card : ℝ) * m = ∑ i ∈ S, (B i - A i) := by
    rw [Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => ?_), Finset.sum_sub_distrib]
    · linarith only [hrow']
    · have hz := hwzero i hi
      simp only [A, B, hz, map_zero, sub_zero]
  have hE : 1 ≤ (E.card : ℝ) := by
    have he : e ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact_mod_cast (Finset.one_le_card.mpr ⟨e, he⟩)
  calc
    |m| ≤ (E.card : ℝ) * |m| := le_mul_of_one_le_left (abs_nonneg _) hE
    _ = |(E.card : ℝ) * m| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg E.card : 0 ≤ (E.card : ℝ))]
    _ = |∑ i ∈ S, (B i - A i)| := congrArg abs heq
    _ ≤ ∑ i ∈ S, |B i - A i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      let T := M.cells i
      let z := poissonRectangleRestrictH1 M i (u - (uh : H[Ω]))
      let d := C * T.size * poissonRectangleResidualOscillation M f i
      have hd : 0 ≤ d := by
        have hs : 0 ≤ T.size := T.width_pos.le.trans (le_max_left _ _)
        change 0 ≤ C * T.size * ‖poissonRectangleResidualDefect M f i‖
        positivity
      calc
        _ ≤ |B i| + |A i| := abs_sub _ _
        _ ≤ d * gradNorm (w i) + gradNorm z * gradNorm (w i) :=
          add_le_add (hdefect i (w i)) (Elliptic.abs_dirichletForm_le T.cell z (w i))
        _ = gradNorm (w i) * (gradNorm z + d) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hw i hi).2 (add_nonneg (gradNorm_nonneg _) hd)

/-- The local efficiency patch consists of the cell and its whole-side neighbors. -/
def poissonRectangleEdgePatch (i : I) : Finset I := by
  classical
  exact insert i (Finset.univ.biUnion fun a : Fin 4 => poissonRectangleIncidentCells M (i, a))

/-- Every incidence patch of a side of the selected cell lies in the cell patch. -/
theorem poissonRectangleIncidentCells_subset_edgePatch (i : I) (a : Fin 4) :
    poissonRectangleIncidentCells M (i, a) ⊆ poissonRectangleEdgePatch M i := by
  classical
  intro j hj
  exact Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hj⟩)

include R in
/-- A physical side has at most two incident rectangles. -/
theorem poissonRectangleIncidentCells_card_le (e : I × Fin 4) :
    (poissonRectangleIncidentCells M e).card ≤ 2 := by
  classical
  have hs (i : I) :
      i ∈ poissonRectangleIncidentCells M e →
        i = e.1 ∨ ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
          i = (poissonRectanglePartner M R e he).1 := by
    intro hi
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hi).2
    rcases poissonRectangleSide_eq_or_partner_of_endpoints M R e (i, a) ha.symm with h | ⟨he, h⟩
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr ⟨he, congrArg Prod.fst h⟩
  by_cases he : poissonRectangleIsBoundarySide M R e
  · have h : poissonRectangleIncidentCells M e ⊆ {e.1} := by
      intro i hi
      rcases hs i hi with h | ⟨hn, _⟩
      · simpa using h
      · exact (hn he).elim
    exact (Finset.card_le_card h).trans (by simp)
  · have h : poissonRectangleIncidentCells M e ⊆ {e.1, (poissonRectanglePartner M R e he).1} := by
      intro i hi
      rcases hs i hi with h | ⟨_, h⟩
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))
    exact (Finset.card_le_card h).trans Finset.card_le_two

include R in
/-- The whole-side patch contains at most the central cell and four neighbors. -/
theorem poissonRectangleEdgePatch_card_le (i : I) :
    (poissonRectangleEdgePatch M i).card ≤ 5 := by
  classical
  let J (a : Fin 4) := (poissonRectangleIncidentCells M (i, a)).erase i
  let P := Finset.univ.biUnion J
  have hP : poissonRectangleEdgePatch M i = insert i P := by
    ext j
    simp only [poissonRectangleEdgePatch, Finset.mem_insert, P, J, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases h : j = i <;> simp [h]
  have hJ (a : Fin 4) : (J a).card ≤ 1 := by
    have hi : i ∈ poissonRectangleIncidentCells M (i, a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, rfl⟩
    change ((poissonRectangleIncidentCells M (i, a)).erase i).card ≤ 1
    rw [Finset.card_erase_of_mem hi]
    exact Nat.sub_le_sub_right (poissonRectangleIncidentCells_card_le M R (i, a)) 1
  rw [hP]
  calc
    _ ≤ P.card + 1 := Finset.card_insert_le _ _
    _ ≤ (∑ a : Fin 4, (J a).card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le _
    _ ≤ (∑ _ : Fin 4, (1 : ℕ)) + 1 :=
      Nat.add_le_add_right (Finset.sum_le_sum fun a _ => hJ a) _
    _ = 5 := by decide

end
end ElmanSilvesterWathen.Chapter01
