/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleBounds

/-!
# Elman, Silvester and Wathen, Chapter 1: Conforming rectangular center bubble lifts

The triangular refinement glues compatible smooth rectangle pieces into a Sobolev function. A single
center bubble has zero boundary trace and zero restrictions on the other cells. Using it in the
local error identity yields the projected volume-residual bound with oscillation. This material
accompanies Chapter 1 of [elman2014finite].
-/

open Approximation EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => (SobolevEuclidean 2 1 2 T)
local notation "L²[" T "]" => (Lp ℝ 2 (volume.restrict (T : Set V)))

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)

/-- Compatible smooth rectangle pieces assemble into a conforming Sobolev
function through the mesh's triangular refinement. The representative
agrees with the pieces on the closed rectangles. -/
theorem exists_poissonRectanglePiecewiseH1 (g : I → V → ℝ)
    (hc : ∀ i, ContDiff ℝ 1 (g i))
    (hvertex : ∀ (i j : I) (a b : Fin 4),
      (M.cells i).vertex a = (M.cells j).vertex b →
        g i ((M.cells i).vertex a) = g j ((M.cells j).vertex b))
    (hside : ∀ (i j : I) (e f : Fin 4),
      (M.cells i).vertex (PoissonRectangle.edgeStart e) =
        (M.cells j).vertex (PoissonRectangle.edgeStart f) →
      (M.cells i).vertex (PoissonRectangle.edgeEnd e) =
        (M.cells j).vertex (PoissonRectangle.edgeEnd f) →
      EqOn (g i) (g j) ((M.cells i).edge e)) :
    ∃ (v : H[Ω]) (F : V → ℝ), ContinuousOn F (closure (Ω : Set V)) ∧
      fn v =ᵐ[volume.restrict (Ω : Set V)] F ∧
      ∀ i, EqOn F (g i) (closure ((M.cells i).cell : Set V)) := by
  let piece (K : M.triangulation.elems) := g (M.owner K)
  have hp : M.triangulation.Compatible piece := by
    intro K L x hx hy
    change g (M.owner K) x = g (M.owner L) x
    by_cases he : M.owner K = M.owner L
    · rw [he]
    rcases M.meet (M.owner K) (M.owner L) he x
      (M.triangle_in_cell K hx) (M.triangle_in_cell L hy) with
      ⟨a, b, hxa, hxb⟩ | ⟨e, f, h₀, h₁, hp⟩
    · have hv := hvertex (M.owner K) (M.owner L) a b (hxa.symm.trans hxb)
      rw [← hxa, ← hxb] at hv
      exact hv
    · exact hside (M.owner K) (M.owner L) e f h₀ h₁ hp
  obtain ⟨v, hv⟩ := ((M.triangulation.memSobolev_glue hp (fun K => hc (M.owner K)) 2
    ).memSobolevMultiIndex (b :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  refine ⟨v, M.triangulation.glue piece, M.triangulation.continuousOn_glue hp
    (fun K => (hc (M.owner K)).continuous.continuousOn), hv, ?_⟩
  intro i x hx
  obtain ⟨K, hK, hxK⟩ := M.cell_covered i x hx
  exact (M.triangulation.glue_eq_of_mem_closedK hp K hxK).trans (congrArg (g · x) hK)

private theorem poissonRectangleCenterBubble_eq_zero_on_side (T : PoissonRectangle) (e : Fin 4) :
    EqOn (poissonRectangleBubble T none) 0 (T.edge e) := by
  intro x hx
  rw [PoissonRectangle.edge, segment_eq_image_lineMap] at hx
  obtain ⟨t, -, rfl⟩ := hx
  simp [poissonRectangleBubble_on_side]

/-- The center polynomial vanishes on the entire physical rectangle boundary. -/
theorem poissonRectangleCenterBubble_eq_zero_on_frontier (T : PoissonRectangle) :
    EqOn (poissonRectangleBubble T none) 0 (frontier (T.cell : Set V)) := by
  intro x hx
  rw [frontier, T.cell.isOpen.interior_eq] at hx
  let e := T.linearPart.toHomeomorph.trans (Homeomorph.addRight T.center)
  have hcell : e '' (poissonReferenceSquare : Set V) = (T.cell : Set V) := T.image_ref
  have hxcl := hx.1
  rw [← hcell, ← e.image_closure] at hxcl
  obtain ⟨y, hy, rfl⟩ := hxcl
  have hweb : y ∉ (poissonReferenceSquare : Set V) :=
    fun hy' => hx.2 (hcell ▸ ⟨y, hy', rfl⟩)
  have hf (i : Fin 2) : Continuous fun z : V => z i := (EuclideanSpace.proj i).continuous
  have hbounds : closure (poissonReferenceSquare : Set V) ⊆
      {z | -1 ≤ z 0 ∧ z 0 ≤ 1 ∧ -1 ≤ z 1 ∧ z 1 ≤ 1} := by
    refine closure_minimal ?_ ((isClosed_le continuous_const (hf 0)).inter
      ((isClosed_le (hf 0) continuous_const).inter ((isClosed_le continuous_const (hf 1)).inter
        (isClosed_le (hf 1) continuous_const))))
    intro z hz
    change z ∈ (EuclideanSpace.rect (-1) 1 (-1) 1 : Set V) at hz
    rw [EuclideanSpace.mem_rect] at hz
    exact ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
  have hyb := hbounds hy
  have hside : y 0 = -1 ∨ y 0 = 1 ∨ y 1 = -1 ∨ y 1 = 1 := by
    by_contra! hn
    apply hweb
    change y ∈ (EuclideanSpace.rect (-1) 1 (-1) 1 : Set V)
    rw [EuclideanSpace.mem_rect]
    exact ⟨lt_of_le_of_ne hyb.1 (Ne.symm hn.1), lt_of_le_of_ne hyb.2.1 hn.2.1,
      lt_of_le_of_ne hyb.2.2.1 (Ne.symm hn.2.2.1), lt_of_le_of_ne hyb.2.2.2 hn.2.2.2⟩
  change poissonRectangleBubble T none (T.linearPart y + T.center) = 0
  rw [poissonRectangleBubble_center_apply, add_sub_cancel_right,
    ContinuousLinearEquiv.symm_apply_apply]
  rcases hside with h | h | h | h <;> rw [h] <;> norm_num

/-- The physical center bubble has a conforming extension supported on its
own rectangle. All other cell restrictions vanish. -/
theorem exists_poissonRectangleCenterBubbleLift (j : I) :
    ∃ (v : H[Ω]) (F : V → ℝ), ContinuousOn F (closure (Ω : Set V)) ∧
      fn v =ᵐ[volume.restrict (Ω : Set V)] F ∧
      EqOn F 0 (frontier (Ω : Set V)) ∧
      EqOn F (poissonRectangleBubble (M.cells j) none) (closure ((M.cells j).cell : Set V)) ∧
      ∀ i, i ≠ j → EqOn F 0 (closure ((M.cells i).cell : Set V)) := by
  classical
  let g (i : I) : V → ℝ := if i = j then poissonRectangleBubble (M.cells i) none else 0
  have hc (i : I) : ContDiff ℝ 1 (g i) := by
    by_cases he : i = j
    · simp only [g, ite_eq_left he]
      exact (referenceTensorShape_contDiff q2Axis (poissonBubbleTensorIndex none) 1).comp
        ((M.cells i).linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))
    · simp only [g, ite_eq_right he]
      exact contDiff_const
  have hv (i : I) (a : Fin 4) : g i ((M.cells i).vertex a) = 0 := by
    by_cases he : i = j <;> simp [g, he, poissonRectangleBubble_zero_vertices]
  have hs (i : I) (e : Fin 4) : EqOn (g i) 0 ((M.cells i).edge e) := by
    by_cases he : i = j
    · simpa only [g, ite_eq_left he] using
        poissonRectangleCenterBubble_eq_zero_on_side (M.cells i) e
    · simp only [g, ite_eq_right he]
      exact fun _ _ => rfl
  have hside (i k : I) (e f : Fin 4)
      (h₀ : (M.cells i).vertex (PoissonRectangle.edgeStart e) =
        (M.cells k).vertex (PoissonRectangle.edgeStart f))
      (h₁ : (M.cells i).vertex (PoissonRectangle.edgeEnd e) =
        (M.cells k).vertex (PoissonRectangle.edgeEnd f)) :
      EqOn (g i) (g k) ((M.cells i).edge e) := by
    have he : (M.cells i).edge e = (M.cells k).edge f := by
      unfold PoissonRectangle.edge
      rw [h₀, h₁]
    intro x hx
    exact (hs i e hx).trans (hs k f (he ▸ hx)).symm
  obtain ⟨v, F, hF, hvF, hpieces⟩ :=
    exists_poissonRectanglePiecewiseH1 M g hc (fun i k a b _ => (hv i a).trans (hv k b).symm) hside
  refine ⟨v, F, hF, hvF, ?_, ?_, ?_⟩
  · intro x hx
    rw [frontier, Ω.isOpen.interior_eq] at hx
    obtain ⟨K, hK⟩ := mem_iUnion.mp (M.triangulation.closure_eq_iUnion_closedK ▸ hx.1)
    let i := M.owner K
    have hi := M.triangle_in_cell K hK
    by_cases h : i = j
    · refine (hpieces i hi).trans ?_
      simp only [g, ite_eq_left h]
      apply poissonRectangleCenterBubble_eq_zero_on_frontier (M.cells i)
      rw [frontier, (M.cells i).cell.isOpen.interior_eq]
      exact ⟨hi, fun hmem => hx.2 (M.cell_le i hmem)⟩
    · exact (hpieces i hi).trans (by simp [g, h])
  · simpa only [g, ite_eq_left rfl] using hpieces j
  · intro i hi
    simpa only [g, ite_eq_right hi] using hpieces i

section ErrorTest

variable [Fintype I] (R : PoissonRectangleSideRefinement M)

omit [Fintype I] in
/-- A continuous Sobolev representative restricts to the physical side trace. -/
theorem poissonRectangleSideTrace_of_representative (e : I × Fin 4) (v : H[Ω])
    {F : V → ℝ} (hF : ContinuousOn F (closure (Ω : Set V)))
    (hv : fn v =ᵐ[volume.restrict (Ω : Set V)] F) :
    poissonRectangleSideTrace M R e v =ᵐ[poissonRectangleSideMeasure M e] F := by
  let s := (R.side e).val
  have hμ : edgeMeasure (s.1.val s.2) (s.1.val (s.2 + 1)) =
      poissonRectangleSideMeasure M e := by
    rcases R.endpoints e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · unfold poissonRectangleSideMeasure
      change s.1.val s.2 = _ at h₁
      change s.1.val (s.2 + 1) = _ at h₂
      rw [h₁, h₂]
    · unfold poissonRectangleSideMeasure
      change s.1.val s.2 = _ at h₁
      change s.1.val (s.2 + 1) = _ at h₂
      rw [h₁, h₂, edgeMeasure_symm]
  rw [← hμ]
  exact (M.triangulation.elemTraceL_ae_eq_of_continuousOn ENNReal.ofNat_ne_top s.1 v hv
    hF).filter_mono
    (ae_mono (edgeMeasure_le_triangleBoundaryMeasure s.1.val s.2))

omit [Fintype I] in
/-- The physical center bubble is a legitimate global error test in (1.109).
Its support and zero traces remove every term in (1.93) except the volume
residual on its own cell. -/
theorem poissonRectangle_center_residual_test [Finite I]
    (R : PoissonRectangleSideRefinement M)
    (hI : M.triangulation.InteriorEdgesSubset)
    {Γ : Set V} (hΓ : MeasurableSet Γ) (hsub : Γ ⊆ frontier (Ω : Set V))
    (f : L²[Ω]) {gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict Γ)}
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (frontier (Ω : Set V) \ Γ)))
    {u : H[Ω]} (hu : isWeakPoissonSolution Ω
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) Γ)
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) (frontier (Ω : Set V) \ Γ)) gD gN f u)
    (uh : M.q1Space) (j : I) :
    ∃ v : H[(M.cells j).cell],
      fn v =ᵐ[volume.restrict ((M.cells j).cell : Set V)] poissonRectangleBubble (M.cells j) none ∧
      Elliptic.dirichletForm (M.cells j).cell (poissonRectangleRestrictH1 M j (u - (uh : H[Ω]))) v =
        Elliptic.load (M.cells j).cell (poissonRectangleCellResidual M f j) v := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨v, F, hF, hv, hfront, hcenter, hother⟩ := exists_poissonRectangleCenterBubbleLift M j
  let T := M.triangulation.traceFamily hI
  have hD : poissonBoundaryTrace T Γ v = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have ht := poissonBoundaryTrace_ae_eq T Γ v
    have hfull := T.traceL_ae_eq 2 ENNReal.ofNat_ne_top v F hv hF
    refine ht.trans ((hfull.filter_mono (ae_mono Measure.restrict_le_self)).trans ?_)
    exact (ae_restrict_mem hΓ).mono (fun x hx => hfront (hsub hx))
  let v₀ : poissonHomogeneousTraceSpace Ω (poissonBoundaryTrace T Γ) := ⟨v, hD⟩
  have hfn (i : I) : fn (poissonRectangleRestrictH1 M i v) =ᵐ[
      volume.restrict ((M.cells i).cell : Set V)] F :=
    (fn_restrictL (M.cell_le i) v).trans (ae_restrict_of_ae_restrict_of_subset (M.cell_le i) hv)
  have hz (i : I) (hi : i ≠ j) : poissonRectangleRestrictH1 M i v = 0 := by
    apply ext_of_fn_ae_eq
    refine (hfn i).trans ?_
    have ht : F =ᵐ[volume.restrict ((M.cells i).cell : Set V)] 0 :=
      (ae_restrict_mem (M.cells i).cell.isOpen.measurableSet).mono
        (fun x hx => hother i hi (subset_closure hx))
    exact ht.trans (fn_zero (E := V) (F := ℝ)).symm
  have hsides (i : I) (a : Fin 4) :
      poissonRectangleSideTrace M R (i, a) v =ᵐ[poissonRectangleSideMeasure M (i, a)] 0 := by
    refine (poissonRectangleSideTrace_of_representative M R (i, a) v hF hv).trans ?_
    have hf (x : V) (hx : x ∈ (M.cells i).edge a) : F x = 0 := by
      by_cases he : i = j
      · subst i
        exact (hcenter ((M.cells j).edge_subset_closure_cell a hx)).trans
          (poissonRectangleCenterBubble_eq_zero_on_side (M.cells j) a hx)
      · exact hother i he ((M.cells i).edge_subset_closure_cell a hx)
    exact (ae_mem_segment _ _).mono (fun x hx => hf x hx)
  have hrow := poissonRectangularResidualLocalization_cellwise M R hI hΓ f gN hu uh v₀
  have he (i : I) (a : Fin 4) :
      (∫ x, poissonRectangleEdgeResidual M R Γ gN uh (i, a) x *
        poissonRectangleSideTrace M R (i, a) v x ∂poissonRectangleSideMeasure M (i, a)) = 0 := by
    rw [← integral_zero (μ := poissonRectangleSideMeasure M (i, a)) (G := ℝ)]
    exact integral_congr_ae ((hsides i a).mono fun x hx => by
      change poissonRectangleSideTrace M R (i, a) v x = 0 at hx
      change _ * poissonRectangleSideTrace M R (i, a) v x = 0
      rw [hx, mul_zero])
  change (∑ i, Elliptic.dirichletForm (M.cells i).cell
    (poissonRectangleRestrictH1 M i (u - (uh : H[Ω]))) (poissonRectangleRestrictH1 M i v)) =
    poissonRectangleResidualAction M R Γ f gN uh v at hrow
  unfold poissonRectangleResidualAction at hrow
  simp only [he, Finset.sum_const_zero, sub_zero] at hrow
  have hE : (∑ i, Elliptic.dirichletForm (M.cells i).cell
      (poissonRectangleRestrictH1 M i (u - (uh : H[Ω]))) (poissonRectangleRestrictH1 M i v)) =
      Elliptic.dirichletForm (M.cells j).cell
        (poissonRectangleRestrictH1 M j (u - (uh : H[Ω]))) (poissonRectangleRestrictH1 M j v) := by
    rw [Finset.sum_eq_single j]
    · intro i _ hi
      rw [hz i hi, map_zero]
    · simp
  have hB : (∑ i, ⟪poissonRectangleCellResidual M f i,
    weakDeriv (poissonRectangleRestrictH1 M i v) 0⟫_ℝ) =
      ⟪poissonRectangleCellResidual M f j, weakDeriv (poissonRectangleRestrictH1 M j v) 0⟫_ℝ := by
    rw [Finset.sum_eq_single j]
    · intro i _ hi
      rw [hz i hi]
      change ⟪poissonRectangleCellResidual M f i,
        (weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 (M.cells i).cell volume 0) 0⟫_ℝ = 0
      rw [map_zero, inner_zero_right]
    · simp
  rw [hE, hB] at hrow
  refine ⟨poissonRectangleRestrictH1 M j v, (hfn j).trans ?_, ?_⟩
  · exact (ae_restrict_mem (M.cells j).cell.isOpen.measurableSet).mono
      (fun x hx => hcenter (subset_closure hx))
  · rw [Elliptic.load_apply_inner]
    exact hrow

omit [Fintype I] in
/-- The constant volume residual in (1.109) is controlled by the error on
its own cell and the oscillation of the unresolved part of the load. -/
theorem poissonRectangle_center_residual_efficiency_of_defect_bound [Finite I]
    (R : PoissonRectangleSideRefinement M)
    (hI : M.triangulation.InteriorEdgesSubset)
    {Γ : Set V} (hΓ : MeasurableSet Γ) (hsub : Γ ⊆ frontier (Ω : Set V))
    (f : L²[Ω]) (C : ℝ) (hC : 0 ≤ C)
    (hdefect : ∀ (i : I) (v : H[(M.cells i).cell]),
      |Elliptic.load (M.cells i).cell (poissonRectangleResidualDefect M f i) v| ≤
        C * (M.cells i).size * poissonRectangleResidualOscillation M f i * gradNorm v)
    {gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict Γ)}
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (frontier (Ω : Set V) \ Γ)))
    {u : H[Ω]} (hu : isWeakPoissonSolution Ω
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) Γ)
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) (frontier (Ω : Set V) \ Γ)) gD gN f u)
    (uh : M.q1Space) :
    ∀ j : I, let T := M.cells j
      T.size * Real.sqrt (T.width * T.height) * |poissonRectangleResidualMean M f j| ≤
        (9 / 4 * Real.sqrt (256 / 45)) * T.aspect *
          (gradNorm (poissonRectangleRestrictH1 M j (u - (uh : H[Ω]))) +
            C * T.size * poissonRectangleResidualOscillation M f j) := by
  intro j
  let T := M.cells j
  let e := poissonRectangleRestrictH1 M j (u - (uh : H[Ω]))
  let r := poissonRectangleResidualMean M f j
  obtain ⟨v, hv, htest⟩ := poissonRectangle_center_residual_test M R hI hΓ hsub f gN hu uh j
  let : IsFiniteMeasure (volume.restrict (T.cell : Set V)) := isFiniteMeasure_restrict.mpr
    (Metric.isBounded_closedBall.subset
      (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne
  let oneR : L²[T.cell] := Lp.const 2 (volume.restrict (T.cell : Set V)) r
  have hconst : Elliptic.load T.cell oneR v =
      r * ∫ x in (T.cell : Set V), poissonRectangleBubble T none x := by
    rw [Elliptic.load_apply_inner, L2.inner_eq_integral_mul, ← integral_const_mul]
    have hv' : (weakDeriv v 0 : V → ℝ) =ᵐ[volume.restrict (T.cell : Set V)]
        poissonRectangleBubble T none := by
      rw [weakDeriv_zero]; exact hv
    exact integral_congr_ae ((Lp.coeFn_const _ _ _).mul hv')
  let defect := poissonRectangleResidualDefect M f j
  have hdef : Elliptic.load T.cell defect v =
      Elliptic.load T.cell (poissonRectangleCellResidual M f j) v -
      Elliptic.load T.cell oneR v := by
    simp only [Elliptic.load_apply_inner, ← inner_sub_left]
    rfl
  let osc := C * T.size * poissonRectangleResidualOscillation M f j
  have hη : 0 ≤ gradNorm e + osc := by
    apply add_nonneg (gradNorm_nonneg _)
    change 0 ≤ C * T.size * ‖poissonRectangleResidualDefect M f j‖
    have hsize : 0 ≤ T.size := T.width_pos.le.trans (le_max_left _ _)
    positivity
  apply poissonRectangle_center_residual_le_of_test_bound T v r (gradNorm e + osc) hv _ hη
  have hrow : r * ∫ x in (T.cell : Set V), poissonRectangleBubble T none x =
      Elliptic.dirichletForm T.cell e v - Elliptic.load T.cell defect v := by
    rw [← hconst, htest, hdef, sub_sub_cancel]
  calc
    _ ≤ |Elliptic.dirichletForm T.cell e v| + |Elliptic.load T.cell defect v| := by
      rw [hrow]
      exact abs_sub _ _
    _ ≤ gradNorm e * gradNorm v + osc * gradNorm v :=
      add_le_add (Elliptic.abs_dirichletForm_le T.cell e v) (hdefect j v)
    _ = _ := (add_mul _ _ _).symm

omit [Fintype I] in
/-- The constant volume residual in (1.109) is controlled by the error on
its own cell and the oscillation of the unresolved part of the load. -/
theorem poissonRectangle_center_residual_efficiency [Finite I]
    (R : PoissonRectangleSideRefinement M)
    (hI : M.triangulation.InteriorEdgesSubset)
    {Γ : Set V} (hΓ : MeasurableSet Γ) (hsub : Γ ⊆ frontier (Ω : Set V))
    (f : L²[Ω]) {gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict Γ)}
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (frontier (Ω : Set V) \ Γ)))
    {u : H[Ω]} (hu : isWeakPoissonSolution Ω
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) Γ)
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) (frontier (Ω : Set V) \ Γ)) gD gN f u)
    (uh : M.q1Space) :
    ∃ C > 0, ∀ j : I, let T := M.cells j
      T.size * Real.sqrt (T.width * T.height) * |poissonRectangleResidualMean M f j| ≤
        (9 / 4 * Real.sqrt (256 / 45)) * T.aspect *
          (gradNorm (poissonRectangleRestrictH1 M j (u - (uh : H[Ω]))) +
            C * T.size * poissonRectangleResidualOscillation M f j) := by
  obtain ⟨C, hC, hdefect⟩ := poissonRectangleResidualDefect_load_bound
  exact ⟨C, hC, poissonRectangle_center_residual_efficiency_of_defect_bound M R hI hΓ hsub f C hC.le
    (hdefect M f) gN hu uh⟩

end ErrorTest

end
end ElmanSilvesterWathen.Chapter01
