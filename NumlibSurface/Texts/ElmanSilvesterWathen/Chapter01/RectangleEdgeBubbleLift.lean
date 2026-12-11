/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleLift

/-!
# Elman, Silvester and Wathen, Chapter 1: Conforming affine side-bubble lifts

Two incidences share an ordered physical side exactly through the whole-side refinement. Multiplying
its midpoint polynomial by an affine residual produces the same trace on both cells and zero on
every other side. The one-axis norms give the factors in the elementwise lift bounds. This material
accompanies Chapter 1 of [elman2014finite].
-/

open Approximation EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M)

/-- Ordered endpoints of a rectangular side, in the coordinate orientation
used by the physical side traces. -/
def poissonRectangleSideEndpoints (e : I × Fin 4) : V × V :=
  ((M.cells e.1).vertex (PoissonRectangle.edgeStart e.2),
    (M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2))

private theorem poissonRectangleVertex_injective (T : PoissonRectangle) :
    Function.Injective T.vertex := by
  intro i j h
  change T.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex i)) + T.center =
    T.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex j)) + T.center at h
  have hnode := T.linearPart.injective (add_right_cancel h)
  apply (show Function.Injective quadrilateralVertexIndex from by decide)
  funext k
  exact q1Axis_injective (congrArg (fun x : V => x k) hnode)

/-- The arclength of each physical rectangular side is positive. -/
theorem poissonRectangleSideMeasure_real_pos (e : I × Fin 4) :
    0 < (poissonRectangleSideMeasure M e).real univ := by
  let p := (poissonRectangleSideEndpoints M e).1
  let q := (poissonRectangleSideEndpoints M e).2
  have hneq : q ≠ p := by
    intro h
    have hside (a : Fin 4) : PoissonRectangle.edgeEnd a ≠ PoissonRectangle.edgeStart a := by
      fin_cases a <;> decide
    exact hside e.2 (poissonRectangleVertex_injective (M.cells e.1) h)
  change 0 < (edgeMeasure p q).real univ
  rw [measureReal_def, edgeMeasure_apply p q MeasurableSet.univ]
  simp only [preimage_univ, univ_inter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    mul_one, ENNReal.toReal_ofReal (norm_nonneg _)]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr hneq)

private theorem side_endpoints_index_injective (T : PoissonRectangle) :
    Function.Injective (fun a => (T.vertex (PoissonRectangle.edgeStart a),
      T.vertex (PoissonRectangle.edgeEnd a))) := by
  intro a b h
  apply (show Function.Injective (fun c => (PoissonRectangle.edgeStart c,
    PoissonRectangle.edgeEnd c)) from by decide)
  exact Prod.ext (poissonRectangleVertex_injective T (congrArg Prod.fst h))
    (poissonRectangleVertex_injective T (congrArg Prod.snd h))

private theorem matching_rectangular_side_same_cell (e f : I × Fin 4)
    (hcell : f.1 = e.1) (h : poissonRectangleSideEndpoints M e =
      poissonRectangleSideEndpoints M f) :
    f = e := by
  rcases e with ⟨i, a⟩
  rcases f with ⟨j, b⟩
  change j = i at hcell
  subst j
  exact Prod.ext rfl (side_endpoints_index_injective (M.cells i) h.symm)

private theorem matching_rectangular_side_isPartner (e f : I × Fin 4)
    (hne : f.1 ≠ e.1) (h : poissonRectangleSideEndpoints M e = poissonRectangleSideEndpoints M f) :
    M.triangulation.IsPartner (R.side e).val.1 (R.side e).val.2
      (R.side f).val.1 (R.side f).val.2 := by
  have ht : (R.side f).val.1 ≠ (R.side e).val.1 := by
    intro he
    exact hne ((R.owner_side f).symm.trans ((congrArg M.owner he).trans (R.owner_side e)))
  refine ⟨ht, ?_⟩
  have h₀ := congrArg Prod.fst h
  have h₁ := congrArg Prod.snd h
  change (M.cells e.1).vertex (PoissonRectangle.edgeStart e.2) =
    (M.cells f.1).vertex (PoissonRectangle.edgeStart f.2) at h₀
  change (M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2) =
    (M.cells f.1).vertex (PoissonRectangle.edgeEnd f.2) at h₁
  rcases R.endpoints e with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;>
    rcases R.endpoints f with ⟨f₀, f₁⟩ | ⟨f₀, f₁⟩
  · exact Or.inl ⟨e₀.trans (h₀.trans f₀.symm), e₁.trans (h₁.trans f₁.symm)⟩
  · exact Or.inr ⟨e₀.trans (h₀.trans f₁.symm), e₁.trans (h₁.trans f₀.symm)⟩
  · exact Or.inr ⟨e₀.trans (h₁.trans f₁.symm), e₁.trans (h₀.trans f₀.symm)⟩
  · exact Or.inl ⟨e₀.trans (h₁.trans f₀.symm), e₁.trans (h₀.trans f₁.symm)⟩

/-- A physical side with the same ordered endpoints is either the given
incidence itself or its unique neighbor in the whole-side refinement. -/
theorem poissonRectangleSide_eq_or_partner_of_endpoints (e f : I × Fin 4)
    (h : poissonRectangleSideEndpoints M e = poissonRectangleSideEndpoints M f) :
    f = e ∨ ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
      f = poissonRectanglePartner M R e he := by
  by_cases hcell : f.1 = e.1
  · exact Or.inl (matching_rectangular_side_same_cell M e f hcell h)
  · right
    have hp := matching_rectangular_side_isPartner M R e f hcell h
    have he : ¬ poissonRectangleIsBoundarySide M R e := hp.not_isBoundaryEdge
    refine ⟨he, ?_⟩
    let s := (R.side e).val
    let t := M.triangulation.partner s.1 s.2 he
    have ht := M.triangulation.isPartner_partner s.1 s.2 he
    obtain ⟨h₀, h₁⟩ := M.triangulation.partner_unique ht hp
    have hval : (R.side (poissonRectanglePartner M R e he)).val = t := by
      unfold poissonRectanglePartner
      exact congrArg Subtype.val (R.side.apply_symm_apply _)
    apply R.side.injective
    apply Subtype.ext
    rw [hval]
    exact Prod.ext h₀ h₁

private theorem rectangle_vertex_coordinate (T : PoissonRectangle) (a : Fin 4) (j : Fin 2) :
    T.vertex a j = (![T.width / 2, T.height / 2] : Fin 2 → ℝ) j *
      q1Axis (quadrilateralVertexIndex a j) + T.center j := by
  change (T.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex a)) +
    T.center) j = _
  rw [PiLp.add_apply, PoissonRectangle.linearPart_apply]
  rfl

private theorem rectangle_side_increasing (T : PoissonRectangle) (a : Fin 4) :
    let p := T.vertex (PoissonRectangle.edgeStart a)
    let q := T.vertex (PoissonRectangle.edgeEnd a)
    p 0 + p 1 < q 0 + q 1 := by
  dsimp only
  have hw := T.width_pos
  have hh := T.height_pos
  fin_cases a <;> norm_num [rectangle_vertex_coordinate, PoissonRectangle.edgeStart,
    PoissonRectangle.edgeEnd, quadrilateralVertexIndex, q1Axis] <;> linarith

/-- The two incidences of a physical interior side have the same directed
endpoints, and belong to distinct rectangles. -/
theorem poissonRectanglePartner_endpoints (e : I × Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide M R e) :
    poissonRectangleSideEndpoints M (poissonRectanglePartner M R e he) =
      poissonRectangleSideEndpoints M e ∧ (poissonRectanglePartner M R e he).1 ≠ e.1 := by
  let f := poissonRectanglePartner M R e he
  let s := (R.side e).val
  let t := (R.side f).val
  have hval : t = M.triangulation.partner s.1 s.2 he := by
    change (R.side (poissonRectanglePartner M R e he)).val = _
    unfold poissonRectanglePartner
    exact congrArg Subtype.val (R.side.apply_symm_apply _)
  have ht : M.triangulation.IsPartner s.1 s.2 t.1 t.2 := by
    rw [hval]
    exact M.triangulation.isPartner_partner s.1 s.2 he
  let p := poissonRectangleSideEndpoints M e
  let q := poissonRectangleSideEndpoints M f
  have hmatch : (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.2 ∧ p.2 = q.1) := by
    rcases R.endpoints e with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;>
      rcases R.endpoints f with ⟨f₀, f₁⟩ | ⟨f₀, f₁⟩ <;>
      rcases ht.2 with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    all_goals first | left; constructor <;> grind [poissonRectangleSideEndpoints]
                    | right; constructor <;> grind [poissonRectangleSideEndpoints]
  have heq : p = q := by
    rcases hmatch with h | h
    · exact Prod.ext h.1 h.2
    · have h₁ : p.1 0 + p.1 1 < p.2 0 + p.2 1 := rectangle_side_increasing (M.cells e.1) e.2
      have h₂ : q.1 0 + q.1 1 < q.2 0 + q.2 1 := rectangle_side_increasing (M.cells f.1) f.2
      rw [h.1, h.2] at h₁
      exact (asymm h₁ h₂).elim
  refine ⟨heq.symm, ?_⟩
  intro hc
  have hf : f = e := matching_rectangular_side_same_cell M e f hc heq
  apply ht.1
  exact congrArg (fun x => (R.side x).val.1) hf

/-- The affine side residual multiplied by its physical midpoint bubble. -/
def poissonRectangleAffineEdgeBubble (T : PoissonRectangle) (a : Fin 4)
    (offset : ℝ) (slope : V →L[ℝ] ℝ) (x : V) : ℝ :=
  (offset + slope x) * poissonRectangleBubble T (some a) x

private theorem affineEdgeBubble_contDiff (T : PoissonRectangle) (a : Fin 4)
    (offset : ℝ) (slope : V →L[ℝ] ℝ) :
    ContDiff ℝ 1 (poissonRectangleAffineEdgeBubble T a offset slope) := by
  apply (contDiff_const.add slope.contDiff).mul
  exact (referenceTensorShape_contDiff q2Axis (poissonBubbleTensorIndex (some a)) 1).comp
    (T.linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))

/-- Adding a center multiple to each incident side lift preserves the common
trace and the support on the incident rectangles. -/
theorem exists_poissonRectangleAdjustedEdgeBubbleLift (e : I × Fin 4)
    (offset : ℝ) (slope : V →L[ℝ] ℝ) (center : ℝ) :
    ∃ (v : SobolevEuclidean 2 1 2 Ω) (F : V → ℝ),
      ContinuousOn F (closure (Ω : Set V)) ∧
      fn v =ᵐ[volume.restrict (Ω : Set V)] F ∧
      (∀ f : I × Fin 4, ∀ t ∈ Icc (0 : ℝ) 1,
        let x := AffineMap.lineMap (poissonRectangleSideEndpoints M f).1
          (poissonRectangleSideEndpoints M f).2 t
        F x = if poissonRectangleSideEndpoints M f = poissonRectangleSideEndpoints M e then
          (offset + slope x) * (4 * t * (1 - t)) else 0) ∧
      (∀ f : I × Fin 4, poissonRectangleSideEndpoints M f = poissonRectangleSideEndpoints M e →
        EqOn F (fun x => poissonRectangleAffineEdgeBubble (M.cells f.1) f.2 offset slope x +
          center * poissonRectangleBubble (M.cells f.1) none x)
          (closure ((M.cells f.1).cell : Set V))) ∧
      ∀ i : I, (∀ a : Fin 4, poissonRectangleSideEndpoints M (i, a) ≠
          poissonRectangleSideEndpoints M e) →
        EqOn F 0 (closure ((M.cells i).cell : Set V)) := by
  classical
  let matchSide (i : I) (a : Fin 4) :=
    poissonRectangleSideEndpoints M (i, a) = poissonRectangleSideEndpoints M e
  let g (i : I) : V → ℝ :=
    if h : ∃ a, matchSide i a then
      (fun x => poissonRectangleAffineEdgeBubble (M.cells i) (Classical.choose h) offset slope x +
        center * poissonRectangleBubble (M.cells i) none x) else 0
  have hc (i : I) : ContDiff ℝ 1 (g i) := by
    by_cases h : ∃ a, matchSide i a
    · simp only [g, dite_eq_left h]
      apply (affineEdgeBubble_contDiff (M.cells i) (Classical.choose h) offset slope).add
      apply contDiff_const.mul
      exact (referenceTensorShape_contDiff q2Axis (poissonBubbleTensorIndex none) 1).comp
        ((M.cells i).linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))
    · have hz : (0 : V → ℝ) = fun _ => 0 := rfl
      rw [show g i = 0 by simp only [g, dite_eq_right h], hz]
      exact contDiff_const
  have hv (i : I) (a : Fin 4) : g i ((M.cells i).vertex a) = 0 := by
    by_cases h : ∃ a, matchSide i a
    · simp [g, h, poissonRectangleAffineEdgeBubble, poissonRectangleBubble_zero_vertices]
    · simp [g, h]
  have hpieceTrace (i : I) (a : Fin 4) (t : ℝ) :
      let x := AffineMap.lineMap (poissonRectangleSideEndpoints M (i, a)).1
        (poissonRectangleSideEndpoints M (i, a)).2 t
      g i x = if matchSide i a then (offset + slope x) * (4 * t * (1 - t)) else 0 := by
    dsimp only
    by_cases h : ∃ b, matchSide i b
    · have hb := Classical.choose_spec h
      by_cases ha : matchSide i a
      · have heq : Classical.choose h = a :=
          side_endpoints_index_injective (M.cells i) (hb.trans ha.symm)
        simp [g, h, heq, ha, poissonRectangleAffineEdgeBubble, poissonRectangleSideEndpoints,
          poissonRectangleBubble_on_side]
      · have hne : Classical.choose h ≠ a := fun heq => ha (heq ▸ hb)
        simp [g, h, ha, hne, poissonRectangleAffineEdgeBubble, poissonRectangleSideEndpoints,
          poissonRectangleBubble_on_side]
    · have ha : ¬ matchSide i a := fun ha => h ⟨a, ha⟩
      simp [g, h, ha]
  have hside (i j : I) (a b : Fin 4)
      (h₀ : (M.cells i).vertex (PoissonRectangle.edgeStart a) =
        (M.cells j).vertex (PoissonRectangle.edgeStart b))
      (h₁ : (M.cells i).vertex (PoissonRectangle.edgeEnd a) =
        (M.cells j).vertex (PoissonRectangle.edgeEnd b)) :
      EqOn (g i) (g j) ((M.cells i).edge a) := by
    intro x hx
    rw [PoissonRectangle.edge, segment_eq_image_lineMap] at hx
    obtain ⟨t, -, rfl⟩ := hx
    have heq : poissonRectangleSideEndpoints M (i, a) = poissonRectangleSideEndpoints M (j, b) :=
      Prod.ext h₀ h₁
    have hl := hpieceTrace i a t
    have hr := hpieceTrace j b t
    dsimp only [matchSide] at hl hr
    rw [← heq] at hr
    exact hl.trans hr.symm
  obtain ⟨v, F, hF, hvF, hpieces⟩ :=
    exists_poissonRectanglePiecewiseH1 M g hc (fun i j a b _ => (hv i a).trans (hv j b).symm) hside
  refine ⟨v, F, hF, hvF, ?_, ?_, ?_⟩
  · intro f t ht
    have hx : AffineMap.lineMap (poissonRectangleSideEndpoints M f).1
        (poissonRectangleSideEndpoints M f).2 t ∈ (M.cells f.1).edge f.2 := by
      rw [PoissonRectangle.edge, segment_eq_image_lineMap]
      exact ⟨t, ht, rfl⟩
    exact (hpieces f.1 ((M.cells f.1).edge_subset_closure_cell f.2 hx)).trans
      (hpieceTrace f.1 f.2 t)
  · intro f hf
    have hh : ∃ a, matchSide f.1 a := ⟨f.2, hf⟩
    have ha : Classical.choose hh = f.2 :=
      side_endpoints_index_injective (M.cells f.1) ((Classical.choose_spec hh).trans hf.symm)
    simpa only [g, dite_eq_left hh, ha] using hpieces f.1
  · intro i hi
    have hn : ¬ ∃ a, matchSide i a := fun ⟨a, ha⟩ => hi a ha
    simpa only [g, dite_eq_right hn] using hpieces i

/-- A side bubble lift matches the same physical affine residual across the
whole side. Its side traces vanish elsewhere and its cell support lies
in the given rectangle and its unique partner when the side is interior. -/
theorem exists_poissonRectangleAffineEdgeBubbleLift (e : I × Fin 4)
    (offset : ℝ) (slope : V →L[ℝ] ℝ) :
    ∃ (v : SobolevEuclidean 2 1 2 Ω) (F : V → ℝ),
      ContinuousOn F (closure (Ω : Set V)) ∧
      fn v =ᵐ[volume.restrict (Ω : Set V)] F ∧
      (∀ f : I × Fin 4, ∀ t ∈ Icc (0 : ℝ) 1,
        let x := AffineMap.lineMap (poissonRectangleSideEndpoints M f).1
          (poissonRectangleSideEndpoints M f).2 t
        F x = if poissonRectangleSideEndpoints M f = poissonRectangleSideEndpoints M e then
          (offset + slope x) * (4 * t * (1 - t)) else 0) ∧
      (∀ f : I × Fin 4, poissonRectangleSideEndpoints M f = poissonRectangleSideEndpoints M e →
        EqOn F (poissonRectangleAffineEdgeBubble (M.cells f.1) f.2 offset slope)
          (closure ((M.cells f.1).cell : Set V))) ∧
      ∀ i : I, i ≠ e.1 →
        (∀ he : ¬ poissonRectangleIsBoundarySide M R e, i ≠ (poissonRectanglePartner M R e he).1) →
        EqOn F 0 (closure ((M.cells i).cell : Set V)) := by
  obtain ⟨v, F, hF, hv, hs, hp, hz⟩ :=
    exists_poissonRectangleAdjustedEdgeBubbleLift M e offset slope 0
  refine ⟨v, F, hF, hv, hs, ?_, ?_⟩
  · intro f hf
    simpa only [zero_mul, add_zero] using hp f hf
  · intro i hi hj
    apply hz i
    intro a ha
    rcases poissonRectangleSide_eq_or_partner_of_endpoints M R e (i, a) ha.symm with
      he | ⟨h, hf⟩
    · exact hi (congrArg Prod.fst he)
    · exact hj h (congrArg Prod.fst hf)

/-- The tangential factor of the polynomial lift of an affine side residual. -/
def affineSideBubbleFactor (a b t : ℝ) : ℝ := (1 - t ^ 2) * (a + b * t)

/-- The tangential derivative of the affine midpoint factor. -/
theorem affineSideBubbleFactor_hasDerivAt (a b t : ℝ) :
    HasDerivAt (affineSideBubbleFactor a b) (b - 2 * a * t - 3 * b * t ^ 2) t := by
  have h₁ := (hasDerivAt_pow 2 t).const_sub 1
  have h₂ := ((hasDerivAt_id t).const_mul b).const_add a
  exact (h₁.mul h₂).congr_deriv (by simp only [id_eq]; push_cast; ring)

/-- The squared tangential factor and its derivative have explicit
reference integrals. The derivative grows at most by a fixed factor
relative to the affine side norm. -/
theorem affineSideBubbleFactor_integrals (a b : ℝ) :
    (∫ t in Ioo (-1 : ℝ) 1, affineSideBubbleFactor a b t ^ 2) =
        (16 / 15) * a ^ 2 + (16 / 105) * b ^ 2 ∧
      (∫ t in Ioo (-1 : ℝ) 1, (b - 2 * a * t - 3 * b * t ^ 2) ^ 2) =
        (8 / 3) * a ^ 2 + (8 / 5) * b ^ 2 := by
  constructor
  · let F (x : ℝ) :=
      a ^ 2 * (x - 2 * x ^ 3 / 3 + x ^ 5 / 5) +
        2 * a * b * (x ^ 2 / 2 - x ^ 4 / 2 + x ^ 6 / 6) +
        b ^ 2 * (x ^ 3 / 3 - 2 * x ^ 5 / 5 + x ^ 7 / 7)
    have hF (x : ℝ) : HasDerivAt F (affineSideBubbleFactor a b x ^ 2) x := by
      have h₀ := (((hasDerivAt_id x).sub (((hasDerivAt_pow 3 x).const_mul 2).div_const 3)).add
        ((hasDerivAt_pow 5 x).div_const 5)).const_mul (a ^ 2)
      have h₁ := ((((hasDerivAt_pow 2 x).div_const 2).sub
        ((hasDerivAt_pow 4 x).div_const 2)).add
        ((hasDerivAt_pow 6 x).div_const 6)).const_mul (2 * a * b)
      have h₂ := ((((hasDerivAt_pow 3 x).div_const 3).sub
        (((hasDerivAt_pow 5 x).const_mul 2).div_const 5)).add
        ((hasDerivAt_pow 7 x).div_const 7)).const_mul (b ^ 2)
      apply ((h₀.add h₁).add h₂).congr_deriv
      simp only [affineSideBubbleFactor]
      push_cast
      ring
    rw [rectangleReferenceInterval_integral_eq_sub (by unfold affineSideBubbleFactor; fun_prop) hF]
    dsimp only [F]
    ring
  · let F (x : ℝ) := b ^ 2 * x - 2 * a * b * x ^ 2 +
      (4 * a ^ 2 - 6 * b ^ 2) * x ^ 3 / 3 + 3 * a * b * x ^ 4 + 9 * b ^ 2 * x ^ 5 / 5
    have hF (x : ℝ) : HasDerivAt F ((b - 2 * a * x - 3 * b * x ^ 2) ^ 2) x := by
      have h₁ := (hasDerivAt_id x).const_mul (b ^ 2)
      have h₂ := (hasDerivAt_pow 2 x).const_mul (2 * a * b)
      have h₃ := ((hasDerivAt_pow 3 x).const_mul (4 * a ^ 2 - 6 * b ^ 2)).div_const 3
      have h₄ := (hasDerivAt_pow 4 x).const_mul (3 * a * b)
      have h₅ := ((hasDerivAt_pow 5 x).const_mul (9 * b ^ 2)).div_const 5
      apply ((((h₁.sub h₂).add h₃).add h₄).add h₅).congr_deriv
      push_cast
      ring
    rw [rectangleReferenceInterval_integral_eq_sub (by fun_prop) hF]
    dsimp only [F]
    ring

/-- The normal endpoint factor of the edge lift. The sign locates the
endpoint on the lower or upper side of the reference square. -/
noncomputable def sideBubbleEndpointFactor (σ t : ℝ) : ℝ := t * (t + σ) / 2

/-- The normal derivative of the quadratic endpoint factor. -/
theorem sideBubbleEndpointFactor_hasDerivAt (σ t : ℝ) :
    HasDerivAt (sideBubbleEndpointFactor σ) (t + σ / 2) t := by
  exact (((hasDerivAt_id t).mul ((hasDerivAt_id t).add_const σ)).div_const 2).congr_deriv
    (by simp only [id_eq]; ring)

/-- The normal lift factor and its reference derivative have squared
norms independent of the chosen endpoint sign. -/
theorem sideBubbleEndpointFactor_integrals {σ : ℝ} (hσ : σ ^ 2 = 1) :
    (∫ t in Ioo (-1 : ℝ) 1, sideBubbleEndpointFactor σ t ^ 2) = 4 / 15 ∧
      (∫ t in Ioo (-1 : ℝ) 1, (t + σ / 2) ^ 2) = 7 / 6 := by
  constructor
  · let F (x : ℝ) := x ^ 5 / 20 + σ * x ^ 4 / 8 + σ ^ 2 * x ^ 3 / 12
    have hF (x : ℝ) : HasDerivAt F (sideBubbleEndpointFactor σ x ^ 2) x := by
      have h₁ := (hasDerivAt_pow 5 x).div_const 20
      have h₂ := ((hasDerivAt_pow 4 x).const_mul σ).div_const 8
      have h₃ := ((hasDerivAt_pow 3 x).const_mul (σ ^ 2)).div_const 12
      apply ((h₁.add h₂).add h₃).congr_deriv
      simp only [sideBubbleEndpointFactor]
      push_cast
      ring
    rw [rectangleReferenceInterval_integral_eq_sub
      (by unfold sideBubbleEndpointFactor; fun_prop) hF]
    dsimp only [F]
    rw [hσ]
    ring
  · let F (x : ℝ) := x ^ 3 / 3 + σ * x ^ 2 / 2 + σ ^ 2 * x / 4
    have hF (x : ℝ) : HasDerivAt F ((x + σ / 2) ^ 2) x := by
      have h₁ := (hasDerivAt_pow 3 x).div_const 3
      have h₂ := ((hasDerivAt_pow 2 x).const_mul σ).div_const 2
      have h₃ := ((hasDerivAt_id x).const_mul (σ ^ 2)).div_const 4
      apply ((h₁.add h₂).add h₃).congr_deriv
      push_cast
      ring
    rw [rectangleReferenceInterval_integral_eq_sub (by fun_prop) hF]
    dsimp only [F]
    rw [hσ]
    ring

end
end ElmanSilvesterWathen.Chapter01
