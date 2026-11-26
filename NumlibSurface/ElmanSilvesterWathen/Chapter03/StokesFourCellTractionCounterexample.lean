/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Variational.MixedKernelCoercivity
import NumlibSurface.ElmanSilvesterWathen.Chapter02.UniformSquareTriangles
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorPaired
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesMixedLipschitzDivergence
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesRectanglePoissonCorrection

/-! # A fitted counterexample for the unaugmented rectangular Stokes estimator -/

namespace ElmanSilvesterWathen.Chapter03.StokesFourCellTraction

open Chapter01 Chapter02 Chapter08 EuclideanSpace Filter MeasureTheory Set
  SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)
local notation "Ω" => poissonUniformSquareDomain 1 (1 / 2 : ℝ)
local notation "I" => Fin 2 × Fin 2
local notation "E" => I × Fin 4

private theorem half_pos : (0 : ℝ) < 1 / 2 := by norm_num

private def partition : PoissonRectanglePartition Ω I :=
  poissonUniformSquarePartition 1 half_pos

private theorem faceToFace : partition.FaceToFace :=
  (poissonUniformSquareMesh 1 half_pos).mesh.meet

/-- The four congruent squares in the open unit square. -/
def mesh : PoissonRectangleQ1Mesh Ω I := partition.diagonalMesh faceToFace

/-- Each rectangular side is realized by one whole triangular side. -/
def refinement : PoissonRectangleSideRefinement mesh :=
  partition.diagonalSideRefinement faceToFace

local notation "λ[" e "]" => poissonRectangleSideMeasure mesh e
local notation "P[" e "]" => Prod.fst (poissonRectangleSideEndpoints mesh e)
local notation "Q[" e "]" => Prod.snd (poissonRectangleSideEndpoints mesh e)

private def point (x y : ℝ) : V := WithLp.toLp 2 ![x,y]
private def topLeft : E := ((0,1),2)
private def topRight : E := ((1,1),2)

private def enclosure : PoissonRectangle where
  center := point (1 / 2) (1 / 2)
  width := 1
  height := 1
  width_pos := zero_lt_one
  height_pos := zero_lt_one

private theorem domain_eq : Ω = enclosure.cell := by
  apply Opens.ext
  ext x
  simp only [poissonUniformSquareDomain, EuclideanSpace.mem_rect, enclosure.mem_cell_iff_coords]
  norm_num [enclosure, PoissonRectangle.coordLower, PoissonRectangle.coordUpper, point]
  exact and_assoc.symm

private theorem regularOpen : interior (closure (Ω : Set V)) = (Ω : Set V) := by
  rw [domain_eq]
  exact enclosure.regularOpen_cell

private theorem interiorEdges : mesh.triangulation.InteriorEdgesSubset :=
  mesh.triangulation.interiorEdgesSubset_of_regularOpen regularOpen

/-- The three essential faces are fitted by six exterior rectangle sides. -/
def essential : Finset E := Finset.univ.filter fun e =>
  (e.2 = 0 ∧ e.1.2 = 0) ∨ (e.2 = 1 ∧ e.1.1 = 1) ∨ (e.2 = 3 ∧ e.1.1 = 0)

/-- Every cell has aspect ratio one. -/
theorem aspect_eq_one (i : I) : (mesh.cells i).aspect = 1 := by
  have hw : (mesh.cells i).width = 1 / 2 := rfl
  have hh : (mesh.cells i).height = 1 / 2 := rfl
  norm_num [PoissonRectangle.aspect, hw, hh]

private theorem side_vertex_coord (i : I) (a : Fin 4) (k : Fin 2) :
    (mesh.cells i).vertex a k =
      ((if k = 0 then (i.1 : ℕ) else (i.2 : ℕ)) : ℝ) / 2 +
        (if quadrilateralVertexIndex a k = 0 then 0 else (1 / 2 : ℝ)) := by
  change (poissonUniformSquareCell half_pos i).vertex a k = _
  rw [PoissonRectangle.vertex_apply]
  fin_cases k <;> fin_cases a <;>
    simp [poissonUniformSquareCell, quadrilateralVertexIndex, q1Axis] <;> ring

private theorem line_coord (e : E) (t : ℝ) (k : Fin 2) :
    (AffineMap.lineMap P[e] Q[e] t : V) k = (1 - t) * P[e] k + t * Q[e] k := by
  rw [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
  rfl

private theorem topLeft_endpoints : poissonRectangleSideEndpoints mesh topLeft =
    (point 0 1, point (1 / 2) 1) := by
  apply Prod.ext <;> ext k <;> fin_cases k <;>
    change (mesh.cells _).vertex _ _ = _ <;>
    norm_num [side_vertex_coord, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
      quadrilateralVertexIndex, topLeft, point]

private theorem topRight_endpoints : poissonRectangleSideEndpoints mesh topRight =
    (point (1 / 2) 1, point 1 1) := by
  apply Prod.ext <;> ext k <;> fin_cases k <;>
    change (mesh.cells _).vertex _ _ = _ <;>
    norm_num [side_vertex_coord, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
      quadrilateralVertexIndex, topRight, point]

private theorem side_boundary_of_extreme (e : E) (k : Fin 2) (c : ℝ) (hc : c = 0 ∨ c = 1)
    (hP : P[e] k = c) (hQ : Q[e] k = c) : poissonRectangleIsBoundarySide mesh refinement e := by
  by_contra hn
  let s := (refinement.side e).val
  let x := midpoint ℝ P[e] Q[e]
  have hx : x ∈ openSegment ℝ P[e] Q[e] := midpoint_mem_openSegment _ _
  have hseg : x ∈ openSegment ℝ (s.1.val s.2) (s.1.val (s.2 + 1)) := by
    rcases refinement.endpoints e with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · change s.1.val s.2 = P[e] at h₀
      change s.1.val (s.2 + 1) = Q[e] at h₁
      rwa [h₀, h₁]
    · change s.1.val s.2 = Q[e] at h₀
      change s.1.val (s.2 + 1) = P[e] at h₁
      rwa [h₀, h₁, openSegment_symm]
  have hdom := interiorEdges s.1 s.2 hn hseg
  have hcoord : x k = c := by
    change (AffineMap.lineMap P[e] Q[e] (⅟(2 : ℝ)) : V) k = c
    rw [line_coord, hP, hQ]
    ring
  rw [domain_eq] at hdom
  have h := (enclosure.mem_cell_iff_coords x).1 hdom k
  rw [hcoord] at h
  fin_cases k <;> rcases hc with rfl | rfl <;>
    norm_num [enclosure, PoissonRectangle.coordLower, PoissonRectangle.coordUpper, point] at h

private theorem essential_extreme (e : E) (he : e ∈ essential) :
    ∃ (k : Fin 2) (c : ℝ), (k = 0 ∧ (c = 0 ∨ c = 1) ∨ k = 1 ∧ c = 0) ∧
      P[e] k = c ∧ Q[e] k = c := by
  rcases e with ⟨⟨i,j⟩,a⟩
  simp only [essential, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨1,0,Or.inr ⟨rfl,rfl⟩,?_,?_⟩ <;>
      change (mesh.cells _).vertex _ _ = _ <;>
      norm_num [side_vertex_coord, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
        quadrilateralVertexIndex]
  · refine ⟨0,1,Or.inl ⟨rfl,Or.inr rfl⟩,?_,?_⟩ <;>
      change (mesh.cells _).vertex _ _ = _ <;>
      norm_num [side_vertex_coord, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
        quadrilateralVertexIndex]
  · refine ⟨0,0,Or.inl ⟨rfl,Or.inl rfl⟩,?_,?_⟩ <;>
      change (mesh.cells _).vertex _ _ = _ <;>
      norm_num [side_vertex_coord, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
        quadrilateralVertexIndex]

private theorem essential_boundary (e : E) (he : e ∈ essential) :
    poissonRectangleIsBoundarySide mesh refinement e := by
  obtain ⟨k,c,h,hP,hQ⟩ := essential_extreme e he
  exact side_boundary_of_extreme e k c (h.elim And.right (fun hc => Or.inl hc.2)) hP hQ

private theorem left_boundary : poissonRectangleIsBoundarySide mesh refinement topLeft := by
  apply side_boundary_of_extreme topLeft 1 1 (Or.inr rfl) <;> rw [topLeft_endpoints] <;> rfl

private theorem right_boundary : poissonRectangleIsBoundarySide mesh refinement topRight := by
  apply side_boundary_of_extreme topRight 1 1 (Or.inr rfl) <;> rw [topRight_endpoints] <;> rfl

private theorem left_not_essential : topLeft ∉ essential := by decide
private theorem right_not_essential : topRight ∉ essential := by decide

private theorem areBoundarySides : mesh.AreBoundarySides essential := by
  intro e he
  exact ⟨(refinement.side e).val.1, (refinement.side e).val.2, essential_boundary e he,
    partition.diagonalSideRefinement_segment faceToFace e⟩

private theorem mem_domain_iff (x : V) :
    x ∈ (Ω : Set V) ↔ ∀ k, x k ∈ Ioo (enclosure.coordLower k) (enclosure.coordUpper k) := by
  rw [domain_eq, enclosure.mem_cell_iff_coords]

private theorem boundary_or_inner_midpoint (e : E) :
    e ∈ essential ∨ e = topLeft ∨ e = topRight ∨ midpoint ℝ P[e] Q[e] ∈ (Ω : Set V) := by
  rcases e with ⟨⟨i, j⟩, a⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;>
    first
    | exact Or.inl (by decide)
    | exact Or.inr (Or.inl (by decide))
    | exact Or.inr (Or.inr (Or.inl (by decide)))
    | refine Or.inr (Or.inr (Or.inr ?_))
      rw [mem_domain_iff]
      intro k
      change (AffineMap.lineMap _ _ (⅟(2 : ℝ)) : V) k ∈ _
      rw [line_coord]
      fin_cases k <;>
        norm_num [poissonRectangleSideEndpoints, side_vertex_coord, PoissonRectangle.edgeStart,
          PoissonRectangle.edgeEnd, quadrilateralVertexIndex, enclosure, point,
          PoissonRectangle.coordLower, PoissonRectangle.coordUpper, invOf_eq_inv]

/-- The fitted natural boundary consists of the two upper rectangle sides. -/
theorem natural_side_iff (e : E) :
    poissonRectangleIsBoundarySide mesh refinement e ∧ e ∉ essential ↔
      e.2 = 2 ∧ e.1.2 = 1 := by
  constructor
  · rintro ⟨hb, hn⟩
    rcases boundary_or_inner_midpoint e with he | rfl | rfl | hi
    · exact (hn he).elim
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · have hE (f : E) (hf : f ∈ ({e} : Finset E)) :
          poissonRectangleIsBoundarySide mesh refinement f :=
        (Finset.mem_singleton.mp hf).symm ▸ hb
      have hx : midpoint ℝ P[e] Q[e] ∈ mesh.essentialSides ({e} : Finset E) :=
        mem_iUnion₂.mpr ⟨e, Finset.mem_singleton_self _, midpoint_mem_segment _ _⟩
      have hf := poissonRectangleEssentialSides_subset_frontier mesh refinement {e} hE hx
      rw [(poissonUniformSquareDomain 1 (1 / 2 : ℝ)).isOpen.frontier_eq] at hf
      exact (hf.2 hi).elim
  · rintro ⟨ha, hj⟩
    rcases e with ⟨⟨i, j⟩, a⟩
    change a = 2 at ha
    change j = 1 at hj
    subst a
    subst j
    fin_cases i
    · exact ⟨left_boundary, left_not_essential⟩
    · exact ⟨right_boundary, right_not_essential⟩

private def tractionFn (e : E) (k : Fin 2) (x : V) : ℝ :=
  if k = 0 then
    if e = topLeft then 4 * x 0 - 1 else if e = topRight then 4 * x 0 - 3 else 0
  else 0

private theorem continuous_tractionFn (e : E) (k : Fin 2) : Continuous (tractionFn e k) := by
  unfold tractionFn
  split_ifs <;> fun_prop

private theorem memLp_tractionFn (e : E) (k : Fin 2) : MemLp (tractionFn e k) 2 λ[e] := by
  let : IsFiniteMeasure λ[e] := isFiniteMeasure_edgeMeasure P[e] Q[e]
  have h := (continuous_tractionFn e k).memLp_restrict_of_isCompact_closure
    (μ := λ[e]) (p := (2 : ℝ≥0∞)) (isCompact_segment P[e] Q[e]).closure
  have hm : (λ[e]).restrict (segment ℝ P[e] Q[e]) = λ[e] :=
    Measure.restrict_eq_self_of_ae_mem (ae_mem_segment P[e] Q[e])
  rw [hm] at h
  exact h

/-- The first traction component is odd affine on each of the two top sides. -/
def traction (e : E) (k : Fin 2) : Lp ℝ 2 λ[e] :=
  (memLp_tractionFn e k).toLp (tractionFn e k)

/-- The actual fitted arclength load with zero body force. -/
def load : StokesVelocity Ω →L[ℝ] ℝ :=
  stokesRectangleMixedMomentumLoad refinement essential 0 traction

private theorem traction_ae (e : E) (k : Fin 2) :
    (traction e k : V → ℝ) =ᵐ[λ[e]] tractionFn e k :=
  (memLp_tractionFn e k).coeFn_toLp

private theorem traction_eq_zero_of_non_top (e : E) (k : Fin 2)
    (hL : e ≠ topLeft) (hR : e ≠ topRight) : traction e k = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  exact (traction_ae e k).trans (Eventually.of_forall fun x => by simp [tractionFn, hL, hR])

private theorem traction_second_eq_zero (e : E) : traction e 1 = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  exact (traction_ae e 1).trans (Eventually.of_forall fun x => by norm_num [tractionFn])

private theorem load_pairings (v : StokesVelocity Ω) :
    load v =
      ⟪traction topLeft 0, poissonRectangleSideTraceL mesh refinement topLeft (v 0)⟫_ℝ +
      ⟪traction topRight 0, poissonRectangleSideTraceL mesh refinement topRight (v 0)⟫_ℝ := by
  classical
  let pair (e : E) (k : Fin 2) : ℝ :=
    ⟪traction e k, poissonRectangleSideTraceL mesh refinement e (v k)⟫_ℝ
  unfold load stokesRectangleMixedMomentumLoad
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    add_apply, PiLp.proj_apply, Pi.zero_apply, Elliptic.load_apply_inner,
    inner_zero_left, zero_add]
  calc
    _ = ∑ k : Fin 2, ∑ e : E, if
        poissonRectangleIsBoundarySide mesh refinement e ∧ e ∉ essential then pair e k else 0 := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases h : poissonRectangleIsBoundarySide mesh refinement e ∧ e ∉ essential <;>
        simp [h, pair]
    _ = _ := ?_
  have hk (e : E) : pair e 1 = 0 := by simp only [pair, traction_second_eq_zero, inner_zero_left]
  rw [Fin.sum_univ_two]
  simp only [hk, ite_self, Finset.sum_const_zero, add_zero]
  have hne : topLeft ≠ topRight := by decide
  have hterm (e : E) :
      (if poissonRectangleIsBoundarySide mesh refinement e ∧ e ∉ essential then pair e 0 else 0) =
        if e ∈ ({topLeft, topRight} : Finset E) then pair e 0 else 0 := by
    by_cases hl : e = topLeft
    · subst e
      simp [left_boundary, left_not_essential]
    by_cases hr : e = topRight
    · subst e
      simp [right_boundary, right_not_essential]
    have hz : pair e 0 = 0 := by
      simp only [pair, traction_eq_zero_of_non_top e 0 hl hr, inner_zero_left]
    simp [hl, hr, hz]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hf : (Finset.univ.filter fun e => e ∈ ({topLeft, topRight} : Finset E)) =
      {topLeft, topRight} := by ext e; simp
  rw [hf, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]

private theorem top_line (s : Bool) (t : ℝ) :
    AffineMap.lineMap P[if s then topRight else topLeft] Q[if s then topRight else topLeft] t =
      point ((if s then 1 / 2 else 0) + t / 2) 1 := by
  cases s <;> ext k <;> rw [line_coord] <;> fin_cases k <;>
    norm_num [topLeft_endpoints, topRight_endpoints, point] <;> ring

private theorem top_length (s : Bool) :
    ‖Q[if s then topRight else topLeft] - P[if s then topRight else topLeft]‖ = 1 / 2 := by
  have h (e : E) :
      ‖Q[e] - P[e]‖ = poissonRectangleSideLength (mesh.cells e.1) e.2 := by
    change ‖(mesh.cells e.1).vertex (PoissonRectangle.edgeEnd e.2) -
      (mesh.cells e.1).vertex (PoissonRectangle.edgeStart e.2)‖ = _
    rw [poissonRectangle_side_chord_eq_tangent, norm_smul, EuclideanSpace.single,
      PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (poissonRectangleSideLength_pos (mesh.cells e.1) e.2)]
  rw [h]
  cases s <;> rfl

private theorem traction_top_line (s : Bool) (t : ℝ) :
    let e := if s then topRight else topLeft
    tractionFn e 0 (AffineMap.lineMap P[e] Q[e] t) = 2 * t - 1 := by
  intro e
  change tractionFn e 0 (AffineMap.lineMap P[if s then topRight else topLeft]
    Q[if s then topRight else topLeft] t) = _
  rw [top_line]
  have hne : topRight ≠ topLeft := by decide
  cases s <;> norm_num [e, tractionFn, point, hne] <;> ring

/-- On each natural side the horizontal datum has trace 2t - 1 in the
normalized physical side coordinate. The vertical datum is zero. -/
theorem natural_traction_affine (e : E)
    (he : poissonRectangleIsBoundarySide mesh refinement e ∧ e ∉ essential) :
    ∃ F : V → ℝ, Continuous F ∧ (traction e 0 : V → ℝ) =ᵐ[λ[e]] F ∧
      (∀ t : ℝ, F (AffineMap.lineMap P[e] Q[e] t) = 2 * t - 1) ∧ traction e 1 = 0 := by
  obtain ⟨ha, hj⟩ := (natural_side_iff e).mp he
  rcases e with ⟨⟨i, j⟩, a⟩
  change a = 2 at ha
  change j = 1 at hj
  subst a
  subst j
  fin_cases i
  · exact ⟨tractionFn topLeft 0, continuous_tractionFn _ _, traction_ae _ _,
      traction_top_line false, traction_second_eq_zero _⟩
  · exact ⟨tractionFn topRight 0, continuous_tractionFn _ _, traction_ae _ _,
      traction_top_line true, traction_second_eq_zero _⟩

private theorem side_pair_of_rep (v : H[Ω]) {f : V → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set V))) (hv : fn v =ᵐ[μ[Ω]] f) (s : Bool) :
    let e := if s then topRight else topLeft
    ⟪traction e 0, poissonRectangleSideTraceL mesh refinement e v⟫_ℝ =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (2 * t - 1) *
        f (point ((if s then 1 / 2 else 0) + t / 2) 1) := by
  intro e
  have htrace := (poissonRectangleSideTraceL_ae_eq mesh refinement e v).trans
    (poissonRectangleSideTrace_of_representative mesh refinement e v hf hv)
  rw [L2.inner_eq_integral_mul]
  have hpair :
      (∫ x, traction e 0 x * poissonRectangleSideTraceL mesh refinement e v x ∂λ[e]) =
        ∫ x, (tractionFn e 0 * f) x ∂λ[e] :=
    integral_congr_ae ((traction_ae e 0).mul htrace)
  rw [hpair]
  have hsub : segment ℝ P[e] Q[e] ⊆ closure (Ω : Set V) :=
    ((mesh.cells e.1).edge_subset_closure_cell e.2).trans (closure_mono (mesh.cell_le e.1))
  change (∫ x, (tractionFn e 0 * f) x ∂edgeMeasure P[e] Q[e]) = _
  rw [integral_edgeMeasure ((continuous_tractionFn e 0).continuousOn.mul (hf.mono hsub)),
    show ‖Q[e] - P[e]‖ = 1 / 2 from top_length s]
  simp_rw [Pi.mul_apply, show ∀ t : ℝ, tractionFn e 0 (AffineMap.lineMap P[e] Q[e] t) =
    2 * t - 1 from traction_top_line s]
  simp_rw [show ∀ t : ℝ, AffineMap.lineMap P[e] Q[e] t =
    point ((if s then 1 / 2 else 0) + t / 2) 1 from top_line s]

private theorem integral_quartic (a b c d e : ℝ) :
    (∫ t in (0 : ℝ)..1, a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) =
      a + b / 2 + c / 3 + d / 4 + e / 5 := by
  let F (t : ℝ) := a * t + (b / 2) * t ^ 2 + (c / 3) * t ^ 3 +
    (d / 4) * t ^ 4 + (e / 5) * t ^ 5
  have hF (t : ℝ) : HasDerivAt F (a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) t := by
    have ht := hasDerivAt_id t
    apply (((((ht.const_mul a).add ((ht.pow 2).const_mul (b / 2))).add
      ((ht.pow 3).const_mul (c / 3))).add ((ht.pow 4).const_mul (d / 4))).add
      ((ht.pow 5).const_mul (e / 5))).congr_deriv
    simp only [id_eq, mul_one, Nat.cast_ofNat]
    ring
  have hC : Continuous (fun t : ℝ => a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    (hC.intervalIntegrable _ _)]
  norm_num [F]

private theorem affine_pair_integral (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, (2 * t - 1) * ((1 - t) * a + t * b)) = (b - a) / 6 := by
  have h (t : ℝ) : (2 * t - 1) * ((1 - t) * a + t * b) =
      -a + (3 * a - b) * t + (2 * b - 2 * a) * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 := by
    ring
  simp_rw [h]
  rw [integral_quartic]
  ring

private theorem top_endpoints_essential :
    P[topLeft] ∈ mesh.essentialSides essential ∧ Q[topRight] ∈ mesh.essentialSides essential := by
  constructor
  · refine mem_iUnion₂.mpr ⟨((0,1),3), by decide, ?_⟩
    have he : Q[((0,1),3)] = point 0 1 := by
      ext k
      fin_cases k <;> change (mesh.cells _).vertex _ _ = _ <;>
        norm_num [side_vertex_coord, PoissonRectangle.edgeEnd, quadrilateralVertexIndex, point]
    rw [topLeft_endpoints]
    change point 0 1 ∈ segment ℝ P[((0,1),3)] Q[((0,1),3)]
    rw [← he]
    exact right_mem_segment ℝ _ _
  · refine mem_iUnion₂.mpr ⟨((1,1),1), by decide, ?_⟩
    have he : Q[((1,1),1)] = point 1 1 := by
      ext k
      fin_cases k <;> change (mesh.cells _).vertex _ _ = _ <;>
        norm_num [side_vertex_coord, PoissonRectangle.edgeEnd, quadrilateralVertexIndex, point]
    rw [topRight_endpoints]
    change point 1 1 ∈ segment ℝ P[((1,1),1)] Q[((1,1),1)]
    rw [← he]
    exact right_mem_segment ℝ _ _

private theorem glued_line (g : V → ℝ) (e : E) (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
    mesh.glued g (AffineMap.lineMap P[e] Q[e] t) = (1 - t) * g P[e] + t * g Q[e] := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have hx : AffineMap.lineMap P[e] Q[e] t ∈ (mesh.cells e.1).edge e.2 :=
    lineMap_mem_segment' P[e] Q[e] ht'
  rw [mesh.glued_on_cell g e.1 ((mesh.cells e.1).edge_subset_closure_cell e.2 hx)]
  exact (mesh.cells e.1).interpolate_lineMap g e.2 t

private theorem integral_glued_top (g : V → ℝ) (s : Bool) :
    let e := if s then topRight else topLeft
    (∫ t in (0 : ℝ)..1, (2 * t - 1) *
      mesh.glued g (point ((if s then 1 / 2 else 0) + t / 2) 1)) =
      (g Q[e] - g P[e]) / 6 := by
  intro e
  rw [← affine_pair_integral (g P[e]) (g Q[e])]
  apply intervalIntegral.integral_congr
  intro t ht
  change (2 * t - 1) * mesh.glued g (point ((if s then 1 / 2 else 0) + t / 2) 1) = _
  rw [← top_line s, glued_line g e t ht]

set_option maxHeartbeats 2000000 in
-- The traces are evaluated on the two original physical arclength measures.
/-- The two loads cancel on every fitted homogeneous Q₁ velocity test. -/
theorem load_eq_zero_on_q1_tests (v : StokesVelocity Ω)
    (hv : ∀ k, v k ∈ mesh.q1TestSpace (mesh.triangulation.traceFamily interiorEdges)
      essential) : load v = 0 := by
  obtain ⟨hq, ht⟩ := hv 0
  obtain ⟨g, hg⟩ := hq
  have hrep : fn (v 0) =ᵐ[μ[Ω]] mesh.glued g := by
    rw [← hg]
    exact mesh.fn_q1Interp g
  have hzero := mesh.eqOn_essentialSides_of_trace interiorEdges essential areBoundarySides
    (v 0) hrep (mesh.continuousOn_glued g) continuousOn_const
    (Lp.eq_zero_iff_ae_eq_zero.mp ht)
  have hL := hzero top_endpoints_essential.1
  have hR := hzero top_endpoints_essential.2
  have hpL : g P[topLeft] = 0 := by
    change mesh.glued g ((mesh.cells topLeft.1).vertex (PoissonRectangle.edgeStart topLeft.2)) = 0
      at hL
    rwa [mesh.glued_vertex] at hL
  have hpR : g Q[topRight] = 0 := by
    change mesh.glued g ((mesh.cells topRight.1).vertex (PoissonRectangle.edgeEnd topRight.2)) = 0
      at hR
    rwa [mesh.glued_vertex] at hR
  have hmid : Q[topLeft] = P[topRight] := by rw [topLeft_endpoints, topRight_endpoints]
  have hpairL := side_pair_of_rep (v 0) (mesh.continuousOn_glued g) hrep false
  have hpairR := side_pair_of_rep (v 0) (mesh.continuousOn_glued g) hrep true
  have hIntL := integral_glued_top g false
  have hIntR := integral_glued_top g true
  simp only [Bool.false_eq_true, ite_false, ite_true] at hpairL hpairR hIntL hIntR
  change ⟪traction topLeft 0, poissonRectangleSideTraceL mesh refinement topLeft (v 0)⟫_ℝ =
    _ at hpairL
  change ⟪traction topRight 0, poissonRectangleSideTraceL mesh refinement topRight (v 0)⟫_ℝ =
    _ at hpairR
  rw [load_pairings, hpairL, hpairR, hIntL, hIntR]
  change (1 / 2 : ℝ) * ((g Q[topLeft] - g P[topLeft]) / 6) +
    (1 / 2 : ℝ) * ((g Q[topRight] - g P[topRight]) / 6) = 0
  rw [hpL, hpR, hmid]
  ring

private def profile (x : V) : ℝ := x 1 * x 0 * (1 - x 0) * (2 * x 0 - 1)

private theorem profile_contDiff : ContDiff ℝ 1 profile := by unfold profile; fun_prop

private theorem essential_coordinate_zero {x : V} (hx : x ∈ mesh.essentialSides essential) :
    x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 := by
  obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨k, c, h, hP, hQ⟩ := essential_extreme e he
  change x ∈ segment ℝ P[e] Q[e] at hx
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  have hxk : (AffineMap.lineMap P[e] Q[e] t : V) k = c := by
    rw [line_coord, hP, hQ]
    ring
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hxk
  · exact Or.inr (Or.inl hxk)
  · exact Or.inr (Or.inr hxk)

private theorem profile_zero_on_essential : EqOn profile 0 (mesh.essentialSides essential) := by
  intro x hx
  rcases essential_coordinate_zero hx with h | h | h <;> simp [profile, h]

private theorem integral_profile_top (s : Bool) :
    (∫ t in (0 : ℝ)..1, (2 * t - 1) * profile (point ((if s then 1 / 2 else 0) + t / 2) 1)) =
      1 / 240 := by
  have h (t : ℝ) : (2 * t - 1) * profile (point ((if s then 1 / 2 else 0) + t / 2) 1) =
      0 + (if s then -(1 / 4 : ℝ) else 1 / 2) * t +
      (if s then (1 / 2 : ℝ) else -(7 / 4)) * t ^ 2 +
      (if s then (1 / 4 : ℝ) else 7 / 4) * t ^ 3 - (1 / 2 : ℝ) * t ^ 4 := by
    cases s <;> norm_num [profile, point] <;> ring
  simp_rw [h, sub_eq_add_neg, ← neg_mul]
  rw [integral_quartic]
  cases s <;> norm_num

private def essentialTrace := stokesBoundaryTrace Ω (mesh.triangulation.traceFamily interiorEdges)
  (mesh.essentialSides essential)

/-- The physical continuous velocity test space with homogeneous essential trace. -/
def testSpace : Submodule ℝ (StokesVelocity Ω) := essentialTrace.ker

private theorem single_mem_testSpace (k : Fin 2) (z : H[Ω]) {f : V → ℝ}
    (hf : Continuous f) (hz : fn z =ᵐ[μ[Ω]] f)
    (hzero : EqOn f 0 (mesh.essentialSides essential)) :
    PiLp.single 2 k z ∈ testSpace := by
  have htrace : poissonBoundaryTrace (mesh.triangulation.traceFamily interiorEdges)
      (mesh.essentialSides essential) z = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    refine (poissonBoundaryTrace_ae_eq _ _ z).trans ?_
    have hae := (mesh.triangulation.traceFamily interiorEdges).traceL_ae_eq 2
      ENNReal.ofNat_ne_top z _ hz hf.continuousOn
    refine Filter.EventuallyEq.trans (ae_restrict_of_ae hae) ?_
    exact (ae_restrict_mem (mesh.measurableSet_essentialSides essential)).mono
      fun x hx => hzero hx
  change essentialTrace (PiLp.single 2 k z) = 0
  apply PiLp.ext
  intro j
  change poissonBoundaryTrace (mesh.triangulation.traceFamily interiorEdges)
    (mesh.essentialSides essential) ((PiLp.single 2 k z : StokesVelocity Ω) j) = 0
  by_cases h : j = k
  · subst j
    simpa [PiLp.single_apply] using htrace
  · have hv : (PiLp.single 2 k z : StokesVelocity Ω) j = 0 := by simp [h]
    rw [hv, map_zero]

set_option maxHeartbeats 1600000 in
-- The polynomial witness is represented in the physical Sobolev trace kernel.
/-- A smooth admissible continuous velocity test has physical traction load 1/240. -/
theorem exists_continuous_test_load : ∃ v : testSpace, load v = 1 / 240 := by
  have hmem := profile_contDiff.memSobolev_of_isBounded (μ := volume)
    mesh.triangulation.isBounded 2
  obtain ⟨z, hz⟩ := (hmem.memSobolevMultiIndex
    (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  let v : StokesVelocity Ω := PiLp.single 2 (0 : Fin 2) z
  have hv : v ∈ testSpace :=
    single_mem_testSpace 0 z profile_contDiff.continuous hz profile_zero_on_essential
  refine ⟨⟨v, hv⟩, ?_⟩
  change load v = 1 / 240
  rw [load_pairings]
  have hv₀ : fn (v 0) =ᵐ[μ[Ω]] profile := by simpa [v] using hz
  have hL := side_pair_of_rep (v 0) profile_contDiff.continuous.continuousOn hv₀ false
  have hR := side_pair_of_rep (v 0) profile_contDiff.continuous.continuousOn hv₀ true
  have hiL := integral_profile_top false
  have hiR := integral_profile_top true
  simp only [Bool.false_eq_true, ite_false, ite_true] at hL hR hiL hiR
  change ⟪traction topLeft 0, poissonRectangleSideTraceL mesh refinement topLeft (v 0)⟫_ℝ =
    _ at hL
  change ⟪traction topRight 0, poissonRectangleSideTraceL mesh refinement topRight (v 0)⟫_ℝ =
    _ at hR
  rw [hL, hR, hiL, hiR]
  norm_num

/-- The zero pair satisfies every stabilized discrete row, in particular
the pressure-jump stabilization of (3.131) with parameter 1/4. -/
theorem zero_solves_stabilized
    (c : StokesPressure Ω →L[ℝ] StokesPressure Ω →L[ℝ] ℝ)
    (v : StokesVelocity Ω)
    (hv : ∀ k, v k ∈ mesh.q1TestSpace (mesh.triangulation.traceFamily interiorEdges) essential)
    (q : StokesPressure Ω) :
    stabilizedStokesMixedForm Ω c (0, 0) (v, q) = stokesMixedLoad Ω load (v, q) := by
  change stabilizedStokesMixedForm Ω c 0 (v, q) = load v
  rw [map_zero, zero_apply, load_eq_zero_on_q1_tests v hv]

private def incidenceIndex (e : E) : Fin (Fintype.card E) := Fintype.equivFin E e

private def internalSides : Finset E := by
  classical
  exact Finset.univ.filter fun e => ∃ he : ¬ poissonRectangleIsBoundarySide mesh refinement e,
    incidenceIndex e < incidenceIndex (poissonRectanglePartner mesh refinement e he)

private theorem mem_internalSides (e : E) :
    e ∈ internalSides ↔ ∃ he : ¬ poissonRectangleIsBoundarySide mesh refinement e,
      incidenceIndex e < incidenceIndex (poissonRectanglePartner mesh refinement e he) := by
  classical
  simp [internalSides]

private theorem internal_isInterior (e : E) (he : e ∈ internalSides) :
    ¬ poissonRectangleIsBoundarySide mesh refinement e :=
  ((mem_internalSides e).mp he).choose

/-- All four cells belong to one macroelement, with one orientation of
each shared physical side in its pressure-jump list. -/
def macroelement : StokesRectangleMacroelementPartition (J := Unit) mesh refinement where
  owner := fun _ => ()
  internal := fun _ => internalSides
  isInterior := fun _ => internal_isInterior
  owner_left := fun j _ _ => Subsingleton.elim _ j
  owner_right := fun j _ _ => Subsingleton.elim _ j
  other_orientation_excluded := by
    intro j e he hp
    let hb := internal_isInterior e he
    let g := poissonRectanglePartner mesh refinement e hb
    have hlt : incidenceIndex e < incidenceIndex g :=
      ((mem_internalSides e).mp he).choose_spec
    obtain ⟨hg, hgt⟩ := (mem_internalSides g).mp hp
    have hback : poissonRectanglePartner mesh refinement g hg = e :=
      poissonRectanglePartner_partner mesh refinement e hb
    rw [hback] at hgt
    exact (lt_asymm hlt hgt)
  covers_internal := by
    intro e he _
    let g := poissonRectanglePartner mesh refinement e he
    have hne : incidenceIndex e ≠ incidenceIndex g := by
      intro h
      have heq : e = g := (Fintype.equivFin E).injective h
      exact (poissonRectanglePartner_endpoints mesh refinement e he).2 (congrArg Prod.fst heq.symm)
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact Or.inl ((mem_internalSides e).mpr ⟨he, hl⟩)
    · have hg : ¬ poissonRectangleIsBoundarySide mesh refinement g :=
        poissonRectanglePartner_not_boundary mesh refinement e he
      have hback : poissonRectanglePartner mesh refinement g hg = e :=
        poissonRectanglePartner_partner mesh refinement e he
      exact Or.inr ((mem_internalSides g).mpr ⟨hg, hback.symm ▸ hl⟩)

/-- The zero pair solves the actual four-cell pressure-jump stabilized problem. -/
theorem zero_solves_pressure_jump (v : StokesVelocity Ω)
    (hv : ∀ k, v k ∈ mesh.q1TestSpace (mesh.triangulation.traceFamily interiorEdges) essential)
    (q : StokesPressure Ω) :
    stabilizedStokesMixedForm Ω (stokesRectangleMacroelementPressureForm macroelement (1 / 4))
      (0, 0) (v, q) = stokesMixedLoad Ω load (v, q) :=
  zero_solves_stabilized _ v hv q

private theorem top_moment_zero (b : Bool) :
    let e := if b then topRight else topLeft
    (∫ x, traction e 0 x * poissonRectangleBubble (mesh.cells e.1) (some e.2) x ∂λ[e]) = 0 := by
  intro e
  let B := poissonRectangleBubble (mesh.cells e.1) (some e.2)
  have h : (∫ x, traction e 0 x * B x ∂λ[e]) = ∫ x, (tractionFn e 0 * B) x ∂λ[e] :=
    integral_congr_ae ((traction_ae e 0).mul EventuallyEq.rfl)
  change (∫ x, traction e 0 x * B x ∂λ[e]) = 0
  rw [h]
  change (∫ x, (tractionFn e 0 * B) x ∂edgeMeasure P[e] Q[e]) = 0
  rw [integral_edgeMeasure ((continuous_tractionFn e 0).mul
    (continuous_stokesEstimatorBubble _ _)).continuousOn]
  have hB (t : ℝ) : B (AffineMap.lineMap P[e] Q[e] t) = 4 * t * (1 - t) := by
    exact (poissonRectangleBubble_on_side (mesh.cells e.1) (some e.2) e.2 t).trans
      (ite_eq_left rfl)
  have hFn (t : ℝ) : tractionFn e 0 (AffineMap.lineMap P[e] Q[e] t) = 2 * t - 1 :=
    traction_top_line b t
  calc
    _ = ‖Q[e] - P[e]‖ * (∫ t in (0 : ℝ)..1, (2 * t - 1) * (4 * t * (1 - t))) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      change tractionFn e 0 (AffineMap.lineMap P[e] Q[e] t) *
        B (AffineMap.lineMap P[e] Q[e] t) = _
      rw [hFn, hB]
    _ = 0 := by
      have hp (t : ℝ) : (2 * t - 1) * (4 * t * (1 - t)) =
          0 + (-4) * t + 12 * t ^ 2 + (-8) * t ^ 3 + 0 * t ^ 4 := by ring
      simp_rw [hp]
      rw [integral_quartic]
      norm_num

set_option backward.isDefEq.respectTransparency false in
private theorem traction_moment_zero (e : E) (k : Fin 2) :
    rectangleMidpointResidualMoment (mesh.cells e.1) e.2 (traction e k) = 0 := by
  change (∫ x, traction e k x * poissonRectangleBubble (mesh.cells e.1) (some e.2) x ∂λ[e]) = 0
  have hz (h : traction e k = 0) :
      (∫ x, traction e k x * poissonRectangleBubble (mesh.cells e.1) (some e.2) x ∂λ[e]) = 0 := by
    rw [h]
    refine (integral_congr_ae ((Lp.coeFn_zero ℝ 2 λ[e]).mono fun x hx => ?_)).trans
      (integral_zero _ _)
    rw [hx, Pi.zero_apply, zero_mul]
  by_cases hk : k = 0
  · subst k
    by_cases hl : e = topLeft
    · subst e
      exact top_moment_zero false
    by_cases hr : e = topRight
    · subst e
      exact top_moment_zero true
    exact hz (traction_eq_zero_of_non_top e 0 hl hr)
  · have h₁ : k = 1 := by fin_cases k <;> simp_all
    exact hz (h₁.symm ▸ traction_second_eq_zero e)

/-- Actual cell boundary data given by the physical Lipschitz trace. -/
def cellBoundary (i : I) : BoundaryData (mesh.cells i).cell :=
  (mesh.cells i).isLipschitzDomain_cell.boundaryData
    (mesh.triangulation.isBounded.subset (mesh.cell_le i))

/-- Each local boundary trace is computed on its entire physical rectangle. -/
def cellTrace (i : I) : (cellBoundary i).TraceFamily :=
  navierStokesRectangleTraceFamily mesh i

private theorem cellTraceMeasure (e : E) :
    (cellBoundary e.1).σ.restrict ((mesh.cells e.1).edge e.2) = λ[e] :=
  navierStokesRectangleTraceMeasure_restrict_side mesh refinement e.1 e.2

/-- The signed fitted stress for the identically zero discrete fields. -/
def stress : Fin 2 → ∀ e, Lp ℝ 2 λ[e] :=
  stokesRectangleMixedStress refinement cellBoundary cellTrace essential 0 0
    cellTraceMeasure traction

private theorem discreteStress_zero (i : I) (k : Fin 2) :
    stokesOutwardTraction (cellTrace i) 1 0 0 k = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have hN := (cellTrace i).normalTrace_add 0 0
  have hP : ((cellTrace i).traceL 2 ENNReal.ofNat_ne_top 0 : V → ℝ) =ᵐ[(cellBoundary i).σ]
      (0 : V → ℝ) := by
    rw [map_zero]
    exact Lp.coeFn_zero ℝ 2 _
  filter_upwards [stokesOutwardTraction_ae_eq (cellTrace i) 1 0 0 k, hN, hP] with x hx hN' hP'
  have hz : (cellTrace i).normalTrace 0 x = 0 := by
    simp only [zero_add, Pi.add_apply] at hN'
    linarith only [hN']
  simpa only [Pi.zero_apply, hP', one_mul, zero_mul, sub_zero, hz] using hx

private theorem stress_eq_neg_traction (e : E) (k : Fin 2) : stress k e = -traction e k := by
  classical
  let F (e : E) (k : Fin 2) : V → ℝ := traction e k
  have hs : (stress k e : V → ℝ) =ᵐ[λ[e]]
      stokesRectangleSubtractedStressResidual refinement cellBoundary cellTrace 0 0
        essential F e k := by
    unfold stress stokesRectangleMixedStress
    exact MemLp.coeFn_toLp _
  have hz (g : E) : (stokesOutwardTraction (cellTrace g.1) 1 0 0 k : V → ℝ) =ᵐ[λ[g]]
      (0 : V → ℝ) := by
    rw [discreteStress_zero]
    have hle : λ[g] ≤ (cellBoundary g.1).σ := by
      rw [← cellTraceMeasure g]
      exact Measure.restrict_le_self
    exact (Lp.coeFn_zero ℝ 2 _).filter_mono (ae_mono hle)
  have htop (hb : ¬ poissonRectangleIsBoundarySide mesh refinement e) : traction e k = 0 :=
    traction_eq_zero_of_non_top e k (fun h => hb (h ▸ left_boundary))
      (fun h => hb (h ▸ right_boundary))
  apply Lp.ext
  by_cases hb : poissonRectangleIsBoundarySide mesh refinement e
  · by_cases he : e ∈ essential
    · have hn := traction_eq_zero_of_non_top e k (fun h => left_not_essential (h ▸ he))
        (fun h => right_not_essential (h ▸ he))
      rw [hn, neg_zero]
      have hzero : stress k e = 0 :=
        stokesRectangleMixedStress_eq_zero_of_essential refinement cellBoundary cellTrace essential
          0 0 cellTraceMeasure traction essential_boundary k e he
      rw [hzero]
    filter_upwards [hs, hz e, Lp.coeFn_neg (traction e k)] with x hx hτ hn
    rw [hx, hn, Pi.neg_apply]
    simp only [stokesRectangleSubtractedStressResidual, ite_eq_left hb,
      neg_stokesRectangleStressResidual_natural refinement cellBoundary cellTrace 0 0
        essential F e hb he k, Pi.sub_apply]
    change (stokesOutwardTraction (cellTrace e.1) 1 0 0 k : V → ℝ) x - traction e k x = _
    rw [hτ, Pi.zero_apply, zero_sub]
  · let g := poissonRectanglePartner mesh refinement e hb
    have hμ : λ[g] = λ[e] := by
      change edgeMeasure P[g] Q[g] = edgeMeasure P[e] Q[e]
      rw [(poissonRectanglePartner_endpoints mesh refinement e hb).1]
    have hg := hz g
    rw [hμ] at hg
    rw [htop hb, neg_zero]
    filter_upwards [hs, hz e, hg, Lp.coeFn_zero ℝ 2 λ[e]] with x hx h₁ h₂ h₀
    rw [h₀, hx]
    simp only [stokesRectangleSubtractedStressResidual, ite_eq_right hb,
      stokesRectangleStressResidual, dite_eq_right hb, stokesInteriorStressResidual]
    change ((stokesOutwardTraction (cellTrace e.1) 1 0 0 k : V → ℝ) x +
      (stokesOutwardTraction (cellTrace g.1) 1 0 0 k : V → ℝ) x) / 2 = 0
    rw [h₁, h₂]
    norm_num

set_option backward.isDefEq.respectTransparency false in
private theorem stress_moment_zero (e : E) (k : Fin 2) :
    rectangleMidpointResidualMoment (mesh.cells e.1) e.2 (stress k e) = 0 := by
  rw [stress_eq_neg_traction]
  unfold rectangleMidpointResidualMoment
  rw [← neg_zero, ← traction_moment_zero e k]
  unfold rectangleMidpointResidualMoment
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_neg (traction e k)] with x hx
  rw [hx, Pi.neg_apply, neg_mul]

set_option backward.isDefEq.respectTransparency false in
private theorem correction_energy_zero (i : I) (k : Fin 2) :
    gradNorm (stokesRectangleMomentumCorrection mesh refinement essential 0 (stress k) i :
      H[(mesh.cells i).cell]) = 0 := by
  let T := mesh.cells i
  let A := poissonRectangleActiveBubbleSides essential i
  let z := stokesRectangleMomentumCorrection mesh refinement essential 0 (stress k) i
  let f := poissonRectangleBubbleRep T A z
  have hf : Continuous f := by
    unfold f poissonRectangleBubbleRep poissonRectangleBubbleCombination
    exact continuous_finsetSum _ fun a _ =>
      continuous_const.mul (continuous_stokesEstimatorBubble _ _)
  have hs (a : Fin 4) :
      ⟪stress k (i,a), poissonRectangleCellSideTraceL mesh refinement (i,a) z⟫_ℝ = 0 := by
    rw [L2.inner_eq_integral_mul]
    have htr := poissonRectangleCellSideTraceL_ae_eq_of_representative mesh refinement (i,a)
      (z : H[T.cell]) hf (fn_poissonRectangleBubbleRep T A z)
    have hpair :
        (∫ x, stress k (i,a) x * poissonRectangleCellSideTraceL mesh refinement (i,a) z x
          ∂λ[(i,a)]) = ∫ x, stress k (i,a) x * f x ∂λ[(i,a)] :=
      integral_congr_ae (EventuallyEq.rfl.mul htr)
    rw [hpair]
    have hOn := ae_mem_segment P[(i,a)] Q[(i,a)]
    change ∀ᵐ x ∂λ[(i,a)], x ∈ T.edge a at hOn
    by_cases ha : a ∈ A
    · let d := (poissonRectangleBubbleCoordinates T A).symm z (some ⟨a,ha⟩)
      calc
        _ = ∫ x, d * (stress k (i,a) x * poissonRectangleBubble T (some a) x) ∂λ[(i,a)] := by
          apply integral_congr_ae
          filter_upwards [hOn] with x hx
          rw [show f x = d * poissonRectangleBubble T (some a) x from
            poissonRectangleBubbleRep_on_active_side T A z ha hx]
          ring
        _ = d * rectangleMidpointResidualMoment T a (stress k (i,a)) := integral_const_mul _ _
        _ = 0 := by
          have hm : rectangleMidpointResidualMoment T a (stress k (i,a)) = 0 :=
            stress_moment_zero (i,a) k
          rw [hm, mul_zero]
    · calc
        _ = ∫ _ : V, 0 ∂λ[(i,a)] := by
          apply integral_congr_ae
          filter_upwards [hOn] with x hx
          rw [show f x = 0 from poissonRectangleBubbleRep_zero_on_excluded_side T A z ha hx,
            mul_zero]
        _ = 0 := integral_zero _ _
  have h := stokesRectangleMomentumCorrection_spec mesh refinement essential 0 (stress k) i z
  change Elliptic.dirichletForm T.cell (z : H[T.cell]) z = _ at h
  rw [Elliptic.dirichletForm_self_eq_gradNorm_sq] at h
  have h' : gradNorm (z : H[T.cell]) ^ 2 = 0 := by
    simpa only [Pi.zero_apply, Elliptic.load_apply_inner, inner_zero_left, hs,
      Finset.sum_const_zero, sub_zero] using h
  exact sq_eq_zero_iff.mp h'

/-- Each physical cell indicator is zero for the computed zero pair. -/
theorem solvedLocalEstimator_eq_zero (i : I) :
    stokesRectangleSolvedLocalEstimator mesh refinement essential stress 0 i = 0 := by
  have hP : stokesRectangleRestrictPressure mesh i 0 = 0 :=
    map_zero (Lp.monoMeasureL (Measure.restrict_mono (mesh.cell_le i) le_rfl))
  unfold stokesRectangleSolvedLocalEstimator
  simp only [correction_energy_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero, map_zero, hP, norm_zero, add_zero, Real.sqrt_zero]

/-- The genuine solved indicator from (3.146), summed over the four cells,
vanishes for the zero discrete solution and the prescribed top traction. -/
theorem solvedEstimatorSq_eq_zero :
    stokesRectangleForcedEstimatorSq mesh refinement essential 0 stress 0 = 0 := by
  rw [stokesRectangleForcedEstimatorSq_eq_sum_solvedLocalEstimator_sq]
  simp [solvedLocalEstimator_eq_zero]

/-- Any exact weak solution of the physical momentum equation has nonzero
error against the zero discrete pair. Consequently (3.147) with the
unaugmented solved indicator fails for every proposed finite constant. -/
theorem no_unaugmented_reliability (u : StokesVelocity Ω) (p : StokesPressure Ω)
    (hweak : ∀ v : testSpace, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = load v)
    (C γ : ℝ) :
    ¬ stokesVelocityGradientNorm u + ‖p‖ ≤ (C / γ) *
      Real.sqrt (stokesRectangleForcedEstimatorSq mesh refinement essential 0 stress 0) := by
  rw [solvedEstimatorSq_eq_zero, Real.sqrt_zero, mul_zero]
  intro herr
  have hu : stokesVelocityGradientNorm u = 0 :=
    le_antisymm (herr.trans' (le_add_of_nonneg_right (norm_nonneg _))) (Real.sqrt_nonneg _)
  have hp : p = 0 := by
    apply norm_eq_zero.mp
    simpa only [hu, zero_add] using le_antisymm herr
      (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hsum : (∑ k : Fin 2, gradNorm (u k) ^ 2) = 0 := by
    unfold stokesVelocityGradientNorm at hu
    exact (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hu
  have hgrad (k : Fin 2) : gradNorm (u k) = 0 := by
    have hle : gradNorm (u k) ^ 2 ≤ ∑ j : Fin 2, gradNorm (u j) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin 2 => gradNorm (u j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    rw [hsum] at hle
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  obtain ⟨v, hv⟩ := exists_continuous_test_load
  have hz : stokesVelocityForm Ω u v = 0 := by
    rw [stokesVelocityForm_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have habs := Elliptic.abs_dirichletForm_le Ω (u k) ((v : StokesVelocity Ω) k)
    rw [hgrad, zero_mul] at habs
    exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
  have hc := hweak v
  rw [hz, hp, map_zero, zero_apply, sub_zero, hv] at hc
  norm_num at hc

section Continuum

local notation "ΓD" => mesh.essentialSides essential
local notation "X" => testSpace
local notation "P" => StokesPressure Ω

private theorem essential_measure_ne_zero : mesh.triangulation.boundaryData.σ ΓD ≠ 0 := by
  let e : E := ((0, 0), 0)
  have he : e ∈ essential := by decide
  have hle : λ[e] ≤ mesh.triangulation.boundaryMeasure := by
    rw [← poissonRectangleSideMeasure_eq_triangleEdge mesh refinement e]
    exact mesh.triangulation.edgeMeasure_le_boundaryMeasure (essential_boundary e he)
  have hs : (λ[e]).restrict ΓD = λ[e] :=
    Measure.restrict_eq_self_of_ae_mem ((ae_mem_segment P[e] Q[e]).mono fun x hx =>
      mem_iUnion₂.mpr ⟨e, he, hx⟩)
  have hq : P[e] ≠ Q[e] := by
    intro h
    exact (poissonRectangle_side_tangent_coord_lt (mesh.cells e.1) e.2).ne
      (congrArg (fun x : V => x (poissonRectangleSideTangent e.2)) h)
  have hpos : 0 < λ[e] univ := by
    change 0 < edgeMeasure P[e] Q[e] univ
    rw [edgeMeasure_apply _ _ MeasurableSet.univ]
    simp only [preimage_univ, univ_inter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    exact ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hq.symm))
  apply ne_of_gt
  calc
    0 < λ[e] univ := hpos
    _ = (λ[e]).restrict ΓD univ := congrArg (fun m : Measure V => m univ) hs.symm
    _ = λ[e] ΓD := Measure.restrict_apply_univ ΓD
    _ ≤ mesh.triangulation.boundaryData.σ ΓD := hle ΓD

private theorem center_mem_domain : enclosure.center ∈ (Ω : Set V) := by
  rw [mem_domain_iff]
  intro k
  fin_cases k <;>
    norm_num [enclosure, PoissonRectangle.coordLower, PoissonRectangle.coordUpper, point]

private theorem domain_connected : IsConnected (Ω : Set V) := by
  refine ⟨⟨enclosure.center, center_mem_domain⟩, ?_⟩
  rw [domain_eq]
  exact enclosure.convex_cell.isPreconnected

private theorem viscosity_coercive :
    ∃ α > 0, ∀ v : X, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v := by
  obtain ⟨C, hC, hP⟩ := proposition_1_6_triangulation mesh.triangulation interiorEdges
    domain_connected.isPreconnected essential_measure_ne_zero
  refine ⟨(C ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hC), fun v => ?_⟩
  have hz : essentialTrace (v : StokesVelocity Ω) = 0 := v.property
  have hnorm (a : Fin 2) : ‖(v : StokesVelocity Ω) a‖ ≤
      C * gradNorm ((v : StokesVelocity Ω) a) := by
    apply (hP _ ?_).2
    have ht := congrArg (fun w : StokesBoundaryValues
      (mesh.triangulation.boundaryData.σ.restrict ΓD) => w a) hz
    apply LinearMap.mem_ker.mpr
    change poissonBoundaryTrace (mesh.triangulation.traceFamily interiorEdges) ΓD
      ((v : StokesVelocity Ω) a) = 0
    simpa only [essentialTrace, stokesBoundaryTrace_apply, PiLp.zero_apply] using ht
  have hsum : ‖v‖ ^ 2 ≤ C ^ 2 * stokesVelocityForm Ω v v := by
    rw [← Submodule.norm_coe, PiLp.norm_sq_eq_of_L2, stokesVelocityForm_apply, Finset.mul_sum]
    simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hnorm a) 2
  rwa [inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hC), mul_comm]

private def fluxProfile (x : V) : ℝ := x 1 * (x 0 * (1 - x 0))

private theorem fluxProfile_contDiff : ContDiff ℝ 1 fluxProfile := by
  unfold fluxProfile
  fun_prop

private theorem fluxProfile_zero : EqOn fluxProfile 0 ΓD := by
  intro x hx
  rcases essential_coordinate_zero hx with h | h | h <;> simp [fluxProfile, h]

private theorem fluxProfile_deriv (x : V) :
    fderiv ℝ fluxProfile x (EuclideanSpace.single 1 1) = x 0 * (1 - x 0) := by
  let Y : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  let Z : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hdiff := ((Y.hasFDerivAt (x := x)).mul
    (Z.hasFDerivAt.mul (Z.hasFDerivAt.const_sub 1))).fderiv
  rw [show fluxProfile = ⇑Y * (⇑Z * fun y => 1 - Z y) from rfl, hdiff]
  simp [Y, Z, EuclideanSpace.single, smul_eq_mul]

private theorem exists_positive_flux :
    ∃ w : X, 0 < ∫ x in (Ω : Set V), stokesDivergence Ω w x := by
  have hm := fluxProfile_contDiff.memSobolev_of_isBounded (μ := volume)
    mesh.triangulation.isBounded 2
  obtain ⟨z, hz⟩ := (hm.memSobolevMultiIndex
    (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  let w : X :=
    ⟨PiLp.single 2 1 z,
      single_mem_testSpace 1 z fluxProfile_contDiff.continuous hz fluxProfile_zero⟩
  refine ⟨w, ?_⟩
  change 0 < ∫ x in (Ω : Set V), stokesDivergence Ω (PiLp.single 2 1 z) x
  rw [stokesDivergence_single]
  let g (x : V) := x 0 * (1 - x 0)
  have hderiv : (weakDeriv z (MultiIndexLE.single 1) : V → ℝ) =ᵐ[μ[Ω]] g :=
    (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω
      fluxProfile_contDiff.contDiffOn hz 1).trans (Eventually.of_forall fluxProfile_deriv)
  let : IsFiniteMeasure μ[Ω] := mesh.triangulation.boundaryData.isFiniteMeasure_volume_restrict
  have hgi : Integrable g μ[Ω] :=
    ((Lp.memLp (weakDeriv z (MultiIndexLE.single 1))).integrable (by norm_num)).congr hderiv
  have hg (x : V) (hx : x ∈ (Ω : Set V)) : 0 < g x := by
    have h := (mem_domain_iff x).mp hx 0
    have h' : 0 < x 0 ∧ x 0 < 1 := by
      norm_num [enclosure, PoissonRectangle.coordLower, PoissonRectangle.coordUpper, point] at h
      constructor
      · exact h.1
      · linarith [h.2]
    exact mul_pos h'.1 (sub_pos.mpr h'.2)
  have hOpen : IsOpen (Ω : Set V) := (poissonUniformSquareDomain 1 (1 / 2 : ℝ)).isOpen
  rw [integral_congr_ae hderiv]
  apply (integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem hOpen.measurableSet).mono fun x hx => (hg x hx).le) hgi).2
  have hvol : 0 < μ[Ω] (Ω : Set V) := by
    rw [Measure.restrict_apply_self]
    exact hOpen.measure_pos volume ⟨enclosure.center, center_mem_domain⟩
  exact hvol.trans_le (measure_mono fun x hx => (hg x hx).ne')

set_option maxHeartbeats 2800000 in
-- The weak operator acts on the closed physical trace kernel and the full pressure space.
/-- The four-cell traction problem has a weak Stokes solution with homogeneous
essential trace and full physical pressure. -/
theorem exists_continuum_solution :
    ∃ (u : X) (p : P), stokesDivergence Ω u = 0 ∧
      ∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = load v := by
  let _ : CompleteSpace X := essentialTrace.isClosed_ker.completeSpace_coe
  obtain ⟨α, hα, hA⟩ := viscosity_coercive
  obtain ⟨w, hw⟩ := exists_positive_flux
  have hΩ : IsLipschitzDomain (d := 1) (Ω : Set V) := by
    rw [domain_eq]
    exact enclosure.isLipschitzDomain_cell
  obtain ⟨R, hR⟩ := exists_mixed_stokesDivergenceRightInverse_lipschitzDomain
    (mesh.triangulation.traceFamily interiorEdges) ΓD hΩ domain_connected w hw.ne'
  let D : X →L[ℝ] P := (stokesDivergence Ω).comp testSpace.subtypeL
  let A : X →L[ℝ] X →L[ℝ] ℝ :=
    (stokesVelocityForm Ω).bilinearComp testSpace.subtypeL testSpace.subtypeL
  let B : P →L[ℝ] X →L[ℝ] ℝ :=
    (stokesPressureForm Ω).bilinearComp (ContinuousLinearMap.id ℝ P) testSpace.subtypeL
  let π₁ := ContinuousLinearMap.fst ℝ X P
  let π₂ := ContinuousLinearMap.snd ℝ X P
  let J := (A.comp π₁ - B.comp π₂).prod ((innerSL ℝ).comp (D.comp π₁))
  have h₁ (s : X × P) (v : X) : (J s).1 v = A s.1 v - ⟪s.2, D v⟫_ℝ := rfl
  have h₂ (s : X × P) (q : P) : (J s).2 q = ⟪D s.1, q⟫_ℝ := rfl
  obtain ⟨S, hS, _⟩ := ContinuousLinearMap.exists_equiv_of_mixed_kernel_coercive A D R J
    hα (le_refl ‖A‖) (le_refl ‖R‖) (fun v => hA v.1) hR h₁ h₂
  let y : (X →L[ℝ] ℝ) × (P →L[ℝ] ℝ) := (load.comp testSpace.subtypeL, 0)
  let z := S.symm y
  have hz : J z = y := by
    rw [← hS]
    exact S.apply_symm_apply y
  refine ⟨z.1, z.2, ?_, fun v => ?_⟩
  · have he := (h₂ z (D z.1)).symm
    rw [hz] at he
    change ⟪D z.1, D z.1⟫_ℝ = 0 at he
    exact inner_self_eq_zero.mp he
  · have he := h₁ z v
    rw [hz] at he
    exact he.symm

/-- The unaugmented reliability estimate fails on four fitted squares
for a realized exact Stokes solution and the zero discrete pair. -/
theorem exists_counterexample :
    ∃ (u : X) (p : P), stokesDivergence Ω u = 0 ∧
      (∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = load v) ∧
      (∀ (v : StokesVelocity Ω),
        (∀ k, v k ∈ mesh.q1TestSpace
          (mesh.triangulation.traceFamily interiorEdges) essential) →
        ∀ q : P,
          stabilizedStokesMixedForm Ω
            (stokesRectangleMacroelementPressureForm macroelement (1 / 4)) (0, 0) (v, q) =
              stokesMixedLoad Ω load (v, q)) ∧
      stokesRectangleForcedEstimatorSq mesh refinement essential 0 stress 0 = 0 ∧
      ∀ C γ : ℝ, ¬ stokesVelocityGradientNorm (u : StokesVelocity Ω) + ‖p‖ ≤ (C / γ) *
        Real.sqrt (stokesRectangleForcedEstimatorSq mesh refinement essential 0 stress 0) := by
  obtain ⟨u, p, hd, hw⟩ := exists_continuum_solution
  exact ⟨u, p, hd, hw, zero_solves_pressure_jump, solvedEstimatorSq_eq_zero,
    no_unaugmented_reliability u p hw⟩

end Continuum

end
end ElmanSilvesterWathen.Chapter03.StokesFourCellTraction
