/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.CrossProduct
import Numlib.Analysis.Sobolev.Boundary.HausdorffGraphMeasure
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickPhysicalFaceMeasure

/-! # Euclidean facet measures and outward normals of an affine brick -/

namespace ElmanSilvesterWathen.Chapter03.StokesAffineBrick

open Chapter01 EuclideanSpace Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

noncomputable section

local notation "V" => FlowSpace 3
local notation "W" => EuclideanSpace ℝ (Fin 2)
local notation "P" => Fin 2 → ℝ
local notation "Side" => Fin 3 × Bool
local notation "endpt" => poissonBrickEndpoint

variable (A : V ≃L[ℝ] V) (c : V)

/-- Tangential parameter square of a reference facet, including its edges. -/
def faceParameterBox : Set P := Icc (fun _ => -1) (fun _ => 1)

private def openParameterBox : Set P := univ.pi fun _ => Ioo (-1 : ℝ) 1

/-- The reference parameter map inserts the prescribed lower or upper normal coordinate. -/
def referenceFacePoint (s : Side) (y : P) : V :=
  WithLp.toLp 2 (s.1.insertNth (endpt s.2) y)

/-- The true physical affine parametrization of one oblique brick facet. -/
def facePoint (s : Side) (y : P) : V := A (referenceFacePoint s y) + c

private theorem continuous_referenceFacePoint (s : Side) : Continuous (referenceFacePoint s) := by
  have h : Continuous (fun y : P =>
      s.1.insertNth (α := fun _ : Fin 3 => ℝ) (endpt s.2) y) :=
    continuous_const.finInsertNth s.1 continuous_id
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp h

/-- The affine facet parametrization is continuous in its two tangential coordinates. -/
theorem continuous_facePoint (s : Side) : Continuous (facePoint A c s) :=
  (A.continuous.comp (continuous_referenceFacePoint s)).add continuous_const

/-- The linear tangent map has the two remaining physical chart columns. -/
def faceTangent (a : Fin 3) : W →L[ℝ] V :=
  (EuclideanSpace.proj 0).smulRight (A (single (a.succAbove 0) 1)) +
    (EuclideanSpace.proj 1).smulRight (A (single (a.succAbove 1) 1))

private theorem facePoint_eq_tangent_add (s : Side) (y : P) :
    facePoint A c s y = (c + A (single s.1 (endpt s.2))) +
      faceTangent A s.1 (WithLp.toLp 2 y) := by
  have he (a : Fin 3) (t : ℝ) :
      (WithLp.toLp 2 (a.insertNth (α := fun _ : Fin 3 => ℝ) t y) : V) =
        single a t + y 0 • single (a.succAbove 0) (1 : ℝ) +
          y 1 • single (a.succAbove 1) (1 : ℝ) := by
    ext k
    refine a.succAboveCases ?_ (fun j => ?_) k
    · simp [Fin.insertNth_apply_same,
        Ne.symm (Fin.succAbove_ne a (0 : Fin 2)), Ne.symm (Fin.succAbove_ne a (1 : Fin 2))]
    · fin_cases j <;> simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
  simp only [facePoint, referenceFacePoint, he, map_add, map_smul]
  change A (single s.1 (endpt s.2)) + y 0 • A (single (s.1.succAbove 0) 1) +
    y 1 • A (single (s.1.succAbove 1) 1) + c =
      c + A (single s.1 (endpt s.2)) +
        (y 0 • A (single (s.1.succAbove 0) 1) + y 1 • A (single (s.1.succAbove 1) 1))
  abel

/-- The relative interior of the actual facet in inverse affine coordinates. -/
def relativeOpenFace (s : Side) : Set V :=
  {x | poissonBrickCoords A c x s.1 = endpt s.2 ∧
    ∀ k ≠ s.1, poissonBrickCoords A c x k ∈ Ioo (-1 : ℝ) 1}

/-- The open physical brick is characterized by strict inverse coordinate bounds. -/
theorem mem_cell_iff_coordinates (x : V) :
    x ∈ (poissonAffineBrick A c : Set V) ↔
      ∀ k, poissonBrickCoords A c x k ∈ Ioo (-1 : ℝ) 1 := by
  change A.symm x + -A.symm c ∈ (poissonReferenceBrick : Set V) ↔ _
  rw [← sub_eq_add_neg, ← map_sub]
  exact mem_axisBox

private theorem facePoint_image_open (s : Side) :
    facePoint A c s '' openParameterBox = relativeOpenFace A c s := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change poissonBrickCoords A c (A (referenceFacePoint s y) + c) s.1 = _ ∧ _
    simp only [facePoint, poissonBrickCoords_apply_map, referenceFacePoint]
    refine ⟨Fin.insertNth_apply_same _ _ _, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    rw [Fin.insertNth_apply_succAbove]
    exact hy j (mem_univ j)
  · intro hx
    let w := A.symm (x - c)
    let y : P := fun j => w (s.1.succAbove j)
    refine ⟨y, ?_, ?_⟩
    · exact fun j _ => hx.2 _ (Fin.succAbove_ne _ _)
    have h : referenceFacePoint s y = w := by
      ext k
      refine s.1.succAboveCases ?_ (fun j => ?_) k
      · change (s.1.insertNth (α := fun _ : Fin 3 => ℝ) (endpt s.2) y) s.1 = w s.1
        rw [Fin.insertNth_apply_same]
        exact hx.1.symm
      · change (s.1.insertNth (α := fun _ : Fin 3 => ℝ) (endpt s.2) y) (s.1.succAbove j) = _
        rw [Fin.insertNth_apply_succAbove]
    simp [facePoint, h, w]

/-- The relative interior of an oblique facet is contained in the physical cell frontier. -/
theorem relativeOpenFace_subset_frontier (s : Side) :
    relativeOpenFace A c s ⊆ frontier (poissonAffineBrick A c : Set V) := by
  intro x hx
  rw [(poissonAffineBrick A c).isOpen.frontier_eq]
  refine ⟨(mem_poissonAffineBrick_closure A c x).2 (fun k => ?_), fun hi => ?_⟩
  · by_cases hk : k = s.1
    · subst k
      rw [hx.1]
      rcases s with ⟨a, b⟩
      cases b <;> norm_num [poissonBrickEndpoint]
    · exact Ioo_subset_Icc_self (hx.2 k hk)
  · have h := (mem_cell_iff_coordinates A c x).1 hi s.1
    rw [hx.1] at h
    rcases s with ⟨a, b⟩
    cases b <;> norm_num [poissonBrickEndpoint] at h

/-- Distinct facet slots have disjoint relative interiors. -/
theorem relativeOpenFace_disjoint {r s : Side} (hrs : r ≠ s) :
    Disjoint (relativeOpenFace A c r) (relativeOpenFace A c s) := by
  apply Set.disjoint_left.2
  intro x hr hs
  have ha : r.1 = s.1 := by
    by_contra h
    have hi := hs.2 r.1 h
    rw [hr.1] at hi
    rcases r with ⟨a, b⟩
    cases b <;> norm_num [poissonBrickEndpoint] at hi
  rcases r with ⟨a, b⟩
  rcases s with ⟨a', b'⟩
  change a = a' at ha
  subst a'
  have hb := hr.1.symm.trans hs.1
  apply hrs
  cases b <;> cases b' <;> first | rfl | norm_num [poissonBrickEndpoint] at hb

private theorem faceParameterBox_ae_eq_open :
    faceParameterBox =ᵐ[(volume : Measure P)] openParameterBox := by
  simpa only [faceParameterBox, openParameterBox, volume_pi] using
    (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin 2 => (volume : Measure ℝ))
      (f := fun _ => -1) (g := fun _ => 1)).symm

/-- Physical facet area is the Gram-scaled pushforward of tangential Lebesgue measure. -/
def faceMeasure (s : Side) : Measure V :=
  ENNReal.ofReal (gram (faceTangent A s.1)) •
    Measure.map (facePoint A c s) (volume.restrict faceParameterBox)

instance (s : Side) : IsFiniteMeasure (faceMeasure A c s) := by
  let _ : IsFiniteMeasure ((volume : Measure P).restrict faceParameterBox) :=
    isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne
  constructor
  rw [faceMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem hausdorff_facePoint (s : Side) {S : Set P} (hS : MeasurableSet S) :
    (μHE[2] : Measure V) (facePoint A c s '' S) =
      ENNReal.ofReal (gram (faceTangent A s.1)) * volume S := by
  let e := MeasurableEquiv.toLp 2 P
  let t := c + A (single s.1 (endpt s.2))
  have himage : facePoint A c s '' S = (fun x : V => t + x) ''
      (faceTangent A s.1 '' (e '' S)) := by
    simp only [image_image, t, e]
    exact congrArg (fun f : P → V => f '' S) (funext (facePoint_eq_tangent_add A c s))
  have hT : Isometry (fun x : V => t + x) := by
    apply Isometry.of_dist_eq
    intro x y
    simp only [dist_eq_norm, add_sub_add_left_eq_sub]
  have hpre : e '' S = e.symm ⁻¹' S := e.toEquiv.image_eq_preimage_symm S
  have hv : volume (e '' S) = volume S := by
    rw [hpre]
    exact (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hS.nullMeasurableSet
  rw [himage, hT.euclideanHausdorffMeasure_image, gram_eq_normDet, ← hv]
  have h := (faceTangent A s.1).toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume
    (e '' S)
  simpa only [finrank_euclideanSpace_fin, ContinuousLinearMap.coe_coe] using h

/-- The affine facet measure is normalized two-dimensional Hausdorff area on the actual facet. -/
theorem faceMeasure_eq_hausdorff (s : Side) :
    faceMeasure A c s = (μHE[2] : Measure V).restrict (relativeOpenFace A c s) := by
  refine Measure.ext fun S hS => ?_
  have hpre := (continuous_facePoint A c s).measurable hS
  have hOpen : MeasurableSet openParameterBox :=
    MeasurableSet.pi (to_countable univ) (fun _ _ => measurableSet_Ioo)
  rw [faceMeasure, Measure.restrict_congr_set faceParameterBox_ae_eq_open,
    Measure.smul_apply, smul_eq_mul, Measure.map_apply (continuous_facePoint A c s).measurable hS,
    Measure.restrict_apply hpre, ← hausdorff_facePoint A c s (hpre.inter hOpen),
    image_preimage_inter, facePoint_image_open, Measure.restrict_apply hS]

/-- The Riesz vector of the inverse affine coordinate covector. -/
def faceGradient (a : Fin 3) : V :=
  (InnerProductSpace.toDual ℝ V).symm
    ((EuclideanSpace.proj a : V →L[ℝ] ℝ).comp A.symm.toContinuousLinearMap)

/-- Pairing the inverse coordinate gradient extracts that coordinate of the inverse chart. -/
theorem inner_faceGradient (a : Fin 3) (v : V) :
    ⟪faceGradient A a, v⟫_ℝ = A.symm v a :=
  InnerProductSpace.toDual_symm_apply

/-- Invertibility of the affine chart makes each normal covector nonzero. -/
theorem norm_faceGradient_pos (a : Fin 3) : 0 < ‖faceGradient A a‖ := by
  apply norm_pos_iff.2
  intro h
  have he := inner_faceGradient A a (A (single a 1))
  rw [h, inner_zero_left, A.symm_apply_apply] at he
  simp at he

/-- The outward unit normal is the signed, normalized inverse coordinate gradient. -/
def faceNormal (s : Side) : V := (endpt s.2 / ‖faceGradient A s.1‖) • faceGradient A s.1

/-- Each physical facet normal has length one. -/
theorem norm_faceNormal (s : Side) : ‖faceNormal A s‖ = 1 := by
  rw [faceNormal, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg _)]
  have hb : |endpt s.2| = 1 := by rcases s with ⟨a, b⟩; cases b <;> simp [poissonBrickEndpoint]
  rw [hb, div_mul_cancel₀ _ (norm_faceGradient_pos A s.1).ne']

/-- The normalized outward normal acts by the signed inverse reference coordinate. -/
theorem inner_faceNormal (s : Side) (v : V) :
    ⟪v, faceNormal A s⟫_ℝ = (endpt s.2 / ‖faceGradient A s.1‖) * A.symm v s.1 := by
  rw [real_inner_comm, faceNormal, real_inner_smul_left, inner_faceGradient]

/-- The physical outward normal is perpendicular to every chord of its facet. -/
theorem inner_faceNormal_sub_eq_zero (s : Side) {x y : V}
    (hx : x ∈ relativeOpenFace A c s) (hy : y ∈ relativeOpenFace A c s) :
    ⟪y - x, faceNormal A s⟫_ℝ = 0 := by
  have hx' : A.symm (x - c) s.1 = endpt s.2 := hx.1
  have hy' : A.symm (y - c) s.1 = endpt s.2 := hy.1
  rw [inner_faceNormal, show y - x = (y - c) - (x - c) by abel,
    map_sub, PiLp.sub_apply, hx', hy', sub_self, mul_zero]

/-- The outward normal points strictly away from every interior point. -/
theorem inner_faceNormal_sub_lt_zero (s : Side) {x y : V}
    (hx : x ∈ relativeOpenFace A c s) (hy : y ∈ (poissonAffineBrick A c : Set V)) :
    ⟪y - x, faceNormal A s⟫_ℝ < 0 := by
  have hY := (mem_cell_iff_coordinates A c y).1 hy s.1
  have hX := hx.1
  change A.symm (x - c) s.1 = endpt s.2 at hX
  change -1 < A.symm (y - c) s.1 ∧ A.symm (y - c) s.1 < 1 at hY
  rw [inner_faceNormal, show y - x = (y - c) - (x - c) by abel, map_sub, PiLp.sub_apply, hX]
  have hp := norm_faceGradient_pos A s.1
  rcases s with ⟨a, b⟩
  cases b
  · exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num [poissonBrickEndpoint]) hp)
      (sub_pos.2 hY.1)
  · exact mul_neg_of_pos_of_neg (div_pos (by norm_num [poissonBrickEndpoint]) hp)
      (sub_neg.2 hY.2)

private def cross (u v : V) : V := WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

private theorem cross_inner_eq_det (u v w : V) :
    ⟪cross u v, w⟫_ℝ = Matrix.det (Matrix.of ![w.ofLp, u.ofLp, v.ofLp]) := by
  rw [inner_eq_star_dotProduct, star_trivial]
  exact triple_product_eq_det w.ofLp u.ofLp v.ofLp

private theorem cross_inner_map (L : V →L[ℝ] V) (u v w : V) :
    ⟪cross (L u) (L v), L w⟫_ℝ =
      LinearMap.det L.toLinearMap * ⟪cross u v, w⟫_ℝ := by
  let B := (basisFun (Fin 3) ℝ).toBasis
  have hrepr (x : V) : (B.repr x : Fin 3 → ℝ) = x.ofLp := rfl
  have hrow (x : V) : x.ofLp ᵥ* (stdMatrix L)ᵀ = (L x).ofLp := by
    rw [Matrix.vecMul_transpose, ← hrepr x, ← hrepr (L x)]
    exact L.toLinearMap.toMatrix_mulVec_repr B B x
  have hm : Matrix.of ![(L w).ofLp, (L u).ofLp, (L v).ofLp] =
      Matrix.of ![w.ofLp, u.ofLp, v.ofLp] * (stdMatrix L)ᵀ := by
    ext j k
    fin_cases j
    · exact (congrFun (hrow w) k).symm
    · exact (congrFun (hrow u) k).symm
    · exact (congrFun (hrow v) k).symm
  rw [cross_inner_eq_det, cross_inner_eq_det, hm, Matrix.det_mul, Matrix.det_transpose,
    det_stdMatrix, mul_comm]

private theorem cross_reference_inner (a : Fin 3) (w : V) :
    ⟪cross (single (a.succAbove 0) 1) (single (a.succAbove 1) 1), w⟫_ℝ =
      (-1 : ℝ) ^ a.val * w a := by
  rw [cross_inner_eq_det, Matrix.det_fin_three]
  fin_cases a <;> norm_num [Matrix.of_apply, PiLp.single_apply, Pi.single_apply]
  all_goals rfl

private theorem cross_column_eq_gradient (a : Fin 3) :
    cross (A (single (a.succAbove 0) 1)) (A (single (a.succAbove 1) 1)) =
      (LinearMap.det A.toLinearEquiv.toLinearMap * (-1 : ℝ) ^ a.val) • faceGradient A a := by
  apply ext_inner_right ℝ
  intro w
  conv_lhs => rw [← A.apply_symm_apply w]
  rw [show ⟪cross (A (single (a.succAbove 0) 1)) (A (single (a.succAbove 1) 1)),
      A (A.symm w)⟫_ℝ = _ from cross_inner_map A.toContinuousLinearMap _ _ _,
    cross_reference_inner, real_inner_smul_left, inner_faceGradient]
  change LinearMap.det A.toLinearEquiv.toLinearMap * ((-1 : ℝ) ^ a.val * A.symm w a) =
    (LinearMap.det A.toLinearEquiv.toLinearMap * (-1 : ℝ) ^ a.val) * A.symm w a
  ring

/-- The physical tangent Gram factor equals the absolute chart determinant
times the norm of the inverse coordinate covector. -/
theorem gram_faceTangent (a : Fin 3) :
    gram (faceTangent A a) =
      |LinearMap.det A.toLinearEquiv.toLinearMap| * ‖faceGradient A a‖ := by
  have he (l : Fin 2) : faceTangent A a (single l 1) = A (single (a.succAbove l) 1) := by
    fin_cases l <;> simp [faceTangent]
  have hg : gram (faceTangent A a) =
      ‖cross (A (single (a.succAbove 0) 1)) (A (single (a.succAbove 1) 1))‖ := by
    rw [gram, gramDet_eq_det_of_inner, Matrix.det_fin_two, norm_eq_sqrt_real_inner]
    simp only [Matrix.of_apply, he, cross, inner_eq_star_dotProduct, star_trivial, cross_dot_cross]
    congr 1
    ring
  rw [hg, cross_column_eq_gradient, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
  simp

end

end ElmanSilvesterWathen.Chapter03.StokesAffineBrick
