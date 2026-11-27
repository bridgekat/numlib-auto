/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StackedTrapezoidMacroelement

/-! # Pressure stability of the two-cell stacked trapezoid columns -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 Chapter08 EuclideanSpace Filter Matrix MeasureTheory MvPolynomial
  Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "LP" => Fin 2 → Fin 2
local notation "LV" => Fin 2 → Fin 3
local notation "Slope" => Icc (-(1 / 2) : ℝ) (1 / 2)
local notation "G₁" => PoissonRectangleNodalGrid.evenlySpaced (k := 1) (by decide)
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

private def left (e : Fin 2) : ℝ := if e = 0 then -1 else 0
private def right (e : Fin 2) : ℝ := if e = 0 then 0 else 1

private theorem right_eq (e : Fin 2) : right e = left e + 1 := by
  fin_cases e <;> norm_num [left, right]

private theorem left_rev (e : Fin 2) : left e.rev = -right e := by
  fin_cases e <;> norm_num [left, right, Fin.rev]

private theorem negSlope {t : ℝ} (ht : t ∈ Slope) : -t ∈ Slope :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

private theorem height_pos {t : ℝ} (ht : t ∈ Slope) (e : Fin 2)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < 1 + t * (left e + x) := by
  have hb : left e + x ∈ Icc (-1 : ℝ) 1 := by
    fin_cases e <;> norm_num [left] <;>
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h : |t * (left e + x)| ≤ (1 / 2 : ℝ) := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_le.mpr ht) (abs_le.mpr hb) (abs_nonneg _) (by norm_num)
  linarith [(abs_le.mp h).1]

private def physicalPoint (t : ℝ) (e : Fin 2) (r : ℝ × ℝ) : V :=
  WithLp.toLp 2 ![left e + r.1, r.2 * (1 + t * (left e + r.1))]

private theorem key_eq_of_point_eq {t : ℝ} (ht : t ∈ Slope) (e : Fin 2)
    {r s : ℝ × ℝ} (hr : r.1 ∈ Icc (0 : ℝ) 1)
    (h : physicalPoint t e r = physicalPoint t e s) : r = s := by
  have h₀ := congrArg (fun x : V => x 0) h
  change left e + r.1 = left e + s.1 at h₀
  have hx : r.1 = s.1 := add_left_cancel h₀
  have h₁ := congrArg (fun x : V => x 1) h
  change r.2 * (1 + t * (left e + r.1)) = s.2 * (1 + t * (left e + s.1)) at h₁
  rw [← hx] at h₁
  exact Prod.ext hx (mul_right_cancel₀ (height_pos ht e hr).ne' h₁)

private def chartKey (b : Bool) (x y : ℝ) : ℝ × ℝ :=
  if b then (1 - (1 + x) / 2, -(1 + y) / 2)
  else ((1 + x) / 2, (1 + y) / 2)

variable {t : ℝ} (ht : t ∈ Slope) (e : Fin 2)

local notation "M" => stokesStackedTrapezoidColumnMesh ht e
local notation "D" => StokesElementPartition.cell (stokesStackedTrapezoidPartition ht) e

private theorem chart_eq (b : Bool) (x : V) :
    quadrilateralElementMap ((M).vertex b) x = physicalPoint t e (chartKey b (x 0) (x 1)) := by
  rw [stokesStackedTrapezoidColumn_vertices]
  cases b
  · have h := trapezoidPair_elementMap_coords t e x
    ext k
    fin_cases k
    · exact h.1
    · change quadrilateralElementMap (trapezoidPairVertex t e) x 1 =
        (1 + x 1) / 2 * (1 + t * (left e + (1 + x 0) / 2))
      rw [h.2]
      change (1 + x 1) * (1 + t * (left e + (1 + x 0) / 2)) / 2 = _
      ring
  · have hh := quadrilateralElementMap_similarity 0 (-1)
      (trapezoidPairVertex (-t) e.rev) x
    simp only [zero_add, neg_one_smul] at hh
    change quadrilateralElementMap (fun a => -trapezoidPairVertex (-t) e.rev a) x = _
    rw [hh]
    have h := trapezoidPair_elementMap_coords (-t) e.rev x
    have hx := h.1
    change _ = left e.rev + (1 + x 0) / 2 at hx
    have hy := h.2
    change _ = (1 + x 1) * (1 + (-t) * (left e.rev + (1 + x 0) / 2)) / 2 at hy
    ext k
    fin_cases k
    · change -(quadrilateralElementMap (trapezoidPairVertex (-t) e.rev) x 0) = _
      rw [hx, left_rev, right_eq]
      change -(-(left e + 1) + (1 + x 0) / 2) = left e + (1 - (1 + x 0) / 2)
      ring
    · change -(quadrilateralElementMap (trapezoidPairVertex (-t) e.rev) x 1) = _
      rw [hy, left_rev, right_eq]
      change -((1 + x 1) * (1 + (-t) * (-(left e + 1) + (1 + x 0) / 2)) / 2) =
        (-(1 + x 1) / 2) * (1 + t * (left e + (1 - (1 + x 0) / 2)))
      ring

private theorem q1_coord (b : Bool) (r : LP) :
    (((M).q1Assembly.nodeIndex b r : (M).q1Assembly.nodes) : V) =
      physicalPoint t e (chartKey b (q1Axis (r 0)) (q1Axis (r 1))) := by
  change quadrilateralElementMap ((M).vertex b)
    (poissonReferenceTensorNode (G₁).axis r) = _
  rw [PoissonRectangleNodalGrid.evenlySpaced_one_axis]
  exact chart_eq ht e b _

private theorem q2_coord (b : Bool) (r : LV) :
    (((M).q2Assembly.nodeIndex b r : (M).q2Assembly.nodes) : V) =
      physicalPoint t e (chartKey b (q2Axis (r 0)) (q2Axis (r 1))) := by
  change quadrilateralElementMap ((M).vertex b)
    (poissonReferenceTensorNode (G₂).axis r) = _
  rw [PoissonRectangleNodalGrid.evenlySpaced_two_axis]
  exact chart_eq ht e b _

private def cornerEquiv : Fin 4 ≃ LP := Equiv.ofBijective quadrilateralVertexIndex (by decide)

private def cornerLabel (b : Bool) : Fin 4 → Fin 6 :=
  if b then ![1, 0, 4, 5] else ![0, 1, 2, 3]

/-- The pressure incidence identifies the two endpoints of the common
horizontal side and keeps the four exterior corners distinct. -/
def stokesStackedColumnPressureLabel (b : Bool) (r : LP) : Fin 6 :=
  cornerLabel b (cornerEquiv.symm r)

private theorem label_corner (b : Bool) (j : Fin 4) :
    stokesStackedColumnPressureLabel b (cornerEquiv j) = cornerLabel b j := by
  simp [stokesStackedColumnPressureLabel]

private def pKey : Fin 6 → ℝ × ℝ := ![(0, 0), (1, 0), (1, 1), (0, 1), (0, -1), (1, -1)]

private def pRep : Fin 6 → Bool × Fin 4 :=
  ![(false, 0), (false, 1), (false, 2), (false, 3), (true, 2), (true, 3)]

private def pNode (j : Fin 6) : (M).q1Assembly.nodes :=
  (M).q1Assembly.nodeIndex (pRep j).1 (cornerEquiv (pRep j).2)

private theorem q1_corner (b : Bool) (i : Fin 4) :
    (((M).q1Assembly.nodeIndex b (cornerEquiv i) : (M).q1Assembly.nodes) : V) =
      physicalPoint t e (pKey (cornerLabel b i)) := by
  rw [q1_coord ht e]
  congr 1
  cases b <;> fin_cases i <;>
    norm_num [cornerEquiv, quadrilateralVertexIndex, chartKey, q1Axis, pKey, cornerLabel]

private theorem pNode_coord (j : Fin 6) :
    (pNode ht e j : V) = physicalPoint t e (pKey j) := by
  unfold pNode
  rw [q1_corner ht e]
  fin_cases j <;> rfl

private theorem pNode_incidence (b : Bool) (r : LP) :
    (M).q1Assembly.nodeIndex b r = pNode ht e (stokesStackedColumnPressureLabel b r) := by
  obtain ⟨i, rfl⟩ := cornerEquiv.surjective r
  apply Subtype.ext
  rw [q1_corner ht e, pNode_coord ht e, label_corner]

private theorem pNode_injective : Function.Injective (pNode ht e) := by
  intro a b h
  have hp := congrArg (fun z : (M).q1Assembly.nodes => (z : V)) h
  rw [pNode_coord ht e, pNode_coord ht e] at hp
  have hkey := key_eq_of_point_eq ht e (r := pKey a) (s := pKey b) (by
    fin_cases a <;> norm_num [pKey]) hp
  fin_cases a <;> fin_cases b <;> norm_num [pKey, Prod.mk.injEq] at hkey
  all_goals rfl

private def pNodeEquiv : Fin 6 ≃ (M).q1Assembly.nodes :=
  Equiv.ofBijective (pNode ht e) ⟨pNode_injective ht e, by
    rintro ⟨x, ⟨⟨b, r⟩, rfl⟩⟩
    exact ⟨stokesStackedColumnPressureLabel b r, (pNode_incidence ht e b r).symm⟩⟩

private def localVelocity (b : Bool) (k : Fin 3) : Option LV :=
  if k = 2 then some ![1, 0]
  else if k = (if b then 1 else 0) then some ![1, 1] else none

/-- The velocity incidence selects the center of each cell and the shared
horizontal midpoint, in both physical velocity components. -/
def stokesStackedColumnVelocityIncidence (b : Bool) (k : Fin 3) (r : LV) : Prop :=
  localVelocity b k = some r

private def vKey : Fin 3 → ℝ × ℝ := ![(1 / 2, 1 / 2), (1 / 2, -(1 / 2)), (1 / 2, 0)]

private def vRep : Fin 3 → Bool × LV :=
  ![(false, ![1, 1]), (true, ![1, 1]), (false, ![1, 0])]

private def vNode (k : Fin 3) : (M).q2Assembly.nodes :=
  (M).q2Assembly.nodeIndex (vRep k).1 (vRep k).2

private theorem vNode_coord (k : Fin 3) :
    (vNode ht e k : V) = physicalPoint t e (vKey k) := by
  unfold vNode
  rw [q2_coord ht e]
  congr 1
  fin_cases k <;> norm_num [vRep, vKey, chartKey, q2Axis]

private theorem vKey_x (k : Fin 3) : (vKey k).1 = (1 / 2 : ℝ) := by fin_cases k <;> rfl

private theorem vNode_injective : Function.Injective (vNode ht e) := by
  intro a b h
  have hp := congrArg (fun z : (M).q2Assembly.nodes => (z : V)) h
  rw [vNode_coord ht e, vNode_coord ht e] at hp
  have hkey := key_eq_of_point_eq ht e (r := vKey a) (s := vKey b)
    (by rw [vKey_x]; norm_num) hp
  fin_cases a <;> fin_cases b <;> norm_num [vKey, Prod.mk.injEq] at hkey
  all_goals rfl

private theorem vNode_incidence (b : Bool) (k : Fin 3) (r : LV) :
    vNode ht e k = (M).q2Assembly.nodeIndex b r ↔ stokesStackedColumnVelocityIncidence b k r := by
  rw [Subtype.ext_iff, vNode_coord ht e, q2_coord ht e]
  have hx : (vKey k).1 ∈ Icc (0 : ℝ) 1 := by rw [vKey_x]; norm_num
  have hkey : vKey k = chartKey b (q2Axis (r 0)) (q2Axis (r 1)) ↔
      stokesStackedColumnVelocityIncidence b k r := by
    obtain ⟨i, j, rfl⟩ : ∃ i j : Fin 3, r = ![i, j] := by
      refine ⟨r 0, r 1, ?_⟩
      funext a
      fin_cases a <;> rfl
    cases b <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
      norm_num [vKey, chartKey, q2Axis, Prod.mk.injEq,
        stokesStackedColumnVelocityIncidence, localVelocity]
  exact ⟨fun h => hkey.mp (key_eq_of_point_eq ht e hx h),
    fun h => congrArg (physicalPoint t e) (hkey.mpr h)⟩

/-- The actual conforming pressure basis and the three interior scalar
velocity nodes of the physical column. -/
def stokesStackedColumnBasis :
    StokesQuadrilateralMacroelementBasis stokesStackedColumnPressureLabel
      stokesStackedColumnVelocityIncidence M :=
  StokesQuadrilateralMacroelementBasis.ofNodes M (pNodeEquiv ht e)
    ⟨vNode ht e, vNode_injective ht e⟩ (pNode_incidence ht e) (vNode_incidence ht e)

private theorem vNode_inside (k : Fin 3) : (vNode ht e k : V) ∈ (D : Set V) := by
  rw [vNode_coord ht e, stokesStackedTrapezoidColumn_mem ht e]
  have h := height_pos ht e (x := 1 / 2) (by norm_num)
  change (left e + (vKey k).1) ∈ Ioo (left e) (right e) ∧
    (vKey k).2 * (1 + t * (left e + (vKey k).1)) ∈
      Ioo (-(1 + t * (left e + (vKey k).1))) (1 + t * (left e + (vKey k).1))
  rw [vKey_x, right_eq]
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  fin_cases k <;> norm_num [vKey] <;> constructor <;> linarith


private def weights (j : Fin 3) : ℝ := rectangleSimpsonWeight j / 3

private theorem halfTurn_gauss {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (a : Fin 2) :
    stokesBilinearQ2Q1DivergenceGauss (fun j => -v j) a weights rectangleSimpsonNode =
      -stokesBilinearQ2Q1DivergenceGauss v a weights rectangleSimpsonNode := by
  ext i k
  simp only [stokesBilinearQ2Q1DivergenceGauss, Matrix.of_apply, Matrix.neg_apply, neg_neg,
    quadrilateralGaussRule_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  let x : V := WithLp.toLp 2 ![rectangleSimpsonNode b, rectangleSimpsonNode d]
  let A := quadrilateralJacobian v x
  have hx : x ∈ quadrilateralReferenceCell := by
    intro j
    fin_cases j
    · exact trapezoidPair_simpson_nodes b
    · exact trapezoidPair_simpson_nodes d
  have hA : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (quadrilateralJacobian_det_ne_zero_of_convex_vertices hv x hx)
  have hJ : quadrilateralJacobian (fun j => -v j) x = -A := by
    simpa only [zero_add, neg_one_smul] using quadrilateralJacobian_similarity 0 (-1) v x
  have hinv : (-A)⁻¹ = -A⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, Matrix.nonsing_inv_mul A hA]
  have hdet : (-A).det = A.det := by rw [Matrix.det_neg, Fintype.card_fin]; norm_num
  let p := quadrilateralTensorPolynomial q2Axis k
  have hpoly : eval x.ofLp (triangleGradientPolynomial (-A⁻¹) p a) =
      -eval x.ofLp (triangleGradientPolynomial A⁻¹ p a) := by
    rw [eval_triangleGradientPolynomial, eval_triangleGradientPolynomial,
      ← neg_one_smul ℝ A⁻¹, Matrix.toEuclideanLin_smul_apply, neg_one_smul, PiLp.neg_apply]
  change -(weights b * weights d * (|(quadrilateralJacobian (fun j => -v j) x).det| *
    (eval x.ofLp (quadrilateralTensorPolynomial q1Axis i) *
      eval x.ofLp (triangleGradientPolynomial (quadrilateralJacobian (fun j => -v j) x)⁻¹ p a))))
    = _
  rw [hJ, hinv, hdet, hpoly]
  ring

private def baseRow (L R : ℝ) (a : Fin 2) (seam : Bool) : Fin 4 → ℝ :=
  if seam then ![(L + R) / 18, -(L + R) / 18, 0, 0]
  else if a = 0 then ![2 * L / 9, -2 * R / 9, -2 * L / 9, 2 * R / 9]
  else ![2 / 9, 2 / 9, -2 / 9, -2 / 9]

private def columnRow (L R : ℝ) (b : Bool) (a : Fin 2) (k : Fin 3) (i : Fin 4) : ℝ :=
  if k = 2 ∨ k = (if b then 1 else 0) then
    if b then -baseRow R L a (decide (k = 2)) i else baseRow L R a (decide (k = 2)) i
  else 0

open Classical in
private theorem cellRow_eq (b : Bool) (a : Fin 2) (k : Fin 3) (i : Fin 4)
    (h : k ≠ 2 ∨ a = 0) :
    let L := 1 + t * left e
    let R := 1 + t * right e
    (∑ r : LV, (if stokesStackedColumnVelocityIncidence b k r then 1 else 0) *
      stokesBilinearQ2Q1DivergenceGauss ((M).vertex b) a weights
        rectangleSimpsonNode (quadrilateralVertexIndex i) r) = -columnRow L R b a k i := by
  classical
  have hr (s : ℝ) (f : Fin 2) (ha : s ∈ Slope) :
      stokesBilinearQ2Q1DivergenceGauss (trapezoidPairVertex s f) a weights rectangleSimpsonNode
        (quadrilateralVertexIndex i) ![1, 1] =
          -baseRow (1 + s * left f) (1 + s * right f) a false i := trapezoidPair_centerRows ha f a i
  have hs (s : ℝ) (f : Fin 2) (ha : s ∈ Slope) (he : a = 0) :
      stokesBilinearQ2Q1DivergenceGauss (trapezoidPairVertex s f) a weights rectangleSimpsonNode
        (quadrilateralVertexIndex i) ![1, 0] =
          -baseRow (1 + s * left f) (1 + s * right f) a true i := by
    subst a
    exact trapezoidPair_flatMidpointHorizontalRow ha f i
  have he (f : Fin 2) : right f.rev = -left f := by
    fin_cases f <;> norm_num [left, right, Fin.rev]
  rw [stokesStackedTrapezoidColumn_vertices]
  cases b
  · fin_cases k
    · simpa [stokesStackedColumnVelocityIncidence, localVelocity, columnRow, Finset.sum_ite_eq']
        using hr t e ht
    · simp [stokesStackedColumnVelocityIncidence, localVelocity, columnRow]
    · have ha : a = 0 := h.resolve_left (by decide)
      simpa [stokesStackedColumnVelocityIncidence, localVelocity, columnRow, Finset.sum_ite_eq']
        using hs t e ht ha
  · simp only [ite_true]
    rw [halfTurn_gauss (trapezoidPair_strictConvex (negSlope ht) e.rev)]
    have hneg (u : ℝ) : -t * -u = t * u := by ring
    fin_cases k
    · simp [stokesStackedColumnVelocityIncidence, localVelocity, columnRow]
    · have hh := congrArg Neg.neg (hr (-t) e.rev (negSlope ht))
      simpa [stokesStackedColumnVelocityIncidence, localVelocity, columnRow,
        Finset.sum_ite_eq', left_rev, he, hneg] using hh
    · have ha : a = 0 := h.resolve_left (by decide)
      have hh := congrArg Neg.neg (hs (-t) e.rev (negSlope ht) ha)
      simpa [stokesStackedColumnVelocityIncidence, localVelocity, columnRow,
        Finset.sum_ite_eq', left_rev, he, hneg] using hh

private theorem column_kernel {L R : ℝ} (hpos : 0 < L + R) (p : Fin 6 → ℝ)
    (h : ∀ a k, (k ≠ 2 ∨ a = 0) →
      ∑ b : Bool, ∑ i : Fin 4, p (cornerLabel b i) * columnRow L R b a k i = 0) :
    ∀ j, p j = p 0 := by
  have hux := h 0 0 (Or.inl (by decide))
  have huy := h 1 0 (Or.inl (by decide))
  have hlx := h 0 1 (Or.inl (by decide))
  have hly := h 1 1 (Or.inl (by decide))
  have hs := h 0 2 (Or.inr rfl)
  norm_num [Fintype.sum_bool, Fin.sum_univ_succ, columnRow, cornerLabel, baseRow]
    at hux huy hlx hly hs
  have hu : p 2 = p 0 + p 1 - p 3 := by linarith only [huy]
  have hl : p 4 = p 1 + p 0 - p 5 := by linarith only [hly]
  have hu' : (L + R) * (p 3 - p 1) = 0 := by
    rw [hu] at hux
    linear_combination 9 / 2 * hux
  have hl' : (L + R) * (p 5 - p 0) = 0 := by
    rw [hl] at hlx
    linear_combination -(9 / 2) * hlx
  have hs' : (L + R) * (p 1 - p 0) = 0 := by linear_combination -9 * hs
  have h3 := sub_eq_zero.mp ((mul_eq_zero.mp hu').resolve_left hpos.ne')
  have h5 := sub_eq_zero.mp ((mul_eq_zero.mp hl').resolve_left hpos.ne')
  have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hs').resolve_left hpos.ne')
  intro j
  fin_cases j
  · rfl
  · exact h1
  · change p 2 = p 0
    linarith only [hu, h3]
  · exact h3.trans h1
  · change p 4 = p 0
    linarith only [hl, h5, h1]
  · exact h5

local notation "B" => stokesStackedColumnBasis ht e

private theorem homogeneous : (B).velocitySpace ≤ stokesZeroBoundaryVelocity D := by
  have hq := stokesQuadrilateralVelocityBasis_le_Q2 (B) (vNode_inside ht e)
  intro v hv a
  obtain ⟨z, _, hz⟩ := hq hv a
  change z.val = v a at hz
  exact hz ▸ z.property

private theorem cellWork (p : Fin 6 → ℝ) (a : Fin 2) (k : Fin 3) (h : k ≠ 2 ∨ a = 0) :
    stokesPressureForm D (∑ j, p j • ((B).pressureBasis j : StokesPressure D))
      ((B).velocityBasis (a, k)) =
        ∑ b : Bool, ∑ i : Fin 4, p (cornerLabel b i) *
          columnRow (1 + t * left e) (1 + t * right e) b a k i := by
  classical
  let f := ((stokesPressureForm D).flip ((B).velocityBasis (a, k) :
    StokesVelocity D)).toLinearMap
  change f (∑ j, p j • ((B).pressureBasis j : StokesPressure D)) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  have hw (j : Fin 6) : f ((B).pressureBasis j) =
      ∑ b : Bool, ∑ i : Fin 4, (if j = cornerLabel b i then 1 else 0) *
        columnRow (1 + t * left e) (1 + t * right e) b a k i := by
    change stokesPressureForm D ((B).pressureBasis j) ((B).velocityBasis (a, k)) = _
    simp only [(B).pressureBasis_eq, (B).velocityBasis_eq]
    rw [stokesBilinearMacroelement_pressureDivergence_eq_gauss
      (fun _ : Unit => M) (fun _ => (B).pressureNode) (fun _ => (B).velocityNode)
      stokesStackedColumnPressureLabel stokesStackedColumnVelocityIncidence
      trapezoidPair_simpson_exact trapezoidPair_simpson_nodes
      (fun _ => (B).pressureIncidence) (fun _ => (B).velocityIncidence) () a j k]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcorner (g : LP → ℝ) : ∑ i, g i = ∑ i : Fin 4, g (cornerEquiv i) :=
      (cornerEquiv.sum_comp g).symm
    simp_rw [hcorner, label_corner, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := cellRow_eq ht e b a k i h
    change _ = (if j = cornerLabel b i then 1 else 0) * _
    by_cases hj : j = cornerLabel b i
    · simp only [hj, ite_true, one_mul]
      have hv : (∑ r : LV, stokesBilinearQ2Q1DivergenceGauss ((M).vertex b) a weights
          rectangleSimpsonNode (quadrilateralVertexIndex i) r *
          (if stokesStackedColumnVelocityIncidence b k r then 1 else 0)) =
            -columnRow (1 + t * left e) (1 + t * right e) b a k i := by
        simpa only [mul_comm] using hi
      exact (congrArg Neg.neg hv).trans (neg_neg _)
    · simp [hj]
  simp only [hw, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The physical column has finite volume. -/
theorem stokesStackedColumn_finiteMeasure : IsFiniteMeasure (volume.restrict (D : Set V)) :=
  isFiniteMeasure_restrict.mpr ((M).partition.bounded.measure_lt_top (μ := volume)).ne

/-- The actual enclosed mapped column pressure kernel consists exactly of constants. -/
theorem stokesStackedColumn_macroelementStability [IsFiniteMeasure (volume.restrict (D : Set V))] :
    macroelementStability D (B).velocitySpace (B).pressureSpace := by
  have hone : ∑ j, ((B).pressureBasis j : StokesPressure D) = stokesConstantPressure D := by
    let _ : Fintype (M).q1Assembly.nodes := Fintype.ofFinite _
    simp only [(B).pressureBasis_eq]
    rw [(B).pressureNode.sum_comp, stokesQuadrilateralQ1NodalPressure_sum]
  rw [macroelementStability_iff]
  intro q
  constructor
  · rintro ⟨hq, hqv⟩
    let p := (B).pressureBasis.equivFun ⟨q, hq⟩
    have hrep : (∑ j, p j • ((B).pressureBasis j : StokesPressure D)) = q := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg (fun z : (B).pressureSpace => (z : StokesPressure D))
          ((B).pressureBasis.sum_equivFun (⟨q, hq⟩ : (B).pressureSpace))
    have hpL := height_pos ht e (x := 0) (by norm_num)
    have hpR := height_pos ht e (x := 1) (by norm_num)
    rw [add_zero] at hpL
    rw [← right_eq] at hpR
    have hk := column_kernel (add_pos hpL hpR) p fun a k h => by
      rw [← cellWork ht e p a k h, hrep]
      exact hqv ((B).velocityBasis (a, k))
    refine ⟨p 0, ?_⟩
    rw [← hrep, ← hone, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hk j]
  · rintro ⟨c, rfl⟩
    refine ⟨(B).pressureSpace.smul_mem c (hone ▸
      (B).pressureSpace.sum_mem fun j _ => ((B).pressureBasis j).property), fun w => ?_⟩
    have hz := (mem_stokesMeanZeroPressure D _).mp
      (stokesDivergence_mem_meanZero_of_zeroBoundary (d := 0)
        (⟨w, homogeneous ht e w.property⟩ : stokesZeroBoundaryVelocity D))
    rw [map_smul, smul_apply]
    change c * stokesPressureForm D (stokesConstantPressure D) w = 0
    rw [show stokesPressureForm D (stokesConstantPressure D) w =
      ∫ x in (D : Set V), stokesDivergence D w x from stokesConstantPressure_inner D _,
      hz, mul_zero]


/-- The labeled pressure basis spans the full physical mapped Q₁
pressure space on each column. -/
theorem stokesStackedColumn_pressureSpace_eq :
    (B).pressureSpace = stokesQuadrilateralQ1PressureSpace M := by
  apply le_antisymm _ (stokesQuadrilateralQ1PressureSpace_le_basis (B))
  change Submodule.span ℝ (range fun j =>
    stokesQuadrilateralQ1NodalPressure M (pNodeEquiv ht e j)) ≤ _
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  let z := pNodeEquiv ht e j
  refine ⟨(M).q1Assembly.nodeData (Pi.basisFun ℝ (M).q1Assembly.nodes z), ?_⟩
  rfl

/-- The selected physical column velocities are free mapped Q₂ functions. -/
theorem stokesStackedColumn_selectedVelocity_le :
    (B).velocitySpace ≤ stokesQuadrilateralQ2VelocitySpace M :=
  stokesQuadrilateralVelocityBasis_le_Q2 (B) (vNode_inside ht e)

local notation "Mesh[" p "," i "]" => stokesStackedTrapezoidColumnMesh p i
local notation "Dom[" p "," i "]" =>
  StokesElementPartition.cell (stokesStackedTrapezoidPartition p) i

set_option maxHeartbeats 1400000 in
-- The compact family packages dependent volume and Sobolev spaces at each retained slope.
private theorem uniform_one_column (e : Fin 2) :
    ∃ β > 0, ∀ (t : ℝ) (ht : t ∈ Slope),
      let _ : IsFiniteMeasure (volume.restrict (Dom[ht,e] : Set V)) :=
        stokesStackedColumn_finiteMeasure ht e
      ∀ q : ↥(stokesQuadrilateralQ1PressureSpace Mesh[ht,e] ⊓ stokesMeanZeroPressure Dom[ht,e]),
        ∃ v : stokesQuadrilateralQ2VelocitySpace Mesh[ht,e],
          stokesVelocityGradientNorm (v : StokesVelocity Dom[ht,e]) ≤ ‖q‖ ∧
            β * ‖q‖ ^ 2 ≤ stokesPressureForm Dom[ht,e] (q : StokesPressure Dom[ht,e]) v := by
  let J := ↥Slope
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let geom (j : J) := stokesStackedTrapezoidColumnMesh j.property e
  let bas (j : J) := stokesStackedColumnBasis j.property e
  let dom (j : J) := (stokesStackedTrapezoidPartition j.property).cell e
  let _ : ∀ j, IsFiniteMeasure (volume.restrict (dom j : Set V)) :=
    fun j => stokesStackedColumn_finiteMeasure j.property e
  have hV (b : Bool) : Continuous (fun j : J => (geom j).vertex b) := by
    change Continuous (fun j : J => (stokesStackedTrapezoidColumnMesh j.property e).vertex b)
    simp_rw [stokesStackedTrapezoidColumn_vertices]
    cases b
    · exact ((continuous_pi_iff.mp trapezoidPairVertex_continuous) e).comp
        continuous_subtype_val
    · exact (((continuous_pi_iff.mp trapezoidPairVertex_continuous) e.rev).comp
        continuous_subtype_val.neg).neg
  obtain ⟨β, hβ, htest⟩ := stokesBilinearMacroelement_uniform_localDivergenceTest geom
    (fun j => (bas j).pressureNode) (fun j => (bas j).velocityNode)
    stokesStackedColumnPressureLabel stokesStackedColumnVelocityIncidence isCompact_univ
    (fun b => (hV b).continuousOn) (fun j => (bas j).pressureIncidence)
    (fun j => (bas j).velocityIncidence) (fun j => (bas j).velocitySpace)
    (fun j => (bas j).pressureSpace) (fun j => (bas j).velocityBasis)
    (fun j => (bas j).pressureBasis) (fun j => (bas j).pressureBasis_eq)
    (fun j => (bas j).velocityBasis_eq)
    (fun j _ => stokesStackedColumn_macroelementStability j.property e)
  refine ⟨β, hβ, fun t ht => ?_⟩
  intro hfinite q
  let _ : IsFiniteMeasure (volume.restrict (Dom[ht,e] : Set V)) := hfinite
  let B' := stokesStackedColumnBasis ht e
  let q' : ↥(B'.pressureSpace ⊓ stokesMeanZeroPressure Dom[ht,e]) :=
    ⟨q, stokesQuadrilateralQ1PressureSpace_le_basis B' q.property.1, q.property.2⟩
  obtain ⟨v, hv, hp⟩ := htest (⟨t, ht⟩ : J) (mem_univ _) q'
  exact ⟨⟨v, stokesStackedColumn_selectedVelocity_le ht e v.property⟩, hv, hp⟩

/-- Both physical two-cell columns admit a single uniform mean-zero
pressure test constant over the whole closed slope interval. -/
theorem stokesStackedColumn_uniform_localDivergenceTest :
    ∃ β > 0, ∀ (e : Fin 2) (t : ℝ) (ht : t ∈ Slope),
      let _ : IsFiniteMeasure (volume.restrict (Dom[ht,e] : Set V)) :=
        stokesStackedColumn_finiteMeasure ht e
      ∀ q : ↥(stokesQuadrilateralQ1PressureSpace Mesh[ht,e] ⊓ stokesMeanZeroPressure Dom[ht,e]),
        ∃ v : stokesQuadrilateralQ2VelocitySpace Mesh[ht,e],
          stokesVelocityGradientNorm (v : StokesVelocity Dom[ht,e]) ≤ ‖q‖ ∧
            β * ‖q‖ ^ 2 ≤ stokesPressureForm Dom[ht,e] (q : StokesPressure Dom[ht,e]) v := by
  choose β hβ htest using uniform_one_column
  refine ⟨min (β 0) (β 1), lt_min (hβ 0) (hβ 1), fun e t ht => ?_⟩
  intro hfinite q
  let _ : IsFiniteMeasure (volume.restrict (Dom[ht,e] : Set V)) := hfinite
  have he : min (β 0) (β 1) ≤ β e := by
    fin_cases e
    · exact min_le_left _ _
    · exact min_le_right _ _
  obtain ⟨v, hv, hp⟩ := htest e t ht q
  exact ⟨v, hv, (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans hp⟩

end
end ElmanSilvesterWathen.Chapter03
