/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PoissonRectangleRefinement
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBoundaryBasics
import NumlibSurface.ElmanSilvesterWathen.Chapter02.UniformSquareTriangles
import NumlibSurface.ElmanSilvesterWathen.Chapter03.QuadrilateralVertexUniformInfSup

/-! # Two stacked physical Taylor–Hood pairs -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 Matrix MeasureTheory Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "LP" => Fin 2 → Fin 2
local notation "LV" => Fin 2 → Fin 3
local notation "I" => Fin 2 × Fin 2
local notation "L" => OrthogonalPolynomial.legendreMeasure

private def shift (b : Fin 2) : V := WithLp.toLp 2 ![1, (b.val : ℝ)]

/-- The four unit squares in a two-by-two block, indexed by row and then column. -/
def fourCellQuadVertex (e : I) (i : Fin 4) : V :=
  shift e.1 + trapezoidPairVertex 0 e.2 i

private def rowLabel (b : Fin 2) : Fin 6 → Fin 9 :=
  if b = 0 then ![0, 1, 2, 5, 4, 3] else ![3, 4, 5, 8, 7, 6]

/-- The nine pressure labels of the block, numbered along the three horizontal grid lines. -/
def fourCellQuadPressureLabel (e : I) (i : LP) : Fin 9 :=
  rowLabel e.1 (trapezoidPairPressureLabel e.2 i)

/-- Select the two element centers and common vertical midpoint in each of the two rows.
These six scalar velocity hats suffice for the pressure kernel test. -/
def fourCellQuadVelocityIncidence (e : I) (k : Fin 2 × Fin 3) (r : LV) : Prop :=
  e.1 = k.1 ∧ trapezoidPairVelocityIncidence e.2 k.2 r

private def sw (i : Fin 3) : ℝ := rectangleSimpsonWeight i / 3

private theorem sw_exact : Quadrature.IsExactOnMeasure L sw rectangleSimpsonNode 3 := by
  intro p hp
  rw [OrthogonalPolynomial.integral_legendreMeasure,
    Quadrature.integral_eq_simpson_of_natDegree_le (by norm_num)
      (Polynomial.natDegree_le_of_degree_le hp)]
  norm_num [sw, rectangleSimpsonWeight, rectangleSimpsonNode, Fin.sum_univ_succ]
  ring

private theorem sw_nodes (i : Fin 3) : rectangleSimpsonNode i ∈ Icc (-1 : ℝ) 1 := by
  fin_cases i <;> norm_num [rectangleSimpsonNode]

private theorem t0_mem : (0 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by norm_num

private def localVelocity (e : Fin 2) (seam : Bool) : LV :=
  if seam then (if e = 0 then ![2, 1] else ![0, 1]) else ![1, 1]

private def localRow (t : ℝ) (e : Fin 2) (seam : Bool) (a : Fin 2) : Fin 4 → ℝ :=
  if seam then
    if e = 0 then
      if a = 0 then ![1/18, (5-t)/18, (5+t)/18, 1/18]
      else ![0,1/9,-1/9,0]
    else
      if a = 0 then ![(-5-t)/18, -1/18, -1/18, (-5+t)/18]
      else ![1/9,0,0,-1/9]
  else
    if a = 0 then
      if e = 0 then ![(2-2*t)/9,-2/9,(-2+2*t)/9,2/9]
      else ![2/9,(-2-2*t)/9,-2/9,(2+2*t)/9]
    else ![2/9,2/9,-2/9,-2/9]

private def A (e : I) (a : Fin 2) : Matrix LP LV ℝ :=
  stokesBilinearQ2Q1DivergenceGauss (fourCellQuadVertex e) a sw rectangleSimpsonNode

private theorem A_local (b e a : Fin 2) (seam : Bool) (i : Fin 4) :
    A (b, e) a (quadrilateralVertexIndex i) (localVelocity e seam) =
      -localRow 0 e seam a i := by
  have hs := stokesBilinearQ2Q1DivergenceGauss_similarity sw rectangleSimpsonNode sw_nodes
    (shift b) (s := 1) zero_lt_one (trapezoidPair_strictConvex t0_mem e) a
  have ht : A (b, e) a =
      stokesBilinearQ2Q1DivergenceGauss (trapezoidPairVertex 0 e) a sw rectangleSimpsonNode := by
    change stokesBilinearQ2Q1DivergenceGauss (fun i => shift b + trapezoidPairVertex 0 e i)
        a sw rectangleSimpsonNode = _
    simpa only [one_smul] using hs
  rw [ht]
  exact trapezoidPair_localRows t0_mem e a seam i

private def cornerEquiv : Fin 4 ≃ LP :=
  Equiv.ofBijective quadrilateralVertexIndex (by decide)

private def corner (e : Fin 2) : Fin 4 → Fin 6 :=
  if e = 0 then ![0, 1, 4, 5] else ![1, 2, 3, 4]

private theorem corner_eq (e : Fin 2) (i : Fin 4) :
    trapezoidPairPressureLabel e (cornerEquiv i) = corner e i := by
  change corner e (cornerEquiv.symm (cornerEquiv i)) = _
  rw [Equiv.symm_apply_apply]

private theorem localInc (e : Fin 2) (k : Fin 3) (r : LV) :
    trapezoidPairVelocityIncidence e k r ↔
      (if k = 2 then some (localVelocity e true)
       else if k = e.castSucc then some (localVelocity e false) else none) = some r := Iff.rfl

private def row (e a : Fin 2) (k : Fin 3) (i : Fin 4) : ℝ :=
  if k = 2 then localRow 0 e true a i
  else if k = e.castSucc then localRow 0 e false a i else 0

open Classical in
private theorem cellContribution (b e a : Fin 2) (k : Fin 3) (p : Fin 6 → ℝ) :
    -(∑ r : LV, (∑ l : LP, p (trapezoidPairPressureLabel e l) * A (b, e) a l r) *
      (if trapezoidPairVelocityIncidence e k r then 1 else 0)) =
      ∑ i : Fin 4, p (corner e i) * row e a k i := by
  have hcorner (f : LP → ℝ) : ∑ r, f r = ∑ i : Fin 4, f (cornerEquiv i) :=
    (cornerEquiv.sum_comp f).symm
  simp only [hcorner, corner_eq, localInc, row]
  by_cases hs : k = 2
  · simp only [hs, ite_true, Option.some.injEq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show cornerEquiv i = quadrilateralVertexIndex i from rfl, A_local]
      ring
  · by_cases hc : k = e.castSucc
    · have hne : e.castSucc ≠ (2 : Fin 3) := by fin_cases e <;> decide
      simp only [hc, hne, ite_false, ite_true, Option.some.injEq, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [show cornerEquiv i = quadrilateralVertexIndex i from rfl, A_local]
        ring
    · simp [hs, hc]

private theorem row_kernel (p : Fin 6 → ℝ)
    (h : ∀ (a : Fin 2) (k : Fin 3), ∑ e : Fin 2, ∑ i : Fin 4,
      p (corner e i) * row e a k i = 0) :
    ∀ u, p u = p 1 := by
  have hS := h 1 2
  have hLy := h 1 0
  have hRy := h 1 1
  have hLx := h 0 0
  have hRx := h 0 1
  norm_num [Fin.sum_univ_succ, corner, row, localRow] at hS hLy hRy hLx hRx
  have h14 : p 4 = p 1 := by linarith only [hS]
  have h05 : p 5 = p 0 := by linarith only [hLy, h14]
  have h23 : p 3 = p 2 := by linarith only [hRy, h14]
  have h01 : p 0 = p 1 := by linarith only [hLx, h14, h05]
  have h21 : p 2 = p 1 := by linarith only [hRx, h14, h23]
  intro u
  fin_cases u
  · exact h01
  · rfl
  · exact h21
  · exact h23.trans h21
  · exact h14
  · exact h05.trans h01

private theorem row_zero (c : ℝ) (a : Fin 2) (k : Fin 3) :
    ∑ e : Fin 2, ∑ i : Fin 4, c * row e a k i = 0 := by
  fin_cases a <;> fin_cases k <;>
    norm_num [Fin.sum_univ_succ, row, localRow]
  ring

variable {D : Opens V} {M : PoissonConvexQuadrilateralMesh D I}
  (B : StokesQuadrilateralMacroelementBasis fourCellQuadPressureLabel
    fourCellQuadVelocityIncidence M)

private theorem basis_work (hvert : M.vertex = fourCellQuadVertex)
    (u : Fin 9) (a b : Fin 2) (k : Fin 3) :
    stokesPressureForm D (B.pressureBasis u) (B.velocityBasis (a, (b, k))) =
      ∑ e : Fin 2, ∑ i : Fin 4,
        (if u = rowLabel b (corner e i) then 1 else 0) * row e a k i := by
  classical
  simp only [B.pressureBasis_eq, B.velocityBasis_eq]
  rw [stokesBilinearMacroelement_pressureDivergence_eq_gauss
    (fun _ : Unit => M) (fun _ => B.pressureNode) (fun _ => B.velocityNode)
    fourCellQuadPressureLabel fourCellQuadVelocityIncidence sw_exact sw_nodes
    (fun _ => B.pressureIncidence) (fun _ => B.velocityIncidence) () a u (b, k)]
  simp only [hvert, Fintype.sum_prod_type, fourCellQuadPressureLabel,
    fourCellQuadVelocityIncidence]
  rw [Finset.sum_eq_single b]
  · simp only [true_and, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_neg_distrib]
    have hw := cellContribution b e a k (fun j => if u = rowLabel b j then 1 else 0)
    refine Eq.trans ?_ hw
    apply congrArg Neg.neg
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hu : u = rowLabel b (trapezoidPairPressureLabel e l) <;>
      simp only [hu, ite_true, ite_false, A]
  · intro j _ hj
    simp [hj]
  · simp

private theorem pressure_work (hvert : M.vertex = fourCellQuadVertex) (p : Fin 9 → ℝ)
    (a b : Fin 2) (k : Fin 3) :
    stokesPressureForm D (∑ u, p u • (B.pressureBasis u : StokesPressure D))
        (B.velocityBasis (a, (b, k))) =
      ∑ e : Fin 2, ∑ i : Fin 4, p (rowLabel b (corner e i)) * row e a k i := by
  let f : StokesPressure D →ₗ[ℝ] ℝ :=
    ((stokesPressureForm D).flip (B.velocityBasis (a, (b, k)) : StokesVelocity D)).toLinearMap
  change f (∑ u, p u • (B.pressureBasis u : StokesPressure D)) = _
  have hf (u : Fin 9) : f (B.pressureBasis u) =
      ∑ e : Fin 2, ∑ i : Fin 4,
        (if u = rowLabel b (corner e i) then 1 else 0) * row e a k i :=
    basis_work B hvert u a b k
  simp only [map_sum, map_smul, smul_eq_mul, hf, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private theorem sum_pressure_basis [IsFiniteMeasure (volume.restrict (D : Set V))] :
    ∑ u, (B.pressureBasis u : StokesPressure D) = stokesConstantPressure D := by
  let : Fintype M.q1Assembly.nodes := Fintype.ofFinite _
  simp only [B.pressureBasis_eq]
  rw [B.pressureNode.sum_comp, stokesQuadrilateralQ1NodalPressure_sum]

private theorem labels_cover (u : Fin 9) : ∃ b j, rowLabel b j = u := by
  fin_cases u <;> decide

private theorem block_kernel (p : Fin 9 → ℝ)
    (h : ∀ (a b : Fin 2) (k : Fin 3), ∑ e : Fin 2, ∑ i : Fin 4,
      p (rowLabel b (corner e i)) * row e a k i = 0) :
    ∀ u, p u = p 4 := by
  have hrow (b : Fin 2) := row_kernel (fun j => p (rowLabel b j)) (fun a k => h a b k)
  intro u
  obtain ⟨b, j, rfl⟩ := labels_cover u
  fin_cases b
  · exact (hrow 0 j).trans (hrow 0 4).symm
  · exact hrow 1 j

set_option maxHeartbeats 1300000 in
-- The two row kernels share the middle vertex of the common horizontal side.
/-- The physical pressure kernel of the four-cell block is exactly the constants.
The test uses the actual six selected nodal velocity hats in both components. -/
theorem fourCellQuad_macroelementStability
    [IsFiniteMeasure (volume.restrict (D : Set V))] (hvert : M.vertex = fourCellQuadVertex) :
    macroelementStability D B.velocitySpace B.pressureSpace := by
  rw [macroelementStability_iff]
  intro p
  constructor
  · rintro ⟨hp, hoff⟩
    let q : B.pressureSpace := ⟨p, hp⟩
    let z : Fin 9 → ℝ := B.pressureBasis.equivFun q
    have hq : ∑ u, z u • (B.pressureBasis u : StokesPressure D) = p := by
      have he := congrArg (fun p : B.pressureSpace => (p : StokesPressure D))
        (B.pressureBasis.sum_equivFun q)
      simpa only [Submodule.coe_sum, Submodule.coe_smul, z] using he
    have hc := block_kernel z (fun a b k => by
      rw [← pressure_work B hvert, hq]
      exact hoff (B.velocityBasis (a, (b, k))))
    refine ⟨z 4, ?_⟩
    calc
      z 4 • stokesConstantPressure D = ∑ u, z 4 • (B.pressureBasis u : StokesPressure D) := by
        rw [← Finset.smul_sum, sum_pressure_basis B]
      _ = ∑ u, z u • (B.pressureBasis u : StokesPressure D) :=
        Finset.sum_congr rfl fun u _ => by rw [hc u]
      _ = p := hq
  · rintro ⟨c, rfl⟩
    have hsum : c • stokesConstantPressure D =
        ∑ u, c • (B.pressureBasis u : StokesPressure D) := by
      rw [← sum_pressure_basis B, Finset.smul_sum]
    refine ⟨?_, ?_⟩
    · rw [hsum]
      exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ c (B.pressureBasis u).property
    · intro v
      let f : B.velocitySpace →ₗ[ℝ] ℝ :=
        (stokesPressureForm D (c • stokesConstantPressure D)).toLinearMap.comp
          B.velocitySpace.subtype
      have hf : f = 0 := B.velocityBasis.ext (fun ⟨a, b, k⟩ => by
        change stokesPressureForm D (c • stokesConstantPressure D)
          (B.velocityBasis (a, (b, k))) = 0
        rw [hsum, pressure_work B hvert]
        exact row_zero c a k)
      exact LinearMap.congr_fun hf v


section Geometry

open Chapter02 EuclideanSpace

private def halfSide (T : PoissonRectangle) (k : Fin 2) : ℝ :=
  (![T.width / 2, T.height / 2] : Fin 2 → ℝ) k

private theorem rectangleChart (T : PoissonRectangle) (x : V) (k : Fin 2) :
    quadrilateralElementMap T.vertex x k = T.center k + halfSide T k * x k := by
  have hx : x.ofLp = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  change (∑ j : Fin 4, quadrilateralShape j x.ofLp • T.vertex j) k = _
  rw [hx, Fin.sum_univ_four]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PoissonRectangle.vertex_apply]
  fin_cases k <;>
    norm_num [equation_1_26, quadrilateralVertexIndex, q1Axis, halfSide] <;> ring

private theorem rectangleCell (T : PoissonRectangle) :
    quadrilateralCell T.vertex = closure (T.cell : Set V) := by
  have hd (k : Fin 2) : 0 < halfSide T k := by
    fin_cases k
    · exact half_pos T.width_pos
    · exact half_pos T.height_pos
  have hl (k : Fin 2) : T.coordLower k = T.center k - halfSide T k := by
    fin_cases k <;> rfl
  have hu (k : Fin 2) : T.coordUpper k = T.center k + halfSide T k := by
    fin_cases k <;> rfl
  ext y
  rw [T.mem_closure_cell_iff_coords]
  constructor
  · rintro ⟨x, hx, rfl⟩ k
    rw [rectangleChart, hl, hu]
    have h := hx k
    change -1 ≤ x k ∧ x k ≤ 1 at h
    constructor
    · linarith only [mul_le_mul_of_nonneg_left h.1 (hd k).le]
    · linarith only [mul_le_mul_of_nonneg_left h.2 (hd k).le]
  · intro hy
    let x : V := WithLp.toLp 2 (fun k => (y k - T.center k) / halfSide T k)
    refine ⟨x, ?_, ?_⟩
    · intro k
      have h := hy k
      rw [hl, hu] at h
      change (y k - T.center k) / halfSide T k ∈ Icc (-1 : ℝ) 1
      exact ⟨(le_div_iff₀ (hd k)).mpr (by linarith [h.1]),
        (div_le_iff₀ (hd k)).mpr (by linarith [h.2])⟩
    · ext k
      rw [rectangleChart]
      change T.center k + halfSide T k * ((y k - T.center k) / halfSide T k) = y k
      rw [mul_comm (halfSide T k), div_mul_cancel₀ _ (hd k).ne']
      ring

private theorem rectangleSide (T : PoissonRectangle) (a : Fin 4) :
    T.edge a = segment ℝ (T.vertex a) (T.vertex (a + 1)) := by
  fin_cases a
  · rfl
  · rfl
  · exact segment_symm _ _ _
  · exact segment_symm _ _ _

private theorem rectangleSide_endpoints (T S : PoissonRectangle) (a b : Fin 4)
    (ha : T.vertex (PoissonRectangle.edgeStart a) = S.vertex (PoissonRectangle.edgeStart b))
    (hb : T.vertex (PoissonRectangle.edgeEnd a) = S.vertex (PoissonRectangle.edgeEnd b)) :
    (T.vertex a = S.vertex b ∧ T.vertex (a + 1) = S.vertex (b + 1)) ∨
      (T.vertex a = S.vertex (b + 1) ∧ T.vertex (a + 1) = S.vertex b) := by
  fin_cases a <;> fin_cases b <;>
    first | exact Or.inl ⟨ha, hb⟩ | exact Or.inl ⟨hb, ha⟩ |
      exact Or.inr ⟨ha, hb⟩ | exact Or.inr ⟨hb, ha⟩


private theorem rectangleVertices (T : PoissonRectangle) :
    T.vertex = ![WithLp.toLp 2 ![T.coordLower 0, T.coordLower 1],
      WithLp.toLp 2 ![T.coordLower 0, T.coordLower 1] + EuclideanSpace.single 0 T.width,
      WithLp.toLp 2 ![T.coordLower 0, T.coordLower 1] + EuclideanSpace.single 0 T.width +
        EuclideanSpace.single 1 T.height,
      WithLp.toLp 2 ![T.coordLower 0, T.coordLower 1] + EuclideanSpace.single 1 T.height] := by
  funext i
  ext k
  fin_cases i <;> fin_cases k <;>
    norm_num [PoissonRectangle.vertex_apply, quadrilateralVertexIndex, q1Axis,
      PoissonRectangle.coordLower, PiLp.add_apply, EuclideanSpace.single] <;> ring

private theorem rectangleStrictConvex (T : PoissonRectangle) :
    IsCyclicStrictConvexQuadrilateral T.vertex := by
  apply (isCyclicStrictConvexQuadrilateral_iff_corner_det_sign _).mpr
  refine Or.inl fun i => ?_
  rw [rectangleVertices T, quadrilateralJacobian_rectangle, Matrix.det_fin_two]
  change 0 < T.width / 2 * (T.height / 2) - 0 * 0
  rw [mul_zero, sub_zero]
  exact mul_pos (half_pos T.width_pos) (half_pos T.height_pos)

/-- An axis-aligned face-to-face rectangular partition is a fitted bilinear
quadrilateral mesh on the same regular open domain. -/
def PoissonRectanglePartition.toFittedQuadrilateralMesh {Ω : Opens V} {C : Type*} [Finite C]
    (R : PoissonRectanglePartition Ω C) (hF : R.FaceToFace)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) :
    PoissonConvexQuadrilateralMesh Ω C := by
  let : Fintype C := Fintype.ofFinite _
  have hc (c : C) : quadrilateralOpenCell (R.cells c).vertex = (R.cells c).cell := by
    apply Opens.ext
    change interior (quadrilateralCell (R.cells c).vertex) = _
    rw [rectangleCell, PoissonRectangle.regularOpen_cell]
  refine
    { vertex := fun c => (R.cells c).vertex
      strictConvex := fun c => rectangleStrictConvex (R.cells c)
      cell_le := fun c => hc c ▸ R.cell_le c
      closure_eq := by simp_rw [rectangleCell, R.closure_eq_iUnion_closedCells]
      cell_disjoint := ?_
      shared_faces := ?_
      boundary_faces := ?_ }
  · intro c d hcd
    rw [hc c, hc d]
    exact R.pairwise_disjoint hcd
  · intro c d hcd x hx
    have hh := hF c d hcd x (rectangleCell (R.cells c) ▸ hx.1)
      (rectangleCell (R.cells d) ▸ hx.2)
    rcases hh with h | ⟨a, b, ha, hb, hx⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, b, rectangleSide (R.cells c) a ▸ hx,
        rectangleSide_endpoints (R.cells c) (R.cells d) a b ha hb⟩
  · intro x hx
    have hΩ : interior (⋃ c, closure ((R.cells c).cell : Set V)) = (Ω : Set V) := by
      rw [← R.closure_eq_iUnion_closedCells, hreg]
    have hedge := R.diagonalMesh_frontier_eq_iUnion_boundarySides hF hΩ
    rw [hedge] at hx
    obtain ⟨⟨c, a⟩, he, hx⟩ := mem_iUnion₂.mp hx
    refine ⟨c, a, rectangleSide _ _ ▸ hx, ?_⟩
    rw [← rectangleSide, hedge]
    exact subset_iUnion₂_of_subset (c, a) he Subset.rfl

/-- The fitted quadrilateral chart of an axis-aligned rectangle agrees with
its physical affine chart. -/
theorem quadrilateralElementMap_rectangle_eq_linearPart (T : PoissonRectangle) (x : V) :
    quadrilateralElementMap T.vertex x = T.linearPart x + T.center := by
  ext k
  rw [rectangleChart, PiLp.add_apply, PoissonRectangle.linearPart_apply]
  change T.center k + halfSide T k * x k = halfSide T k * x k + T.center k
  exact add_comm _ _

/-- The closed fitted quadrilateral cell and the closed physical rectangle coincide. -/
theorem quadrilateralCell_rectangle_eq_closure (T : PoissonRectangle) :
    quadrilateralCell T.vertex = closure (T.cell : Set V) := rectangleCell T

private theorem one_pos_real : (0 : ℝ) < 1 := zero_lt_one

/-- The open square occupied by the four unit cells. -/
def fourCellQuadDomain : Opens V := poissonUniformSquareDomain 1 1

private def rectPartition : PoissonRectanglePartition fourCellQuadDomain I :=
  poissonUniformSquarePartition 1 one_pos_real

private theorem rectPartition_faces : rectPartition.FaceToFace :=
  (poissonUniformSquareMesh 1 one_pos_real).mesh.meet

private def squareRectangle : PoissonRectangle where
  center := WithLp.toLp 2 ![1, 1]
  width := 2
  height := 2
  width_pos := by norm_num
  height_pos := by norm_num

private theorem domain_eq_rectangle : fourCellQuadDomain = squareRectangle.cell := by
  apply Opens.ext
  ext x
  change x ∈ (poissonUniformSquareDomain 1 1 : Set V) ↔ x ∈ (squareRectangle.cell : Set V)
  rw [poissonUniformSquareDomain, EuclideanSpace.mem_rect, squareRectangle.mem_cell_iff_coords,
    Fin.forall_fin_two]
  norm_num [squareRectangle, PoissonRectangle.coordLower, PoissonRectangle.coordUpper]
  exact and_assoc.symm

private theorem rectPartition_boundary :
    interior (⋃ e, closure ((rectPartition.cells e).cell : Set V)) =
      (fourCellQuadDomain : Set V) := by
  rw [← rectPartition.closure_eq_iUnion_closedCells, domain_eq_rectangle]
  exact squareRectangle.regularOpen_cell

private theorem blockVertex (e : I) (i : Fin 4) :
    (rectPartition.cells e.swap).vertex i = fourCellQuadVertex e i := by
  ext k
  rw [PoissonRectangle.vertex_apply]
  rcases e with ⟨b, e⟩
  fin_cases k
  · fin_cases e <;> fin_cases i <;>
      norm_num [rectPartition, poissonUniformSquarePartition, poissonUniformSquareCell,
        quadrilateralVertexIndex, q1Axis, fourCellQuadVertex, shift, PiLp.add_apply] <;> ring_nf
    · change (0 : ℝ) = 1 + (-1)
      norm_num
    · change (-1 : ℝ) + 1 = 0
      norm_num
    · change (-1 : ℝ) + 1 = 0
      norm_num
    · change (0 : ℝ) = 1 + (-1)
      norm_num
    · rfl
    · change (2 : ℝ) = 1 + (0 + 1)
      norm_num
    · change (2 : ℝ) = 1 + (0 + 1)
      norm_num
    · rfl
  · fin_cases i <;>
      norm_num [rectPartition, poissonUniformSquarePartition, poissonUniformSquareCell,
        quadrilateralVertexIndex, q1Axis, fourCellQuadVertex, shift, PiLp.add_apply] <;> ring_nf
    · rfl
    · rfl
    · change (1 : ℝ) + b.val = (b.val : ℝ) + (1 + 0 * _)
      ring
    · change (1 : ℝ) + b.val = (b.val : ℝ) + (1 + 0 * _)
      ring

private theorem block_convex (e : I) :
    IsCyclicStrictConvexQuadrilateral (fourCellQuadVertex e) := by
  apply (isCyclicStrictConvexQuadrilateral_iff_corner_det_sign _).mpr
  refine Or.inl fun i => ?_
  have h := trapezoidPair_jacobian_margin t0_mem e.2
    (quadrilateralReferenceVertex_mem_cell i)
  have he : fourCellQuadVertex e = fun j => shift e.1 + (1 : ℝ) • trapezoidPairVertex 0 e.2 j := by
    funext j
    rw [one_smul]
    rfl
  rw [he, quadrilateralJacobian_similarity, one_smul]
  exact (by norm_num : (0 : ℝ) < 1 / 8).trans_le h

private theorem blockCell (e : I) :
    quadrilateralCell (fourCellQuadVertex e) =
      closure ((rectPartition.cells e.swap).cell : Set V) := by
  rw [← show (rectPartition.cells e.swap).vertex = fourCellQuadVertex e from funext (blockVertex e)]
  exact rectangleCell _

private theorem blockOpenCell (e : I) :
    quadrilateralOpenCell (fourCellQuadVertex e) = (rectPartition.cells e.swap).cell := by
  apply Opens.ext
  change interior (quadrilateralCell (fourCellQuadVertex e)) = _
  rw [blockCell, PoissonRectangle.regularOpen_cell]

/-- The reference block is an actual fitted face-to-face quadrilateral mesh. -/
def fourCellQuadMesh : PoissonConvexQuadrilateralMesh fourCellQuadDomain I where
  vertex := fourCellQuadVertex
  strictConvex := block_convex
  cell_le e := blockOpenCell e ▸ rectPartition.cell_le e.swap
  closure_eq := by
    simp_rw [blockCell, rectPartition.closure_eq_iUnion_closedCells]
    ext x
    simp only [mem_iUnion]
    constructor <;> rintro ⟨e, he⟩ <;> exact ⟨e.swap, he⟩
  cell_disjoint e f hef := by
    change Disjoint (quadrilateralOpenCell (fourCellQuadVertex e) : Set V)
      (quadrilateralOpenCell (fourCellQuadVertex f) : Set V)
    rw [blockOpenCell, blockOpenCell]
    exact rectPartition.pairwise_disjoint (fun h => hef (Prod.swap_injective h))
  shared_faces := by
    intro e f hef x hx
    have he := blockCell e ▸ hx.1
    have hf := blockCell f ▸ hx.2
    rcases rectPartition_faces e.swap f.swap (fun h => hef (Prod.swap_injective h)) x he hf with
      ⟨a, b, ha, hb⟩ | ⟨a, b, ha, hb, hs⟩
    · exact Or.inl ⟨a, b, ha.trans (blockVertex e a), hb.trans (blockVertex f b)⟩
    · rw [rectangleSide, blockVertex, blockVertex] at hs
      have hend := rectangleSide_endpoints _ _ a b ha hb
      simp only [blockVertex] at hend
      exact Or.inr ⟨a, b, hs, hend⟩
  boundary_faces := by
    intro x hx
    have hu := rectPartition.diagonalMesh_frontier_eq_iUnion_boundarySides
      rectPartition_faces rectPartition_boundary
    rw [hu] at hx
    obtain ⟨⟨e, a⟩, he, hx⟩ := mem_iUnion₂.mp hx
    have hs := rectangleSide (rectPartition.cells e) a
    rw [show (rectPartition.cells e).vertex = fourCellQuadVertex e.swap from
      funext (blockVertex e.swap)] at hs
    refine ⟨e.swap, a, hs ▸ hx, ?_⟩
    rw [← hs, hu]
    exact subset_iUnion₂_of_subset (e, a) he (Subset.rfl)

end Geometry


section Nodes

open Chapter02 SobolevMultiIndex

local notation "P" => fourCellQuadMesh
local notation "H" => SobolevEuclidean 2 1 2 fourCellQuadDomain

private theorem blockChart (e : I) (x : V) (k : Fin 2) :
    quadrilateralElementMap ((P).vertex e) x k =
      (if k = 0 then (e.2.val : ℝ) else (e.1.val : ℝ)) + (1 + x k) / 2 := by
  change quadrilateralElementMap (fourCellQuadVertex e) x k = _
  rw [← funext (blockVertex e), rectangleChart]
  fin_cases k <;>
    norm_num [halfSide, rectPartition, poissonUniformSquarePartition, poissonUniformSquareCell] <;>
    ring

private def pPoint (u : Fin 9) : V :=
  WithLp.toLp 2 ![((u.val % 3 : ℕ) : ℝ), ((u.val / 3 : ℕ) : ℝ)]

private theorem q1Node_point (e : I) (i : Fin 4) :
    ((P).q1Assembly.nodeIndex e (cornerEquiv i) : V) = pPoint (rowLabel e.1 (corner e.2 i)) := by
  change quadrilateralElementMap ((P).vertex e)
    (poissonReferenceTensorNode _ (cornerEquiv i)) = _
  rw [PoissonRectangleNodalGrid.evenlySpaced_one_axis]
  change quadrilateralElementMap ((P).vertex e) (quadrilateralReferenceVertex i) = _
  ext k
  rw [blockChart]
  rcases e with ⟨b, e⟩
  fin_cases b <;> fin_cases e <;> fin_cases i <;> fin_cases k <;>
    norm_num [pPoint, rowLabel, corner, quadrilateralReferenceVertex,
      quadrilateralVertexIndex, q1Axis]

private theorem pPoint_inj : Function.Injective pPoint := by
  intro u v h
  have hx : u.val % 3 = v.val % 3 := by
    have he : ((u.val % 3 : ℕ) : ℝ) = ((v.val % 3 : ℕ) : ℝ) :=
      congrArg (fun x : V => x 0) h
    exact_mod_cast he
  have hy : u.val / 3 = v.val / 3 := by
    have he : ((u.val / 3 : ℕ) : ℝ) = ((v.val / 3 : ℕ) : ℝ) :=
      congrArg (fun x : V => x 1) h
    exact_mod_cast he
  apply Fin.ext
  calc
    u.val = u.val % 3 + 3 * (u.val / 3) := (Nat.mod_add_div _ _).symm
    _ = v.val % 3 + 3 * (v.val / 3) := by rw [hx, hy]
    _ = v.val := Nat.mod_add_div _ _

private theorem pPoint_isNode (u : Fin 9) : pPoint u ∈ (P).q1Assembly.nodes := by
  obtain ⟨b, j, rfl⟩ := labels_cover u
  have hcorner (k : Fin 6) : ∃ e i, corner e i = k := by
    fin_cases k <;> decide
  obtain ⟨e, i, rfl⟩ := hcorner j
  exact ⟨((b, e), cornerEquiv i), q1Node_point (b, e) i⟩

private def pNodeEquiv : Fin 9 ≃ (P).q1Assembly.nodes :=
  Equiv.ofBijective (fun u => ⟨pPoint u, pPoint_isNode u⟩) ⟨
    fun _ _ h => pPoint_inj (congrArg Subtype.val h), by
      rintro ⟨_, ⟨⟨e, r⟩, rfl⟩⟩
      obtain ⟨i, rfl⟩ := cornerEquiv.surjective r
      exact ⟨rowLabel e.1 (corner e.2 i), Subtype.ext (q1Node_point e i).symm⟩⟩

private theorem pIncidence (e : I) (r : LP) :
    (P).q1Assembly.nodeIndex e r = pNodeEquiv (fourCellQuadPressureLabel e r) := by
  obtain ⟨i, rfl⟩ := cornerEquiv.surjective r
  apply Subtype.ext
  exact (q1Node_point e i).trans (by
    change pPoint (rowLabel e.1 (corner e.2 i)) =
      pPoint (rowLabel e.1 (trapezoidPairPressureLabel e.2 (cornerEquiv i)))
    rw [corner_eq])

private def vX (k : Fin 3) : ℝ := ![(1/2 : ℝ), 3/2, 1] k

private def vPoint (u : Fin 2 × Fin 3) : V :=
  WithLp.toLp 2 ![vX u.2, (u.1.val : ℝ) + 1 / 2]

private theorem q2Node_coord (e : I) (r : LV) (k : Fin 2) :
    ((P).q2Assembly.nodeIndex e r : V) k =
      (if k = 0 then (e.2.val : ℝ) else (e.1.val : ℝ)) + (1 + q2Axis (r k)) / 2 := by
  change quadrilateralElementMap ((P).vertex e)
    (WithLp.toLp 2 (fun j => (PoissonRectangleNodalGrid.evenlySpaced (k := 2)
      (by decide)).axis (r j))) k = _
  rw [PoissonRectangleNodalGrid.evenlySpaced_two_axis, blockChart]

private theorem vPoint_isNode (u : Fin 2 × Fin 3) : vPoint u ∈ (P).q2Assembly.nodes := by
  rcases u with ⟨b, k⟩
  fin_cases k
  · refine ⟨((b, 0), ![1, 1]), ?_⟩
    ext j
    exact (q2Node_coord (b, 0) ![1, 1] j).trans (by
      fin_cases j <;> norm_num [vPoint, vX, q2Axis])
  · refine ⟨((b, 1), ![1, 1]), ?_⟩
    ext j
    exact (q2Node_coord (b, 1) ![1, 1] j).trans (by
      fin_cases j <;> norm_num [vPoint, vX, q2Axis])
  · refine ⟨((b, 0), ![2, 1]), ?_⟩
    ext j
    exact (q2Node_coord (b, 0) ![2, 1] j).trans (by
      fin_cases j <;> norm_num [vPoint, vX, q2Axis])

private def vNode : (Fin 2 × Fin 3) ↪ (P).q2Assembly.nodes :=
  ⟨fun u => ⟨vPoint u, vPoint_isNode u⟩, by
    rintro ⟨b, k⟩ ⟨b', k'⟩ h
    have hx : vX k = vX k' :=
      congrArg (fun z : (P).q2Assembly.nodes => (z : V) 0) h
    have hy : (b.val : ℝ) + 1 / 2 = (b'.val : ℝ) + 1 / 2 :=
      congrArg (fun z : (P).q2Assembly.nodes => (z : V) 1) h
    apply Prod.ext
    · apply Fin.ext
      exact_mod_cast (add_right_cancel hy)
    · fin_cases k <;> fin_cases k' <;> try rfl
      all_goals norm_num [vX] at hx⟩

private theorem vIncidence (e : I) (u : Fin 2 × Fin 3) (r : LV) :
    vNode u = (P).q2Assembly.nodeIndex e r ↔ fourCellQuadVelocityIncidence e u r := by
  rw [Subtype.ext_iff]
  constructor
  · intro h
    have hx := congrArg (fun x : V => x 0) h
    have hy := congrArg (fun x : V => x 1) h
    change vPoint u 0 = ((P).q2Assembly.nodeIndex e r : V) 0 at hx
    change vPoint u 1 = ((P).q2Assembly.nodeIndex e r : V) 1 at hy
    rw [q2Node_coord] at hx hy
    have hy' : e.1 = u.1 ∧ r 1 = 1 := by
      rcases e with ⟨b, e⟩
      rcases u with ⟨b', k⟩
      revert hy
      generalize r 1 = j
      fin_cases b <;> fin_cases b' <;> fin_cases j <;>
        norm_num [vPoint, q2Axis]
    refine ⟨hy'.1, ?_⟩
    rw [localInc]
    have hr : r = ![r 0, r 1] := by
      funext j
      fin_cases j <;> rfl
    have hloc : (if u.2 = 2 then some (localVelocity e.2 true)
        else if u.2 = e.2.castSucc then some (localVelocity e.2 false) else none) =
        some ![r 0, 1] := by
      rcases e with ⟨b, e⟩
      rcases u with ⟨b', k⟩
      revert hx
      generalize r 0 = j
      fin_cases e <;> fin_cases k <;> fin_cases j <;>
        norm_num [vPoint, vX, q2Axis, localVelocity]
    exact hloc.trans (by rw [← hy'.2, ← hr])
  · rintro ⟨hrow, h⟩
    rw [localInc] at h
    rcases e with ⟨b, e⟩
    rcases u with ⟨b', k⟩
    change b = b' at hrow
    subst b'
    have he (r : LV) : (vNode (b, k) : V) = ((P).q2Assembly.nodeIndex (b, e) r : V) ↔
      vPoint (b, k) 0 = (e.val : ℝ) + (1 + q2Axis (r 0)) / 2 ∧
      vPoint (b, k) 1 = (b.val : ℝ) + (1 + q2Axis (r 1)) / 2 := by
      constructor
      · intro h
        exact ⟨(congrArg (fun x : V => x 0) h).trans (q2Node_coord (b, e) r 0),
          (congrArg (fun x : V => x 1) h).trans (q2Node_coord (b, e) r 1)⟩
      · intro h
        ext j
        rw [q2Node_coord]
        fin_cases j
        · exact h.1
        · exact h.2
    rw [he]
    fin_cases e <;> fin_cases k <;> norm_num [localVelocity] at h
    all_goals subst r
    all_goals norm_num [vPoint, vX, q2Axis]

end Nodes

section Spaces

open SobolevMultiIndex

local notation "P" => fourCellQuadMesh
local notation "H" => SobolevEuclidean 2 1 2 fourCellQuadDomain
local notation "U" => StokesVelocity fourCellQuadDomain

private theorem nodal_independent {Ω : Opens V} {C S R : Type*}
    [Finite C] [Finite S] [Fintype R]
    {part : AffineCellPartition Ω C S} (E : AffineNodalAssembly part R) :
    LinearIndependent ℝ (fun z : E.nodes =>
      E.sobolevInterpolate (by decide : 2 ≤ 2) 2 (E.nodeData (Pi.basisFun ℝ E.nodes z))) := by
  let : Fintype E.nodes := Fintype.ofFinite _
  let lin := (E.sobolevInterpolate (by decide : 2 ≤ 2) 2).comp E.nodeData
  have hinj : Function.Injective lin := by
    intro a b hab
    have he := (E.sobolevInterpolate_eq_iff_eqOn_nodes (by decide) 2 _ _).mp hab
    funext z
    exact (E.nodeData_at a z).symm.trans ((he z.property).trans (E.nodeData_at b z))
  exact (Pi.basisFun ℝ E.nodes).linearIndependent.map' lin (LinearMap.ker_eq_bot.mpr hinj)

private theorem pHat_independent :
    LinearIndependent ℝ (fun z : (P).q1Assembly.nodes =>
      stokesQuadrilateralQ1NodalPressure P z) := by
  let f := fnL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 fourCellQuadDomain volume
  have hinj : Function.Injective f := fnL_injective
  exact (nodal_independent (P).q1Assembly).map' f.toLinearMap (LinearMap.ker_eq_bot.mpr hinj)

private def vHat (ak : Fin 2 × (Fin 2 × Fin 3)) : U :=
  PiLp.single 2 ak.1 (stokesQuadrilateralQ2NodalVelocity P (vNode ak.2))

private theorem vHat_independent : LinearIndependent ℝ vHat := by
  have hs : LinearIndependent ℝ (fun k : Fin 2 × Fin 3 =>
      stokesQuadrilateralQ2NodalVelocity P (vNode k)) :=
    (nodal_independent (P).q2Assembly).comp _ vNode.injective
  exact (PiLp.linearIndependent_single 2 ℝ (fun (_ : Fin 2) k =>
    stokesQuadrilateralQ2NodalVelocity P (vNode k)) (fun _ => hs)).comp
      (fun ak : Fin 2 × (Fin 2 × Fin 3) => Sigma.mk ak.1 ak.2) (fun x y h =>
        Prod.ext (congrArg Sigma.fst h) (congrArg (fun z : Σ _ : Fin 2, Fin 2 × Fin 3 => z.2) h))

set_option maxHeartbeats 800000 in
-- The nodal and assembled submodule indices agree by their physical coordinates.
/-- The nine physical pressure hats and six selected scalar velocity hats
on the fitted block. -/
def fourCellQuadBasis :
    StokesQuadrilateralMacroelementBasis fourCellQuadPressureLabel
      fourCellQuadVelocityIncidence P where
  pressureNode := pNodeEquiv
  velocityNode := vNode
  pressureSpace := Submodule.span ℝ
    (range fun j => stokesQuadrilateralQ1NodalPressure P (pNodeEquiv j))
  velocitySpace := Submodule.span ℝ (range vHat)
  pressureBasis := Module.Basis.span (pHat_independent.comp _ pNodeEquiv.injective)
  velocityBasis := Module.Basis.span vHat_independent
  pressureIncidence := pIncidence
  velocityIncidence := vIncidence
  pressureBasis_eq := fun _ => Module.Basis.coe_span_apply _ _
  velocityBasis_eq := fun _ _ => Module.Basis.coe_span_apply _ _

private theorem node_inside (u : Fin 2 × Fin 3) : vPoint u ∈ fourCellQuadDomain := by
  rw [domain_eq_rectangle]
  apply (squareRectangle.mem_cell_iff_coords _).2
  intro k
  rcases u with ⟨b, j⟩
  fin_cases b <;> fin_cases j <;> fin_cases k <;>
    norm_num [squareRectangle, PoissonRectangle.coordLower, PoissonRectangle.coordUpper, vPoint, vX]

private theorem vHat_zero (ak : Fin 2 × (Fin 2 × Fin 3)) :
    vHat ak ∈ stokesZeroBoundaryVelocity fourCellQuadDomain := by
  classical
  let E := (P).q2Assembly
  let z : E.nodes := vNode ak.2
  have hz : (z : V) ∉ frontier (fourCellQuadDomain : Set V) := by
    intro h
    rw [frontier, fourCellQuadDomain.isOpen.interior_eq] at h
    exact h.2 (node_inside ak.2)
  let zf : E.freeNodes := ⟨z, z.property, hz⟩
  have hhat : stokesQuadrilateralQ2NodalVelocity P z =
      (E.basis (by decide) zf).val.val := by
    change E.sobolevInterpolate (by decide) 2 (E.nodeData (Pi.basisFun ℝ E.nodes z)) =
      (E.basis (by decide) zf).val.val
    rw [E.basis_apply, ← E.sobolevInterpolate_freeData]
    apply E.sobolevInterpolate_eq_of_node_eq
    intro x hx
    let xn : E.nodes := ⟨x, hx⟩
    rw [show x = (xn : V) from rfl, E.nodeData_at, Pi.basisFun_apply]
    by_cases hf : x ∈ E.freeNodes
    · let xf : E.freeNodes := ⟨x, hf⟩
      have he : xn = z ↔ xf = zf := by
        simp only [Subtype.ext_iff]
        rfl
      rw [show (xn : V) = (xf : V) from rfl, E.freeData_at]
      by_cases hh : xn = z
      · rw [hh, he.mp hh, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hh, Pi.single_eq_of_ne (mt he.mpr hh)]
    · have hne : xn ≠ z := by
        intro hh
        have he : x = (zf : V) := congrArg (fun w : E.nodes => (w : V)) hh
        exact hf (he.symm ▸ zf.property)
      rw [E.freeData_eqOn_zero _ hf, Pi.single_eq_of_ne hne]
      rfl
  change (PiLp.single 2 ak.1 (stokesQuadrilateralQ2NodalVelocity P z) : U) ∈ _
  rw [hhat]
  intro j
  by_cases hj : j = ak.1
  · subst j
    rw [PiLp.single_eq_same]
    exact (E.basis (by decide) zf).val.property
  · rw [PiLp.single_eq_of_ne 2 hj]
    exact Submodule.zero_mem _

/-- The fully realized enclosed four-cell reference shape, including its physical Sobolev spaces. -/
def fourCellQuadEnclosed : EnclosedQuadrilateralMacroelement fourCellQuadPressureLabel
    fourCellQuadVelocityIncidence where
  domain := fourCellQuadDomain
  finiteVolume :=
    isFiniteMeasure_restrict.mpr ((P).partition.bounded.measure_lt_top (μ := volume)).ne
  mesh := P
  basis := fourCellQuadBasis
  homogeneous := Submodule.span_le.mpr (by rintro _ ⟨ak, rfl⟩; exact vHat_zero ak)

/-- The actual fitted two-by-two reference patch supplies a stable vertex center. -/
theorem fourCellQuadEnclosed_stable :
    let _ : IsFiniteMeasure (volume.restrict (fourCellQuadDomain : Set V)) :=
      fourCellQuadEnclosed.finiteVolume
    macroelementStability fourCellQuadDomain fourCellQuadBasis.velocitySpace
      fourCellQuadBasis.pressureSpace := by
  let : IsFiniteMeasure (volume.restrict (fourCellQuadDomain : Set V)) :=
    fourCellQuadEnclosed.finiteVolume
  exact fourCellQuad_macroelementStability fourCellQuadBasis rfl

/-- One physical pressure-test constant works throughout a full fitted vertex
neighborhood of the actual four-cell reference patch. -/
theorem fourCellQuad_uniform_localDivergenceTest_near :
    ∃ r > 0, ∃ β > 0, ∀ N : EnclosedQuadrilateralMacroelement fourCellQuadPressureLabel
        fourCellQuadVelocityIncidence,
      dist N.mesh.vertex fourCellQuadVertex < r →
        let _ := N.finiteVolume
        ∀ p : ↥(N.basis.pressureSpace ⊓ stokesMeanZeroPressure N.domain),
          ∃ v : N.basis.velocitySpace,
            stokesVelocityGradientNorm (v : StokesVelocity N.domain) ≤ ‖p‖ ∧
              β * ‖p‖ ^ 2 ≤ stokesPressureForm N.domain (p : StokesPressure N.domain) v :=
  fourCellQuadEnclosed.exists_vertexBall_uniform_localDivergenceTest fourCellQuadEnclosed_stable

end Spaces

end
end ElmanSilvesterWathen.Chapter03
