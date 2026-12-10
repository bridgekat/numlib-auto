/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.SquareConditionAsymptotics
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PlanarStiffness

/-!
# Elman, Silvester and Wathen, Chapter 2: Physical square-grid stiffness and the tensor stencil

The physical cell energy is transferred to the unit-interval mass and stiffness factors in Problem
1.37 of [elman2014finite]. Opposite scale factors cancel on a square.
-/

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Matrix MeasureTheory Set TopologicalSpace EuclideanSpace
open scoped Matrix Kronecker

noncomputable section

local notation "V" => FlowSpace 2

/-- Tensor corner order on the four cyclic reference corner slots. -/
def poissonSquareCorner : Fin 4 ≃ (Fin 2 × Fin 2) :=
  Equiv.ofBijective (fun i => (quadrilateralVertexIndex i 0, quadrilateralVertexIndex i 1))
    (by decide)

/-- The derivative of the unit interval nodal hat in one coordinate. -/
def rectangleAxisSlope (i : Fin 2) : ℝ := if i = 0 then -1 else 1

/-- The unit-interval nodal hat is affine on the element. -/
theorem poissonUnitIntervalHat_affine (i : Fin 2) (t : ℝ) :
    poissonUnitIntervalHat i t = (if i = 0 then 1 else 0) + rectangleAxisSlope i * t := rfl

/-- The affine nodal hat on the interval of width `w` centered at `c`. -/
def rectangleAxisHat (i : Fin 2) (c w t : ℝ) : ℝ :=
  poissonUnitIntervalHat i ((t - (c - w / 2)) / w)

/-- The affine interval nodal hat is continuous. -/
theorem rectangleAxisHat_continuous (i : Fin 2) (c w : ℝ) :
    Continuous (rectangleAxisHat i c w) := by
  change Continuous (fun t : ℝ =>
    (if i = 0 then 1 else 0) + rectangleAxisSlope i * ((t - (c - w / 2)) / w))
  fun_prop

/-- An interval hat composed with a coordinate projection has the
corresponding coordinate derivative in any Euclidean dimension. -/
theorem rectangleAxisHat_hasFDerivAt {d : ℕ} (i : Fin 2) (c w : ℝ)
    (k : Fin d) (x : FlowSpace d) :
    HasFDerivAt (𝕜 := ℝ) (fun y : FlowSpace d => rectangleAxisHat i c w (y k))
      ((rectangleAxisSlope i / w) • (EuclideanSpace.proj k : FlowSpace d →L[ℝ] ℝ)) x := by
  let P : FlowSpace d →L[ℝ] ℝ := EuclideanSpace.proj k
  have ht : HasFDerivAt (𝕜 := ℝ) (fun y : FlowSpace d => P y - (c - w / 2)) P x :=
    P.hasFDerivAt.sub_const _
  have hd := ((ht.const_mul w⁻¹).const_mul (rectangleAxisSlope i)).const_add
    (if i = 0 then 1 else 0)
  convert hd using 1
  · funext y
    simp [rectangleAxisHat, poissonUnitIntervalHat_affine, P, div_eq_inv_mul]
  · simp [P, div_eq_inv_mul, smul_smul, mul_comm]

private theorem rectangle_inv_coord (R : PoissonRectangle) (x : V) (k : Fin 2) :
    R.linearPart.symm (x - R.center) k =
      (x k - R.center k) / (![R.width / 2, R.height / 2] : Fin 2 → ℝ) k := by
  have h := congrArg (fun y : V => y k)
    (R.linearPart.apply_symm_apply (x - R.center))
  change R.linearPart (R.linearPart.symm (x - R.center)) k = _ at h
  rw [PoissonRectangle.linearPart_apply, PiLp.sub_apply] at h
  have hn : (![R.width / 2, R.height / 2] : Fin 2 → ℝ) k ≠ 0 := by
    fin_cases k
    · exact div_ne_zero R.width_pos.ne' (by norm_num)
    · exact div_ne_zero R.height_pos.ne' (by norm_num)
  exact (eq_div_iff hn).2 ((mul_comm _ _).trans h)

/-- The physical rectangle shape function factors into the two interval hats. -/
theorem rectangleQ1Shape_eq_product (R : PoissonRectangle) (i : Fin 4) :
    rectangleQ1Shape R i = fun x : V =>
      rectangleAxisHat (poissonSquareCorner i).1 (R.center 0) R.width (x 0) *
      rectangleAxisHat (poissonSquareCorner i).2 (R.center 1) R.height (x 1) := by
  funext x
  let y := R.linearPart.symm (x - R.center)
  have hy : (fun k => y k) = ![y 0, y 1] := by
    funext k
    fin_cases k <;> rfl
  rw [rectangleQ1Shape, hy, equation_1_26]
  have h₀ : y 0 = (x 0 - R.center 0) / (R.width / 2) := rectangle_inv_coord R x 0
  have h₁ : y 1 = (x 1 - R.center 1) / (R.height / 2) := rectangle_inv_coord R x 1
  rw [h₀, h₁]
  fin_cases i <;>
    simp [poissonSquareCorner, quadrilateralVertexIndex, rectangleAxisHat,
      poissonUnitIntervalHat_affine, rectangleAxisSlope] <;>
    field_simp [R.width_pos.ne', R.height_pos.ne'] <;> ring

/-- The two Cartesian derivatives of a physical rectangle shape function. -/
theorem rectangleQ1Shape_partials (R : PoissonRectangle) (i : Fin 4) (x : V) :
    fderiv ℝ (rectangleQ1Shape R i) x (EuclideanSpace.single 0 1) =
      (rectangleAxisSlope (poissonSquareCorner i).1 / R.width) *
        rectangleAxisHat (poissonSquareCorner i).2 (R.center 1) R.height (x 1) ∧
    fderiv ℝ (rectangleQ1Shape R i) x (EuclideanSpace.single 1 1) =
      rectangleAxisHat (poissonSquareCorner i).1 (R.center 0) R.width (x 0) *
        (rectangleAxisSlope (poissonSquareCorner i).2 / R.height) := by
  let u (y : V) := rectangleAxisHat (poissonSquareCorner i).1 (R.center 0) R.width (y 0)
  let v (y : V) := rectangleAxisHat (poissonSquareCorner i).2 (R.center 1) R.height (y 1)
  have hs : rectangleQ1Shape R i = u * v := rectangleQ1Shape_eq_product R i
  rw [hs]
  have h₀ := rectangleAxisHat_hasFDerivAt (poissonSquareCorner i).1 (R.center 0) R.width 0 x
  have h₁ := rectangleAxisHat_hasFDerivAt (poissonSquareCorner i).2 (R.center 1) R.height 1 x
  have hd := (h₀.mul h₁).fderiv
  change fderiv ℝ (u * v) x = _ at hd
  rw [hd]
  constructor <;> simp [EuclideanSpace.single, mul_comm]

/-- The integral of a coordinate product on a rectangle factors into interval integrals. -/
theorem rectangle_integral_product (R : PoissonRectangle) (f g : ℝ → ℝ) :
    (∫ x in (R.cell : Set V), f (x 0) * g (x 1)) =
      (∫ x in R.center 0 - R.width / 2..R.center 0 + R.width / 2, f x) *
      (∫ y in R.center 1 - R.height / 2..R.center 1 + R.height / 2, g y) := by
  let e₀ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  let e := e₀.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  let I := Ioo (R.center 0 - R.width / 2) (R.center 0 + R.width / 2)
  let J := Ioo (R.center 1 - R.height / 2) (R.center 1 + R.height / 2)
  have hp : MeasurePreserving e (volume : Measure V) (volume : Measure (ℝ × ℝ)) :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have he : (R.cell : Set V) = e ⁻¹' (I ×ˢ J) := by
    ext x
    change x ∈ (R.cell : Set V) ↔ (x 0 ∈ I ∧ x 1 ∈ J)
    rw [PoissonRectangle.cell, EuclideanSpace.mem_rect]
    simp only [I, J, Set.mem_Ioo, and_assoc]
  rw [he]
  refine (hp.setIntegral_preimage_emb e.measurableEmbedding
    (fun z : ℝ × ℝ => f z.1 * g z.2) (I ×ˢ J)).trans ?_
  rw [Measure.volume_eq_prod,
    setIntegral_prod_mul, intervalIntegral.integral_of_le, intervalIntegral.integral_of_le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  · linarith [R.height_pos]
  · linarith [R.width_pos]

/-- The interval mass entry scales by its physical width. -/
theorem rectangleAxisHat_mass (i j : Fin 2) (c w : ℝ) (hw : 0 < w) :
    (∫ x in c - w / 2..c + w / 2, rectangleAxisHat i c w x * rectangleAxisHat j c w x) =
      w * symmTridiagonalToeplitz 2 (1 / 6) (1 / 3) i j := by
  let F (x : ℝ) := poissonUnitIntervalHat i x * poissonUnitIntervalHat j x
  change (∫ x in c - w / 2..c + w / 2, F ((x - (c - w / 2)) / w)) = _
  rw [show (∫ x in c - w / 2..c + w / 2, F ((x - (c - w / 2)) / w)) =
      ∫ x in (c - w / 2) - (c - w / 2)..(c + w / 2) - (c - w / 2), F (x / w)
    from intervalIntegral.integral_comp_sub_right (fun x => F (x / w)) _]
  rw [sub_self, show c + w / 2 - (c - w / 2) = w by ring,
    intervalIntegral.integral_comp_div F hw.ne', zero_div, div_self hw.ne', smul_eq_mul]
  exact congrArg (w * ·) (poissonUnitIntervalHat_mass i j)

/-- The products of the unit-interval endpoint slopes are the normalized
interval stiffness entries. -/
theorem rectangleAxisSlope_mul (i j : Fin 2) :
    rectangleAxisSlope i * rectangleAxisSlope j = symmTridiagonalToeplitz 2 (-1) 1 i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [rectangleAxisSlope, symmTridiagonalToeplitz_apply', Fin.val_zero, Fin.val_one]

/-- A globally continuous scalar function is integrable over a bounded physical rectangle. -/
theorem integrableOn_rectangle (R : PoissonRectangle) {f : V → ℝ} (hf : Continuous f) :
    IntegrableOn f (R.cell : Set V) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    (EuclideanSpace.rect_subset_closedBall _ _ _ _)

/-- The two normalized tensor contributions to a rectangular cell stiffness
entry carry the exact aspect factors $h_y/h_x$ and $h_x/h_y$. -/
theorem rectangleQ1Stiffness_tensor (R : PoissonRectangle) (i j : Fin 4) :
    let K := symmTridiagonalToeplitz 2 (-1) 1
    let M := symmTridiagonalToeplitz 2 (1 / 6) (1 / 3)
    rectangleQ1Stiffness R i j =
      (R.height / R.width) * (K ⊗ₖ M) (poissonSquareCorner i) (poissonSquareCorner j) +
      (R.width / R.height) * (M ⊗ₖ K) (poissonSquareCorner i) (poissonSquareCorner j) := by
  dsimp only
  let a := poissonSquareCorner i
  let b := poissonSquareCorner j
  let f (x : ℝ) :=
    rectangleAxisHat a.1 (R.center 0) R.width x * rectangleAxisHat b.1 (R.center 0) R.width x
  let g (y : ℝ) :=
    rectangleAxisHat a.2 (R.center 1) R.height y * rectangleAxisHat b.2 (R.center 1) R.height y
  let k := rectangleAxisSlope a.1 / R.width * (rectangleAxisSlope b.1 / R.width)
  let l := rectangleAxisSlope a.2 / R.height * (rectangleAxisSlope b.2 / R.height)
  have hfg : (∫ x in (R.cell : Set V), k * g (x 1) + f (x 0) * l) =
      (∫ x in (R.cell : Set V), k * g (x 1)) + ∫ x in (R.cell : Set V), f (x 0) * l := by
    apply integral_add
    · apply integrableOn_rectangle
      exact continuous_const.mul (((rectangleAxisHat_continuous _ _ _).mul
        (rectangleAxisHat_continuous _ _ _)).comp ((EuclideanSpace.proj 1 : V →L[ℝ] ℝ).continuous))
    · apply integrableOn_rectangle
      exact (((rectangleAxisHat_continuous _ _ _).mul
        (rectangleAxisHat_continuous _ _ _)).comp (EuclideanSpace.proj 0).continuous).mul
        continuous_const
  calc
    rectangleQ1Stiffness R i j = ∫ x in (R.cell : Set V), k * g (x 1) + f (x 0) * l := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      simp only [Fin.sum_univ_two, (rectangleQ1Shape_partials R i x).1,
        (rectangleQ1Shape_partials R i x).2, (rectangleQ1Shape_partials R j x).1,
        (rectangleQ1Shape_partials R j x).2, f, g, k, l, a, b]
      ring
    _ = _ := by
      rw [hfg, rectangle_integral_product R (fun _ => k) g,
        rectangle_integral_product R f (fun _ => l)]
      simp only [f, g, rectangleAxisHat_mass _ _ _ _ R.width_pos,
        rectangleAxisHat_mass _ _ _ _ R.height_pos, intervalIntegral.integral_const,
        smul_eq_mul, Matrix.kroneckerMap_apply]
      change _ = R.height / R.width *
          (symmTridiagonalToeplitz 2 (-1) 1 a.1 b.1 *
            symmTridiagonalToeplitz 2 (1 / 6) (1 / 3) a.2 b.2) +
        R.width / R.height * (symmTridiagonalToeplitz 2 (1 / 6) (1 / 3) a.1 b.1 *
          symmTridiagonalToeplitz 2 (-1) 1 a.2 b.2)
      rw [← rectangleAxisSlope_mul, ← rectangleAxisSlope_mul]
      dsimp only [k, l]
      field_simp [R.width_pos.ne', R.height_pos.ne']
      ring

/-- A physical square of any positive side length has the reference tensor
stiffness block of Problem 1.37. -/
theorem poissonSquareQ1ElementStiffness_physical (R : PoissonRectangle)
    (h : R.width = R.height) :
    rectangleQ1Stiffness R = poissonSquareQ1ElementStiffness.submatrix
      poissonSquareCorner poissonSquareCorner := by
  ext i j
  simpa [poissonSquareQ1ElementStiffness, h, R.height_pos.ne'] using
    rectangleQ1Stiffness_tensor R i j

/-- The open square with spacing $h$ and $n$ interior vertices per axis. -/
def poissonUniformSquareDomain (n : ℕ) (h : ℝ) : Opens V :=
  EuclideanSpace.rect 0 (((n : ℝ) + 1) * h) 0 (((n : ℝ) + 1) * h)

/-- The physical square cell indexed by its lower-left grid point. -/
def poissonUniformSquareCell {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Fin (n + 1) × Fin (n + 1)) : PoissonRectangle where
  center := WithLp.toLp 2
    ![(((e.1 : ℕ) : ℝ) + 1 / 2) * h, (((e.2 : ℕ) : ℝ) + 1 / 2) * h]
  width := h
  height := h
  width_pos := hh
  height_pos := hh

/-- A conforming mesh realization of the explicit square cells in lexicographic
grid coordinates. The triangular refinement is part of the fitted mesh data. -/
structure PoissonUniformSquareMesh (n : ℕ) {h : ℝ} (hh : 0 < h) where
  mesh : PoissonRectangleQ1Mesh (poissonUniformSquareDomain n h) (Fin (n + 1) × Fin (n + 1))
  cells_eq : ∀ e, mesh.cells e = poissonUniformSquareCell hh e

private theorem uniform_square_vertex {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Fin (n + 1) × Fin (n + 1)) (j : Fin 4) :
    (poissonUniformSquareCell hh e).vertex j = WithLp.toLp 2
      ![(((e.1 : ℕ) + ((poissonSquareCorner j).1 : ℕ) : ℕ) : ℝ) * h,
        (((e.2 : ℕ) + ((poissonSquareCorner j).2 : ℕ) : ℕ) : ℝ) * h] := by
  ext k
  change ((poissonUniformSquareCell hh e).linearPart
      (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex j)) +
      (poissonUniformSquareCell hh e).center) k = _
  rw [PiLp.add_apply, PoissonRectangle.linearPart_apply]
  fin_cases j <;> fin_cases k <;>
    norm_num [poissonUniformSquareCell, poissonReferenceTensorNode,
      Approximation.TensorLagrange.node,
      poissonSquareCorner,
      quadrilateralVertexIndex, q1Axis] <;> ring

private def interiorCell {n : ℕ} (i : Fin n × Fin n) : Fin (n + 1) × Fin (n + 1) :=
  (i.1.castSucc, i.2.castSucc)

private theorem square_corner_two : poissonSquareCorner 2 = (1, 1) := rfl

namespace PoissonUniformSquareMesh

variable {n : ℕ} {h : ℝ} {hh : 0 < h} (M : PoissonUniformSquareMesh n hh)

private def interiorNode (i : Fin n × Fin n) : M.mesh.Vertex :=
  poissonQ1MassNode M.mesh (interiorCell i) 2

private theorem interiorNode_val (i : Fin n × Fin n) :
    (M.interiorNode i).val = WithLp.toLp 2
      ![(((i.1 : ℕ) : ℝ) + 1) * h, (((i.2 : ℕ) : ℝ) + 1) * h] := by
  change (M.mesh.cells (interiorCell i)).vertex 2 = _
  rw [M.cells_eq, uniform_square_vertex, square_corner_two]
  simp [interiorCell]

private theorem interior_eq_corner_iff (i : Fin n × Fin n)
    (e : Fin (n + 1) × Fin (n + 1)) (j : Fin 4) :
    M.interiorNode i = poissonQ1MassNode M.mesh e j ↔
      (e.1 : ℕ) + ((poissonSquareCorner j).1 : ℕ) = (i.1 : ℕ) + 1 ∧
      (e.2 : ℕ) + ((poissonSquareCorner j).2 : ℕ) = (i.2 : ℕ) + 1 := by
  rw [Subtype.ext_iff]
  change (M.interiorNode i).val = (M.mesh.cells e).vertex j ↔ _
  rw [M.interiorNode_val, M.cells_eq, uniform_square_vertex]
  have hp : ∀ a b : ℕ, (a : ℝ) * h = (b : ℝ) * h ↔ a = b := by
    intro a b
    rw [mul_left_inj' hh.ne']
    norm_cast
  constructor
  · intro he
    have h₀ := congrArg (fun x : V => x 0) he
    have h₁ := congrArg (fun x : V => x 1) he
    refine ⟨(hp _ _).1 ?_, (hp _ _).1 ?_⟩
    · simpa [Nat.cast_add, Nat.cast_one] using h₀.symm
    · simpa [Nat.cast_add, Nat.cast_one] using h₁.symm
  · rintro ⟨h₀, h₁⟩
    ext k
    fin_cases k
    · simpa [Nat.cast_add, Nat.cast_one] using ((hp _ _).2 h₀).symm
    · simpa [Nat.cast_add, Nat.cast_one] using ((hp _ _).2 h₁).symm

/-- The canonical embedding of the interior lexicographic nodes into all
physical vertices. -/
def interiorEmbedding : (Fin n × Fin n) ↪ M.mesh.Vertex where
  toFun := M.interiorNode
  inj' := by
    intro i j hij
    have he := (M.interior_eq_corner_iff i (interiorCell j) 2).mp hij
    rw [square_corner_two] at he
    exact Prod.ext (Fin.ext (by simpa [interiorCell] using he.1.symm))
      (Fin.ext (by simpa [interiorCell] using he.2.symm))

/-- Each free square vertex has the corresponding positive grid coordinates. -/
theorem interiorEmbedding_val (i : Fin n × Fin n) :
    (M.interiorEmbedding i).val = WithLp.toLp 2
      ![(((i.1 : ℕ) : ℝ) + 1) * h, (((i.2 : ℕ) : ℝ) + 1) * h] :=
  M.interiorNode_val i

/-- A cell corner represents a free coefficient exactly when its two grid
indices agree with the corresponding interior vertex. -/
theorem interiorEmbedding_eq_corner_iff (i : Fin n × Fin n)
    (e : Fin (n + 1) × Fin (n + 1)) (j : Fin 4) :
    M.interiorEmbedding i = poissonQ1MassNode M.mesh e j ↔
      (e.1 : ℕ) + ((poissonSquareCorner j).1 : ℕ) = (i.1 : ℕ) + 1 ∧
      (e.2 : ℕ) + ((poissonSquareCorner j).2 : ℕ) = (i.2 : ℕ) + 1 :=
  M.interior_eq_corner_iff i e j

/-- Exactly the vertices strictly inside the physical square survive the
homogeneous Dirichlet deletion. -/
theorem range_interiorEmbedding :
    Set.range M.interiorEmbedding =
      {v : M.mesh.Vertex | v.val ∉ frontier (poissonUniformSquareDomain n h : Set V)} := by
  let D := poissonUniformSquareDomain n h
  ext v
  have hvcl : v.val ∈ closure (D : Set V) := by
    obtain ⟨⟨e, j⟩, he⟩ := v.property
    change (M.mesh.cells e).vertex j = v.val at he
    rw [← he]
    exact closure_mono (M.mesh.cell_le e) ((M.mesh.cells e).vertex_mem_closure_cell j)
  change v ∈ Set.range M.interiorEmbedding ↔ v.val ∉ frontier (D : Set V)
  have he : v.val ∉ frontier (D : Set V) ↔
      v.val ∈ closure (D : Set V) \ frontier (D : Set V) :=
    ⟨fun hf => ⟨hvcl, hf⟩, fun hf => hf.2⟩
  rw [he, closure_sdiff_frontier, D.isOpen.interior_eq]
  constructor
  · rintro ⟨i, rfl⟩
    change (M.interiorNode i).val ∈ (D : Set V)
    rw [M.interiorNode_val]
    change 0 < (((i.1 : ℕ) : ℝ) + 1) * h ∧
      (((i.1 : ℕ) : ℝ) + 1) * h < ((n : ℝ) + 1) * h ∧
      0 < (((i.2 : ℕ) : ℝ) + 1) * h ∧
      (((i.2 : ℕ) : ℝ) + 1) * h < ((n : ℝ) + 1) * h
    have h₀ : ((i.1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast i.1.isLt
    have h₁ : ((i.2 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast i.2.isLt
    exact ⟨by positivity, mul_lt_mul_of_pos_right (by linarith) hh,
      by positivity, mul_lt_mul_of_pos_right (by linarith) hh⟩
  · intro hv
    obtain ⟨⟨e, j⟩, he⟩ := v.property
    change (M.mesh.cells e).vertex j = v.val at he
    let a := (e.1 : ℕ) + ((poissonSquareCorner j).1 : ℕ)
    let b := (e.2 : ℕ) + ((poissonSquareCorner j).2 : ℕ)
    have hxy : v.val = WithLp.toLp 2 ![((a : ℝ) * h), ((b : ℝ) * h)] := by
      rw [← he, M.cells_eq, uniform_square_vertex]
    rw [hxy] at hv
    change 0 < (a : ℝ) * h ∧ (a : ℝ) * h < ((n : ℝ) + 1) * h ∧
      0 < (b : ℝ) * h ∧ (b : ℝ) * h < ((n : ℝ) + 1) * h at hv
    have ha₀ : 0 < a := by exact_mod_cast (pos_of_mul_pos_left hv.1 hh.le)
    have hb₀ : 0 < b := by exact_mod_cast (pos_of_mul_pos_left hv.2.2.1 hh.le)
    have ha₁ : a < n + 1 := by
      have ha := (mul_lt_mul_iff_of_pos_right hh).mp hv.2.1
      exact_mod_cast ha
    have hb₁ : b < n + 1 := by
      have hb := (mul_lt_mul_iff_of_pos_right hh).mp hv.2.2.2
      exact_mod_cast hb
    let i : Fin n × Fin n := (⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩)
    refine ⟨i, ?_⟩
    change M.interiorNode i = v
    have hv' : poissonQ1MassNode M.mesh e j = v := Subtype.ext he
    rw [← hv', M.interior_eq_corner_iff]
    change a = (a - 1) + 1 ∧ b = (b - 1) + 1
    omega

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

/-- The physical stiffness matrix in the free nodal basis, with the
lexicographic indexing of the interior grid. -/
def poissonSquarePhysicalStiffness : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  poissonStiffness (poissonFreeNodalBasis (poissonQ1MassBasis M.mesh) M.interiorEmbedding)

private theorem restrict_connectivity (e : Fin (n + 1) × Fin (n + 1)) :
    (connectivity (poissonQ1MassNode M.mesh e) : Matrix M.mesh.Vertex (Fin 4) ℝ).submatrix
      M.interiorEmbedding poissonSquareCorner.symm =
        poissonInteriorAxisScatter n e.1 ⊗ₖ poissonInteriorAxisScatter n e.2 := by
  classical
  ext i j
  simp only [Matrix.submatrix_apply, connectivity_apply, Matrix.kroneckerMap_apply]
  change (if M.interiorNode i = poissonQ1MassNode M.mesh e (poissonSquareCorner.symm j)
      then (1 : ℝ) else 0) = _
  simp only [M.interior_eq_corner_iff, Equiv.apply_symm_apply]
  simp only [poissonInteriorAxisScatter, Matrix.of_apply]
  split_ifs <;> simp_all

/-- Physical square connectivity converts any tensor-ordered cell blocks
to the products of the two interval scatters on free nodes. -/
theorem submatrix_scatter_eq
    (A : (Fin (n + 1) × Fin (n + 1)) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    (∑ e, connectivity (poissonQ1MassNode M.mesh e) *
      (A e).submatrix poissonSquareCorner poissonSquareCorner *
      (connectivity (poissonQ1MassNode M.mesh e))ᵀ).submatrix
      M.interiorEmbedding M.interiorEmbedding =
      ∑ e, (poissonInteriorAxisScatter n e.1 ⊗ₖ poissonInteriorAxisScatter n e.2) *
        A e * (poissonInteriorAxisScatter n e.1 ⊗ₖ poissonInteriorAxisScatter n e.2)ᵀ := by
  classical
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  let P : Matrix M.mesh.Vertex (Fin 4) ℝ := connectivity (poissonQ1MassNode M.mesh e)
  let S := poissonInteriorAxisScatter n e.1 ⊗ₖ poissonInteriorAxisScatter n e.2
  have hblock : (P * (A e).submatrix poissonSquareCorner poissonSquareCorner * Pᵀ).submatrix
      M.interiorEmbedding M.interiorEmbedding = S * A e * Sᵀ := by
    rw [Matrix.submatrix_mul _ _ _ poissonSquareCorner.symm _ poissonSquareCorner.symm.bijective,
      Matrix.submatrix_mul _ _ _ poissonSquareCorner.symm _ poissonSquareCorner.symm.bijective,
      ← Matrix.transpose_submatrix, M.restrict_connectivity, Matrix.submatrix_submatrix]
    simp only [Function.comp_def, Equiv.apply_symm_apply]
    rfl
  exact congrArg (fun B : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ => B i j) hblock


/-- **Problem 1.37** and §1.6 of [elman2014finite]. For a fitted realization
of the uniform square cells, physical cell assembly and exact boundary
deletion give the algebraic tensor stencil. -/
theorem poissonSquarePhysicalStiffness_eq :
    M.poissonSquarePhysicalStiffness = poissonSquareQ1Stencil n := by
  classical
  rw [poissonSquarePhysicalStiffness, poissonFreeNodalStiffness_eq_submatrix,
    poissonQ1Stiffness_assembly, ← poissonSquareQ1AssembledStiffness_eq]
  have hA (e : Fin (n + 1) × Fin (n + 1)) : rectangleQ1Stiffness (M.mesh.cells e) =
      poissonSquareQ1ElementStiffness.submatrix poissonSquareCorner poissonSquareCorner := by
    rw [M.cells_eq]
    exact poissonSquareQ1ElementStiffness_physical _ rfl
  simp_rw [hA]
  rw [M.submatrix_scatter_eq]
  rfl

end PoissonUniformSquareMesh

private theorem closure_box_bounds {a b c d : ℝ} {x : V}
    (hx : x ∈ closure (EuclideanSpace.rect a b c d : Set V)) :
    a ≤ x 0 ∧ x 0 ≤ b ∧ c ≤ x 1 ∧ x 1 ≤ d := by
  have h₀ := (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).continuous
  have h₁ := (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).continuous
  refine closure_minimal (fun y hy => ?_) ((isClosed_le continuous_const h₀).inter
    ((isClosed_le h₀ continuous_const).inter
      ((isClosed_le continuous_const h₁).inter (isClosed_le h₁ continuous_const)))) hx
  change y ∈ (EuclideanSpace.rect a b c d : Set V) at hy
  rw [EuclideanSpace.mem_rect] at hy
  exact ⟨hy.1.le, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.le⟩

private theorem frontier_square_coords {n : ℕ} {h : ℝ} {x : V}
    (hx : x ∈ frontier (poissonUniformSquareDomain n h : Set V)) :
    ∃ k : Fin 2, x k = 0 ∨ x k = ((n : ℝ) + 1) * h := by
  let D := poissonUniformSquareDomain n h
  change x ∈ frontier (D : Set V) at hx
  rw [D.isOpen.frontier_eq] at hx
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := closure_box_bounds hx.1
  by_contra! hn
  apply hx.2
  exact ⟨lt_of_le_of_ne hx₀ (hn 0).1.symm, lt_of_le_of_ne hx₁ (hn 0).2,
    lt_of_le_of_ne hy₀ (hn 1).1.symm, lt_of_le_of_ne hy₁ (hn 1).2⟩

private theorem square_cell_closure_coords {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Fin (n + 1) × Fin (n + 1)) {x : V}
    (hx : x ∈ closure ((poissonUniformSquareCell hh e).cell : Set V)) :
    (((e.1 : ℕ) : ℝ) * h ≤ x 0 ∧ x 0 ≤ (((e.1 : ℕ) : ℝ) + 1) * h) ∧
      (((e.2 : ℕ) : ℝ) * h ≤ x 1 ∧ x 1 ≤ (((e.2 : ℕ) : ℝ) + 1) * h) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := closure_box_bounds hx
  simp [poissonUniformSquareCell] at h₀ h₁ h₂ h₃
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem axisHat_outer_zero (p : Fin 2) {c N h x : ℝ} (hh : 0 < h)
    (hc : 0 ≤ c) (hcN : c ≤ N) (hx : c * h ≤ x ∧ x ≤ (c + 1) * h)
    (he : x = 0 ∨ x = (N + 1) * h)
    (hp : 0 < (c + ((p : ℕ) : ℝ)) * h ∧ (c + ((p : ℕ) : ℝ)) * h < (N + 1) * h) :
    rectangleAxisHat p ((c + 1 / 2) * h) h x = 0 := by
  fin_cases p
  · rcases he with rfl | rfl
    · norm_num at hp
      linarith [hx.1, hp.1]
    · have htop : (N + 1) * h = (c + 1) * h :=
        le_antisymm hx.2 (mul_le_mul_of_nonneg_right (by linarith) hh.le)
      unfold rectangleAxisHat
      rw [htop, show ((c + 1) * h - ((c + 1 / 2) * h - h / 2)) / h = 1 by
        field_simp [hh.ne']; ring]
      norm_num [poissonUnitIntervalHat_affine, rectangleAxisSlope]
  · rcases he with rfl | rfl
    · have hbot : c * h = 0 := le_antisymm hx.1 (mul_nonneg hc hh.le)
      unfold rectangleAxisHat
      rw [show (0 - ((c + 1 / 2) * h - h / 2)) / h = 0 by
        rw [show (c + 1 / 2) * h - h / 2 = c * h by ring, hbot, sub_self, zero_div]]
      norm_num [poissonUnitIntervalHat_affine, rectangleAxisSlope]
    · norm_num at hp
      linarith [hx.2, hp.2]

namespace PoissonUniformSquareMesh

variable {n : ℕ} {h : ℝ} {hh : 0 < h} (M : PoissonUniformSquareMesh n hh)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

open Classical in
/-- Each free nodal basis function has a continuous representative with zero boundary values. -/
theorem interiorNodalBasis_has_zero_boundary_rep (i : Fin n × Fin n) :
    let D := poissonUniformSquareDomain n h
    let u := (poissonQ1MassBasis M.mesh (M.interiorEmbedding i) : SobolevEuclidean 2 1 2 D)
    ∃ v : V → ℝ, ContinuousOn v (closure (D : Set V)) ∧
      SobolevMultiIndex.fn u =ᵐ[volume.restrict (D : Set V)] v ∧
      Set.EqOn v 0 (frontier (D : Set V)) := by
  let D := poissonUniformSquareDomain n h
  let q := M.interiorEmbedding i
  let a : M.mesh.Vertex → ℝ := Pi.single q 1
  have hbase : poissonQ1MassBasis M.mesh q = M.mesh.q1NodalInterpolation a := by
    rw [poissonQ1MassBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  obtain ⟨v, hvc, hfn, _⟩ := M.mesh.q1NodalInterpolation_hasRepresentative a
  rw [← hbase] at hfn
  have hzero (x : V) (hx : x ∈ frontier (D : Set V)) : v x = 0 := by
    have hcl := frontier_subset_closure hx
    rw [M.mesh.triangulation.closure_eq_iUnion_closedK, Set.mem_iUnion] at hcl
    obtain ⟨t, ht⟩ := hcl
    let e := M.mesh.owner t
    let R := M.mesh.cells e
    have hxcell : x ∈ closure (R.cell : Set V) := M.mesh.triangle_in_cell t ht
    have hb (k : Fin 4) : Continuous (rectangleQ1Shape R k) := by
      rw [rectangleQ1Shape_eq_product]
      exact ((rectangleAxisHat_continuous _ _ _).comp (EuclideanSpace.proj 0).continuous).mul
        ((rectangleAxisHat_continuous _ _ _).comp (EuclideanSpace.proj 1).continuous)
    let F (y : V) := ∑ j : Fin 4, rectangleQ1Shape R j y * a (poissonQ1MassNode M.mesh e j)
    have hFc : Continuous F := continuous_finsetSum _ fun j _ => (hb j).mul continuous_const
    have hrestrict : SobolevMultiIndex.fn (poissonQ1MassBasis M.mesh q).val =ᵐ[
        volume.restrict (R.cell : Set V)] v :=
      ae_mono (Measure.restrict_mono (M.mesh.cell_le e) le_rfl) hfn
    have hloc : v =ᵐ[volume.restrict (R.cell : Set V)] F :=
      hrestrict.symm.trans (poissonQ1NodalBasis_ae_eq_cell M.mesh e q)
    have heq := (hvc.mono (closure_mono (M.mesh.cell_le e))).eqOn_closure_of_ae_eq
      R.cell.isOpen hFc.continuousOn hloc
    rw [heq hxcell]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hq : poissonQ1MassNode M.mesh e j = q
    · have hxy := M.interiorNode_val i
      change q.val = _ at hxy
      have hv : R.vertex j = q.val := congrArg Subtype.val hq
      have hh₀ : ((i.1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast i.1.isLt
      have hh₁ : ((i.2 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast i.2.isLt
      have hvD : R.vertex j ∈ (D : Set V) := by
        rw [hv, hxy]
        change 0 < (((i.1 : ℕ) : ℝ) + 1) * h ∧
          (((i.1 : ℕ) : ℝ) + 1) * h < ((n : ℝ) + 1) * h ∧
          0 < (((i.2 : ℕ) : ℝ) + 1) * h ∧
          (((i.2 : ℕ) : ℝ) + 1) * h < ((n : ℝ) + 1) * h
        exact ⟨by positivity, mul_lt_mul_of_pos_right (by linarith) hh,
          by positivity, mul_lt_mul_of_pos_right (by linarith) hh⟩
      have hR : R = poissonUniformSquareCell hh e := M.cells_eq e
      obtain ⟨hx₀, hx₁⟩ := square_cell_closure_coords hh e (hR ▸ hxcell)
      obtain ⟨k, hk⟩ := frontier_square_coords hx
      rw [hR, uniform_square_vertex] at hvD
      change 0 < ((((e.1 : ℕ) + ((poissonSquareCorner j).1 : ℕ) : ℕ) : ℝ) * h) ∧
        (((e.1 : ℕ) + ((poissonSquareCorner j).1 : ℕ) : ℕ) : ℝ) * h < ((n : ℝ) + 1) * h ∧
        0 < ((((e.2 : ℕ) + ((poissonSquareCorner j).2 : ℕ) : ℕ) : ℝ) * h) ∧
        (((e.2 : ℕ) + ((poissonSquareCorner j).2 : ℕ) : ℕ) : ℝ) * h < ((n : ℝ) + 1) * h at hvD
      simp only [Nat.cast_add] at hvD
      have hle₀ : ((e.1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ e.1.isLt
      have hle₁ : ((e.2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ e.2.isLt
      have hshape : rectangleQ1Shape R j x = 0 := by
        rw [hR, rectangleQ1Shape_eq_product]
        fin_cases k
        · have hz := axisHat_outer_zero (poissonSquareCorner j).1 hh
            (Nat.cast_nonneg _) hle₀ hx₀ hk ⟨hvD.1, hvD.2.1⟩
          change rectangleAxisHat (poissonSquareCorner j).1
            ((((e.1 : ℕ) : ℝ) + 1 / 2) * h) h (x 0) * _ = 0
          rw [hz, zero_mul]
        · have hz := axisHat_outer_zero (poissonSquareCorner j).2 hh
            (Nat.cast_nonneg _) hle₁ hx₁ hk ⟨hvD.2.2.1, hvD.2.2.2⟩
          change _ * rectangleAxisHat (poissonSquareCorner j).2
            ((((e.2 : ℕ) : ℝ) + 1 / 2) * h) h (x 1) = 0
          rw [hz, mul_zero]
      rw [hshape, zero_mul]
    · have ha : a (poissonQ1MassNode M.mesh e j) = 0 := Pi.single_eq_of_ne hq 1
      rw [ha, mul_zero]
  exact ⟨v, hvc, hfn, hzero⟩

/-- The free physical nodal hats lie in the homogeneous Sobolev space. -/
theorem interiorNodalBasis_mem_zero (i : Fin n × Fin n) :
    (poissonQ1MassBasis M.mesh (M.interiorEmbedding i) :
      SobolevEuclidean 2 1 2 (poissonUniformSquareDomain n h)) ∈
        SobolevEuclideanZero 2 1 2 (poissonUniformSquareDomain n h) := by
  obtain ⟨v, hv, hfn, hz⟩ := M.interiorNodalBasis_has_zero_boundary_rep i
  exact SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier
    ENNReal.ofNat_ne_top _ hfn hv hz

/-- On every physical boundary point the interior nodal representatives
vanish. Consequently their Sobolev trace vanishes on the entire boundary. -/
theorem interiorNodalBasis_trace_zero
    {B : BoundaryData (poissonUniformSquareDomain n h)} (T : B.TraceFamily)
    (i : Fin n × Fin n) :
    poissonBoundaryTrace T (frontier (poissonUniformSquareDomain n h : Set V))
      (poissonQ1MassBasis M.mesh (M.interiorEmbedding i) :
        SobolevEuclidean 2 1 2 (poissonUniformSquareDomain n h)) = 0 := by
  let D := poissonUniformSquareDomain n h
  let u := (poissonQ1MassBasis M.mesh (M.interiorEmbedding i) : SobolevEuclidean 2 1 2 D)
  obtain ⟨v, hv, hfn, hz⟩ := M.interiorNodalBasis_has_zero_boundary_rep i
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have htr := (poissonBoundaryTrace_ae_eq T (frontier (D : Set V)) u).trans
      (ae_restrict_of_ae (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ v hfn hv))
  exact htr.trans ((ae_restrict_mem isClosed_frontier.measurableSet).mono hz)

/-- Equations (1.123)–(1.124) for the physical Dirichlet matrix of a fitted
uniform square realization. -/
theorem uniformSquareQ1Spectrum_of_physicalMesh (μ : ℝ) :
    Module.End.HasEigenvalue M.poissonSquarePhysicalStiffness.mulVecLin μ ↔
      ∃ i : Fin n × Fin n, poissonSquareQ1Eigenvalue n i = μ := by
  rw [M.poissonSquarePhysicalStiffness_eq, ← poissonSquareQ1AssembledStiffness_eq]
  exact uniformSquareQ1Spectrum n μ

end PoissonUniformSquareMesh

open Filter Asymptotics

/-- Equation (1.125) for physical Dirichlet matrices on any fitted sequence
realizing the square grids of fixed side length $L$. -/
theorem poissonSquarePhysicalConditionNumber_asymptotic {L : ℝ} (hL : 0 < L)
    (M : ∀ n : ℕ, PoissonUniformSquareMesh (n + 1)
      (h := L / ((n : ℝ) + 2)) (by positivity)) :
    let h := fun n : ℕ => L / ((n : ℝ) + 2)
    (fun n => poissonMatrixConditionNumber (M n).poissonSquarePhysicalStiffness -
      (2 * L ^ 2 / (Real.pi ^ 2 * (h n) ^ 2) - 1 / 6)) =O[atTop]
        (fun n => (h n) ^ 2) := by
  dsimp only
  simp_rw [PoissonUniformSquareMesh.poissonSquarePhysicalStiffness_eq]
  exact uniformSquareQ1_conditionNumber_asymptotic hL

end
end ElmanSilvesterWathen.Chapter02
