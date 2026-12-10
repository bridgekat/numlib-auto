/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleQ1VertexHat
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.SquarePhysicalStencil

/-!
# Elman, Silvester and Wathen, Chapter 1: Energy of rectangular nodal hats

The local tensor stiffness diagonal gives the exact gradient energy of each corner shape. The
assembled hat meets at most four cells. This material accompanies Chapter 1 of [elman2014finite].
-/

open Matrix

namespace ElmanSilvesterWathen.Chapter01

open Chapter02

/-- Each corner shape has the same local rectangular gradient energy,
namely one third of the sum of the two side ratios. -/
theorem rectangleQ1Stiffness_diagonal (R : PoissonRectangle) (i : Fin 4) :
    rectangleQ1Stiffness R i i = (R.height / R.width + R.width / R.height) / 3 := by
  rw [rectangleQ1Stiffness_tensor R i i]
  fin_cases i <;>
    norm_num [Matrix.kroneckerMap_apply, poissonSquareCorner, symmTridiagonalToeplitz_apply',
      quadrilateralVertexIndex] <;> ring

/-- The local gradient energy of a corner shape is bounded by two
thirds of the physical aspect ratio. -/
theorem rectangleQ1Stiffness_diagonal_le (R : PoissonRectangle) (i : Fin 4) :
    rectangleQ1Stiffness R i i ≤ (2 / 3) * R.aspect := by
  rw [rectangleQ1Stiffness_diagonal]
  have h : R.height / R.width + R.width / R.height ≤ R.aspect + R.aspect :=
    add_le_add (le_max_right _ _) (le_max_left _ _)
  linarith only [h]


open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" t "]" => SobolevEuclidean 2 1 2 t

private theorem scatter_diagonal_of_injective {N I : Type*} [Fintype I] [DecidableEq N]
    {ip : I → N} (hip : Function.Injective ip) (A : Matrix I I ℝ) (a : N) :
    ((connectivity ip : Matrix N I ℝ) * A * (connectivity ip : Matrix N I ℝ)ᵀ) a a =
      ∑ i : I, if ip i = a then A i i else 0 := by
  classical
  by_cases he : a ∈ Set.range ip
  · obtain ⟨i, rfl⟩ := he
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [Matrix.transpose_apply, connectivity_apply_of_injective hip, ite_eq_left rfl, mul_one]
      rw [Matrix.mul_apply, Finset.sum_eq_single i, Finset.sum_eq_single i]
      · rw [connectivity_apply_of_injective hip, ite_eq_left rfl, one_mul, ite_eq_left rfl]
      · intro j _ hj
        rw [ite_eq_right (fun h => hj (hip h))]
      · simp
      · intro j _ hj
        rw [connectivity_apply_of_injective hip, ite_eq_right hj.symm, zero_mul]
      · simp
    · intro j _ hj
      rw [Matrix.transpose_apply, connectivity_apply_of_injective hip, ite_eq_right hj.symm,
        mul_zero]
    · simp
  · have hc (i : I) : ip i ≠ a := fun h => he ⟨i, h⟩
    simp [Matrix.mul_apply, Matrix.transpose_apply, connectivity_apply, hc, fun i => (hc i).symm]

private theorem physical_vertex_injective (T : PoissonRectangle) : Function.Injective T.vertex := by
  intro i j h
  change T.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex i)) + T.center =
    T.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex j)) + T.center at h
  have hv := T.linearPart.injective (add_right_cancel h)
  apply (show Function.Injective quadrilateralVertexIndex from by decide)
  funext k
  exact q1Axis_injective (congrArg (fun x : V => x k) hv)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

/-- On a fitted rectangular mesh an assembled $Q_1$ nodal basis function
has gradient energy at most eight thirds of the common aspect cap. -/
theorem poissonQ1MassBasis_gradNorm_sq_le {Ω : Opens V} {I : Type*} [Fintype I]
    (M : PoissonRectangleQ1Mesh Ω I) {β : ℝ} (hβ : 0 ≤ β)
    (hshape : ∀ i, (M.cells i).aspect ≤ β) (a : M.Vertex) :
    gradNorm (poissonQ1MassBasis M a : H[Ω]) ^ 2 ≤ (8 / 3) * β := by
  rw [← Elliptic.dirichletForm_self_eq_gradNorm_sq]
  change poissonStiffness (poissonQ1MassBasis M) a a ≤ _
  rw [poissonQ1Stiffness_assembly]
  simp only [Matrix.sum_apply]
  have hnode (i : I) : Function.Injective (poissonQ1MassNode M i) :=
    fun _ _ h => physical_vertex_injective (M.cells i) (congrArg Subtype.val h)
  simp_rw [scatter_diagonal_of_injective (hnode _)]
  calc
    _ ≤ ∑ i, ∑ j : Fin 4, if poissonQ1MassNode M i j = a then (2 / 3) * β else 0 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact (rectangleQ1Stiffness_diagonal_le (M.cells i) j).trans
          (mul_le_mul_of_nonneg_left (hshape i) (by norm_num))
      · exact le_rfl
    _ = ((2 / 3) * β) * poissonNodeIncidence (poissonQ1MassNode M) a := by
      unfold poissonNodeIncidence
      simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    _ ≤ _ := by
      have hn := poissonQ1NodeIncidence_le_four M a
      have h := mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ) / 3) hβ)
      linarith only [h]

/-- The fitted vertex hat is the existing assembled nodal basis function
at its physical vertex. -/
theorem poissonRectangleQ1VertexHat_eq_massBasis {Ω : Opens V} {I : Type*} [Fintype I]
    (M : PoissonRectangleQ1Mesh Ω I) (a : M.Vertex) :
    poissonRectangleQ1VertexHat M a = poissonQ1MassBasis M a := by
  let d : M.Vertex → ℝ := Pi.single a 1
  let w := poissonQ1MassBasis M a
  have hw : w = M.q1NodalInterpolation d := by
    simp [w, poissonQ1MassBasis, d]
  obtain ⟨g, hg⟩ := w.property
  change M.q1Interp g = (w : H[Ω]) at hg
  obtain ⟨G, hCG, hG, hn⟩ := M.q1NodalInterpolation_hasRepresentative d
  have hr : M.glued g =ᵐ[volume.restrict (Ω : Set V)] G := by
    apply (M.fn_q1Interp g).symm.trans
    rw [hg, hw]
    exact hG
  have hn' := (M.continuousOn_glued g).eqOn_closure_of_ae_eq Ω.isOpen hCG hr
  let f (x : V) := if x = a.val then (1 : ℝ) else 0
  apply Subtype.ext
  change M.q1Interp f = (w : H[Ω])
  rw [← hg]
  apply M.q1Interp_congr_vertices
  intro x hx
  let X : M.Vertex := ⟨x, hx⟩
  obtain ⟨⟨i, j⟩, hj⟩ := hx
  change (M.cells i).vertex j = x at hj
  have hmem : x ∈ closure (Ω : Set V) :=
    hj ▸ closure_mono (M.cell_le i) ((M.cells i).vertex_mem_closure_cell j)
  have hv : M.glued g x = g x := by rw [← hj, M.glued_vertex]
  have hGx : G x = d X := hn X
  rw [← hv, hn' hmem, hGx]
  by_cases hh : x = a.val
  · have hX : X = a := Subtype.ext hh
    simp [f, d, hh, hX]
  · have hX : X ≠ a := fun h => hh (congrArg Subtype.val h)
    simp [f, d, hh, hX]

/-- The physical nodal hat has mesh-uniform gradient energy on
aspect-ratio-bounded fitted rectangles. -/
theorem poissonRectangleQ1VertexHat_gradNorm_sq_le {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I) {β : ℝ} (hβ : 0 ≤ β)
    (hshape : ∀ i, (M.cells i).aspect ≤ β) (a : M.Vertex) :
    gradNorm (poissonRectangleQ1VertexHat M a : H[Ω]) ^ 2 ≤ (8 / 3) * β := by
  let _ := Fintype.ofFinite I
  rw [poissonRectangleQ1VertexHat_eq_massBasis]
  exact poissonQ1MassBasis_gradNorm_sq_le M hβ hshape a

/-- A rectangular Q1 corner has physical gradient energy at least
two thirds. The bound holds for every positive pair of side lengths. -/
theorem two_thirds_le_rectangleQ1Stiffness_diagonal (T : PoissonRectangle) (j : Fin 4) :
    (2 / 3 : ℝ) ≤ rectangleQ1Stiffness T j j := by
  rw [rectangleQ1Stiffness_diagonal]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
  have h : T.height / T.width + T.width / T.height =
      (T.height ^ 2 + T.width ^ 2) / (T.height * T.width) := by
    field_simp [T.width_pos.ne', T.height_pos.ne']
  rw [h]
  apply (le_div_iff₀ (mul_pos T.height_pos T.width_pos)).mpr
  nlinarith only [sq_nonneg (T.height - T.width)]

/-- Every fitted rectangular nodal function has a shape-independent
lower bound on its assembled stiffness diagonal. -/
theorem two_thirds_le_poissonQ1Stiffness_diagonal {Ω : Opens V} {I : Type*} [Fintype I]
    (M : PoissonRectangleQ1Mesh Ω I) (a : M.Vertex) :
    (2 / 3 : ℝ) ≤ poissonStiffness (poissonQ1MassBasis M) a a := by
  rw [poissonQ1Stiffness_assembly]
  simp only [Matrix.sum_apply]
  have hnode (i : I) : Function.Injective (poissonQ1MassNode M i) :=
    fun _ _ h => physical_vertex_injective (M.cells i) (congrArg Subtype.val h)
  simp_rw [scatter_diagonal_of_injective (hnode _)]
  obtain ⟨⟨i, j⟩, ha⟩ := a.property
  have hj : poissonQ1MassNode M i j = a := Subtype.ext ha
  let energy (k : I) (l : Fin 4) :=
    if poissonQ1MassNode M k l = a then rectangleQ1Stiffness (M.cells k) l l else 0
  change (2 / 3 : ℝ) ≤ ∑ k, ∑ l, energy k l
  have hnonneg (k : I) (l : Fin 4) : 0 ≤ energy k l := by
    dsimp only [energy]
    split_ifs
    · exact (by norm_num : (0 : ℝ) ≤ 2 / 3).trans (two_thirds_le_rectangleQ1Stiffness_diagonal _ _)
    · exact le_rfl
  calc
    _ ≤ rectangleQ1Stiffness (M.cells i) j j := two_thirds_le_rectangleQ1Stiffness_diagonal _ _
    _ = energy i j := by simp [energy, hj]
    _ ≤ ∑ l, energy i l := Finset.single_le_sum (f := energy i)
      (fun l _ => hnonneg i l) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun k => ∑ l, energy k l)
      (fun k _ => Finset.sum_nonneg fun l _ => hnonneg k l) (Finset.mem_univ i)

end
end ElmanSilvesterWathen.Chapter01
