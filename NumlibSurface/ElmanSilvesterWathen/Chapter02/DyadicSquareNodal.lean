/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.DyadicSquareGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareDirichletNodal

/-! # Physical nodal prolongation on dyadic square grids -/

open EuclideanSpace MeasureTheory Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Chapter07

noncomputable section

local notation "V" => FlowSpace 2

open Matrix
open scoped Matrix Kronecker

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

private def squareVertexHatData {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) (j : Fin n × Fin n) (y : V) : ℝ := by
  classical
  let a : M.mesh.Vertex → ℝ := Pi.single (M.interiorEmbedding j) 1
  exact if hy : y ∈ M.mesh.vertexSet then a ⟨y, hy⟩ else 0

/-- The continuous physical representative of a free square nodal basis function. -/
def PoissonUniformSquareMesh.interiorBasisRep {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) (j : Fin n × Fin n) : V → ℝ :=
  M.mesh.glued (squareVertexHatData M j)

/-- The basis representative agrees almost everywhere with the actual Sobolev hat. -/
theorem PoissonUniformSquareMesh.fn_interiorBasisRep {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) (j : Fin n × Fin n) :
    SobolevMultiIndex.fn (poissonQ1MassBasis M.mesh (M.interiorEmbedding j)).val =ᵐ[
      volume.restrict (poissonUniformSquareDomain n h : Set V)] M.interiorBasisRep j := by
  classical
  have hbase : poissonQ1MassBasis M.mesh (M.interiorEmbedding j) =
      M.mesh.q1NodalInterpolation (Pi.single (M.interiorEmbedding j) 1) := by
    rw [poissonQ1MassBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  rw [hbase]
  exact M.mesh.fn_q1Interp (squareVertexHatData M j)

/-- The physical representative of a free square hat vanishes pointwise on the boundary. -/
theorem PoissonUniformSquareMesh.interiorBasisRep_eqOn_frontier {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) (j : Fin n × Fin n) :
    EqOn (M.interiorBasisRep j) 0 (frontier (poissonUniformSquareDomain n h : Set V)) := by
  classical
  obtain ⟨v, hvc, hv, hv0⟩ := M.interiorNodalBasis_has_zero_boundary_rep j
  let g := squareVertexHatData M j
  have hc : ContinuousOn (M.interiorBasisRep j)
      (closure (poissonUniformSquareDomain n h : Set V)) := M.mesh.continuousOn_glued g
  have he := hc.eqOn_closure_of_ae_eq (poissonUniformSquareDomain n h).isOpen
    hvc ((M.fn_interiorBasisRep j).symm.trans hv)
  exact (he.mono frontier_subset_closure).trans hv0

set_option maxHeartbeats 2000000 in
-- Pair the exact physical parent hat values with the identified coarse corners.
/-- Evaluating a coarse free basis function at a fine free vertex gives the
corresponding entry of the bilinear prolongation matrix. -/
theorem poissonDyadicSquare_prolong_evaluation {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh)
    (M' : PoissonUniformSquareMesh (2 * n + 1) (half_pos hh))
    (i : Fin (2 * n + 1) × Fin (2 * n + 1)) (j : Fin n × Fin n) :
    poissonSquareQ1Prolong n i j = M.interiorBasisRep j (M'.interiorEmbedding i).val := by
  classical
  let e := (i.1.castSucc, i.2.castSucc)
  let p := poissonDyadicSquareCellParent n e
  let R := M.mesh.cells p
  let x := (M'.interiorEmbedding i).val
  let a : M.mesh.Vertex → ℝ := Pi.single (M.interiorEmbedding j) 1
  let g := squareVertexHatData M j
  have he : x ∈ closure ((M'.mesh.cells e).cell : Set V) := by
    change (M'.mesh.cells e).vertex 2 ∈ _
    exact (M'.mesh.cells e).vertex_mem_closure_cell 2
  have hsub : ((M'.mesh.cells e).cell : Set V) ⊆ (R.cell : Set V) := by
    simpa only [M'.cells_eq, R, M.cells_eq, p] using poissonUniformSquareCell_dyadic_subset hh e
  have hx := closure_mono hsub he
  have hv (k : Fin 4) :
      g (R.vertex k) =
        (if (p.1 : ℕ) + ((poissonSquareCorner k).1 : ℕ) = (j.1 : ℕ) + 1 then (1 : ℝ) else 0) *
          (if (p.2 : ℕ) + ((poissonSquareCorner k).2 : ℕ) = (j.2 : ℕ) + 1 then 1 else 0) := by
    let v := poissonQ1MassNode M.mesh p k
    change g v.val = _
    have hg : g v.val = a v := by
      simp only [g, squareVertexHatData, dite_eq_left v.property, a]
    rw [hg]
    have hk : poissonQ1MassNode M.mesh p k = M.interiorEmbedding j ↔ _ :=
      eq_comm.trans (M.interiorEmbedding_eq_corner_iff j p k)
    simp only [a, v, Pi.single_apply, hk]
    split_ifs <;> norm_num <;> tauto
  let c₀ := (i.1 : ℕ) / 2
  let c₁ := (i.2 : ℕ) / 2
  let t₀ := (((i.1 : ℕ) : ℝ) + 1) * (h / 2)
  let t₁ := (((i.2 : ℕ) : ℝ) + 1) * (h / 2)
  let f₀ (k : Fin 2) := (if c₀ + (k : ℕ) = (j.1 : ℕ) + 1 then (1 : ℝ) else 0) *
    rectangleAxisHat k (((c₀ : ℝ) + 1 / 2) * h) h t₀
  let f₁ (k : Fin 2) := (if c₁ + (k : ℕ) = (j.2 : ℕ) + 1 then (1 : ℝ) else 0) *
    rectangleAxisHat k (((c₁ : ℝ) + 1 / 2) * h) h t₁
  have hxv : x = WithLp.toLp 2 ![t₀, t₁] := M'.interiorEmbedding_val i
  have hsum : M.mesh.glued g x =
      ∑ k : Fin 4, f₀ (poissonSquareCorner k).1 * f₁ (poissonSquareCorner k).2 := by
    rw [M.mesh.glued_on_cell g p hx, rectangle_interp_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hv, rectangleQ1Shape_eq_product, M.cells_eq p, hxv]
    have hp₀ : (p.1 : ℕ) = c₀ := rfl
    have hp₁ : (p.2 : ℕ) = c₁ := rfl
    rw [hp₀, hp₁]
    dsimp only [f₀, f₁]
    change
      rectangleAxisHat (poissonSquareCorner k).1 (((c₀ : ℝ) + 1 / 2) * h) h t₀ *
        rectangleAxisHat (poissonSquareCorner k).2 (((c₁ : ℝ) + 1 / 2) * h) h t₁ * _ = _
    ring
  change poissonSquareQ1Prolong n i j = M.mesh.glued g x
  rw [hsum, poissonSquareQ1Prolong, Matrix.kroneckerMap_apply,
    poissonDyadicAxisInterpolation_eq hh i.1 j.1, poissonDyadicAxisInterpolation_eq hh i.2 j.2]
  change (∑ k, f₀ k) * (∑ k, f₁ k) = _
  norm_num [Fin.sum_univ_two, Fin.sum_univ_four, poissonSquareCorner, quadrilateralVertexIndex]
  ring

set_option maxHeartbeats 1700000 in
-- Identify the two physical spaces over the same domain and check the matrix on the nodal basis.
/-- Bilinear prolongation reconstructs the same homogeneous physical function
on the dyadically refined square grid. -/
theorem poissonDyadicSquare_dirichletProlong {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh)
    (M' : PoissonUniformSquareMesh (2 * n + 1) (half_pos hh))
    (a : Fin n × Fin n → ℝ) :
    let U : (Fin (2 * n + 1) × Fin (2 * n + 1) → ℝ) →ₗ[ℝ]
        SobolevEuclideanZero 2 1 2 (poissonUniformSquareDomain n h) :=
      poissonUniformSquareDomain_dyadic n h ▸ squareQ1DirichletNodalMap M'
    U (poissonSquareQ1Prolong n *ᵥ a) = squareQ1DirichletNodalMap M a := by
  classical
  intro U
  let D := poissonUniformSquareDomain n h
  let D' := poissonUniformSquareDomain (2 * n + 1) (h / 2)
  let d : D' = D := poissonUniformSquareDomain_dyadic n h
  let J := Fin (2 * n + 1) × Fin (2 * n + 1)
  let P := poissonSquareQ1Prolong n
  have hU (b : J → ℝ) :
      (U b).val = cast (congrArg (SobolevEuclidean 2 1 2) d)
        (squareQ1DirichletNodalMap M' b).val := by
    have aux (Z : Opens V) (hd : D' = Z) :
        ((hd ▸ squareQ1DirichletNodalMap M' :
          (J → ℝ) →ₗ[ℝ] SobolevEuclideanZero 2 1 2 Z) b).val =
            cast (congrArg (SobolevEuclidean 2 1 2) hd)
              (squareQ1DirichletNodalMap M' b).val := by
      subst Z
      rfl
    exact aux D d
  have he : U.comp P.mulVecLin = squareQ1DirichletNodalMap M := by
    apply (Pi.basisFun ℝ (Fin n × Fin n)).ext
    intro j
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply]
    let b (i : J) := M.interiorBasisRep j (M'.interiorEmbedding i).val
    have hb : P *ᵥ (Pi.single j 1 : Fin n × Fin n → ℝ) = b := by
      funext i
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
      exact poissonDyadicSquare_prolong_evaluation M M' i j
    have hg : EqOn (M.interiorBasisRep j) 0 (frontier (D' : Set V)) := by
      rw [d]
      exact M.interiorBasisRep_eqOn_frontier j
    have hcoarse : (squareQ1DirichletNodalMap M (Pi.single j 1)).val =
        M.mesh.q1Interp (squareVertexHatData M j) := by
      change squareQ1LineNodalMap M (Pi.single j 1) = _
      rw [squareQ1LineNodalMap_eq_sum, Finset.sum_eq_single j]
      · have hbase : poissonQ1MassBasis M.mesh (M.interiorEmbedding j) =
            M.mesh.q1NodalInterpolation (Pi.single (M.interiorEmbedding j) 1) := by
          rw [poissonQ1MassBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
        rw [Pi.single_eq_same, one_smul, hbase]
        rfl
      · intro i _ hi
        rw [Pi.single_eq_of_ne hi, zero_smul]
      · simp
    apply Subtype.ext
    rw [hU, hb]
    change cast (congrArg (SobolevEuclidean 2 1 2) d) (squareQ1DirichletNodalMap M'
      (fun i => M.interiorBasisRep j (M'.interiorEmbedding i).val)).val =
        (squareQ1DirichletNodalMap M (Pi.single j 1)).val
    rw [squareQ1DirichletNodalMap_interpolate M' (M.interiorBasisRep j) hg, hcoarse]
    have hc (Z : Opens V) (hd : D' = Z) (v : SobolevEuclidean 2 1 2 D') :
        cast (congrArg (SobolevEuclidean 2 1 2) hd) v =
          (hd ▸ v : SobolevEuclidean 2 1 2 Z) := by
      cases hd
      rfl
    rw [hc D d]
    exact poissonDyadicSquare_q1Interp M M' (squareVertexHatData M j)
  exact LinearMap.congr_fun he a

end
end ElmanSilvesterWathen.Chapter02
