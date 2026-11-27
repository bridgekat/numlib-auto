/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.DyadicSquareNodal
import NumlibSurface.ElmanSilvesterWathen.Chapter02.UniformSquareTriangles
import NumlibSurface.ElmanSilvesterWathen.Chapter11.Section01

/-! # Physical finite element bases for the dyadic square hierarchy -/

open Matrix MeasureTheory Set TopologicalSpace
open scoped Matrix

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Chapter07

noncomputable section

local notation "V" => FlowSpace 2

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local notation "G" => Chapter11.rectangularCavity 1 1
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D

/-- Every physical mesh width in the unit-square hierarchy is positive. -/
theorem poissonSquareLevelWidth_pos (m l : ℕ) : 0 < poissonSquareLevelWidth m l 1 := by
  unfold poissonSquareLevelWidth
  positivity

/-- Each actual uniform square level is transported to the common physical unit square. -/
theorem poissonSquareLevel_domain (m l : ℕ) :
    poissonUniformSquareDomain (poissonSquareLevelSize m l) (poissonSquareLevelWidth m l 1) =
      G := by
  have h : ((poissonSquareLevelSize m l : ℝ) + 1) ≠ 0 := by positivity
  unfold poissonUniformSquareDomain poissonSquareLevelWidth Chapter11.rectangularCavity
  rw [mul_div_cancel₀ _ h]
  ext x
  rw [EuclideanSpace.mem_rect]
  change (0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1) ↔
    ((0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1))
  tauto

/-- The actual uniform square mesh at a dyadic hierarchy level. -/
def squareLevelMesh (m l : ℕ) :
    PoissonUniformSquareMesh (poissonSquareLevelSize m l) (poissonSquareLevelWidth_pos m l) :=
  poissonUniformSquareMesh _ (poissonSquareLevelWidth_pos m l)

private def squareGridFreeSpace {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) : Submodule ℝ H[poissonUniformSquareDomain n h] :=
  Submodule.span ℝ (Set.range fun j =>
    (poissonQ1MassBasis M.mesh (M.interiorEmbedding j) : H[poissonUniformSquareDomain n h]))

private def squareGridTransportedSpace {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) {D : Opens V}
    (he : poissonUniformSquareDomain n h = D) : Submodule ℝ H[D] :=
  he ▸ squareGridFreeSpace M

private def squareGridTransportedBasis {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) {D : Opens V}
    (he : poissonUniformSquareDomain n h = D) :
    Module.Basis (Fin n × Fin n) ℝ (squareGridTransportedSpace M he) := by
  subst D
  exact poissonFreeNodalBasis (poissonQ1MassBasis M.mesh) M.interiorEmbedding

/-- The physical homogeneous bilinear space on a level of the unit-square hierarchy. -/
def poissonSquareLevelSpace (m l : ℕ) : Submodule ℝ H[G] :=
  squareGridTransportedSpace (squareLevelMesh m l) (poissonSquareLevel_domain m l)

/-- The physical free-node basis realizes the algebraic level index order. -/
def poissonSquareLevelBasis (m l : ℕ) :
    Module.Basis (poissonSquareLevel m l) ℝ (poissonSquareLevelSpace m l) :=
  squareGridTransportedBasis (squareLevelMesh m l) (poissonSquareLevel_domain m l)

/-- The transported basis on the unit square consists of the actual
free nodal hats in the physical square grid ordering. -/
theorem poissonSquareLevelBasis_val (m l : ℕ) (i : poissonSquareLevel m l) :
    let M := squareLevelMesh m l
    (poissonSquareLevelBasis m l i).val =
      (poissonSquareLevel_domain m l ▸
        (poissonQ1MassBasis M.mesh (M.interiorEmbedding i)).val) := by
  have aux {n : ℕ} {h : ℝ} {hh : 0 < h} (M : PoissonUniformSquareMesh n hh)
      (X : Opens V) (he : poissonUniformSquareDomain n h = X) (j : Fin n × Fin n) :
      (squareGridTransportedBasis M he j).val =
        (he ▸ (poissonQ1MassBasis M.mesh (M.interiorEmbedding j) :
          H[poissonUniformSquareDomain n h])) := by
    subst X
    unfold squareGridTransportedBasis poissonFreeNodalBasis
    exact Module.Basis.coe_span_apply _ j
  exact aux (squareLevelMesh m l) G (poissonSquareLevel_domain m l) i

private def squareLevelNodalMap (m l : ℕ) : (poissonSquareLevel m l → ℝ) →ₗ[ℝ] H[G] :=
  poissonSquareLevel_domain m l ▸ squareQ1LineNodalMap (squareLevelMesh m l)

private theorem squareGridExpansion_eq_lineNodalMap {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) :
    poissonBasisExpansion (poissonFreeNodalBasis (poissonQ1MassBasis M.mesh) M.interiorEmbedding) =
      squareQ1LineNodalMap M := by
  apply LinearMap.ext
  intro a
  rw [squareQ1LineNodalMap_eq_sum]
  change ((poissonFreeNodalBasis (poissonQ1MassBasis M.mesh) M.interiorEmbedding).equivFun.symm a :
    H[poissonUniformSquareDomain n h]) = _
  rw [Module.Basis.equivFun_symm_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact Module.Basis.coe_span_apply _ i

private theorem squareLevelBasisExpansion_eq (m l : ℕ) :
    poissonBasisExpansion (poissonSquareLevelBasis m l) = squareLevelNodalMap m l := by
  have aux {n : ℕ} {h : ℝ} {hh : 0 < h} (M : PoissonUniformSquareMesh n hh)
      (D : Opens V) (he : poissonUniformSquareDomain n h = D) :
      poissonBasisExpansion (squareGridTransportedBasis M he) =
        (he ▸ squareQ1LineNodalMap M : (Fin n × Fin n → ℝ) →ₗ[ℝ] H[D]) := by
    subst D
    exact squareGridExpansion_eq_lineNodalMap M
  exact aux (squareLevelMesh m l) G (poissonSquareLevel_domain m l)

private theorem squareNodalMap_comp_prolong_aux {n : ℕ} {h h' : ℝ}
    {hh : 0 < h} {hh' : 0 < h'} (hw : h' = h / 2)
    (M : PoissonUniformSquareMesh n hh) (M' : PoissonUniformSquareMesh (2 * n + 1) hh')
    {D : Opens V} (he : poissonUniformSquareDomain n h = D)
    (he' : poissonUniformSquareDomain (2 * n + 1) h' = D)
    (a : Fin n × Fin n → ℝ) :
    (he' ▸ squareQ1LineNodalMap M' :
      (Fin (2 * n + 1) × Fin (2 * n + 1) → ℝ) →ₗ[ℝ] H[D]) (poissonSquareQ1Prolong n *ᵥ a) =
    (he ▸ squareQ1LineNodalMap M : (Fin n × Fin n → ℝ) →ₗ[ℝ] H[D]) a := by
  subst h'
  subst D
  change
    (poissonUniformSquareDomain_dyadic n h ▸ squareQ1LineNodalMap M' :
      (Fin (2 * n + 1) × Fin (2 * n + 1) → ℝ) →ₗ[ℝ] H[poissonUniformSquareDomain n h])
      (poissonSquareQ1Prolong n *ᵥ a) = squareQ1LineNodalMap M a
  have ht (X : Opens V) (d : poissonUniformSquareDomain (2 * n + 1) (h / 2) = X)
      (b : Fin (2 * n + 1) × Fin (2 * n + 1) → ℝ) :
      ((d ▸ squareQ1DirichletNodalMap M' :
        (Fin (2 * n + 1) × Fin (2 * n + 1) → ℝ) →ₗ[ℝ] SobolevEuclideanZero 2 1 2 X) b).val =
        (d ▸ squareQ1LineNodalMap M' :
          (Fin (2 * n + 1) × Fin (2 * n + 1) → ℝ) →ₗ[ℝ] H[X]) b := by
    subst X
    rfl
  have hx := congrArg Subtype.val (poissonDyadicSquare_dirichletProlong M M' a)
  rw [ht] at hx
  exact hx

private theorem squareLevelNodalMap_prolong (m l : ℕ) (a : poissonSquareLevel m l → ℝ) :
    squareLevelNodalMap m (l + 1) (poissonSquareLevelProlong m l *ᵥ a) =
      squareLevelNodalMap m l a :=
  squareNodalMap_comp_prolong_aux (poissonSquareLevelSize_meshWidth m l 1)
    (squareLevelMesh m l) (squareLevelMesh m (l + 1))
    (poissonSquareLevel_domain m l) (poissonSquareLevel_domain m (l + 1)) a

/-- Each physical level space is contained in the next dyadic level. -/
theorem poissonSquareLevelSpace_le_succ (m l : ℕ) :
    poissonSquareLevelSpace m l ≤ poissonSquareLevelSpace m (l + 1) := by
  intro u hu
  let v : poissonSquareLevelSpace m l := ⟨u, hu⟩
  let a := (poissonSquareLevelBasis m l).equivFun v
  have he : poissonBasisExpansion (poissonSquareLevelBasis m l) a = u := by
    change (((poissonSquareLevelBasis m l).equivFun.symm
      ((poissonSquareLevelBasis m l).equivFun v)) : H[G]) = u
    rw [LinearEquiv.symm_apply_apply]
  rw [← he, squareLevelBasisExpansion_eq, ← squareLevelNodalMap_prolong,
    ← squareLevelBasisExpansion_eq]
  exact ((poissonSquareLevelBasis m (l + 1)).equivFun.symm _).property

/-- The assembled square prolongation is the matrix of the inclusion of the physical bases. -/
theorem poissonSquareLevelBasis_prolong (m l : ℕ) :
    poissonBasisProlongation (poissonSquareLevelBasis m l) (poissonSquareLevelBasis m (l + 1))
      (Submodule.inclusion (poissonSquareLevelSpace_le_succ m l)) =
        poissonSquareLevelProlong m l := by
  classical
  have hinj : Function.Injective (poissonBasisExpansion (poissonSquareLevelBasis m (l + 1))) :=
    Subtype.val_injective.comp (poissonSquareLevelBasis m (l + 1)).equivFun.symm.injective
  ext i j
  let a : poissonSquareLevel m l → ℝ := Pi.single j 1
  have he := poissonBasisProlongation_expand
    (poissonSquareLevelBasis m (l + 1)) (poissonSquareLevelBasis m l)
    (poissonSquareLevelSpace_le_succ m l) a
  rw [squareLevelBasisExpansion_eq, squareLevelBasisExpansion_eq,
    ← squareLevelNodalMap_prolong m l a] at he
  rw [← squareLevelBasisExpansion_eq] at he
  have h := congrFun (hinj he) i
  simpa only [a, Matrix.mulVec_single_one, Matrix.col_apply] using h

/-- The physical stiffness of the free bilinear basis equals the assembled level matrix. -/
theorem poissonSquareLevelBasis_stiffness (m l : ℕ) :
    poissonStiffness (poissonSquareLevelBasis m l) = poissonSquareLevelMatrix m l := by
  have aux {n : ℕ} {h : ℝ} {hh : 0 < h} (M : PoissonUniformSquareMesh n hh)
      (D : Opens V) (he : poissonUniformSquareDomain n h = D) :
      poissonStiffness (squareGridTransportedBasis M he) = poissonSquareQ1AssembledStiffness n := by
    subst D
    rw [poissonSquareQ1AssembledStiffness_eq]
    exact M.poissonSquarePhysicalStiffness_eq
  exact aux (squareLevelMesh m l) G (poissonSquareLevel_domain m l)

/-- The physical mass of the free bilinear basis is the assembled level mass. -/
theorem poissonSquareLevelBasis_mass (m l : ℕ) :
    poissonMassMatrix (poissonSquareLevelBasis m l) =
      poissonSquareQ1AssembledMass (poissonSquareLevelSize m l)
        (poissonSquareLevelWidth m l 1) := by
  have aux {n : ℕ} {h : ℝ} {hh : 0 < h} (M : PoissonUniformSquareMesh n hh)
      (D : Opens V) (he : poissonUniformSquareDomain n h = D) :
      poissonMassMatrix (squareGridTransportedBasis M he) = poissonSquareQ1AssembledMass n h := by
    subst D
    exact M.poissonSquarePhysicalMass_eq
  exact aux (squareLevelMesh m l) G (poissonSquareLevel_domain m l)
/-- The fitted rectangular mesh at a level, viewed over the common unit square. -/
def poissonSquareLevelMesh (m l : ℕ) : PoissonRectangleQ1Mesh G
    (Fin (poissonSquareLevelSize m l + 1) × Fin (poissonSquareLevelSize m l + 1)) :=
  poissonSquareLevel_domain m l ▸ (squareLevelMesh m l).mesh

/-- Each cell of a physical level is a square of its specified mesh width. -/
theorem poissonSquareLevelMesh_cells (m l : ℕ) (i : Fin (poissonSquareLevelSize m l + 1) ×
    Fin (poissonSquareLevelSize m l + 1)) :
    (poissonSquareLevelMesh m l).cells i =
      poissonUniformSquareCell (poissonSquareLevelWidth_pos m l) i := by
  have aux {n : ℕ} {h : ℝ} {hh : 0 < h} (M : PoissonUniformSquareMesh n hh)
      (D : Opens V) (he : poissonUniformSquareDomain n h = D) (i : Fin (n + 1) × Fin (n + 1)) :
      (he ▸ M.mesh : PoissonRectangleQ1Mesh D (Fin (n + 1) × Fin (n + 1))).cells i =
        poissonUniformSquareCell hh i := by
    subst D
    exact M.cells_eq i
  exact aux (squareLevelMesh m l) G (poissonSquareLevel_domain m l) i

/-- The physical free-node space is contained in the full bilinear space on the same grid. -/
theorem poissonSquareLevelSpace_le_q1Space (m l : ℕ) :
    poissonSquareLevelSpace m l ≤ (poissonSquareLevelMesh m l).q1Space := by
  have aux {n : ℕ} {h : ℝ} {hh : 0 < h} (M : PoissonUniformSquareMesh n hh)
      (D : Opens V) (he : poissonUniformSquareDomain n h = D) :
      squareGridTransportedSpace M he ≤
        (he ▸ M.mesh : PoissonRectangleQ1Mesh D (Fin (n + 1) × Fin (n + 1))).q1Space := by
    subst D
    exact Submodule.span_le.2 fun _ ⟨i, hi⟩ => hi ▸
      (poissonQ1MassBasis M.mesh (M.interiorEmbedding i)).property
  exact aux (squareLevelMesh m l) G (poissonSquareLevel_domain m l)

/-- Every function in the free-node space has homogeneous Dirichlet boundary data. -/
theorem poissonSquareLevelSpace_le_zero (m l : ℕ) :
    poissonSquareLevelSpace m l ≤ SobolevEuclideanZero 2 1 2 G := by
  have aux {n : ℕ} {h : ℝ} {hh : 0 < h} (M : PoissonUniformSquareMesh n hh)
      (D : Opens V) (he : poissonUniformSquareDomain n h = D) :
      squareGridTransportedSpace M he ≤ SobolevEuclideanZero 2 1 2 D := by
    subst D
    exact Submodule.span_le.2 (fun _ ⟨i, hi⟩ => hi ▸ M.interiorNodalBasis_mem_zero i)
  exact aux (squareLevelMesh m l) G (poissonSquareLevel_domain m l)

/-- The physical bilinear interpolant of pointwise zero boundary data lies in the free space. -/
theorem poissonSquareLevelMesh_q1Interp_mem (m l : ℕ) (g : V → ℝ)
    (hg : Set.EqOn g 0 (frontier (G : Set V))) :
    (poissonSquareLevelMesh m l).q1Interp g ∈ poissonSquareLevelSpace m l := by
  have aux {n : ℕ} {h : ℝ} {hh : 0 < h} (M : PoissonUniformSquareMesh n hh)
      (D : Opens V) (he : poissonUniformSquareDomain n h = D)
      (hg' : Set.EqOn g 0 (frontier (D : Set V))) :
      (he ▸ M.mesh : PoissonRectangleQ1Mesh D (Fin (n + 1) × Fin (n + 1))).q1Interp g ∈
        squareGridTransportedSpace M he := by
    subst D
    have he := squareQ1DirichletNodalMap_interpolate M g hg'
    change squareQ1LineNodalMap M (fun i => g (M.interiorEmbedding i).val) = M.mesh.q1Interp g at he
    rw [← he, ← squareGridExpansion_eq_lineNodalMap]
    exact ((poissonFreeNodalBasis (poissonQ1MassBasis M.mesh) M.interiorEmbedding).equivFun.symm
      (fun i => g (M.interiorEmbedding i).val)).property
  exact aux (squareLevelMesh m l) G (poissonSquareLevel_domain m l) hg

end
end ElmanSilvesterWathen.Chapter02
