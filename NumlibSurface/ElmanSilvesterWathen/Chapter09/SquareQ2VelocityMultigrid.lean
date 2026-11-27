/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PoissonRectangleRefinement
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareLevelPhysical
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareQ2Multigrid
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityNodalVelocity

/-!
# A refined bilinear V-cycle metric for the square biquadratic velocity

For the uniform dyadic unit-square family, the free velocity nodes in
each coordinate are exactly the free nodes of the once-refined bilinear
grid. This module assembles the physical viscous block in those coordinates.

## Deviations from the source

* **Section 9.4**, discussion following (9.80) of [elman2014finite]. The
  comparison here concerns the viscous block and the scalar V-cycle metric.
  The treatment of convection and of the augmented pressure term requires
  separate bounds.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter02 Chapter03 Chapter04 Chapter10 Chapter11 Matrix Module
  Set TopologicalSpace
open scoped Matrix Kronecker

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "S" => SobolevEuclidean 2 1 2 G
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)
local notation "positiveOne" => (zero_lt_one : (0 : ℝ) < 1)

attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype
  cavityQ2FreeNodeFintype cavityQ2FreeNodeDecidableEq

variable (m l : ℕ)

local notation "N" => poissonSquareLevelSize m l
local notation "H" => poissonSquareLevelWidth m l 1
local notation "I₂" => (Fin (2 * N + 1) × Fin (2 * N + 1))
local notation "Cell" => Fin (N + 1) × Fin (N + 1)

/-- The physical unit-square partition equipped with its whole-side
triangular refinement. The rectangular cells are the given dyadic level. -/
def poissonSquareQ2VelocityMesh : PoissonRectangleQ1Mesh G Cell :=
  (poissonSquareLevelMesh m l).toPoissonRectanglePartition.diagonalMesh
    (poissonSquareLevelMesh m l).meet

local notation "M" => poissonSquareQ2VelocityMesh m l

/-- Each physical side is identified with the corresponding whole triangle
edge. This supplies the homogeneous Q₂ cavity nodal basis. -/
def poissonSquareQ2VelocitySideRefinement : PoissonRectangleSideRefinement M :=
  (poissonSquareLevelMesh m l).toPoissonRectanglePartition.diagonalSideRefinement
    (poissonSquareLevelMesh m l).meet

/-- The side refinement uses exactly the physical cells of the dyadic level. -/
theorem poissonSquareQ2VelocityMesh_cells (c : Cell) :
    (M).cells c = poissonUniformSquareCell (poissonSquareLevelWidth_pos m l) c :=
  poissonSquareLevelMesh_cells m l c

private def q2GridPoint (ij : ℕ × ℕ) : V :=
  planeVector ((ij.1 : ℝ) * (H / 2)) ((ij.2 : ℝ) * (H / 2))

/-- Physical position of the free Q₂ node numbered by the matching
refined-grid interior vertex index. -/
def poissonSquareQ2FreePoint (i : I₂) : V :=
  q2GridPoint m l ((i.1 : ℕ) + 1, (i.2 : ℕ) + 1)

private theorem q2GridPoint_injective : Function.Injective (q2GridPoint m l) := by
  intro i j hij
  have hn : H / 2 ≠ 0 := (half_pos (poissonSquareLevelWidth_pos m l)).ne'
  have h₀ := congrArg (fun x : V => x 0) hij
  have h₁ := congrArg (fun x : V => x 1) hij
  simp only [q2GridPoint, planeVector_zero_coord, planeVector_one_coord] at h₀ h₁
  exact Prod.ext (by exact_mod_cast mul_right_cancel₀ hn h₀)
    (by exact_mod_cast mul_right_cancel₀ hn h₁)

private theorem q2GridPoint_mem (ij : ℕ × ℕ) :
    q2GridPoint m l ij ∈ (G : Set V) ↔
      (0 < ij.1 ∧ ij.1 < 2 * (N + 1)) ∧ (0 < ij.2 ∧ ij.2 < 2 * (N + 1)) := by
  have hp := half_pos (poissonSquareLevelWidth_pos m l)
  have htop : ((2 * (N + 1) : ℕ) : ℝ) * (H / 2) = 1 := by
    push_cast
    unfold poissonSquareLevelWidth
    field_simp
  have h (j : ℕ) : (j : ℝ) * (H / 2) ∈ Ioo (0 : ℝ) 1 ↔
      0 < j ∧ j < 2 * (N + 1) := by
    have hlt : (j : ℝ) * (H / 2) < 1 ↔ j < 2 * (N + 1) := by
      calc
        _ ↔ (j : ℝ) * (H / 2) < ((2 * (N + 1) : ℕ) : ℝ) * (H / 2) :=
          (congrArg (fun s : ℝ => (j : ℝ) * (H / 2) < s) htop.symm).to_iff
        _ ↔ _ := by
          rw [mul_lt_mul_iff_left₀ hp]
          norm_cast
    rw [mem_Ioo, mul_pos_iff_of_pos_right hp, hlt, Nat.cast_pos]
  change q2GridPoint m l ij 0 ∈ Ioo 0 1 ∧ q2GridPoint m l ij 1 ∈ Ioo 0 1 ↔ _
  simp only [q2GridPoint, planeVector_zero_coord, planeVector_one_coord, h]

private theorem q2VelocityMesh_node (c : Cell) (j : Fin 3 × Fin 3) :
    (rectangularQ2Node M c j).val =
      q2GridPoint m l (2 * (c.1 : ℕ) + (j.1 : ℕ), 2 * (c.2 : ℕ) + (j.2 : ℕ)) := by
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  constructor
  · change (rectangularQ2Node M c j).val 0 = _
    have hx : (rectangularQ2Node M c j).val 0 =
        ((M).cells c).width / 2 * q2Axis j.1 + ((M).cells c).center 0 := by
      change ((((M).cells c).tensorNode G₂ ![j.1, j.2]) : V) 0 = _
      rw [PoissonRectangle.tensorNode, PiLp.add_apply, PoissonRectangle.linearPart_apply,
        Matrix.cons_val_zero, PoissonRectangleNodalGrid.evenlySpaced_two_axis]
      rfl
    rw [hx, poissonSquareQ2VelocityMesh_cells, q2GridPoint, planeVector_zero_coord]
    rcases j with ⟨a, b⟩
    fin_cases a <;> simp [poissonUniformSquareCell, q2Axis] <;> ring
  · change (rectangularQ2Node M c j).val 1 = _
    rw [rectangularQ2Node_vertical, poissonSquareQ2VelocityMesh_cells, q2GridPoint,
      planeVector_one_coord]
    rcases j with ⟨a, b⟩
    fin_cases b <;> simp [poissonUniformSquareCell, q2Axis] <;> ring

private theorem q2FreePoint_mem_nodes (i : I₂) :
    poissonSquareQ2FreePoint m l i ∈ (M).tensorNodeSet G₂ := by
  let s₀ := (i.1 : ℕ) + 1
  let s₁ := (i.2 : ℕ) + 1
  have h₀ : s₀ < 2 * (N + 1) := by
    have hi : (i.1 : ℕ) < 2 * N + 1 := i.1.isLt
    dsimp [s₀]
    omega
  have h₁ : s₁ < 2 * (N + 1) := by
    have hi : (i.2 : ℕ) < 2 * N + 1 := i.2.isLt
    dsimp [s₁]
    omega
  let c : Cell := (⟨s₀ / 2, by omega⟩, ⟨s₁ / 2, by omega⟩)
  let j : Fin 3 × Fin 3 := (⟨s₀ % 2, by omega⟩, ⟨s₁ % 2, by omega⟩)
  have he : (rectangularQ2Node M c j).val = poissonSquareQ2FreePoint m l i := by
    rw [q2VelocityMesh_node, poissonSquareQ2FreePoint]
    congr 1
    apply Prod.ext <;> dsimp [c, j, s₀, s₁] <;> omega
  exact he ▸ (rectangularQ2Node M c j).property

private def q2FreeIndex (i : I₂) : CavityQ2FreeNode M :=
  ⟨⟨poissonSquareQ2FreePoint m l i, q2FreePoint_mem_nodes m l i⟩, fun hf => by
    have hi : poissonSquareQ2FreePoint m l i ∈ (G : Set V) := by
      rw [poissonSquareQ2FreePoint, q2GridPoint_mem]
      have h₀ : (i.1 : ℕ) < 2 * N + 1 := i.1.isLt
      have h₁ : (i.2 : ℕ) < 2 * N + 1 := i.2.isLt
      omega
    rw [frontier, (G).isOpen.interior_eq] at hf
    exact hf.2 hi⟩

private theorem q2FreeIndex_bijective : Function.Bijective (q2FreeIndex m l) := by
  constructor
  · intro a b h
    have hh := (q2GridPoint_injective m l) (congrArg (fun x => x.val.val) h)
    exact Prod.ext (Fin.ext (by have := congrArg Prod.fst hh; omega))
      (Fin.ext (by have := congrArg Prod.snd hh; omega))
  · intro i
    obtain ⟨⟨c, j⟩, hj⟩ := i.val.property
    let jp := (j 0, j 1)
    have hloc : (rectangularQ2Node M c jp).val = i.val.val := by
      change ((M).cells c).tensorNode G₂ ![j 0, j 1] = _
      rw [show (![j 0, j 1] : Fin 2 → Fin 3) = j from by
        funext k
        fin_cases k <;> rfl]
      exact hj
    let s₀ := 2 * (c.1 : ℕ) + (jp.1 : ℕ)
    let s₁ := 2 * (c.2 : ℕ) + (jp.2 : ℕ)
    have hi : q2GridPoint m l (s₀, s₁) = i.val.val :=
      (q2VelocityMesh_node m l c jp).symm.trans hloc
    have hs := (q2GridPoint_mem m l (s₀, s₁)).1 (hi ▸ cavityQ2FreeNode_mem_cavity M i)
    change (0 < s₀ ∧ s₀ < 2 * (N + 1)) ∧ (0 < s₁ ∧ s₁ < 2 * (N + 1)) at hs
    have hs₀ : (s₀ - 1) < poissonSquareLevelSize m (l + 1) := by
      change (s₀ - 1) < 2 * N + 1
      omega
    have hs₁ : (s₁ - 1) < poissonSquareLevelSize m (l + 1) := by
      change (s₁ - 1) < 2 * N + 1
      omega
    refine ⟨(⟨s₀ - 1, hs₀⟩, ⟨s₁ - 1, hs₁⟩), Subtype.ext (Subtype.ext ?_)⟩
    change q2GridPoint m l (s₀ - 1 + 1, s₁ - 1 + 1) = i.val.val
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ s₀), Nat.sub_add_cancel (by omega : 1 ≤ s₁)]

/-- All and only the physical interior Q₂ nodes have the once-refined
Q₁ vertex indices, with the same coordinate ordering. -/
def poissonSquareQ2FreeNodeEquiv : I₂ ≃ CavityQ2FreeNode M :=
  Equiv.ofBijective (q2FreeIndex m l) (q2FreeIndex_bijective m l)

/-- The numbering equivalence preserves the physical refined-grid points. -/
theorem poissonSquareQ2FreeNodeEquiv_apply_val (i : I₂) :
    (poissonSquareQ2FreeNodeEquiv m l i).val.val = poissonSquareQ2FreePoint m l i := rfl

/-- A Q₂ free node and the corresponding once-refined bilinear vertex
are the same physical point. -/
theorem poissonSquareQ2FreePoint_eq_refinedVertex (i : poissonSquareLevel m (l + 1)) :
    poissonSquareQ2FreePoint m l i = ((squareLevelMesh m (l + 1)).interiorEmbedding i).val := by
  rw [PoissonUniformSquareMesh.interiorEmbedding_val]
  have hw : poissonSquareLevelWidth m (l + 1) 1 = H / 2 :=
    poissonSquareLevelSize_meshWidth m l 1
  rw [hw]
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  simp [poissonSquareQ2FreePoint, q2GridPoint, planeVector, Nat.cast_add]

/-- The refined index order embeds into the full conforming Q₂ node set
by retaining precisely the interior physical nodes. -/
def poissonSquareQ2FreeNodeEmbedding : I₂ ↪ (M).TensorNode G₂ :=
  (poissonSquareQ2FreeNodeEquiv m l).toEmbedding.trans (cavityQ2FreeNodes M)

private theorem q2VelocityEmbedding_val (i : I₂) :
    (poissonSquareQ2FreeNodeEmbedding m l i).val = poissonSquareQ2FreePoint m l i := rfl

private theorem q2VelocityEmbedding_eq_cellNode (c : Cell) (i : I₂) (j : Fin 3 × Fin 3) :
    poissonSquareQ2FreeNodeEmbedding m l i = rectangularQ2Node M c j ↔
      (i.1 : ℕ) + 1 = 2 * (c.1 : ℕ) + (j.1 : ℕ) ∧
      (i.2 : ℕ) + 1 = 2 * (c.2 : ℕ) + (j.2 : ℕ) := by
  rw [Subtype.ext_iff, q2VelocityMesh_node, q2VelocityEmbedding_val, poissonSquareQ2FreePoint,
    (q2GridPoint_injective m l).eq_iff, Prod.mk.injEq]

private theorem q2VelocityScatter (c : Cell) :
    (connectivity (rectangularQ2Node M c) :
        Matrix ((M).TensorNode G₂) (Fin 3 × Fin 3) ℝ).submatrix
          (poissonSquareQ2FreeNodeEmbedding m l) id =
      poissonSquareQ2AxisScatter N c.1 ⊗ₖ poissonSquareQ2AxisScatter N c.2 := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, connectivity_apply, Matrix.kroneckerMap_apply,
    poissonSquareQ2AxisScatter, Matrix.of_apply]
  by_cases h₀ : (i.1 : ℕ) + 1 = 2 * (c.1 : ℕ) + (j.1 : ℕ) <;>
    by_cases h₁ : (i.2 : ℕ) + 1 = 2 * (c.2 : ℕ) + (j.2 : ℕ) <;>
    simp [q2VelocityEmbedding_eq_cellNode, h₀, h₁]

set_option maxHeartbeats 1000000 in
-- The assembled matrices contain several dependent index types.
open scoped Classical in
private theorem q2VelocityScalarStiffness :
    (poissonStiffness ((M).tensorNodalBasis G₂)).submatrix
      (poissonSquareQ2FreeNodeEmbedding m l) (poissonSquareQ2FreeNodeEmbedding m l) =
        poissonSquareQ2AssembledStiffness N := by
  let ip := poissonSquareQ2FreeNodeEmbedding m l
  rw [rectangularQ2Stiffness_assembly, poissonSquareQ2AssembledStiffness]
  change (∑ c : Cell, connectivity (rectangularQ2Node M c) *
    rectangleQ2Stiffness ((M).cells c) *
    (connectivity (rectangularQ2Node M c))ᵀ).submatrix ip ip = _
  have hK (c : Cell) : rectangleQ2Stiffness ((M).cells c) = q2CellStiffness 1 1 := by
    rw [rectangleQ2Stiffness_eq, poissonSquareQ2VelocityMesh_cells]
    change q2CellStiffness (H / H) (H / H) = _
    rw [div_self (poissonSquareLevelWidth_pos m l).ne']
  have hcell (c : Cell) :
      (connectivity (rectangularQ2Node M c) * rectangleQ2Stiffness ((M).cells c) *
          (connectivity (rectangularQ2Node M c))ᵀ).submatrix ip ip =
        (poissonSquareQ2AxisScatter N c.1 ⊗ₖ poissonSquareQ2AxisScatter N c.2) *
          q2CellStiffness 1 1 *
          (poissonSquareQ2AxisScatter N c.1 ⊗ₖ poissonSquareQ2AxisScatter N c.2)ᵀ := by
    let K := rectangleQ2Stiffness ((M).cells c)
    let C : Matrix ((M).TensorNode G₂) (Fin 3 × Fin 3) ℝ := connectivity (rectangularQ2Node M c)
    change (C * K * Cᵀ).submatrix ip ip = _
    rw [Matrix.submatrix_mul _ _ ip id ip Function.bijective_id,
      Matrix.submatrix_mul _ _ ip id id Function.bijective_id]
    have htrans : (Cᵀ).submatrix id ip = (C.submatrix ip id)ᵀ := rfl
    rw [htrans, show K.submatrix id id = K from rfl]
    dsimp only [K, C, ip]
    rw [hK c, q2VelocityScatter]
  calc
    _ = ∑ c : Cell, (connectivity (rectangularQ2Node M c) *
        rectangleQ2Stiffness ((M).cells c) *
        (connectivity (rectangularQ2Node M c))ᵀ).submatrix ip ip := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.submatrix_apply, Matrix.sum_apply]
    _ = _ := Finset.sum_congr rfl fun c _ => hcell c

/-- The retained scalar nodal basis in the same physical ordering as the
once-refined Q₁ grid. -/
def poissonSquareQ2NodalScalarBasis :
    Basis I₂ ℝ (rectangularQ2FreeScalarSpace M (poissonSquareQ2FreeNodeEmbedding m l)) :=
  rectangularQ2FreeScalarBasis M (poissonSquareQ2FreeNodeEmbedding m l)

/-- The physical scalar Galerkin stiffness in that basis is precisely
the assembled Chapter 2 matrix. -/
theorem poissonSquareQ2NodalScalarStiffness :
    poissonStiffness (poissonSquareQ2NodalScalarBasis m l) =
      poissonSquareQ2AssembledStiffness N := by
  refine Eq.trans ?_ (q2VelocityScalarStiffness m l)
  ext i j
  simp only [poissonStiffness, SesqForm.gramMatrix_apply, poissonSquareQ2NodalScalarBasis,
    rectangularQ2FreeScalarBasis_apply, Matrix.submatrix_apply]

/-- The full homogeneous velocity basis in the refined nodal index order.
Each degree of freedom is a physical Q₂ shape in one component. -/
def poissonSquareQ2NodalVelocityBasis :
    Basis (I₂ × Fin 2) ℝ (stokesRectangleQ2VelocitySpace M) :=
  (cavityQ2NodalVelocityBasis positiveOne positiveOne M
    (poissonSquareQ2VelocitySideRefinement m l)).reindex
      ((poissonSquareQ2FreeNodeEquiv m l).symm.prodCongr (Equiv.refl (Fin 2)))

/-- The reindexed basis uses exactly the scalar Q₂ shape at the corresponding
physical node in its named Cartesian velocity component. -/
theorem poissonSquareQ2NodalVelocityBasis_apply (i : I₂) (a : Fin 2) :
    (poissonSquareQ2NodalVelocityBasis m l (i, a) : StokesVelocity G) =
      PiLp.single 2 a (((M).tensorNodalBasis G₂ (poissonSquareQ2FreeNodeEquiv m l i).val) : S) := by
  rw [poissonSquareQ2NodalVelocityBasis, Basis.reindex_apply]
  exact cavityQ2NodalVelocityBasis_apply positiveOne positiveOne M
    (poissonSquareQ2VelocitySideRefinement m l) (poissonSquareQ2FreeNodeEquiv m l i) a

/-- In the common numbering the vector basis consists of the scalar free
basis inserted into the two Cartesian components. -/
theorem poissonSquareQ2NodalVelocityBasis_eq_single_scalar (i : I₂) (a : Fin 2) :
    (poissonSquareQ2NodalVelocityBasis m l (i, a) : StokesVelocity G) =
      PiLp.single 2 a (poissonSquareQ2NodalScalarBasis m l i : S) := by
  rw [poissonSquareQ2NodalVelocityBasis_apply, poissonSquareQ2NodalScalarBasis,
    rectangularQ2FreeScalarBasis_apply]
  rfl

set_option maxHeartbeats 750000 in
-- Rewrite the physical vector basis before reducing the scalar Gram entry.
/-- The physical viscous matrix on the entire homogeneous nodal velocity
space has two copies of the assembled scalar Q₂ stiffness in the exact
indexing used by the once-refined Q₁ V cycle. -/
theorem poissonSquareQ2NodalVelocityStiffness :
    mixedStokesStiffness G (poissonSquareQ2NodalVelocityBasis m l) =
      blockDiagonal (fun _ : Fin 2 => poissonSquareQ2AssembledStiffness N) := by
  rw [← q2VelocityScalarStiffness m l]
  apply Matrix.ext
  rintro ⟨i, a⟩ ⟨j, b⟩
  rw [mixedStokesStiffness, poissonSquareQ2NodalVelocityBasis_apply,
    poissonSquareQ2NodalVelocityBasis_apply, stokesVelocityForm_single, blockDiagonal_apply]
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl, ite_eq_left rfl]
    rfl
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]


private theorem twoComponent_quadratic {I : Type*} [Fintype I] (Q : Matrix I I ℝ)
    (x : I × Fin 2 → ℝ) :
    x ⬝ᵥ (blockDiagonal (fun _ : Fin 2 => Q) *ᵥ x) =
      ∑ a : Fin 2, (fun i => x (i, a)) ⬝ᵥ (Q *ᵥ fun i => x (i, a)) := by
  have hRow (i : I) (a : Fin 2) :
      (blockDiagonal (fun _ : Fin 2 => Q) *ᵥ x) (i, a) =
        (Q *ᵥ fun j => x (j, a)) i := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [dotProduct, Fintype.sum_prod_type_right]
  simp only [hRow, dotProduct]

private theorem twoComponent_posDef {I : Type*} [Finite I] {Q : Matrix I I ℝ} (hQ : Q.PosDef) :
    (blockDiagonal (fun _ : Fin 2 => Q)).PosDef := by
  let := Fintype.ofFinite I
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, ?_⟩
  · change (blockDiagonal (fun _ : Fin 2 => Q))ᴴ = _
    rw [blockDiagonal_conjTranspose]
    exact congrArg blockDiagonal (funext fun _ : Fin 2 => hQ.isHermitian)
  · intro x hx
    rw [star_trivial, twoComponent_quadratic]
    obtain ⟨a, ha⟩ : ∃ a : Fin 2, (fun i => x (i, a)) ≠ 0 := by
      by_contra! hall
      apply hx
      funext p
      exact congrFun (hall p.2) p.1
    apply Finset.sum_pos'
    · intro b _
      simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg (fun i => x (i, b))
    · refine ⟨a, Finset.mem_univ a, ?_⟩
      simpa only [star_trivial] using hQ.dotProduct_mulVec_pos ha

/-- The physical stiffness on the entire homogeneous nodal velocity
space is positive definite. -/
theorem poissonSquareQ2NodalVelocityStiffness_posDef :
    (mixedStokesStiffness G (poissonSquareQ2NodalVelocityBasis m l)).PosDef := by
  rw [poissonSquareQ2NodalVelocityStiffness]
  exact twoComponent_posDef (poissonSquareQ2AssembledStiffness_posDef N)

set_option maxHeartbeats 1100000 in
-- The component response and the two hierarchy levels share dependent index types.
/-- Two independently applied refined bilinear V cycles define an SPD
inverse metric and a mesh-uniform comparison with the physical Q₂ velocity
stiffness. The constants are those of the scalar comparison on the same
nodal ordering. -/
theorem poissonSquareQ2VelocityVCycle_bounds :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m k, 0 < k → ∀ l,
      let I := Fin (2 * poissonSquareLevelSize m l + 1) × Fin (2 * poissonSquareLevelSize m l + 1)
      let B : Matrix I I ℝ := Matrix.toEuclideanLin.symm (poissonSquareQ1VCycle m k (l + 1))
      let R := blockDiagonal (fun _ : Fin 2 => B)
      let A := mixedStokesStiffness G (poissonSquareQ2NodalVelocityBasis m l)
      let q := K / (K + (k : ℝ))
      R.PosDef ∧ R⁻¹ = blockDiagonal (fun _ : Fin 2 => B⁻¹) ∧ 0 < (1 - q) / 3 ∧
        ∀ x : I × Fin 2 → ℝ,
          (1 - q) / 3 * (x ⬝ᵥ (R⁻¹ *ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ x) ∧
            x ⬝ᵥ (A *ᵥ x) ≤ 4 * (1 + q) * (x ⬝ᵥ (R⁻¹ *ᵥ x)) := by
  obtain ⟨K, hK, hVC⟩ := poissonSquareQ1VCycle_preconditioner_bounds
  refine ⟨K, hK, fun m k hk l => ?_⟩
  dsimp only
  let n := poissonSquareLevelSize m l
  let I := Fin (2 * n + 1) × Fin (2 * n + 1)
  let B : Matrix I I ℝ := Matrix.toEuclideanLin.symm (poissonSquareQ1VCycle m k (l + 1))
  let R := blockDiagonal (fun _ : Fin 2 => B)
  let A₁ : Matrix I I ℝ := poissonSquareQ1AssembledStiffness (2 * n + 1)
  let A₂ : Matrix I I ℝ := poissonSquareQ2AssembledStiffness n
  let q := K / (K + (k : ℝ))
  obtain ⟨hB, hq, hV⟩ := hVC m k hk (l + 1)
  have hB' : B.PosDef := hB
  have hRinv : R⁻¹ = blockDiagonal (fun _ : Fin 2 => B⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [show R = blockDiagonal (fun _ : Fin 2 => B) from rfl, ← Matrix.blockDiagonal_mul]
    have hI : B * B⁻¹ = 1 :=
      Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB'.isUnit)
    simp only [hI]
    exact Matrix.blockDiagonal_one
  refine ⟨twoComponent_posDef hB', hRinv, div_pos (sub_pos.mpr hq) (by norm_num), ?_⟩
  intro x
  have hcomp (z : I → ℝ) :
      (1 - q) / 3 * (z ⬝ᵥ (B⁻¹ *ᵥ z)) ≤ z ⬝ᵥ (A₂ *ᵥ z) ∧
        z ⬝ᵥ (A₂ *ᵥ z) ≤ 4 * (1 + q) * (z ⬝ᵥ (B⁻¹ *ᵥ z)) := by
    have hV' : (1 - q) * (z ⬝ᵥ (B⁻¹ *ᵥ z)) ≤ z ⬝ᵥ (A₁ *ᵥ z) ∧
      z ⬝ᵥ (A₁ *ᵥ z) ≤ (1 + q) * (z ⬝ᵥ (B⁻¹ *ᵥ z)) := hV z
    obtain ⟨hL, hU⟩ := poissonSquareQ2_refinedQ1_bounds n
    have hL' : 0 ≤ star z ⬝ᵥ ((A₂ - (1 / 3 : ℝ) • A₁) *ᵥ z) :=
      hL.dotProduct_mulVec_nonneg z
    have hU' : 0 ≤ star z ⬝ᵥ (((4 : ℝ) • A₁ - A₂) *ᵥ z) :=
      hU.dotProduct_mulVec_nonneg z
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul] at hL' hU'
    have hleft := (mul_le_mul_of_nonneg_left hV'.1 (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans
      (sub_nonneg.mp hL')
    have hright := (sub_nonneg.mp hU').trans
      (mul_le_mul_of_nonneg_left hV'.2 (by norm_num : (0 : ℝ) ≤ 4))
    constructor <;> linarith only [hleft, hright]
  change (1 - q) / 3 * (x ⬝ᵥ (R⁻¹ *ᵥ x)) ≤
      x ⬝ᵥ (mixedStokesStiffness G (poissonSquareQ2NodalVelocityBasis m l) *ᵥ x) ∧
    x ⬝ᵥ (mixedStokesStiffness G (poissonSquareQ2NodalVelocityBasis m l) *ᵥ x) ≤
      4 * (1 + q) * (x ⬝ᵥ (R⁻¹ *ᵥ x))
  simp only [hRinv, poissonSquareQ2NodalVelocityStiffness, twoComponent_quadratic, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun a _ => (hcomp (fun i => x (i, a))).1,
    Finset.sum_le_sum fun a _ => (hcomp (fun i => x (i, a))).2⟩


end

end ElmanSilvesterWathen.Chapter09
