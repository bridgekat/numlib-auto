/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquarePhysicalStencil

/-! # Physical vertical edge energy on a square cell mesh -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter02 Matrix MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped Matrix Kronecker

noncomputable section

local notation "V" => FlowSpace 2

private def squareNodalEdgeEnergy (z : Fin 4 → ℝ) : ℝ :=
  (1 / 6 : ℝ) * ((z 1 - z 0) ^ 2 + (z 2 - z 3) ^ 2 +
    ((z 1 - z 0) + (z 2 - z 3)) ^ 2 + (z 3 - z 0) ^ 2 + (z 2 - z 1) ^ 2 +
      ((z 3 - z 0) + (z 2 - z 1)) ^ 2)

private theorem squareNodalEdgeEnergy_eq (T : PoissonRectangle) (hT : T.width = T.height)
    (z : Fin 4 → ℝ) : z ⬝ᵥ (rectangleQ1Stiffness T *ᵥ z) = squareNodalEdgeEnergy z := by
  rw [poissonSquareQ1ElementStiffness_physical T hT]
  norm_num [squareNodalEdgeEnergy, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
    poissonSquareQ1ElementStiffness, Matrix.kroneckerMap_apply, poissonSquareCorner,
    symmTridiagonalToeplitz_apply', quadrilateralVertexIndex]
  ring

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

set_option maxHeartbeats 1500000 in
-- Pass from the conforming nodal coefficient vector to each finite cell scatter.
private theorem squarePhysicalEnergy_sum {D : Opens V} {I : Type*} [Fintype I]
    (M : PoissonRectangleQ1Mesh D I) (g : V → ℝ) :
    gradNorm (M.q1Interp g) ^ 2 =
      ∑ i, (fun a => g ((M.cells i).vertex a)) ⬝ᵥ
        (rectangleQ1Stiffness (M.cells i) *ᵥ fun a => g ((M.cells i).vertex a)) := by
  classical
  let c (j : M.Vertex) := g j.val
  let B := poissonQ1MassBasis M
  have hb : B.equivFun.symm c = M.q1NodalInterpolation c := by
    change (Module.Basis.ofEquivFun M.q1NodalInterpolation.symm).equivFun.symm c = _
    rw [Module.Basis.equivFun_ofEquivFun, LinearEquiv.symm_symm]
  let u : M.q1Space := ⟨M.q1Interp g, M.q1Interp_mem g⟩
  let d := M.q1NodalInterpolation.symm u
  have hd : (M.q1NodalInterpolation d).val = M.q1Interp g :=
    congrArg Subtype.val (M.q1NodalInterpolation.apply_symm_apply u)
  obtain ⟨v, hv, hvol, hnodes⟩ := M.q1NodalInterpolation_hasRepresentative d
  rw [hd] at hvol
  have heq := hv.eqOn_closure_of_ae_eq D.isOpen (M.continuousOn_glued g)
    (hvol.symm.trans (M.fn_q1Interp g))
  have hdc : d = c := by
    funext a
    obtain ⟨⟨i, j⟩, hj⟩ := a.property
    have ha : a.val ∈ closure (D : Set V) := hj ▸
      closure_mono (M.cell_le i) ((M.cells i).vertex_mem_closure_cell j)
    calc
      d a = v a.val := (hnodes a).symm
      _ = M.glued g a.val := heq ha
      _ = g a.val := by rw [← hj, M.glued_vertex]
      _ = c a := rfl
  have hb' : (B.equivFun.symm c : SobolevEuclidean 2 1 2 D) = M.q1Interp g := by
    rw [hb, ← hdc, hd]
  have hs : (∑ j, c j • (B j : SobolevEuclidean 2 1 2 D)) = M.q1Interp g := by
    rw [← hb', Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
    rfl
  rw [← hs, ← poissonStiffness_quadratic B]
  change c ⬝ᵥ (poissonStiffness (poissonQ1MassBasis M) *ᵥ c) = _
  rw [poissonQ1Stiffness_assembly M, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let C := (connectivity (poissonQ1MassNode M i) : Matrix M.Vertex (Fin 4) ℝ)
  have hc : c ᵥ* C = Cᵀ *ᵥ c := by
    simpa only [transpose_transpose] using vecMul_transpose Cᵀ c
  change c ⬝ᵥ ((C * rectangleQ1Stiffness (M.cells i) * Cᵀ) *ᵥ c) = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hc]
  simp only [C, transpose_connectivity_mulVec, c, poissonQ1MassNode]

private theorem squareNodalEdgeEnergy_nonneg (z : Fin 4 → ℝ) : 0 ≤ squareNodalEdgeEnergy z := by
  unfold squareNodalEdgeEnergy
  positivity

private theorem sq_vertical_le_squareNodalEdgeEnergy (z : Fin 4 → ℝ) :
    (z 3 - z 0) ^ 2 ≤ 6 * squareNodalEdgeEnergy z := by
  unfold squareNodalEdgeEnergy
  linarith only [sq_nonneg (z 1 - z 0), sq_nonneg (z 2 - z 3),
    sq_nonneg ((z 1 - z 0) + (z 2 - z 3)), sq_nonneg (z 2 - z 1),
    sq_nonneg ((z 3 - z 0) + (z 2 - z 1))]

set_option maxHeartbeats 1500000 in
-- Interior columns select distinct cells whose left edges carry their differences.
/-- The summed vertical differences on the interior columns are bounded
by the exact physical Q₁ gradient energy, even with arbitrary outlet nodal
values. This is a local square-cell stiffness estimate. -/
theorem stokesQ1PCartesian_interiorVerticalEnergy_le
    {D : Opens V} {n : ℕ}
    (M : PoissonRectangleQ1Mesh D (Fin (n + 1) × Fin (n + 1)))
    (P : Fin (n + 2) → Fin (n + 2) → V)
    (hw : ∀ ij, (M.cells ij).width = (M.cells ij).height)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)
    (g : V → ℝ) :
    (∑ i : Fin n, ∑ j : Fin (n + 1),
      (g (P i.succ.castSucc j.succ) - g (P i.succ.castSucc j.castSucc)) ^ 2) ≤
      6 * gradNorm (M.q1Interp g) ^ 2 := by
  rw [squarePhysicalEnergy_sum]
  simp only [Fintype.sum_prod_type, squareNodalEdgeEnergy_eq _ (hw _), Finset.mul_sum]
  let E (i j : Fin (n + 1)) :=
    squareNodalEdgeEnergy (fun a => g ((M.cells (i, j)).vertex a))
  change _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), 6 * E i j
  rw [Fin.sum_univ_succ]
  apply le_trans _ (le_add_of_nonneg_left _)
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have he := sq_vertical_le_squareNodalEdgeEnergy (fun a => g ((M.cells (i.succ, j)).vertex a))
    have hsw : (M.cells (i.succ, j)).vertex 0 = P i.succ.castSucc j.castSucc := by
      rw [hcorner]
      rfl
    have hnw : (M.cells (i.succ, j)).vertex 3 = P i.succ.castSucc j.succ := by
      rw [hcorner]
      rfl
    simpa only [hsw, hnw, E] using he
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num)
      (squareNodalEdgeEnergy_nonneg _)


/-- Vanishing assembled gradient energy makes every non-left column
constant along its vertical edges, including the free outlet column. -/
theorem stokesQ1Cartesian_eastColumn_eq_of_zeroEnergy
    {D : Opens V} {n : ℕ}
    (M : PoissonRectangleQ1Mesh D (Fin (n + 1) × Fin (n + 1)))
    (P : Fin (n + 2) → Fin (n + 2) → V)
    (hw : ∀ ij, (M.cells ij).width = (M.cells ij).height)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)
    (g : V → ℝ) (hg : gradNorm (M.q1Interp g) ^ 2 = 0)
    (i : Fin (n + 1)) (j : Fin (n + 2)) :
    g (P i.succ j) = g (P i.succ 0) := by
  rw [squarePhysicalEnergy_sum] at hg
  simp only [squareNodalEdgeEnergy_eq _ (hw _)] at hg
  let z (e : Fin (n + 1) × Fin (n + 1)) (a : Fin 4) := g ((M.cells e).vertex a)
  have hlocal (e : Fin (n + 1) × Fin (n + 1)) : squareNodalEdgeEnergy (z e) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => squareNodalEdgeEnergy_nonneg _)).mp hg
      e (Finset.mem_univ e)
  have hedge (k : Fin (n + 1)) : g (P i.succ k.succ) = g (P i.succ k.castSucc) := by
    let q := z (i, k)
    have h := hlocal (i, k)
    change squareNodalEdgeEnergy q = 0 at h
    unfold squareNodalEdgeEnergy at h
    have hz : (q 2 - q 1) ^ 2 = 0 := by
      apply le_antisymm _ (sq_nonneg _)
      linarith only [h, sq_nonneg (q 1 - q 0), sq_nonneg (q 2 - q 3),
        sq_nonneg ((q 1 - q 0) + (q 2 - q 3)), sq_nonneg (q 3 - q 0),
        sq_nonneg ((q 3 - q 0) + (q 2 - q 1))]
    have ha : q 2 = g (P i.succ k.succ) := by
      dsimp [q, z]
      rw [hcorner]
      rfl
    have hb : q 1 = g (P i.succ k.castSucc) := by
      dsimp [q, z]
      rw [hcorner]
      rfl
    rw [← ha, ← hb]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  induction j using Fin.induction with
  | zero => rfl
  | succ k ih => exact (hedge k).trans ih

end

end ElmanSilvesterWathen.Chapter03
