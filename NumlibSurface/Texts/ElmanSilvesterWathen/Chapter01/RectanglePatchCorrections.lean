/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectanglePartitionNorm
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleQ1VertexHat

/-!
# Elman, Silvester and Wathen, Chapter 1: Gradient energy of sums of local corrections

This module accompanies Chapter 1 of [elman2014finite]. Cell restriction of a nodal hat is zero in
the Sobolev space if the cell has no corner at the hat's vertex.
-/

open EuclideanSpace MeasureTheory SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

private abbrev cellRestriction {T Ω : Opens V} (e : T ≤ Ω) :=
  restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume e

/-- Cell restriction of a nodal hat is zero in the Sobolev space if the
cell has no corner at the hat's vertex. -/
theorem poissonRectangleQ1VertexHat_restrict_eq_zero_of_not_vertex
    {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
    (i : I) (a : M.Vertex) (ha : ∀ j, (M.cells i).vertex j ≠ a.val) :
    cellRestriction (M.cell_le i) (poissonRectangleQ1VertexHat M a : H[Ω]) = 0 := by
  let u := (poissonRectangleQ1VertexHat M a : H[Ω])
  let T := (M.cells i).cell
  let L := fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 T volume
  let w := cellRestriction (M.cell_le i) u
  have hw := (fn_restrictL (M.cell_le i) u).trans
    (poissonRectangleQ1VertexHat_ae_zero M (i := i) a ha)
  have h : L w = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr hw
  exact fnL_injective (h.trans L.map_zero.symm)

set_option maxHeartbeats 1200000 in
-- The finite sums run over independent correction and mesh index types.
/-- A sum of cell-supported corrections has gradient energy bounded by
the maximal number of active corrections on one cell times their total
gradient energy. -/
theorem poissonRectanglePartition_sum_gradNorm_sq_le
    {Ω : Opens V} {I K : Type*} [Finite I] [Fintype K]
    (M : PoissonRectanglePartition Ω I) (v : K → H[Ω])
    (active : I → Finset K) {N : ℕ} (hcard : ∀ i, (active i).card ≤ N)
    (hzero : ∀ i k, k ∉ active i → gradNorm (cellRestriction (M.cell_le i) (v k)) = 0) :
    gradNorm (∑ k, v k) ^ 2 ≤ (N : ℝ) * ∑ k, gradNorm (v k) ^ 2 := by
  classical
  let _ := Fintype.ofFinite I
  let a (i : I) (k : K) := gradNorm (cellRestriction (M.cell_le i) (v k))
  have hloc (i : I) : gradNorm (cellRestriction (M.cell_le i) (∑ k, v k)) ^ 2 ≤
      (N : ℝ) * ∑ k, a i k ^ 2 := by
    let T := (M.cells i).cell
    let μ := volume.restrict (T : Set V)
    let L : H[T] →ₗ[ℝ] PiLp 2 (fun _ : Fin 2 => Lp ℝ 2 μ) :=
      ⟨⟨grad, grad_add⟩, grad_smul⟩
    let G := L.comp (cellRestriction (M.cell_le i)).toLinearMap
    have hs : (∑ k ∈ active i, G (v k)) = ∑ k, G (v k) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have h := hzero i k hk
      change ‖G (v k)‖ = 0 at h
      exact norm_eq_zero.mp h
    have hnorm : gradNorm (cellRestriction (M.cell_le i) (∑ k, v k)) ≤
        ∑ k ∈ active i, a i k := by
      change ‖G (∑ k, v k)‖ ≤ _
      rw [map_sum, ← hs]
      exact norm_sum_le _ _
    have hsq := (sq_le_sq₀ (gradNorm_nonneg _)
      (Finset.sum_nonneg fun k _ =>
        gradNorm_nonneg (cellRestriction (M.cell_le i) (v k)))).mpr hnorm
    have hcs : (∑ k ∈ active i, a i k) ^ 2 ≤
        ((active i).card : ℝ) * ∑ k ∈ active i, a i k ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (active i) (fun _ => (1 : ℝ)) (a i)
    refine hsq.trans (hcs.trans ?_)
    apply mul_le_mul
    · exact_mod_cast hcard i
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · positivity
  rw [← poissonRectanglePartition_gradNorm_sq_sum M (∑ k, v k)]
  calc
    _ ≤ ∑ i, (N : ℝ) * ∑ k, a i k ^ 2 := Finset.sum_le_sum fun i _ => hloc i
    _ = (N : ℝ) * ∑ k, ∑ i, a i k ^ 2 := by
      rw [← Finset.mul_sum]
      exact congrArg ((N : ℝ) * ·) Finset.sum_comm
    _ = _ := by
      congr 1
      exact Finset.sum_congr rfl fun k _ => poissonRectanglePartition_gradNorm_sq_sum M (v k)

end
end ElmanSilvesterWathen.Chapter01
