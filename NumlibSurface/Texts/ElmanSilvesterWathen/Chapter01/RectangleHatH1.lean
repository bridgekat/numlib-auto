/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectanglePatchCorrections
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleLocalQ1Bounds
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleEfficiency
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleVertexPaths

/-!
# Elman, Silvester and Wathen, Chapter 1: Full Sobolev energy of fitted vertex hats

This module accompanies Chapter 1 of [elman2014finite]. The cells on a fitted rectangle partition
decompose the full squared (H^1) norm, including the volume and derivative terms.
-/

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => (volume.restrict (Ω : Set V))

private abbrev restrictRectangleH1 {T Ω : Opens V} (h : T ≤ Ω) :=
  restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume h

/-- The cells on a fitted rectangle partition decompose the full squared
(H^1) norm, including the volume and derivative terms. -/
theorem poissonRectanglePartition_H1_sq_sum {Ω : Opens V} {I : Type*} [Fintype I]
    (M : PoissonRectanglePartition Ω I) (u : H[Ω]) :
    ‖u‖ ^ 2 = ∑ i, ‖restrictRectangleH1 (M.cell_le i) u‖ ^ 2 := by
  have hu : ‖u‖ ^ 2 = ‖weakDeriv u 0‖ ^ 2 + gradNorm u ^ 2 := definition_1_4 u
  rw [hu, poissonRectanglePartition_L2_sq_sum M u, ← poissonRectanglePartition_gradNorm_sq_sum M u,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (definition_1_4 (restrictRectangleH1 (M.cell_le i) u)).symm

/-- Uniform overlap of compactly supported corrections on the cells
controls the squared norm of their sum in the full (H^1) norm. -/
theorem poissonRectanglePartition_sum_H1_sq_le
    {Ω : Opens V} {I K : Type*} [Finite I] [Fintype K]
    (M : PoissonRectanglePartition Ω I) (v : K → H[Ω])
    (active : I → Finset K) {N : ℕ} (hcard : ∀ i, (active i).card ≤ N)
    (hzero : ∀ i k, k ∉ active i → restrictRectangleH1 (M.cell_le i) (v k) = 0) :
    ‖∑ k, v k‖ ^ 2 ≤ (N : ℝ) * ∑ k, ‖v k‖ ^ 2 := by
  classical
  let _ := Fintype.ofFinite I
  let a (i : I) (k : K) := ‖restrictRectangleH1 (M.cell_le i) (v k)‖
  have hl (i : I) : ‖restrictRectangleH1 (M.cell_le i) (∑ k, v k)‖ ^ 2 ≤
      (N : ℝ) * ∑ k, a i k ^ 2 := by
    let L := restrictRectangleH1 (M.cell_le i)
    have hs : (∑ k ∈ active i, L (v k)) = ∑ k, L (v k) :=
      Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => hzero i k hk)
    have hnorm : ‖L (∑ k, v k)‖ ≤ ∑ k ∈ active i, a i k := by
      rw [map_sum, ← hs]
      exact norm_sum_le _ _
    have hsq := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr hnorm
    have hcs : (∑ k ∈ active i, a i k) ^ 2 ≤
        ((active i).card : ℝ) * ∑ k ∈ active i, a i k ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (active i) (fun _ => (1 : ℝ)) (a i)
    refine hsq.trans (hcs.trans ?_)
    exact mul_le_mul (by exact_mod_cast hcard i)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  rw [poissonRectanglePartition_H1_sq_sum M (∑ k, v k)]
  calc
    _ ≤ ∑ i, (N : ℝ) * ∑ k, a i k ^ 2 := Finset.sum_le_sum fun i _ => hl i
    _ = (N : ℝ) * ∑ k, ∑ i, a i k ^ 2 := by
      rw [← Finset.mul_sum]
      exact congrArg ((N : ℝ) * ·) Finset.sum_comm
    _ = _ := congrArg ((N : ℝ) * ·) <| Finset.sum_congr rfl fun k _ =>
      (poissonRectanglePartition_H1_sq_sum M (v k)).symm

private theorem rectangle_hat_L2_local_le {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (a : M.Vertex) (i : I) (h : (M.cells i).size ≤ 1) :
    ‖weakDeriv (restrictRectangleH1 (M.cell_le i)
      (poissonRectangleQ1VertexHat M a : H[Ω])) 0‖ ^ 2 ≤ 1 := by
  classical
  let T := M.cells i
  let g (x : V) := if x = a.val then (1 : ℝ) else 0
  let u := restrictRectangleH1 (M.cell_le i) (M.q1Interp g)
  let f := weakDeriv u 0
  have hfn : (f : V → ℝ) =ᵐ[μ[T.cell]] T.interpolate g :=
    (fn_restrictL (M.cell_le i) (M.q1Interp g)).trans (M.fn_q1Interp_on_cell g i)
  have hBound : ∀ᵐ x ∂μ[T.cell], ‖f x‖ ≤ 1 := by
    filter_upwards [hfn, ae_restrict_mem T.cell.isOpen.measurableSet] with x hx hT
    rw [hx]
    have hc := poissonRectangle_interpolate_norm_sub_const_le T g 0
      (E := 1) (by intro j; dsimp only [g]; split_ifs <;> norm_num) hT
    rwa [sub_zero] at hc
  have hsize : T.width * T.height ≤ 1 := by
    have h₁ : T.width ≤ 1 := (le_max_left _ _).trans h
    have h₂ : T.height ≤ 1 := (le_max_right _ _).trans h
    have he : T.width * T.height ≤ (1 : ℝ) * 1 := mul_le_mul h₁ h₂ T.height_pos.le zero_le_one
    simpa only [mul_one] using he
  let : IsFiniteMeasure μ[T.cell] := isFiniteMeasure_restrict.mpr
    (Metric.isBounded_closedBall.subset
      (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne
  change ‖f‖ ^ 2 ≤ 1
  rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
  calc
    _ ≤ ∫ _ : V, (1 : ℝ) ∂μ[T.cell] := by
      apply integral_mono_ae ((Lp.memLp f).integrable_mul (Lp.memLp f)) (integrable_const _)
      filter_upwards [hBound] with x hx
      change f x * f x ≤ 1
      rw [← pow_two]
      have hsq := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hx
      simpa only [Real.norm_eq_abs, sq_abs, one_pow] using hsq
    _ = T.width * T.height := by
      rw [integral_const, smul_eq_mul, mul_one, poissonRectangle_measureReal_cell]
    _ ≤ _ := hsize

set_option maxHeartbeats 1800000 in
-- The hat support is indexed by fitted corner slots and the local norm uses weak representatives.
/-- The full Sobolev energy of a fitted vertex hat is uniformly bounded
on meshes with aspect cap (
ho) and largest side at most one. -/
theorem poissonRectangleQ1VertexHat_norm_sq_le
    {Ω : Opens V} {I : Type*} [Fintype I] [Nonempty I]
    (M : PoissonRectangleQ1Mesh Ω I) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ha : ∀ i, (M.cells i).aspect ≤ ρ) (hh : M.meshSize ≤ 1) (a : M.Vertex) :
    ‖(poissonRectangleQ1VertexHat M a : H[Ω])‖ ^ 2 ≤ 4 + (8 / 3) * ρ := by
  classical
  let u := (poissonRectangleQ1VertexHat M a : H[Ω])
  let S := Finset.univ.filter fun i => ∃ j : Fin 4, (M.cells i).vertex j = a.val
  have hcard : S.card ≤ 4 := by
    let b (i : S) := Classical.choose (Finset.mem_filter.mp i.property).2
    have hbij : Function.Injective b := by
      intro i j h
      apply Subtype.ext
      have hi : (M.cells i.val).vertex (b i) = a.val :=
        Classical.choose_spec (Finset.mem_filter.mp i.property).2
      have hj : (M.cells j.val).vertex (b j) = a.val :=
        Classical.choose_spec (Finset.mem_filter.mp j.property).2
      rw [h] at hi
      exact poissonRectangle_same_cornerSlot_eq M (b j) (hi.trans hj.symm)
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective b hbij
  have hL : ‖weakDeriv u 0‖ ^ 2 ≤ 4 := by
    rw [poissonRectanglePartition_L2_sq_sum M.toPoissonRectanglePartition u]
    have hS : (∑ i ∈ S, ‖weakDeriv (restrictRectangleH1 (M.cell_le i) u) 0‖ ^ 2) =
        ∑ i, ‖weakDeriv (restrictRectangleH1 (M.cell_le i) u) 0‖ ^ 2 := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hn
      have hno (j : Fin 4) : (M.cells i).vertex j ≠ a.val :=
        fun hj => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj⟩)
      rw [poissonRectangleQ1VertexHat_restrict_eq_zero_of_not_vertex M i a hno]
      rw [show weakDeriv (0 : H[(M.cells i).cell]) 0 = 0 from rfl]
      norm_num
    rw [← hS]
    calc
      _ ≤ ∑ _ ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        rectangle_hat_L2_local_le M a i ((M.size_le_meshSize i).trans hh)
      _ ≤ _ := by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one]
        using (show (S.card : ℝ) ≤ 4 by exact_mod_cast hcard)
  have hnorm : ‖u‖ ^ 2 = ‖weakDeriv u 0‖ ^ 2 + gradNorm u ^ 2 := definition_1_4 u
  rw [hnorm]
  exact add_le_add hL (poissonRectangleQ1VertexHat_gradNorm_sq_le M hρ ha a)

end
end ElmanSilvesterWathen.Chapter01
