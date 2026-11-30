/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.FiniteElement.Interpolation.NodalInverse
import NumlibSurface.ElmanSilvesterWathen.Chapter01.SpatialMassBounds

/-!
# Elman, Silvester and Wathen, Chapter 1: Uniform inverse estimates for the physical spatial nodal expansions

This module accompanies Chapter 1 of [elman2014finite]. The inverse estimate for a conforming affine
brick expansion.
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation EuclideanSpace Matrix MeasureTheory MvPolynomial Set SobolevMultiIndex
open TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

universe u

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The inverse estimate for a conforming affine brick expansion. -/
theorem poissonBrickExpansion_inverse {k : ℕ} (F : PoissonBrickNodalFamily k)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type u} (M : PoissonBrickMesh Ω I)
      [Finite I] {h : ℝ}, SpatialMeshScale M.partition θ h →
      ∀ a : (M.nodalAssembly F).freeNodes → ℝ,
      let v := ((M.nodalAssembly F).freeExpansion (by decide) a).val
      gradNorm v ^ 2 ≤ (C / h) ^ 2 * ‖poissonVolumeValue v‖ ^ 2 := by
  let φ (j : Fin 3 → Fin (k + 1)) (x : V) := TensorLagrange.shape F.axis j (WithLp.ofLp x)
  have hφ (i : Fin 3 → Fin (k + 1)) : ContDiff ℝ 1 (φ i) :=
    F.referenceShape_contDiff i
  have hRef : Bornology.IsBounded (poissonReferenceBrick : Set V) :=
    axisBox_isBounded (fun _ => -1) (fun _ => 1)
  have hball : Metric.closedBall (0 : V) (1 / 2) ⊆ poissonReferenceBrick := by
    intro x hx
    apply mem_axisBox.2
    intro i
    have hx' : ‖x‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hi : |x i| ≤ 1 / 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p := 2) x i).trans hx'
    exact ⟨by linarith only [(abs_le.mp hi).1], by linarith only [(abs_le.mp hi).2]⟩
  obtain ⟨C, hC, hInv⟩ := AffineCellPartition.gradient_sq_le_of_affine_nodalSpan
    φ hφ hRef (show 0 < (1 : ℝ) by norm_num) hball hθ
  refine ⟨C, hC, ?_⟩
  intro Ω I M _ h hs a v
  let E := M.nodalAssembly F
  have hRep (i : I) : ∃ b : (Fin 3 → Fin (k + 1)) → ℝ,
      fn v =ᵐ[volume.restrict (M.partition.cell i : Set V)]
        fun x => ∑ j, b j * φ j ((M.linear i).symm (x - M.origin i)) := by
    refine ⟨fun j => E.freeData a (E.node i j), ?_⟩
    have hrep := (E.freeExpansion_ae_eq (by decide) a).filter_mono
      (ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl))
    filter_upwards [hrep, ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx hx'
    rw [hx, E.interpolate_eqOn (E.freeData a) i (subset_closure hx')]
    simp only [nodalInterp_apply, E, PoissonBrickMesh.nodalAssembly, PoissonBrickNodalFamily.shape,
      smul_eq_mul, mul_comm, φ]
    rfl
  have hi := hInv M.partition M.linear M.origin
    (fun i => poissonAffineBrick_image (M.linear i) (M.origin i))
    hs.positive hs.inball (memSobolev_fn v) hRep
  simpa only [SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm,
    SobolevEuclidean.sobolevSeminorm_fn_zero_toReal_eq_norm, poissonVolumeValue] using hi

private theorem tetraNodalFunction_inverse {J : Type*} [Fintype J]
    (node : J → Fin 3 → ℝ) (shape : J → MvPolynomial (Fin 3) ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type u} (M : PoissonTetrahedralMesh Ω I)
      [Finite I] {h : ℝ}, SpatialMeshScale M.partition θ h →
      ∀ (u : V → ℝ) (v : SobolevEuclidean 3 1 2 Ω),
        fn v =ᵐ[volume.restrict (Ω : Set V)] M.partition.glue (fun i =>
          poissonTetrahedronNodalInterpolate node shape (M.linear i) (M.origin i) u) →
        (M.partition.Compatible (fun i =>
          poissonTetrahedronNodalInterpolate node shape (M.linear i) (M.origin i) u)) →
        gradNorm v ^ 2 ≤ (C / h) ^ 2 * ‖poissonVolumeValue v‖ ^ 2 := by
  let φ (j : J) (x : V) := eval (WithLp.ofLp x) (shape j)
  let L := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  have hφ (j : J) : ContDiff ℝ 1 (φ j) :=
    ((MvPolynomial.contDiff_eval _).comp L.contDiff).of_le (by simp)
  obtain ⟨C, hC, hInv⟩ := AffineCellPartition.gradient_sq_le_of_affine_nodalSpan φ hφ
    isBounded_referenceTetrahedron (show 0 < (1 / 8 : ℝ) by norm_num)
    (show Metric.closedBall (WithLp.toLp 2 (fun _ : Fin 3 => (1 / 4 : ℝ)) : V)
        ((1 / 8 : ℝ) / 2) ⊆ referenceTetrahedron from by
        simpa only [show (1 / 8 : ℝ) / 2 = 1 / 16 by norm_num] using
          closedBall_subset_referenceTetrahedron) hθ
  refine ⟨C, hC, ?_⟩
  intro Ω I M _ h hs u v hrep hc
  have hRep (i : I) : ∃ a : J → ℝ, fn v =ᵐ[volume.restrict (M.partition.cell i : Set V)]
      fun x => ∑ j, a j * φ j ((M.linear i).symm (x - M.origin i)) := by
    refine ⟨fun j => u (M.linear i (WithLp.toLp 2 (node j)) + M.origin i), ?_⟩
    have hAE := hrep.filter_mono (ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl))
    filter_upwards [hAE, ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx hx'
    rw [hx, M.partition.glue_eqOn hc i (subset_closure hx')]
    simp only [poissonTetrahedronNodalInterpolate, nodalInterp_apply, smul_eq_mul, mul_comm, φ]
  have hi := hInv M.partition M.linear M.origin
    (fun i => poissonAffineTetrahedron_image (M.linear i) (M.origin i))
    hs.positive hs.inball (memSobolev_fn v) hRep
  simpa only [SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm,
    SobolevEuclidean.sobolevSeminorm_fn_zero_toReal_eq_norm, poissonVolumeValue] using hi
/-- The inverse estimate for a conforming affine tetrahedral $P_1$ expansion. -/
theorem poissonTetrahedralP1Expansion_inverse {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type u} (M : PoissonTetrahedralMesh Ω I)
      [Finite I] {h : ℝ}, SpatialMeshScale M.partition θ h →
      ∀ a : M.freeNodes SimplexLagrange.p1Node → ℝ,
      let v := (M.p1FreeExpansion a).val
      gradNorm v ^ 2 ≤ (C / h) ^ 2 * ‖poissonVolumeValue v‖ ^ 2 := by
  obtain ⟨C, hC, hInv⟩ := tetraNodalFunction_inverse
    SimplexLagrange.p1Node SimplexLagrange.bary hθ
  refine ⟨C, hC, ?_⟩
  intro Ω I M _ h hs a v
  exact hInv M hs _ _ (M.p1FreeExpansion_ae_eq a) (M.p1_compatible _)

/-- The inverse estimate for a conforming affine tetrahedral $P_2$ expansion. -/
theorem poissonTetrahedralP2Expansion_inverse {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type u} (M : PoissonTetrahedralMesh Ω I)
      [Finite I] {h : ℝ}, SpatialMeshScale M.partition θ h →
      ∀ a : M.freeNodes SimplexLagrange.p2Node → ℝ,
      let v := (M.p2FreeExpansion a).val
      gradNorm v ^ 2 ≤ (C / h) ^ 2 * ‖poissonVolumeValue v‖ ^ 2 := by
  obtain ⟨C, hC, hInv⟩ := tetraNodalFunction_inverse
    SimplexLagrange.p2Node SimplexLagrange.p2Shape hθ
  refine ⟨C, hC, ?_⟩
  intro Ω I M _ h hs a v
  exact hInv M hs _ _ (M.p2FreeExpansion_ae_eq a) (M.p2_compatible _)

end
end ElmanSilvesterWathen.Chapter01
