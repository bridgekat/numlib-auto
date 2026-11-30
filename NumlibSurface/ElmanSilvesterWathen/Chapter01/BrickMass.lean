/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.FiniteElement.Assembly.AffineNodalMassAssembly
import Numlib.NumericalAnalysis.FiniteElement.Assembly.NodalMass
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BrickNodalSpaces
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ConformingNodalMassMatrix

/-!
# Elman, Silvester and Wathen, Chapter 1: Physical mass matrices on conforming brick meshes

This module accompanies Chapter 1 of [elman2014finite]. Each reference tensor basis function is
continuously differentiable.
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation EuclideanSpace Matrix MeasureTheory Set TopologicalSpace SobolevMultiIndex
open scoped ContDiff ENNReal Matrix

noncomputable section

universe u

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- Each reference tensor basis function is continuously differentiable. -/
theorem PoissonBrickNodalFamily.referenceShape_contDiff {k : ℕ} (F : PoissonBrickNodalFamily k)
    (i : Fin 3 → Fin (k + 1)) :
    ContDiff ℝ 1 (fun x : V => TensorLagrange.shape F.axis i x.ofLp) := by
  let R := ContinuousLinearEquiv.refl ℝ V
  have he : F.shape R 0 i = fun x : V => TensorLagrange.shape F.axis i x.ofLp := by
    funext x
    unfold PoissonBrickNodalFamily.shape poissonBrickCoords
    simp only [sub_zero, R, ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply]
  rw [← he]
  exact F.shape_contDiff R 0 i

private theorem brickNodalFamily_volume_bounds {k : ℕ} (F : PoissonBrickNodalFamily k) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (T : V ≃L[ℝ] V) (b : V) (a : (Fin 3 → Fin (k + 1)) → ℝ),
      let K := poissonAffineBrick T b
      c * (volume (K : Set V)).toReal * (∑ i, a i ^ 2) ≤
        (∫ x in (K : Set V), (∑ i, a i * F.shape T b i x) ^ 2) ∧
      (∫ x in (K : Set V), (∑ i, a i * F.shape T b i x) ^ 2) ≤
        C * (volume (K : Set V)).toReal * ∑ i, a i ^ 2 := by
  let y := poissonReferenceBrickTensorNode F.axis
  let φ (i : Fin 3 → Fin (k + 1)) (x : V) := TensorLagrange.shape F.axis i (WithLp.ofLp x)
  have hN : IsNodalBasis y φ :=
    (TensorLagrange.isNodalBasis (ι := Fin 3) F.axis_injective).comp
      (F := WithLp.toLp 2) (G := WithLp.ofLp) (fun x => WithLp.ofLp_toLp 2 x)
  have hy (i : Fin 3 → Fin (k + 1)) : y i ∈ closure (poissonReferenceBrick : Set V) := by
    apply (mem_closure_axisBox_iff (fun _ => -1) (fun _ => 1) (fun _ => by norm_num)).2
    exact fun j => F.axis_mem (i j)
  have hφ (i : Fin 3 → Fin (k + 1)) : ContDiff ℝ 1 (φ i) :=
    F.referenceShape_contDiff i
  have hb : Bornology.IsBounded (poissonReferenceBrick : Set V) :=
    axisBox_isBounded (fun _ => -1) (fun _ => 1)
  have hvol : 0 < (volume (poissonReferenceBrick : Set V)).toReal := by
    refine ENNReal.toReal_pos (poissonReferenceBrick.isOpen.measure_pos volume ⟨0, ?_⟩).ne'
      hb.measure_lt_top.ne
    exact mem_axisBox.2 fun _ => by simp
  obtain ⟨c, C, hc, hC, hlocal⟩ := FiniteElement.affineNodalMass_bounds y φ hN hy
    (fun i => (hφ i).continuous) (fun i => ((hφ i).memSobolev_of_isBounded hb 2).memLp) hvol
  exact ⟨c, C, hc, hC, fun T b a =>
    hlocal T b (poissonAffineBrick T b) (poissonAffineBrick_image T b) a⟩

namespace PoissonBrickMesh

variable {Ω : Opens V} {I : Type u} (M : PoissonBrickMesh Ω I) {k : ℕ}
  (F : PoissonBrickNodalFamily k)

local notation "E" => M.nodalAssembly F
local notation "N" => AffineNodalAssembly.freeNodes (M.nodalAssembly F)

/-- The physical volume Gram matrix of the conforming brick basis. -/
def massMatrix [Finite I] : Matrix N N ℝ :=
  poissonHomogeneousMassMatrix ((E).basis (by decide))

/-- The brick mass quadratic form is the squared $L^2$ norm of the nodal expansion. -/
theorem massMatrix_quadratic [Finite I] [Fintype N] (a : N → ℝ) :
    a ⬝ᵥ (M.massMatrix F *ᵥ a) =
      ∫ x in (Ω : Set V), (E).interpolate ((E).freeData a) x ^ 2 := by
  classical
  exact poissonHomogeneousMassMatrix_quadratic ((E).basis (by decide))
    ((E).freeExpansion (by decide)) ((E).basis_apply (by decide)) a _
    ((E).freeExpansion_ae_eq (by decide) a)

end PoissonBrickMesh

/-- Equation (1.117) for a homogeneous affine brick nodal family, with constants
uniform over meshes satisfying the common inscribed diameter fraction. -/
theorem quasiUniformMassBounds_brick {k : ℕ} (F : PoissonBrickNodalFamily k) {θ : ℝ} (hθ : 0 < θ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Opens V} {I : Type u}
      (M : PoissonBrickMesh Ω I) [Finite I] [Fintype (M.nodalAssembly F).freeNodes]
      (h : ℝ), 0 < h →
        (∀ i, ∃ z : V, Metric.closedBall z (θ * h / 2) ⊆ M.partition.cell i) →
        (∀ i, Metric.diam (M.partition.cell i : Set V) ≤ h) →
        ∀ a : (M.nodalAssembly F).freeNodes → ℝ,
          c * h ^ 3 * (a ⬝ᵥ a) ≤ a ⬝ᵥ (M.massMatrix F *ᵥ a) ∧
            a ⬝ᵥ (M.massMatrix F *ᵥ a) ≤ C * h ^ 3 * (a ⬝ᵥ a) := by
  obtain ⟨c, C, hc, hC, hloc⟩ := brickNodalFamily_volume_bounds F
  let η := (4 * Real.pi / 3) * (θ / 2) ^ 3
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨c * η, max (C * (4 * Real.pi / 3)) 1, mul_pos hc hη,
    zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro Ω I M _ _ h hh hball hd a
  have hvol (i : I) : η * h ^ 3 ≤ (volume (M.partition.cell i : Set V)).toReal := by
    obtain ⟨z, hz⟩ := hball i
    have hb := toReal_volume_ge_of_closedBall_subset
      (M.bounded.subset (SetLike.coe_subset_coe.2 (M.cell_le i)))
      (show 0 ≤ θ * h / 2 by positivity) hz
    calc
      _ = (4 * Real.pi / 3) * (θ * h / 2) ^ 3 := by dsimp [η]; ring
      _ ≤ _ := hb
  have hbounds := (M.nodalAssembly F).squaredIntegral_bounds hh.le hc.le hC hd hvol
    (fun i b => hloc (M.linear i) (M.origin i) b) a
  rw [M.massMatrix_quadratic F]
  obtain ⟨hl, hu⟩ := hbounds
  have hu' := hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left (C * (4 * Real.pi / 3)) 1) (pow_nonneg hh.le 3))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  simpa only [dotProduct, pow_two] using And.intro hl hu'

end
end ElmanSilvesterWathen.Chapter01
