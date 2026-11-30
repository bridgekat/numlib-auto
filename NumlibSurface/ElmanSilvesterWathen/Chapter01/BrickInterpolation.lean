/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.Deriv.RootMultiplicity
import Numlib.Analysis.Sobolev.Extension.AxisBoxExtension
import Numlib.NumericalAnalysis.FiniteElement.Interpolation
import Numlib.NumericalAnalysis.FiniteElement.Lagrange.TensorLagrange

/-!
# Elman, Silvester and Wathen, Chapter 1: Affine brick interpolation estimates for tensor finite elements

This module accompanies Chapter 1 of [elman2014finite]. The open reference brick with corners in
${-1,1}^3$.
-/

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

namespace ElmanSilvesterWathen.Chapter01

open Approximation Polynomial

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The open reference brick with corners in ${-1,1}^3$. -/
def poissonReferenceBrick : Opens V :=
  EuclideanSpace.axisBox (fun _ => -1) (fun _ => 1)

/-- Euclidean coordinates of the reference tensor node. -/
def poissonReferenceBrickTensorNode {k : ℕ} (axis : Fin (k + 1) → ℝ)
    (i : Fin 3 → Fin (k + 1)) : V :=
  WithLp.toLp 2 (TensorLagrange.node axis i)

/-- The interpolant on the affine physical brick with explicitly transported
tensor nodes and shapes. -/
def poissonBrickTensorInterpolate {k : ℕ} (T : V ≃L[ℝ] V) (c : V)
    (axis : Fin (k + 1) → ℝ) (u : V → ℝ) : V → ℝ :=
  nodalInterp (fun i => T (poissonReferenceBrickTensorNode axis i) + c)
    (fun i x => TensorLagrange.shape axis i (fun j => T.symm (x - c) j)) u

private theorem brickTensorShape_contDiff {k : ℕ} (axis : Fin (k + 1) → ℝ)
    (i : Fin 3 → Fin (k + 1)) (m : ℕ∞ω) :
    ContDiff ℝ m (fun x : V => TensorLagrange.shape axis i (fun j => x j)) := by
  unfold TensorLagrange.shape
  exact contDiff_prod fun j _ =>
    (Polynomial.contDiff_eval _ _).comp (EuclideanSpace.proj j : V →L[ℝ] ℝ).contDiff

private theorem brickTensor_eval_mem {k : ℕ}
    (q : MvPolynomial (Fin 3) ℝ) (hq : q.totalDegree ≤ k) :
    (fun x => MvPolynomial.eval x q) ∈ TensorLagrange.space ℝ (Fin 3) (k + 1) := by
  classical
  have he : (fun x => MvPolynomial.eval x q) =
      ∑ s ∈ q.support, q.coeff s • (fun x : Fin 3 → ℝ => ∏ i, x i ^ s i) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_eq']
  rw [he]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨fun i => (Polynomial.X : ℝ[X]) ^ s i, fun i => ?_, ?_⟩
  · have hi := (MvPolynomial.degreeOf_le_iff.mp
        ((MvPolynomial.degreeOf_le_totalDegree q i).trans hq)) s hs
    exact (Polynomial.degree_X_pow_le _).trans_lt (by exact_mod_cast Nat.lt_succ_of_le hi)
  · funext x
    simp

private theorem referenceBrick_halfBall :
    Metric.closedBall (0 : V) (1 / 2) ⊆ poissonReferenceBrick := by
  intro x hx
  apply EuclideanSpace.mem_axisBox.2
  intro i
  have hx' : ‖x‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hi : |x i| ≤ 1 / 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p := 2) x i).trans hx'
  exact ⟨by linarith only [(abs_le.mp hi).1], by linarith only [(abs_le.mp hi).2]⟩

set_option maxHeartbeats 700000 in
-- Elaborate the tensor nodal interpolation and transported finite-index family.
/-- Tensor nodal interpolation on affine bricks has the physical
shape-regular estimate with cell diameter and an inscribed ball.
The constant is uniform in the affine map and the cell. -/
theorem poissonBrickTensorInterpolate_affine_bound {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ k + 1)
    (axis : Fin (k + 1) → ℝ) (haxis : Function.Injective axis)
    (ha : ∀ i, axis i ∈ Icc (-1 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : V ≃L[ℝ] V) (c : V) (K : Opens V),
      (fun x => T x + c) '' (poissonReferenceBrick : Set V) = K →
      ∀ {center : V} {ρ : ℝ}, 0 < ρ → Metric.closedBall center (ρ / 2) ⊆ K →
      ∀ u : V → ℝ, MemSobolev u (k + 1) 2 K volume → ContinuousOn u (closure (K : Set V)) →
        sobolevSeminorm (u - poissonBrickTensorInterpolate T c axis u) m 2 K volume ≤
          ENNReal.ofReal (C * Metric.diam (K : Set V) ^ (k + 1) / ρ ^ m) *
            sobolevSeminorm u (k + 1) 2 K volume := by
  let e := (Fintype.equivFin (Fin 3 → Fin (k + 1))).symm
  let x := poissonReferenceBrickTensorNode axis ∘ e
  let φ := fun i (y : V) => TensorLagrange.shape axis (e i) (fun j => y j)
  have hb := EuclideanSpace.axisBox_isBounded (d := 3) (fun _ => -1) (fun _ => 1)
  have hExt := EuclideanSpace.isSobolevExtensionDomainAll_axisBox (d := 3)
    (fun _ => -1) (fun _ => 1) (fun _ => by norm_num)
  have hx (i : _) : x i ∈ closure (poissonReferenceBrick : Set V) :=
    (EuclideanSpace.mem_closure_axisBox_iff (fun _ => -1) (fun _ => 1) (fun _ => by norm_num)).2
      (fun j => ha (e i j))
  have hφ (i : _) : MemSobolev (φ i) m 2 poissonReferenceBrick volume :=
    (brickTensorShape_contDiff axis (e i) m).memSobolev_of_isBounded hb 2
  have hP (q : MvPolynomial (Fin 3) ℝ) (hq : q.totalDegree ≤ k) (y : V)
      (_ : y ∈ poissonReferenceBrick) :
      nodalInterp x φ (fun z => MvPolynomial.eval (fun i => z i) q) y =
        MvPolynomial.eval (fun i => y i) q := by
    have he := e.sum_comp (fun i => TensorLagrange.shape axis i (fun j => y j) *
      MvPolynomial.eval (TensorLagrange.node axis i) q)
    calc
      _ = nodalInterp (TensorLagrange.node axis) (TensorLagrange.shape axis)
          (fun z => MvPolynomial.eval z q) (fun j => y j) := by
        simpa only [nodalInterp_apply, smul_eq_mul, x, φ, Function.comp_apply,
          poissonReferenceBrickTensorNode, WithLp.ofLp_toLp] using he
      _ = _ := by
        let v : (Fin 3 → ℝ) → ℝ := fun z => MvPolynomial.eval z q
        have hv : v ∈ TensorLagrange.space ℝ (Fin 3) (k + 1) := brickTensor_eval_mem q hq
        have heq : nodalInterp (TensorLagrange.node axis) (TensorLagrange.shape axis) v = v :=
          TensorLagrange.nodalInterp_eq haxis (by simpa only [Fintype.card_fin] using hv)
        exact congrFun heq (fun j => y j)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨C, hC, hmain⟩ := FiniteElement.sobolevSeminorm_sub_nodalInterp_comp_affine_le
    hExt hb (EuclideanSpace.convex_axisBox (fun _ => -1) (fun _ => 1)).isPreconnected
    (show (0 : ℝ) < 1 by norm_num) referenceBrick_halfBall
    (k := k) (m := m) hm (by norm_num; linarith) x φ hx hφ hP
  refine ⟨C, hC, fun T c K hK center ρ hρ hball u hu hcont => ?_⟩
  have hInterp : nodalInterp ((fun y => T y + c) ∘ x)
      (fun i => φ i ∘ fun y => T.symm (y - c)) u =
        poissonBrickTensorInterpolate T c axis u := by
    funext y
    simpa only [poissonBrickTensorInterpolate, nodalInterp_apply, smul_eq_mul,
      x, φ, Function.comp_apply] using e.sum_comp (fun i =>
        TensorLagrange.shape axis i (fun j => T.symm (y - c) j) *
          u (T (poissonReferenceBrickTensorNode axis i) + c))
  simpa only [hInterp] using hmain T c K hK hρ hball u hu hcont

end
end ElmanSilvesterWathen.Chapter01
