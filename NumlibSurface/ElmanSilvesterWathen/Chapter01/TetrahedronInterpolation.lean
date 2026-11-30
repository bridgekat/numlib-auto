/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Extension.TetrahedronExtension
import Numlib.NumericalAnalysis.FiniteElement.Interpolation
import Numlib.NumericalAnalysis.FiniteElement.Lagrange.SimplexLagrange

/-!
# Elman, Silvester and Wathen, Chapter 1: Linear and quadratic interpolation on affine tetrahedra

This module accompanies Chapter 1 of [elman2014finite]. Cartesian points with nonnegative
barycentric coordinates lie in the closure of the open reference tetrahedron.
-/

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

namespace ElmanSilvesterWathen.Chapter01

open Approximation EuclideanSpace MvPolynomial

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "K̂" => referenceTetrahedron

/-- Cartesian points with nonnegative barycentric coordinates lie in the
closure of the open reference tetrahedron. -/
theorem poissonTetrahedronReferencePoint_mem_closure {x : Fin 3 → ℝ}
    (hx : x ∈ SimplexLagrange.referenceSimplex 3) :
    (WithLp.toLp 2 x : V) ∈ closure (K̂ : Set V) := by
  change ∀ i : Fin 4, 0 ≤ eval x (SimplexLagrange.bary i) at hx
  refine mem_closure_referenceTetrahedron_iff.2 ⟨fun i => ?_, ?_⟩
  · simpa [SimplexLagrange.bary] using hx i.succ
  · have h := hx (0 : Fin 4)
    simpa only [SimplexLagrange.bary, Fin.cases_zero, map_sub, map_one,
      Fin.sum_univ_three, map_add, eval_X, sub_nonneg, WithLp.ofLp_toLp] using h

/-- Transport a reference nodal family and interpolate the physical nodal values. -/
def poissonTetrahedronNodalInterpolate {I : Type*} [Fintype I] (node : I → Fin 3 → ℝ)
    (shape : I → MvPolynomial (Fin 3) ℝ) (T : V ≃L[ℝ] V) (c : V) (u : V → ℝ) : V → ℝ :=
  nodalInterp (fun i => T (WithLp.toLp 2 (node i)) + c)
    (fun i x => eval (fun j => T.symm (x - c) j) (shape i)) u

/-- The affine physical $P_1$ tetrahedral interpolant through the four vertices. -/
def poissonTetrahedronP1Interpolate (T : V ≃L[ℝ] V) (c : V) (u : V → ℝ) : V → ℝ :=
  poissonTetrahedronNodalInterpolate SimplexLagrange.p1Node SimplexLagrange.bary T c u

/-- The affine physical $P_2$ tetrahedral interpolant through the vertices and edge midpoints. -/
def poissonTetrahedronP2Interpolate (T : V ≃L[ℝ] V) (c : V) (u : V → ℝ) : V → ℝ :=
  poissonTetrahedronNodalInterpolate SimplexLagrange.p2Node SimplexLagrange.p2Shape T c u

private theorem tetrahedronNodalInterpolate_affine_bound {I : Type*} [Fintype I] {k m : ℕ}
    (hk : (3 : ℝ) / 2 < k + 1) (hm : m ≤ k + 1) (node : I → Fin 3 → ℝ)
    (shape : I → MvPolynomial (Fin 3) ℝ) (hnode : ∀ i, node i ∈ SimplexLagrange.referenceSimplex 3)
    (hP : ∀ q : MvPolynomial (Fin 3) ℝ, q.totalDegree ≤ k → ∀ y : Fin 3 → ℝ,
      nodalInterp node (fun i z => eval z (shape i)) (fun z => eval z q) y = eval y q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : V ≃L[ℝ] V) (c : V) (K : Opens V),
      (fun x => T x + c) '' (K̂ : Set V) = K →
      ∀ {center : V} {ρ : ℝ}, 0 < ρ → Metric.closedBall center (ρ / 2) ⊆ K →
      ∀ u : V → ℝ, MemSobolev u (k + 1) 2 K volume → ContinuousOn u (closure (K : Set V)) →
        sobolevSeminorm (u - poissonTetrahedronNodalInterpolate node shape T c u) m 2 K volume ≤
          ENNReal.ofReal (C * Metric.diam (K : Set V) ^ (k + 1) / ρ ^ m) *
            sobolevSeminorm u (k + 1) 2 K volume := by
  let e := (Fintype.equivFin I).symm
  let n := fun i => (WithLp.toLp 2 (node (e i)) : V)
  let φ := fun i (y : V) => eval (fun j => y j) (shape (e i))
  have hx (i : _) : n i ∈ closure (K̂ : Set V) :=
    poissonTetrahedronReferencePoint_mem_closure (hnode (e i))
  have hφ (i : _) : MemSobolev (φ i) m 2 K̂ volume := by
    let L := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
    have h : ContDiff ℝ ∞ (φ i) := (MvPolynomial.contDiff_eval (shape (e i))).comp L.contDiff
    exact (h.of_le (by simp)).memSobolev_of_isBounded isBounded_referenceTetrahedron 2
  have hpoly (q : MvPolynomial (Fin 3) ℝ) (hq : q.totalDegree ≤ k) (y : V) (_ : y ∈ K̂) :
      nodalInterp n φ (fun z => eval (fun j => z j) q) y = eval (fun j => y j) q := by
    calc
      _ = nodalInterp node (fun i z => eval z (shape i)) (fun z => eval z q) (fun j => y j) := by
        simpa only [nodalInterp_apply, smul_eq_mul, n, φ, WithLp.ofLp_toLp] using
          e.sum_comp (fun i => eval (fun j => y j) (shape i) * eval (node i) q)
      _ = _ := hP q hq _
  have hball : Metric.closedBall
      (WithLp.toLp 2 (fun _ : Fin 3 => (1 / 4 : ℝ)) : V) ((1 / 8 : ℝ) / 2) ⊆ (K̂ : Set V) := by
    convert closedBall_subset_referenceTetrahedron using 1
    norm_num
  obtain ⟨C, hC, hmain⟩ := FiniteElement.sobolevSeminorm_sub_nodalInterp_comp_affine_le
    isSobolevExtensionDomainAll_referenceTetrahedron isBounded_referenceTetrahedron
    convex_referenceTetrahedron.isPreconnected (by norm_num : 0 < (1 / 8 : ℝ))
    hball hm hk n φ hx hφ hpoly
  refine ⟨C, hC, fun T c K hK center ρ hρ hball u hu hcont => ?_⟩
  have hI : nodalInterp ((fun y => T y + c) ∘ n) (fun i => φ i ∘ fun y => T.symm (y - c)) u =
      poissonTetrahedronNodalInterpolate node shape T c u := by
    funext y
    simpa only [poissonTetrahedronNodalInterpolate, nodalInterp_apply, smul_eq_mul, n, φ,
      Function.comp_apply] using e.sum_comp (fun i =>
        eval (fun j => T.symm (y - c) j) (shape i) * u (T (WithLp.toLp 2 (node i)) + c))
  simpa only [hI] using hmain T c K hK hρ hball u hu hcont

/-- The shape-regular affine tetrahedral $P_1$ interpolation estimate from
(1.79), including the first-order gradient estimate. -/
theorem poissonTetrahedronP1Interpolate_affine_bound {m : ℕ} (hm : m ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : V ≃L[ℝ] V) (c : V) (K : Opens V),
      (fun x => T x + c) '' (K̂ : Set V) = K →
      ∀ {center : V} {ρ : ℝ}, 0 < ρ → Metric.closedBall center (ρ / 2) ⊆ K →
      ∀ u : V → ℝ, MemSobolev u 2 2 K volume → ContinuousOn u (closure (K : Set V)) →
        sobolevSeminorm (u - poissonTetrahedronP1Interpolate T c u) m 2 K volume ≤
          ENNReal.ofReal (C * Metric.diam (K : Set V) ^ 2 / ρ ^ m) *
            sobolevSeminorm u 2 2 K volume := by
  exact tetrahedronNodalInterpolate_affine_bound (k := 1) (by norm_num) hm
    SimplexLagrange.p1Node SimplexLagrange.bary SimplexLagrange.p1Node_mem
    (fun q hq y => (SimplexLagrange.p1_eval_eq_nodalInterp
      ⟨q, (mem_restrictTotalDegree _ _ _).2 hq⟩ y).symm)

/-- The shape-regular affine tetrahedral $P_2$ interpolation estimate from (1.79). -/
theorem poissonTetrahedronP2Interpolate_affine_bound {m : ℕ} (hm : m ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : V ≃L[ℝ] V) (c : V) (K : Opens V),
      (fun x => T x + c) '' (K̂ : Set V) = K →
      ∀ {center : V} {ρ : ℝ}, 0 < ρ → Metric.closedBall center (ρ / 2) ⊆ K →
      ∀ u : V → ℝ, MemSobolev u 3 2 K volume → ContinuousOn u (closure (K : Set V)) →
        sobolevSeminorm (u - poissonTetrahedronP2Interpolate T c u) m 2 K volume ≤
          ENNReal.ofReal (C * Metric.diam (K : Set V) ^ 3 / ρ ^ m) *
            sobolevSeminorm u 3 2 K volume := by
  exact tetrahedronNodalInterpolate_affine_bound (k := 2) (by norm_num) hm
    SimplexLagrange.p2Node SimplexLagrange.p2Shape SimplexLagrange.p2Node_mem
    (fun q hq y => (SimplexLagrange.p2_eval_eq_nodalInterp
      ⟨q, (mem_restrictTotalDegree _ _ _).2 hq⟩ y).symm)

end
end ElmanSilvesterWathen.Chapter01
