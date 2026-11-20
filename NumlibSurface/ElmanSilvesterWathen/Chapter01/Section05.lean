/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section03
import Numlib.Analysis.Sobolev.Poincare

/-!
# Poisson Galerkin approximation in the energy norm

For conforming Poisson trial and test spaces, the Galerkin error is orthogonal to the
discrete test functions in the gradient pairing. This yields an attained best approximation
property in the energy seminorm and the full Sobolev-norm estimate when the exact and
discrete essential traces agree and the gradient controls the homogeneous norm.

## Not formalized

* The mixed-boundary Poincaré–Friedrichs estimate and the trace estimate in their stated
  domain classes, the interpolation rates and the a posteriori estimates are pending.
-/

open MeasureTheory TopologicalSpace
open SobolevMultiIndex

namespace ElmanSilvesterWathen.Chapter01

variable {n : ℕ} {Ω : Opens (FlowSpace n)}
set_option hygiene false in
local notation "H" => SobolevEuclidean n 1 2 Ω

/-- **Lemma 1.2** of [elman2014finite], the full Dirichlet case. If the planar domain is
contained in a slab of width $b-a$, then the $L^2$ norm of a function with zero trace is
at most $(b-a)$ times its gradient norm. Containment in the square from the source
implies the slab condition. -/
theorem lemma_1_2_dirichlet {Ω : Opens (FlowSpace 2)} {a b : ℝ} (hab : a ≤ b)
    (hΩ : (Ω : Set (FlowSpace 2)) ⊆ EuclideanSpace.slab 1 a b)
    (u : SobolevEuclideanZero 2 1 2 Ω) :
    ‖fnL ℝ _ 1 2 Ω volume (u : SobolevEuclidean 2 1 2 Ω)‖ ≤
      (b - a) * gradNorm (u : SobolevEuclidean 2 1 2 Ω) :=
  (SobolevEuclideanZero.norm_fnL_le_of_subset_slab ENNReal.ofNat_ne_top hab hΩ u).trans
    (mul_le_mul_of_nonneg_left (norm_weakDeriv_single_le_gradNorm _ _) (sub_nonneg.mpr hab))

section Error

variable {σD σN : Measure (FlowSpace n)}
  {traceD : H →L[ℝ] Lp ℝ 2 σD} {traceN : H →L[ℝ] Lp ℝ 2 σN}
  {gD : Lp ℝ 2 σD} {gN : Lp ℝ 2 σN}
  {f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))}
  {free : Submodule ℝ H} {u uh lift : H}

/-- **Equation (1.59)** of [elman2014finite]. The error of a conforming Poisson Galerkin
solution is gradient-orthogonal to the finite element test space. -/
theorem poissonGalerkinOrthogonality (hfree : free ≤ traceD.ker)
    (hu : isWeakPoissonSolution Ω traceD traceN gD gN f u)
    (hh : isPoissonGalerkinSolution free lift (poissonLoad traceN f gN) uh) :
    ∀ v ∈ free, Elliptic.dirichletForm Ω (u - uh) v = 0 := by
  intro v hv
  have h := hu.2 ⟨v, hfree hv⟩
  have he : Elliptic.dirichletForm Ω u v = poissonLoad traceN f gN v := h
  rw [map_sub, sub_apply, he, hh.2 v hv, sub_self]

/-- The squared gradient error for any discrete trial function is the sum of the squared
Galerkin discretization error and the squared gradient difference between the two discrete
functions. -/
theorem poissonGalerkin_error_pythagoras (hfree : free ≤ traceD.ker)
    (hu : isWeakPoissonSolution Ω traceD traceN gD gN f u)
    (hh : isPoissonGalerkinSolution free lift (poissonLoad traceN f gN) uh)
    {v : H} (hv : v ∈ poissonDiscreteSpaces free lift) :
    gradNorm (u - v) ^ 2 = gradNorm (u - uh) ^ 2 + gradNorm (uh - v) ^ 2 := by
  have hmem : uh - v ∈ free := by
    have he : uh - v = (uh - lift) - (v - lift) := by abel
    rw [he]
    exact free.sub_mem hh.1 hv
  have h0 := poissonGalerkinOrthogonality hfree hu hh (uh - v) hmem
  have h0' : Elliptic.dirichletForm Ω (uh - v) (u - uh) = 0 := by
    rw [Elliptic.dirichletForm_isHermitian Ω (uh - v) (u - uh), h0, map_zero]
  have he : u - v = (u - uh) + (uh - v) := by abel
  simp only [← Elliptic.dirichletForm_self_eq_gradNorm_sq]
  rw [he]
  simp only [map_add, add_apply, h0, h0', add_zero, zero_add]

/-- **Theorem 1.3** of [elman2014finite]. The Poisson Galerkin solution attains the
minimum gradient error among the discrete trial functions. -/
theorem theorem_1_3 (hfree : free ≤ traceD.ker)
    (hu : isWeakPoissonSolution Ω traceD traceN gD gN f u)
    (hh : isPoissonGalerkinSolution free lift (poissonLoad traceN f gN) uh) :
    IsLeast ((fun v => gradNorm (u - v)) '' poissonDiscreteSpaces free lift)
      (gradNorm (u - uh)) := by
  refine ⟨⟨uh, hh.1, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (gradNorm_nonneg _)
  rw [poissonGalerkin_error_pythagoras hfree hu hh hv]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The pointwise comparison used in **Theorem 1.7** of [elman2014finite]. With common
essential trace and a bound
$\|v\|_{H^1}\le C\|\nabla v\|_2$ on the homogeneous space, the full Sobolev
error is at most $C$ times the best discrete Sobolev approximation error. -/
theorem theorem_1_7_le_trial (hfree : free ≤ traceD.ker)
    (hu : isWeakPoissonSolution Ω traceD traceN gD gN f u)
    (hh : isPoissonGalerkinSolution free lift (poissonLoad traceN f gN) uh)
    (hlift : traceD lift = gD) {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ v ∈ traceD.ker, ‖v‖ ≤ C * gradNorm v) :
    ∀ v ∈ poissonDiscreteSpaces free lift, ‖u - uh‖ ≤ C * ‖u - v‖ := by
  have hhtrace : traceD uh = gD :=
    ((mem_poissonEssentialTraceSpaces Ω).mp
      (poissonDiscreteSpaces_subset_trace hfree lift hh.1)).trans hlift
  have herr : u - uh ∈ traceD.ker := by
    change traceD (u - uh) = 0
    rw [map_sub, (mem_poissonEssentialTraceSpaces Ω).mp hu.1, hhtrace, sub_self]
  intro v hv
  have hbest := (theorem_1_3 hfree hu hh).2 ⟨v, hv, rfl⟩
  exact (hP _ herr).trans
    (mul_le_mul_of_nonneg_left (hbest.trans (gradNorm_le_norm _)) hC)

/-- **Theorem 1.7** of [elman2014finite]. On a finite-dimensional conforming trial space,
the full Sobolev error is bounded by the homogeneous norm-equivalence constant times
the attained best Sobolev error. -/
theorem theorem_1_7 [FiniteDimensional ℝ free] (hfree : free ≤ traceD.ker)
    (hu : isWeakPoissonSolution Ω traceD traceN gD gN f u)
    (hh : isPoissonGalerkinSolution free lift (poissonLoad traceN f gN) uh)
    (hlift : traceD lift = gD) {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ v ∈ traceD.ker, ‖v‖ ≤ C * gradNorm v) :
    ∃ e, IsLeast ((fun v => ‖u - v‖) '' poissonDiscreteSpaces free lift) e ∧
      ‖u - uh‖ ≤ C * e := by
  let w := lift + free.starProjection (u - lift)
  have hw : w ∈ poissonDiscreteSpaces free lift := by
    change lift + free.starProjection (u - lift) - lift ∈ free
    rw [add_sub_cancel_left]
    exact free.starProjection_apply_mem _
  refine ⟨‖u - w‖, ⟨⟨w, hw, rfl⟩, ?_⟩, theorem_1_7_le_trial hfree hu hh hlift hC hP w hw⟩
  rintro _ ⟨v, hv, rfl⟩
  have hrel : u - w = (u - lift) - free.starProjection (u - lift) := by
    dsimp [w]
    abel
  have hrel' : u - v = (u - lift) - (v - lift) := by abel
  change ‖u - w‖ ≤ ‖u - v‖
  rw [hrel, hrel']
  simpa only [← dist_eq_norm, free.dist_starProjection_eq_infDist] using
    (Metric.infDist_le_dist_of_mem (x := u - lift) (show v - lift ∈ free from hv))

end Error

end ElmanSilvesterWathen.Chapter01
