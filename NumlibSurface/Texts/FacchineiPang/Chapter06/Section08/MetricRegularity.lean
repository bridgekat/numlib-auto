/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Extremum.MetricRegularity

/-!
# Metric regularity and convex Abadie conditions

Theorem 6.8.3 of [facchinei2003finite] characterizes a global bound
using the normal cone and supporting active subgradients. A strict
feasible point also controls active gradient combinations uniformly
on bounded test regions.
-/

open ConvexAnalysis InnerProductSpace Metric Optimization Set
open scoped Topology

namespace FacchineiPang.Chapter06

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

omit [FiniteDimensional ℝ E] [Fintype ι] in
private theorem mem_frontier_of_unit_normal {S : Set E} {x u : E} (hx : x ∈ S)
    (hu : u ∈ normalCone (innerₗ E) S x) (hu₁ : ‖u‖ = 1) : x ∈ frontier S := by
  refine ⟨subset_closure hx, fun hxInt ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxInt)
  let t := r / 2
  have ht : 0 < t := half_pos hr
  have hy : x + t • u ∈ S := hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.le, hu₁, mul_one]
    exact half_lt_self hr)
  have hn := (mem_normalCone.mp hu) _ hy
  change inner ℝ (x + t • u - x) u ≤ 0 at hn
  rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hu₁, one_pow, mul_one] at hn
  exact ht.not_ge hn

/-- **Theorem 6.8.3** of [facchinei2003finite]. The infimum condition
on the supporting active subgradients is expressed pointwise on unit
normals, with the support maximum attained. The conical hull of the
active subgradients represents the sum of their positive hulls. -/
theorem theorem_6_8_3 {g : ι → E → ℝ} (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hne : (convexConstraintSet g).Nonempty) {η : ℝ} (hη : 0 < η) :
    (∀ y, infDist y (convexConstraintSet g) ≤ η * maxConstraintResidual g y) ↔
      (∀ x ∈ convexConstraintSet g, HasConvexAbadieCQ g x) ∧
      ∀ x ∈ frontier (convexConstraintSet g),
        ∀ u ∈ normalCone (innerₗ E) (convexConstraintSet g) x, ‖u‖ = 1 →
          ∃ w ∈ activeConstraintSubgradients g x, η⁻¹ ≤ inner ℝ w u := by
  constructor
  · intro hb
    have h := normalCone_eq_hull_and_unit_support_of_metric_bound hg hη hb
    exact ⟨h.1, fun x hx ↦ h.2 x ((isClosed_convexConstraintSet hg).closure_eq ▸ hx.1)⟩
  · intro hb
    exact metric_bound_of_normalCone_unit_support hg hne hη fun x hx u hu hn ↦
      hb.2 x (mem_frontier_of_unit_normal hx hu hn) u hu hn

/-- On any fixed bounded test region, strict feasibility gives a
positive lower bound on the norm of an active gradient combination.
This is the bounded-region part of the estimate in Lemma 6.8.4. -/
theorem lemma_6_8_4_on_bounded_sets {g : ι → E → ℝ} (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hd : ∀ i x, DifferentiableAt ℝ (g i) x) {a : E} (ha : ∀ i, g i a < 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ ξ > (0 : ℝ), ∀ x, ‖x - a‖ ≤ R → ∀ (lam : ι → ℝ), (∀ i, 0 ≤ lam i) →
      ξ * (∑ i ∈ Finset.univ.filter (fun i ↦ g i x = 0), lam i) ≤
        ‖∑ i ∈ Finset.univ.filter (fun i ↦ g i x = 0), lam i • gradient (g i) x‖ := by
  classical
  let b : Option ι → ℝ := fun i ↦ i.elim (-1) (fun j ↦ g j a)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Option ι)) b
  let σ := -b i
  have hσ : 0 < σ := by
    dsimp [σ]
    cases i
    · norm_num [b]
    · exact neg_pos.mpr (ha _)
  have hMargin (j : ι) : σ ≤ -g j a := by
    have h := Finset.le_sup' b (Finset.mem_univ (some j))
    rw [hi] at h
    exact neg_le_neg h
  refine ⟨σ / R, div_pos hσ hR, fun x hx lam hlam ↦ ?_⟩
  let I := Finset.univ.filter (fun i ↦ g i x = 0)
  have hOne (i : ι) (hi : i ∈ I) : σ ≤ inner ℝ (x - a) (gradient (g i) x) := by
    have h := (hg i).add_lineDeriv_le (mem_univ x) (mem_univ a)
      (fun d ↦ (hd i x).hasFDerivAt.hasLineDerivAt d)
    rw [(Finset.mem_filter.mp hi).2, zero_add,
      ← inner_gradient_left] at h
    rw [show a - x = -(x - a) by abel, inner_neg_right, real_inner_comm] at h
    linarith only [h, hMargin i]
  have hsum := Finset.sum_le_sum (s := I) fun i hi ↦
    mul_le_mul_of_nonneg_left (hOne i hi) (hlam i)
  have hpair : σ * (∑ i ∈ I, lam i) ≤
      inner ℝ (x - a) (∑ i ∈ I, lam i • gradient (g i) x) := by
    rw [inner_sum]
    simpa only [inner_smul_right, ← Finset.sum_mul, mul_comm σ] using hsum
  have hC := (real_inner_le_norm (x - a) (∑ i ∈ I, lam i • gradient (g i) x)).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  change σ / R * (∑ i ∈ I, lam i) ≤ ‖∑ i ∈ I, lam i • gradient (g i) x‖
  calc
    _ = (σ * (∑ i ∈ I, lam i)) / R := by ring
    _ ≤ _ := (div_le_iff₀ hR).mpr (by simpa only [mul_comm] using hpair.trans hC)

/-- Necessity in **Theorem 6.8.5** of [facchinei2003finite] holds for
all finite convex constraint systems, including convex quadratics. -/
theorem theorem_6_8_5_necessary {g : ι → E → ℝ} (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hb : ∃ η > (0 : ℝ), ∀ y,
      infDist y (convexConstraintSet g) ≤ η * maxConstraintResidual g y) :
    ∀ x ∈ convexConstraintSet g, HasConvexAbadieCQ g x := by
  obtain ⟨η, hη, h⟩ := hb
  exact (normalCone_eq_hull_and_unit_support_of_metric_bound hg hη h).1

end FacchineiPang.Chapter06
