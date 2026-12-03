/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Semidefinite
import Numlib.Analysis.Variational.Inequality.Coercivity
import Numlib.Analysis.Variational.Inequality.Complementarity

/-!
# Coercive nonlinear complementarity

A bounded radial sublevel set gives compact existence for a continuous nonlinear
complementarity problem. For an affine field $q+Ax$ with $A$ positive semidefinite plus,
one strictly positive affine value suffices. A nonlinear term with sufficiently large
radial growth also suffices when $A$ has a nonnegative quadratic form.

## Main results

* `Complementarity.isVariationalInequalitySolution_iff_isNonlinearSolution` identifies the
  nonlinear complementarity problem with the variational inequality on the nonnegative orthant.
* `Complementarity.isBounded_setOf_inner_affine_nonpos` gives the bounded radial sublevel result
  for an affine field on a cone.
* `Complementarity.compact_nonempty_isNonlinearSolution_of_posSemidefPlus` gives compact existence
  when the affine field has a strictly positive value.
* `Complementarity.compact_nonempty_isNonlinearSolution_of_radial_tendsto` gives compact existence
  when the nonlinear term has radial growth faster than the norm.
-/

open Bornology Filter Metric Set

namespace Complementarity

section Orthant

variable {ι : Type*} [Fintype ι]

private theorem zero_mem_nonnegOrthant : (0 : EuclideanSpace ℝ ι) ∈ nonnegOrthant ι :=
  mem_nonnegOrthant_iff.mpr (fun i => by rw [PiLp.zero_apply])

private theorem convex_nonnegOrthant : Convex ℝ (nonnegOrthant ι) := by
  intro x hx y hy a b ha hb _ i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (mem_nonnegOrthant_iff.mp hx i))
    (mul_nonneg hb (mem_nonnegOrthant_iff.mp hy i))

private theorem isClosed_nonnegOrthant : IsClosed (nonnegOrthant ι) := by
  have hset : nonnegOrthant ι = ⋂ i : ι, {x : EuclideanSpace ℝ ι | 0 ≤ x i} := by
    ext x
    simp only [mem_nonnegOrthant_iff, mem_iInter, mem_ofPred_eq]
  rw [hset]
  exact isClosed_iInter fun i => isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

/-- The standard variational inequality on the nonnegative orthant for a field $F$ is
equivalent to the nonlinear complementarity problem for $F$. -/
theorem isVariationalInequalitySolution_iff_isNonlinearSolution
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι} :
    IsVariationalInequalitySolution F 0 0 (nonnegOrthant ι) x ↔ IsNonlinearSolution F x := by
  apply isVariationalInequalitySolution_iff _ zero_mem_nonnegOrthant
  intro a ha y hy i
  rw [PiLp.smul_apply, smul_eq_mul]
  exact mul_nonneg ha.le (mem_nonnegOrthant_iff.mp hy i)

private theorem inner_pos_of_pos_of_nonneg
    {v d : EuclideanSpace ℝ ι} (hv : ∀ i, 0 < v i) (hd : d ∈ nonnegOrthant ι) (hne : d ≠ 0) :
    0 < inner ℝ v d := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, 0 < d i := by
    by_contra! h
    apply hne
    ext i
    exact le_antisymm (h i) (mem_nonnegOrthant_iff.mp hd i)
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (mem_nonnegOrthant_iff.mp hd j) (hv j).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (hv i)⟩

private theorem compact_nonempty_isNonlinearSolution_of_isBounded_radial_nonpos
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hF : ContinuousOn F (nonnegOrthant ι))
    (hB : IsBounded {x ∈ nonnegOrthant ι | inner ℝ (F x) x ≤ 0}) :
    {x | IsNonlinearSolution F x}.Nonempty ∧ IsCompact {x | IsNonlinearSolution F x} := by
  have h := compact_nonempty_setOf_isVariationalInequalitySolution_of_isBounded_radial_nonpos
    isClosed_nonnegOrthant convex_nonnegOrthant hF zero_mem_nonnegOrthant
    (by simpa only [sub_zero] using hB)
  simpa only [isVariationalInequalitySolution_iff_isNonlinearSolution] using h

end Orthant

/-- Let $K$ be a closed cone in a finite-dimensional real inner product space, and let
$A$ be positive semidefinite plus. If for some $z$ the affine value $q+Az$ has strictly
positive pairing with each nonzero vector of $K$, then
$\{x\in K\mid\langle q+Ax,x\rangle\le 0\}$ is bounded.

On the compact set of unit cone directions with $\langle q,d\rangle\le 0$, the quadratic
form of $A$ is strictly positive. Its minimum therefore bounds the norm of each nonzero
point in the radial sublevel set. -/
theorem isBounded_setOf_inner_affine_nonpos {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Set V} {A : V →L[ℝ] V} {q z : V}
    (hclosed : IsClosed K) (hcone : ConvexAnalysis.IsCone K)
    (hA : A.toLinearMap.IsPosSemidefPlus)
    (hz : ∀ d ∈ K, d ≠ 0 → 0 < inner ℝ (q + A z) d) :
    IsBounded {x ∈ K | inner ℝ (q + A x) x ≤ 0} := by
  let S : Set V := {x ∈ K | inner ℝ (q + A x) x ≤ 0}
  let D := (sphere (0 : V) 1 ∩ K) ∩ {d : V | inner ℝ q d ≤ 0}
  have hD : IsCompact D :=
    ((isCompact_sphere _ _).inter_right hclosed).inter_right
      (isClosed_le (continuous_const.inner continuous_id) continuous_const)
  have hnormed (x : V) (hx : x ∈ S) (hne : x ≠ 0) : ‖x‖⁻¹ • x ∈ D := by
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hne
    have hq : inner ℝ q x ≤ 0 := by
      have h := hx.2
      rw [inner_add_left] at h
      have hAx : 0 ≤ inner ℝ (A x) x := hA.inner_apply_self_nonneg x
      linarith only [h, hAx]
    refine ⟨⟨?_, hcone (inv_pos.mpr hn) hx.1⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    · change inner ℝ q (‖x‖⁻¹ • x) ≤ 0
      rw [real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn.le) hq
  by_cases hne : D.Nonempty
  · have hform : Continuous (fun x : V => inner ℝ (A x) x) :=
      A.continuous.inner continuous_id
    obtain ⟨d₀, hd₀, hmin⟩ := hD.exists_isMinOn hne hform.continuousOn
    let δ := inner ℝ (A d₀) d₀
    have hδ : 0 < δ := by
      by_contra! hδ
      have hd₀ne : d₀ ≠ 0 := by
        intro hh
        have hnorm := mem_sphere_zero_iff_norm.mp hd₀.1.1
        rw [hh, norm_zero] at hnorm
        exact zero_ne_one hnorm
      have hz₀ := hA.inner_apply_eq_zero ((hδ.antisymm (hA.inner_apply_self_nonneg d₀)) :
        inner ℝ (A.toLinearMap d₀) d₀ = 0) z
      have hpos := hz d₀ hd₀.1.2 hd₀ne
      rw [inner_add_left, show inner ℝ (A z) d₀ = 0 from hz₀, add_zero] at hpos
      exact hpos.not_ge hd₀.2
    apply (isBounded_closedBall (x := (0 : V)) (r := ‖q‖ / δ)).subset
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx₀
    · exact mem_closedBall_self (div_nonneg (norm_nonneg _) hδ.le)
    · let d := ‖x‖⁻¹ • x
      have hd : d ∈ D := hnormed x hx hx₀
      have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx₀
      have hxform : ‖x‖ • d = x := by
        dsimp only [d]
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      have hscale : inner ℝ q d + ‖x‖ * inner ℝ (A d) d ≤ 0 := by
        have hi : inner ℝ (q + A (‖x‖ • d)) (‖x‖ • d) ≤ 0 := by
          rw [hxform]
          exact hx.2
        simp only [inner_add_left, map_smul, real_inner_smul_left, real_inner_smul_right] at hi
        apply nonpos_of_mul_nonpos_right _ hn
        rwa [mul_add]
      have hqinner := neg_le_of_abs_le (abs_real_inner_le_norm q d)
      rw [mem_sphere_zero_iff_norm.mp hd.1.1, mul_one] at hqinner
      have hmin' : ‖x‖ * δ ≤ ‖x‖ * inner ℝ (A d) d :=
        mul_le_mul_of_nonneg_left (hmin hd) hn.le
      rw [mem_closedBall_zero_iff, le_div_iff₀ hδ]
      linarith only [hscale, hqinner, hmin']
  · refine (isBounded_singleton (x := (0 : V))).subset ?_
    intro x hx
    by_contra hx₀
    exact hne ⟨‖x‖⁻¹ • x, hnormed x hx hx₀⟩

section Coercive

variable {ι : Type*} [Fintype ι]
  {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {q : EuclideanSpace ℝ ι}
  {h : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

/-- Suppose $A$ is positive semidefinite plus, some value $q+Az$ is strictly positive
coordinatewise, and $h$ is continuous with $\langle h(x),x\rangle\ge 0$ on the orthant.
Then the nonlinear complementarity problem for $q+Ax+h(x)$ has a nonempty compact
solution set. -/
theorem compact_nonempty_isNonlinearSolution_of_posSemidefPlus
    (hA : A.toLinearMap.IsPosSemidefPlus) (hh : ContinuousOn h (nonnegOrthant ι))
    (hrad : ∀ x ∈ nonnegOrthant ι, 0 ≤ inner ℝ (h x) x)
    {z : EuclideanSpace ℝ ι} (hz : ∀ i, 0 < (q + A z) i) :
    {x | IsNonlinearSolution (fun y => q + A y + h y) x}.Nonempty ∧
      IsCompact {x | IsNonlinearSolution (fun y => q + A y + h y) x} := by
  have hcone : ConvexAnalysis.IsCone (nonnegOrthant ι) := by
    intro a ha x hx i
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg ha.le (mem_nonnegOrthant_iff.mp hx i)
  have hb := isBounded_setOf_inner_affine_nonpos isClosed_nonnegOrthant hcone hA
    (fun _ hd hne => inner_pos_of_pos_of_nonneg hz hd hne)
  apply compact_nonempty_isNonlinearSolution_of_isBounded_radial_nonpos
    ((continuousOn_const.add A.continuous.continuousOn).add hh)
  apply hb.subset
  rintro x ⟨hx, hle⟩
  refine ⟨hx, ?_⟩
  change inner ℝ (q + A x + h x) x ≤ 0 at hle
  rw [inner_add_left] at hle
  linarith only [hle, hrad x hx]

/-- Suppose the quadratic form of $A$ is nonnegative and $h$ is continuous on the
nonnegative orthant, with $\langle h(x),x\rangle/\|x\|\to+\infty$ as $x$ goes to
infinity there. The nonlinear complementarity problem for $q+Ax+h(x)$ has a nonempty
compact solution set. -/
theorem compact_nonempty_isNonlinearSolution_of_radial_tendsto
    (hA : ∀ x, 0 ≤ inner ℝ (A x) x) (hh : ContinuousOn h (nonnegOrthant ι))
    (hrad : Tendsto (fun x => inner ℝ (h x) x / ‖x‖)
      (cobounded _ ⊓ 𝓟 (nonnegOrthant ι)) atTop) :
    {x | IsNonlinearSolution (fun y => q + A y + h y) x}.Nonempty ∧
      IsCompact {x | IsNonlinearSolution (fun y => q + A y + h y) x} := by
  apply compact_nonempty_isNonlinearSolution_of_isBounded_radial_nonpos
    ((continuousOn_const.add A.continuous.continuousOn).add hh)
  rw [isBounded_def]
  refine (eventually_inf_principal.mp (hrad.eventually_gt_atTop ‖q‖)).mono
    fun x hx hmem => ?_
  have hxratio := hx hmem.1
  have hxnorm : 0 < ‖x‖ := by
    by_contra! hle
    rw [le_antisymm hle (norm_nonneg _), div_zero] at hxratio
    exact (norm_nonneg _).not_gt hxratio
  have hcoer := (lt_div_iff₀ hxnorm).mp hxratio
  have hq := neg_le_of_abs_le (abs_real_inner_le_norm q x)
  have hle := hmem.2
  change inner ℝ (q + A x + h x) x ≤ 0 at hle
  rw [inner_add_left, inner_add_left] at hle
  linarith only [hcoer, hq, hle, hA x]

end Coercive

end Complementarity
