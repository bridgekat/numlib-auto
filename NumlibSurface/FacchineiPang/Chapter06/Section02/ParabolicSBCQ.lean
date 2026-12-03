/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Mul
import NumlibSurface.FacchineiPang.Chapter06.Section02.CurvatureCounterexample

/-!
# The fixed-VI sequentially bounded constraint qualification

The reverse implication in Theorem 6.2.5 of [facchinei2003finite] fails for
the fixed-VI definition of SBCQ in Section 3.2. The convex constraints in
the parabolic example have a unique extreme multiplier, yet its Lagrangian
field misses the curvature responsible for the natural residual bound.
-/

open Filter Metric Set Constrained ConvexAnalysis InnerProductSpace
open scoped Topology

namespace FacchineiPang.Chapter06

/-- The sequentially bounded constraint qualification in Section 3.2 of
[facchinei2003finite]. Every convergent sequence of solutions of the fixed
VI admits a bounded selection of multipliers on a tail. -/
def HasFixedVISBCQAt {V ι κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [Fintype ι] [Fintype κ]
    (F : V → V) (h : ι → V → ℝ) (g : κ → V → ℝ) (a : V) : Prop :=
  IsVariationalInequalitySolution F 0 0 (feasible h g) a ∧
    ∀ x : ℕ → V, (∀ k, IsVariationalInequalitySolution F 0 0 (feasible h g) (x k)) →
      Tendsto x atTop (𝓝 a) →
        ∃ p : ℕ → (ι → ℝ) × (κ → ℝ), Bornology.IsBounded (Set.range p) ∧
          ∀ᶠ k in atTop, IsVIKKTPoint F h g (x k) (p k).1 (p k).2

local notation "E" => WithLp 2 (ℝ × ℝ)
local notation "F" => parabolicField_6_2
local notation "g" => parabolicConstraint_6_2
local notation "K" => parabolicEpigraph_6_2
local notation "pt" => WithLp.toLp 2
local notation "h" => (0 : Fin 0 → E → ℝ)

private noncomputable def coordinates : E ≃L[ℝ] ℝ × ℝ :=
  WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ

private noncomputable def fstCoord : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp coordinates.toContinuousLinearMap

private noncomputable def sndCoord : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp coordinates.toContinuousLinearMap

private theorem inner_vertical (x : E) :
    inner ℝ (pt ((0 : ℝ), (1 : ℝ))) x = x.snd := by
  rw [WithLp.prod_inner_apply, Real.inner_apply, Real.inner_apply]
  change (0 : ℝ) * x.fst + 1 * x.snd = x.snd
  ring

private theorem constraint_zero (x : E) : g 0 x = -x.snd := by
  simp [parabolicConstraint_6_2]

private theorem constraint_one (x : E) : g 1 x = max (x.fst ^ 2 - x.snd) 0 ^ 3 := by
  simp [parabolicConstraint_6_2]

/-- The two convex constraint functions describe the epigraph exactly. -/
theorem parabolicEpigraph_eq_feasible : K = feasible h g := by
  ext x
  constructor
  · intro hx
    change x.fst ^ 2 ≤ x.snd at hx
    refine ⟨fun i => Fin.elim0 i, fun j => ?_⟩
    fin_cases j
    · change g 0 x ≤ 0
      rw [constraint_zero]
      exact neg_nonpos.mpr ((sq_nonneg _).trans hx)
    · change g 1 x ≤ 0
      rw [constraint_one, max_eq_right (sub_nonpos.mpr hx)]
      norm_num
  · intro hx
    by_contra hn
    change ¬ x.fst ^ 2 ≤ x.snd at hn
    have hpos : 0 < max (x.fst ^ 2 - x.snd) 0 :=
      (sub_pos.mpr (lt_of_not_ge hn)).trans_le (le_max_left _ _)
    have hx₁ := hx.2 1
    rw [constraint_one] at hx₁
    exact (pow_pos hpos 3).not_ge hx₁

/-- The redundant constraints of the parabolic example are convex and twice
continuously differentiable on the entire plane. -/
theorem parabolicConstraint_convex_contDiff (i : Fin 2) :
    ConvexOn ℝ univ (g i) ∧ ContDiff ℝ 2 (g i) := by
  fin_cases i
  · change ConvexOn ℝ univ (g 0) ∧ ContDiff ℝ 2 (g 0)
    have he : g 0 = (-sndCoord : E →L[ℝ] ℝ) := funext constraint_zero
    rw [he]
    exact ⟨(-sndCoord).toLinearMap.convexOn convex_univ, (-sndCoord).contDiff⟩
  · change ConvexOn ℝ univ (g 1) ∧ ContDiff ℝ 2 (g 1)
    rw [show g 1 = (fun x => max (x.fst ^ 2 - x.snd) 0 ^ 3) from funext constraint_one]
    let f (x : E) := x.fst ^ 2 - x.snd
    have hf : ConvexOn ℝ univ f := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      change (a * x.fst + b * y.fst) ^ 2 - (a * x.snd + b * y.snd) ≤
        a * (x.fst ^ 2 - x.snd) + b * (y.fst ^ 2 - y.snd)
      have he : a * x.fst ^ 2 + b * y.fst ^ 2 - (a * x.fst + b * y.fst) ^ 2 =
          (a * b) * (x.fst - y.fst) ^ 2 := by
        rw [show b = 1 - a by linarith only [hab]]
        ring
      nlinarith only [he, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.fst - y.fst))]
    have hmax : ConvexOn ℝ univ (fun x => max (f x) 0) := hf.sup (convexOn_const 0 convex_univ)
    refine ⟨hmax.pow (fun x _ => le_max_right _ _) 3, ?_⟩
    have hf' : ContDiff ℝ 2 f := (fstCoord.contDiff.pow 2).sub sndCoord.contDiff
    have hs : ContDiff ℝ 2 (fun t : ℝ => max t 0 ^ 3) := by
      simpa only [sub_zero, Nat.reduceAdd, Nat.cast_ofNat] using Spline.contDiff_max_sub_pow 0 2
    exact hs.comp hf'

/-- The origin is the unique solution of the VI for the vertical field. -/
theorem parabolicEpigraph_solution_iff {x : E} :
    IsVariationalInequalitySolution F 0 0 K x ↔ x = 0 := by
  have hK : (0 : E) ∈ K := by
    change (0 : ℝ) ^ 2 ≤ 0
    norm_num
  rw [isVariationalInequalitySolution_zero_zero_iff]
  constructor
  · rintro ⟨hx, hs⟩
    have htest := hs 0 hK
    change 0 ≤ inner ℝ (pt ((0 : ℝ), (1 : ℝ))) (0 - x) at htest
    rw [inner_vertical] at htest
    change 0 ≤ 0 - x.snd at htest
    change x.fst ^ 2 ≤ x.snd at hx
    have hy : x.snd = 0 := by nlinarith only [htest, hx, sq_nonneg x.fst]
    have hx₀ : x.fst = 0 := sq_eq_zero_iff.mp (by linarith only [hx, hy, sq_nonneg x.fst])
    exact WithLp.ofLp_injective 2 (Prod.ext hx₀ hy)
  · rintro rfl
    refine ⟨hK, fun y hy => ?_⟩
    rw [sub_zero]
    change 0 ≤ inner ℝ (pt ((0 : ℝ), (1 : ℝ))) y
    rw [inner_vertical]
    change y.fst ^ 2 ≤ y.snd at hy
    exact (sq_nonneg _).trans hy

private theorem grad_zero (x : E) : gradient (g 0) x = -F x := by
  apply (toDual ℝ E).injective
  ext y
  rw [toDual_gradient]
  have hg : HasFDerivAt (g 0) (-sndCoord) x :=
    (-sndCoord).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y => (constraint_zero y).symm)
  rw [hg.fderiv, toDual_apply_apply, inner_neg_left]
  change -y.snd = -inner ℝ (pt ((0 : ℝ), (1 : ℝ))) y
  rw [inner_vertical]

private theorem grad_one_base : gradient (g 1) (0 : E) = 0 := by
  let f (x : E) := x.fst ^ 2 - x.snd
  have hf₀ : f 0 = 0 := by change (0 : ℝ) ^ 2 - 0 = 0; norm_num
  have hf : DifferentiableAt ℝ f 0 :=
    (fstCoord.differentiableAt.pow 2).sub sndCoord.differentiableAt
  have hs : HasDerivAt (fun t : ℝ => max t 0 ^ 3) 0 0 := by
    simpa using Spline.hasDerivAt_max_sub_pow 0 1 0
  have hd := hs.comp_hasFDerivAt_of_eq (0 : E) hf.hasFDerivAt hf₀.symm
  have hg : HasFDerivAt (g 1) (0 : E →L[ℝ] ℝ) (0 : E) := by
    have he : g 1 = (fun t : ℝ => max t 0 ^ 3) ∘ f := funext constraint_one
    rw [he]
    simpa only [zero_smul] using hd
  apply (toDual ℝ E).injective
  rw [toDual_gradient, hg.fderiv, map_zero]

private theorem vertical_nonzero : F (0 : E) ≠ 0 := by
  intro hzero
  have he : (1 : ℝ) = 0 := congrArg WithLp.snd hzero
  exact one_ne_zero he

private theorem lagrangian_eq (x : E) (μ : Fin 0 → ℝ) (lam : Fin 2 → ℝ) :
    vectorLagrangian F h g x μ lam =
      (1 - lam 0) • F x + lam 1 • gradient (g 1) x := by
  rw [vectorLagrangian, Finset.sum_of_isEmpty, add_zero, Fin.sum_univ_two, grad_zero,
    smul_neg, ← add_assoc, ← sub_eq_add_neg, sub_smul, one_smul]

/-- The KKT multiplier set at the origin is the ray with first component
one and nonnegative second component. -/
theorem parabolicKKT_iff (μ : Fin 0 → ℝ) (lam : Fin 2 → ℝ) :
    IsVIKKTPoint F h g 0 μ lam ↔ lam 0 = 1 ∧ 0 ≤ lam 1 := by
  have hfeas : (0 : E) ∈ feasible h g := by
    rw [← parabolicEpigraph_eq_feasible]
    have hs := parabolicEpigraph_solution_iff.mpr (rfl : (0 : E) = 0)
    exact (isVariationalInequalitySolution_zero_zero_iff.mp hs).1
  have hg0 (i : Fin 2) : g i (0 : E) = 0 := by
    fin_cases i
    · change g 0 (0 : E) = 0
      rw [constraint_zero]
      change -(0 : ℝ) = 0
      exact neg_zero
    · change g 1 (0 : E) = 0
      rw [constraint_one]
      change max ((0 : ℝ) ^ 2 - 0) 0 ^ 3 = 0
      norm_num
  rw [isVIKKTPoint_iff, lagrangian_eq, grad_one_base, smul_zero, add_zero]
  constructor
  · rintro ⟨_, hs, hn, _⟩
    exact ⟨(sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right vertical_nonzero)).symm, hn 1⟩
  · rintro ⟨hl, hn⟩
    refine ⟨hfeas, by rw [hl, sub_self, zero_smul], fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · change 0 ≤ lam 0
        rw [hl]
        exact zero_le_one
      · exact hn
    · rw [hg0, mul_zero]

/-- The multiplier pair with no equality coordinates and inequality coordinates $(1,s)$. -/
noncomputable def parabolicMultiplierPoint (s : ℝ) : (Fin 0 → ℝ) × (Fin 2 → ℝ) :=
  (0, fun i => if i = 0 then 1 else s)

private theorem rayPoint_zero (s : ℝ) : (parabolicMultiplierPoint s).2 0 = 1 := by
  simp [parabolicMultiplierPoint]

private theorem rayPoint_one (s : ℝ) : (parabolicMultiplierPoint s).2 1 = s := by
  simp [parabolicMultiplierPoint]

private theorem rayPoint_eq {p : (Fin 0 → ℝ) × (Fin 2 → ℝ)} (hp : p.2 0 = 1) :
    p = parabolicMultiplierPoint (p.2 1) := by
  apply Prod.ext
  · funext i
    exact Fin.elim0 i
  · funext i
    fin_cases i
    · change p.2 0 = (parabolicMultiplierPoint (p.2 1)).2 0
      rw [rayPoint_zero]
      exact hp
    · change p.2 1 = (parabolicMultiplierPoint (p.2 1)).2 1
      rw [rayPoint_one]

private theorem rayPoint_kkt {s : ℝ} (hs : 0 ≤ s) :
    IsVIKKTPoint F h g 0 (parabolicMultiplierPoint s).1 (parabolicMultiplierPoint s).2 :=
  (parabolicKKT_iff _ _).mpr ⟨rayPoint_zero _, by rwa [rayPoint_one]⟩

/-- The printed fixed-VI SBCQ holds at the parabolic solution. -/
theorem parabolicEpigraph_hasFixedVISBCQ : HasFixedVISBCQAt F h g 0 := by
  rw [HasFixedVISBCQAt, ← parabolicEpigraph_eq_feasible]
  refine ⟨parabolicEpigraph_solution_iff.mpr rfl, fun x hx _ => ?_⟩
  refine ⟨fun _ => parabolicMultiplierPoint 0, ?_, Eventually.of_forall fun k => ?_⟩
  · simpa only [Set.range_const] using
      (Bornology.isBounded_singleton (x := parabolicMultiplierPoint 0))
  · rw [parabolicEpigraph_solution_iff.mp (hx k)]
    exact rayPoint_kkt le_rfl

/-- The multiplier ray has exactly one extreme point. -/
theorem parabolicKKT_extremePoints :
    ({p : (Fin 0 → ℝ) × (Fin 2 → ℝ) | IsVIKKTPoint F h g 0 p.1 p.2}).extremePoints ℝ =
      {parabolicMultiplierPoint 0} := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨hpk, hex⟩ := mem_extremePoints_iff_left.mp hp
    obtain ⟨hp₀, hp₁⟩ := (parabolicKKT_iff _ _).mp hpk
    have he : p ∈ openSegment ℝ (parabolicMultiplierPoint 0)
        (parabolicMultiplierPoint (2 * p.2 1)) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      apply Prod.ext
      · funext i
        exact Fin.elim0 i
      · funext i
        fin_cases i
        · change (1 / 2 : ℝ) * (parabolicMultiplierPoint 0).2 0 +
            (1 / 2 : ℝ) * (parabolicMultiplierPoint (2 * p.2 1)).2 0 = p.2 0
          rw [rayPoint_zero, rayPoint_zero, hp₀]
          norm_num
        · change (1 / 2 : ℝ) * (parabolicMultiplierPoint 0).2 1 +
            (1 / 2 : ℝ) * (parabolicMultiplierPoint (2 * p.2 1)).2 1 = p.2 1
          rw [rayPoint_one, rayPoint_one]
          ring
    exact (hex (parabolicMultiplierPoint 0) (rayPoint_kkt le_rfl)
      (parabolicMultiplierPoint (2 * p.2 1)) (rayPoint_kkt (mul_nonneg (by norm_num) hp₁)) he).symm
  · rintro p rfl
    apply mem_extremePoints_iff_left.mpr
    refine ⟨rayPoint_kkt le_rfl, fun x hx y hy hseg => ?_⟩
    obtain ⟨hx₀, hx₁⟩ := (parabolicKKT_iff _ _).mp hx
    obtain ⟨_, hy₁⟩ := (parabolicKKT_iff _ _).mp hy
    obtain ⟨a, b, ha, hb, _, hxy⟩ := hseg
    have he := congrArg (fun p : (Fin 0 → ℝ) × (Fin 2 → ℝ) => p.2 1) hxy
    change a * x.2 1 + b * y.2 1 = (parabolicMultiplierPoint 0).2 1 at he
    rw [rayPoint_one] at he
    have hx₁' : x.2 1 = 0 := by
      by_contra hn
      exact (add_pos_of_pos_of_nonneg (mul_pos ha (lt_of_le_of_ne hx₁ (Ne.symm hn)))
        (mul_nonneg hb.le hy₁)).ne' he
    rw [rayPoint_eq hx₀, hx₁']

/-- A counterexample to the reverse implication in Theorem 6.2.5 of
[facchinei2003finite] using its printed fixed-VI SBCQ. The last clause
exhibits a nonzero solution of the homogeneous linearized VI for the
sole extreme multiplier. -/
theorem counterexample_6_2_5_printed_SBCQ :
    K = feasible h g ∧
    (∀ i, ConvexOn ℝ univ (g i) ∧ ContDiff ℝ 2 (g i)) ∧
    ContDiff ℝ 1 F ∧
    HasFixedVISBCQAt F h g 0 ∧
    {x | IsVariationalInequalitySolution F 0 0 K x} = {(0 : E)} ∧
    ({p : (Fin 0 → ℝ) × (Fin 2 → ℝ) |
      IsVIKKTPoint F h g 0 p.1 p.2}).extremePoints ℝ = {parabolicMultiplierPoint 0} ∧
    (∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 (0 : E),
      infDist x {y | IsVariationalInequalitySolution F 0 0 K y} ≤
        c * ‖variationalInequalityNaturalMap K F x‖) ∧
    ∃ d ≠ (0 : E), IsVariationalInequalitySolution
      (fderiv ℝ (fun x => vectorLagrangian F h g x
        (parabolicMultiplierPoint 0).1 (parabolicMultiplierPoint 0).2) 0)
      0 0 (criticalConeAt K 0 (-F 0)) d := by
  have hsol : {x | IsVariationalInequalitySolution F 0 0 K x} = {(0 : E)} :=
    ext fun x => parabolicEpigraph_solution_iff (x := x)
  refine ⟨parabolicEpigraph_eq_feasible, parabolicConstraint_convex_contDiff, contDiff_const,
    parabolicEpigraph_hasFixedVISBCQ, hsol, parabolicKKT_extremePoints, ⟨3, by norm_num, ?_⟩, ?_⟩
  · rw [hsol]
    simpa only [infDist_singleton, dist_zero_right] using parabolicEpigraph_natural_error_bound
  · obtain ⟨d, hd, hdn⟩ := parabolicEpigraph_nonzero_critical_direction
    refine ⟨d, hdn, isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hd, fun y _ => ?_⟩⟩
    have hL : (fun x => vectorLagrangian F h g x
        (parabolicMultiplierPoint 0).1 (parabolicMultiplierPoint 0).2) = 0 := by
      funext x
      rw [lagrangian_eq, rayPoint_zero, rayPoint_one, sub_self, zero_smul, zero_smul, add_zero]
      rfl
    rw [hL, fderiv_zero]
    change 0 ≤ inner ℝ (0 : E) (y - d)
    rw [inner_zero_left]

end FacchineiPang.Chapter06
