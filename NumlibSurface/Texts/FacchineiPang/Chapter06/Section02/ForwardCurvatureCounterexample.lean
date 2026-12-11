/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section02.ParabolicSBCQ

/-!
# Failure of the forward implication in Theorem 6.2.5

With the flat representation of the parabolic epigraph, the weighted
derivative can miss a curvature term that cancels the derivative of the
field. The actual natural residual can then vanish to third order.
-/

open Set Filter Metric InnerProductSpace ConvexAnalysis Constrained
open scoped Topology

namespace FacchineiPang.Chapter06

local notation "E" => WithLp 2 (ℝ × ℝ)
local notation "pt" => WithLp.toLp 2
local notation "K" => parabolicEpigraph_6_2
local notation "g" => parabolicConstraint_6_2
local notation "h" => (0 : Fin 0 → E → ℝ)
local notation "m₀" => parabolicMultiplierPoint 0

/-- The field whose horizontal derivative cancels the second-order
curvature of the parabolic epigraph at the origin. -/
def parabolicCancellationField (x : E) : E :=
  pt (-2 * x.fst + x.fst ^ 3, 1)

local notation "F" => parabolicCancellationField

private noncomputable def coordinates : E ≃L[ℝ] (ℝ × ℝ) :=
  WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ

private noncomputable def horizontal : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp coordinates.toContinuousLinearMap

private noncomputable def vertical : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp coordinates.toContinuousLinearMap

private theorem inner_coords (x y : E) :
    inner ℝ x y = x.fst * y.fst + x.snd * y.snd := by
  rw [WithLp.prod_inner_apply, Real.inner_apply, Real.inner_apply]
  rfl

private theorem field_base : F (0 : E) = parabolicField_6_2 0 := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change -2 * (0 : ℝ) + 0 ^ 3 = 0
    norm_num
  · rfl

private theorem zero_mem_epigraph : (0 : E) ∈ K := by
  change (0 : ℝ) ^ 2 ≤ 0
  norm_num

private theorem closed_epigraph : IsClosed K :=
  isClosed_le (by fun_prop) (by fun_prop)

private theorem convex_epigraph : Convex ℝ K := by
  have he : K = ⋂ j : Fin 2, {x ∈ (univ : Set E) | g j x ≤ 0} := by
    ext x
    rw [parabolicEpigraph_eq_feasible, mem_iInter]
    simp only [mem_ofPred_eq, mem_univ, true_and, mem_feasible]
    refine ⟨And.right, fun hg => ⟨fun i => Fin.elim0 i, hg⟩⟩
  rw [he]
  exact convex_iInter fun j => (parabolicConstraint_convex_contDiff j).1.convex_le 0

/-- The VI for the cancellation field has the origin as its unique solution. -/
theorem parabolicCancellation_vi_iff {x : E} :
    IsVariationalInequalitySolution F 0 0 K x ↔ x = 0 := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  constructor
  · rintro ⟨hx, hs⟩
    change x.fst ^ 2 ≤ x.snd at hx
    have ha := hs (pt (x.fst, x.fst ^ 2)) (by change x.fst ^ 2 ≤ x.fst ^ 2; rfl)
    rw [inner_coords] at ha
    change 0 ≤ (-2 * x.fst + x.fst ^ 3) * (x.fst - x.fst) +
      1 * (x.fst ^ 2 - x.snd) at ha
    have hy : x.snd = x.fst ^ 2 := by nlinarith only [hx, ha]
    let t := -x.fst ^ 3 / 2
    have hb := hs (pt (x.fst + t, (x.fst + t) ^ 2)) (by
      change (x.fst + t) ^ 2 ≤ (x.fst + t) ^ 2
      rfl)
    rw [inner_coords] at hb
    change 0 ≤ (-2 * x.fst + x.fst ^ 3) * (x.fst + t - x.fst) +
      1 * ((x.fst + t) ^ 2 - x.snd) at hb
    rw [hy] at hb
    have hid : (-2 * x.fst + x.fst ^ 3) * (x.fst + t - x.fst) +
        1 * ((x.fst + t) ^ 2 - x.fst ^ 2) = -(x.fst ^ 3) ^ 2 / 4 := by
      dsimp only [t]
      ring
    rw [hid] at hb
    have hx₀ : x.fst = 0 := by
      have hcube : x.fst ^ 3 = 0 :=
        sq_eq_zero_iff.mp (by nlinarith only [hb, sq_nonneg (x.fst ^ 3)])
      by_contra hn
      exact (pow_ne_zero 3 hn) hcube
    apply WithLp.ofLp_injective 2
    refine Prod.ext hx₀ ?_
    change x.snd = 0
    rw [hy, hx₀]
    norm_num
  · rintro rfl
    refine ⟨zero_mem_epigraph, fun y hy => ?_⟩
    rw [field_base]
    exact (isVariationalInequalitySolution_zero_zero_iff.mp
      (parabolicEpigraph_solution_iff.mpr rfl)).2 y hy

private theorem kkt_base_iff (μ : Fin 0 → ℝ) (lam : Fin 2 → ℝ) :
    IsVIKKTPoint F h g 0 μ lam ↔ IsVIKKTPoint parabolicField_6_2 h g 0 μ lam := by
  rw [isVIKKTPoint_iff, isVIKKTPoint_iff]
  simp only [vectorLagrangian, field_base]

private theorem kkt_base_point :
    IsVIKKTPoint F h g 0 m₀.1 m₀.2 := by
  apply (kkt_base_iff _ _).mpr
  exact (parabolicKKT_iff _ _).mpr ⟨by simp [parabolicMultiplierPoint],
    by simp [parabolicMultiplierPoint]⟩

private theorem holds_sbcq : HasFixedVISBCQAt F h g 0 := by
  rw [HasFixedVISBCQAt, Constrained.HasFixedVISBCQAt, ← parabolicEpigraph_eq_feasible]
  refine ⟨parabolicCancellation_vi_iff.mpr rfl, fun x hx _ => ?_⟩
  refine ⟨fun _ => m₀, ?_, Eventually.of_forall fun k => ?_⟩
  · simpa only [Set.range_const] using (Bornology.isBounded_singleton (x := m₀))
  · rw [parabolicCancellation_vi_iff.mp (hx k)]
    exact kkt_base_point

private theorem extreme_base :
    ({p : (Fin 0 → ℝ) × (Fin 2 → ℝ) | IsVIKKTPoint F h g 0 p.1 p.2}).extremePoints ℝ =
      {m₀} := by
  simpa only [kkt_base_iff] using parabolicKKT_extremePoints

private theorem gradient_vertical (x : E) : gradient (g 0) x = -parabolicField_6_2 x := by
  have he : g 0 = (-vertical : E →L[ℝ] ℝ) := by
    funext y
    change g 0 y = -y.snd
    simp [parabolicConstraint_6_2]
  apply (toDual ℝ E).injective
  ext y
  rw [toDual_gradient, he, ContinuousLinearMap.fderiv, toDual_apply_apply, inner_neg_left,
    inner_coords]
  change -y.snd = -(0 * y.fst + 1 * y.snd)
  ring

private noncomputable def cancellationJacobian : E →L[ℝ] E :=
  coordinates.symm.toContinuousLinearMap.comp (((-2 : ℝ) • horizontal).prod 0)

private theorem cancellationJacobian_apply (x : E) :
    cancellationJacobian x = pt (-2 * x.fst, 0) := rfl

private theorem derivative_base :
    fderiv ℝ (fun x => vectorLagrangian F h g x m₀.1 m₀.2) 0 = cancellationJacobian := by
  have hL : (fun x => vectorLagrangian F h g x m₀.1 m₀.2) =
      (fun x => pt (-2 * x.fst + x.fst ^ 3, 0)) := by
    funext x
    simp only [vectorLagrangian, Finset.sum_of_isEmpty, add_zero, Fin.sum_univ_two]
    have hm₁ : m₀.2 0 = 1 := by simp [parabolicMultiplierPoint]
    have hm₂ : m₀.2 1 = 0 := by simp [parabolicMultiplierPoint]
    rw [hm₁, hm₂, one_smul, zero_smul, add_zero, gradient_vertical]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (-2 * x.fst + x.fst ^ 3) + -0 = -2 * x.fst + x.fst ^ 3
      ring
    · change (1 : ℝ) + -1 = 0
      norm_num
  have hd : HasDerivAt (fun t : ℝ => -2 * t + t ^ 3) (-2) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).add (hasDerivAt_pow 3 (0 : ℝ))
      using 1 <;> norm_num
    rfl
  have hx := hd.comp_hasFDerivAt_of_eq (0 : E) horizontal.hasFDerivAt (rfl : 0 = horizontal 0)
  have hp := hx.prodMk (hasFDerivAt_const (0 : ℝ) (0 : E))
  have hpair := coordinates.symm.toContinuousLinearMap.hasFDerivAt.comp (0 : E) hp
  rw [hL]
  exact hpair.fderiv

private theorem homogeneous_unique (d : E) :
    IsVariationalInequalitySolution
      (fderiv ℝ (fun x => vectorLagrangian F h g x m₀.1 m₀.2) 0)
      0 0 (criticalConeAt K 0 (-F 0)) d → d = 0 := by
  intro hs
  obtain ⟨hd, hsol⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hs
  obtain ⟨C, _, hC⟩ := exists_isClosed_pointedCone_eq_posTangentConeAt convex_epigraph
    zero_mem_epigraph
  obtain ⟨hdT, hdN⟩ := mem_criticalConeAt.mp hd
  have h₂ : (2 : ℝ) • d ∈ criticalConeAt K 0 (-F 0) := by
    apply mem_criticalConeAt.mpr
    refine ⟨?_, ?_⟩
    · have hdC : d ∈ (C : Set E) := hC ▸ hdT
      rw [hC]
      exact C.smul_mem (by norm_num) hdC
    · rw [real_inner_smul_left, hdN, mul_zero]
  have he := hsol ((2 : ℝ) • d) h₂
  rw [derivative_base, cancellationJacobian_apply, show (2 : ℝ) • d - d = d by module,
    inner_coords] at he
  change 0 ≤ (-2 * d.fst) * d.fst + 0 * d.snd at he
  have hfst : d.fst = 0 := sq_eq_zero_iff.mp (by nlinarith only [he, sq_nonneg d.fst])
  rw [field_base, inner_coords] at hdN
  change d.fst * (-0) + d.snd * (-1) = 0 at hdN
  have hsnd : d.snd = 0 := by linarith only [hdN]
  exact WithLp.ofLp_injective 2 (Prod.ext hfst hsnd)

private def boundary (t : ℝ) : E := pt (t, t ^ 2)

/-- On the parabolic boundary, the natural residual has cubic growth at most. -/
theorem parabolicCancellation_residual_on_boundary (t : ℝ) :
    ‖variationalInequalityNaturalMap K F (pt (t, t ^ 2))‖ ≤ |t| ^ 3 := by
  let x := boundary t
  let G : E := pt (-2 * t, 1)
  have hn : Set.Nonempty K := ⟨0, zero_mem_epigraph⟩
  have hb : bestApprox K (x - G) = x := by
    apply (bestApprox_eq_iff hn closed_epigraph convex_epigraph).mpr
    refine ⟨by change t ^ 2 ≤ t ^ 2; rfl, fun y hy => ?_⟩
    rw [inner_coords]
    change (t - -2 * t - t) * (y.fst - t) +
      (t ^ 2 - 1 - t ^ 2) * (y.snd - t ^ 2) ≤ 0
    change y.fst ^ 2 ≤ y.snd at hy
    nlinarith only [hy, sq_nonneg (y.fst - t)]
  have he := norm_bestApprox_sub_bestApprox_le hn closed_epigraph convex_epigraph
    (x - G) (x - F x)
  have hin : x - G - (x - F x) = F x - G := by abel
  rw [hb, hin] at he
  have hh : F x - G = pt (t ^ 3, 0) := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change -2 * t + t ^ 3 - -2 * t = t ^ 3
      ring
    · change (1 : ℝ) - 1 = 0
      norm_num
  rw [hh] at he
  have hn₂ : ‖(pt (t ^ 3, 0) : E)‖ = |t| ^ 3 := by
    rw [WithLp.norm_toLp_fst, Real.norm_eq_abs, abs_pow]
  rwa [hn₂] at he

private theorem no_natural_bound :
    ¬ ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 (0 : E),
      infDist x {y | IsVariationalInequalitySolution F 0 0 K y} ≤
        c * ‖variationalInequalityNaturalMap K F x‖ := by
  rintro ⟨c, hc, hb⟩
  have hsol : {y | IsVariationalInequalitySolution F 0 0 K y} = {(0 : E)} :=
    ext fun _ => parabolicCancellation_vi_iff
  rw [hsol] at hb
  have ht : Tendsto boundary (𝓝[>] (0 : ℝ)) (𝓝 (0 : E)) := by
    have hcont : Continuous boundary := by unfold boundary; fun_prop
    have h₀ : boundary 0 = 0 := by
      apply WithLp.ofLp_injective 2
      ext <;> norm_num [boundary]
    simpa only [h₀] using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hcsmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), c * t ^ 2 < 1 := by
    have hccont : Continuous (fun t : ℝ => c * t ^ 2) := by fun_prop
    have hs : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), c * t ^ 2 < 1 :=
      hccont.continuousAt.eventually_lt continuousAt_const (by simp)
    exact hs.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, htb, hts, ht₀⟩ := ((ht.eventually hb).and (hcsmall.and self_mem_nhdsWithin)).exists
  have htpos : 0 < t := ht₀
  have htcoord : t ≤ ‖boundary t‖ := by
    simpa only [boundary, Real.norm_eq_abs, WithLp.toLp_fst, abs_of_pos htpos] using
      WithLp.norm_fst_le (p := 2) ℝ (boundary t)
  have hnorm : ‖boundary t‖ ≤ c * ‖variationalInequalityNaturalMap K F (boundary t)‖ := by
    simpa only [infDist_singleton, dist_zero_right] using htb
  have hrest := (htcoord.trans hnorm).trans
    (mul_le_mul_of_nonneg_left (parabolicCancellation_residual_on_boundary t) hc.le)
  rw [abs_of_pos htpos, pow_succ, ← mul_assoc] at hrest
  exact (mul_lt_mul_of_pos_right hts htpos).not_ge (by simpa only [one_mul] using hrest)

/-- The forward direction of Theorem 6.2.5 of [facchinei2003finite] fails
with the fixed-VI SBCQ as printed. Its linearized VI has no nonzero
solution for the sole extreme multiplier, while its natural residual
has no local Lipschitz error bound. -/
theorem counterexample_6_2_5_forward_printed_SBCQ :
    K = feasible h g ∧
    (∀ i, ConvexOn ℝ univ (g i) ∧ ContDiff ℝ 2 (g i)) ∧
    ContDiff ℝ 1 F ∧ HasFixedVISBCQAt F h g 0 ∧
    {x | IsVariationalInequalitySolution F 0 0 K x} = {(0 : E)} ∧
    ({p : (Fin 0 → ℝ) × (Fin 2 → ℝ) | IsVIKKTPoint F h g 0 p.1 p.2}).extremePoints ℝ = {m₀} ∧
    (∀ d : E, IsVariationalInequalitySolution
      (fderiv ℝ (fun x => vectorLagrangian F h g x m₀.1 m₀.2) 0)
      0 0 (criticalConeAt K 0 (-F 0)) d → d = 0) ∧
    ¬ ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 (0 : E),
      infDist x {y | IsVariationalInequalitySolution F 0 0 K y} ≤
        c * ‖variationalInequalityNaturalMap K F x‖ := by
  have hF : ContDiff ℝ 1 F := by
    change ContDiff ℝ 1 (fun x : E => coordinates.symm (-2 * horizontal x + horizontal x ^ 3, 1))
    exact coordinates.symm.toContinuousLinearMap.contDiff.comp (by fun_prop)
  exact ⟨parabolicEpigraph_eq_feasible, parabolicConstraint_convex_contDiff, hF, holds_sbcq,
    ext fun _ => parabolicCancellation_vi_iff, extreme_base, homogeneous_unique, no_natural_bound⟩

end FacchineiPang.Chapter06
