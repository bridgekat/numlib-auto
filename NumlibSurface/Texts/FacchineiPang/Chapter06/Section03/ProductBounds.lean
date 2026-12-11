/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Numlib.Analysis.Variational.Inequality.Product.NaturalMap
import Numlib.Analysis.Variational.Inequality.Existence
import Numlib.Analysis.Variational.Inequality.Sensitivity.BoundedFeasible
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section02.Polyhedral

/-!
# Global natural and normal residual bounds on products
-/

open Set Metric Bornology ProductVI ConvexAnalysis FacchineiPang.Chapter01 FacchineiPang.Chapter02
open scoped InnerProductSpace

namespace FacchineiPang.Chapter06

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

local notation "V" => PiLp 2 E

private theorem uniformlyP_natural_bound_at {K : ∀ i, Set (E i)} {F : V → V}
    (hcl : ∀ i, IsClosed (K i)) (hcv : ∀ i, Convex ℝ (K i))
    {a x : V} (ha : IsVariationalInequalitySolution F 0 0 (feasible K) a)
    {μ L : ℝ} (hμ : 0 < μ)
    (hP : ∃ i, μ * ‖x - a‖ ^ 2 ≤ blockPairing F x a i)
    (hL : ‖F x - F a‖ ≤ L * ‖x - a‖) (hL₀ : 0 ≤ L) :
    ‖x - a‖ ≤ ((1 + L) / μ) * ‖variationalInequalityNaturalMap (feasible K) F x‖ := by
  let r := variationalInequalityNaturalMap (feasible K) F x
  obtain ⟨i, hi⟩ := hP
  have hbound : μ * ‖x - a‖ ^ 2 ≤ (1 + L) * ‖x - a‖ * ‖r‖ :=
    hi.trans (blockPairing_le_naturalMap_of_norm_sub_le hcl hcv ha hL hL₀ i)
  change ‖x - a‖ ≤ ((1 + L) / μ) * ‖r‖
  by_cases heq : x = a
  · simp only [heq, sub_self, norm_zero]
    positivity
  have hpos : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hdiv : μ * ‖x - a‖ ≤ (1 + L) * ‖r‖ := by
    apply le_of_mul_le_mul_right _ hpos
    nlinarith only [hbound]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hμ).mpr (by linarith only [hdiv])

/-- Proposition 6.3.1(a) of [facchinei2003finite]. A centered field
increment bound gives a global natural residual error bound. -/
theorem proposition_6_3_1_a {K : ∀ i, Set (E i)} {F : V → V}
    (hcl : ∀ i, IsClosed (K i)) (hcv : ∀ i, Convex ℝ (K i)) (hP : IsUniformlyPOn F univ)
    {a : V} (ha : IsVariationalInequalitySolution F 0 0 (feasible K) a)
    {L : ℝ} (hL : 0 < L) (hlip : ∀ x, ‖F x - F a‖ ≤ L * ‖x - a‖) :
    ∃ c > 0, ∀ x, ‖x - a‖ ≤ c * ‖variationalInequalityNaturalMap (feasible K) F x‖ := by
  obtain ⟨μ, hμ, h⟩ := hP
  exact ⟨(1 + L) / μ, by positivity, fun x =>
    uniformlyP_natural_bound_at hcl hcv ha hμ (h (mem_univ x) (mem_univ a)) (hlip x) hL.le⟩

/-- Proposition 6.3.1(b) of [facchinei2003finite]. A compact feasible
product and local Lipschitz continuity also give a global bound. -/
theorem proposition_6_3_1_b {K : ∀ i, Set (E i)} {F : V → V}
    (hcl : ∀ i, IsClosed (K i)) (hcv : ∀ i, Convex ℝ (K i))
    (hP : IsUniformlyPOn F univ) (hB : IsCompact (feasible K))
    (hF : LocallyLipschitzOn univ F)
    {a : V} (ha : IsVariationalInequalitySolution F 0 0 (feasible K) a) :
    ∃ c > 0, ∀ x, ‖x - a‖ ≤ c * ‖variationalInequalityNaturalMap (feasible K) F x‖ := by
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  obtain ⟨R, hR, hR'⟩ := hB.isBounded.exists_pos_norm_le
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : V) (3 * R)) (hF.mono (subset_univ _))
  have hab : a ∈ closedBall (0 : V) (3 * R) := by
    rw [mem_closedBall, dist_zero_right]; linarith only [hR' _ haK, hR]
  obtain ⟨μ, hμ, hP⟩ := hP
  let C : ℝ := max 2 ((1 + L) / μ)
  refine ⟨C, (by norm_num : 0 < (2 : ℝ)).trans_le (le_max_left _ _), fun x => ?_⟩
  let p := bestApprox (feasible K) (x - F x)
  let r := x - p
  change _ ≤ C * ‖r‖
  by_cases hx : x ∈ closedBall (0 : V) (3 * R)
  · have hinc := hL.dist_le_mul x hx a hab
    simp only [dist_eq_norm] at hinc
    exact (uniformlyP_natural_bound_at hcl hcv ha hμ (hP (mem_univ x) (mem_univ a))
      hinc (NNReal.coe_nonneg L)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · have hpk : p ∈ feasible K :=
      bestApprox_mem ⟨a, haK⟩ (isClosed_feasible hcl) (convex_feasible hcv) _
    have hx' : 3 * R < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hx
    have hx₁ := norm_add_le r p
    rw [show r + p = x by dsimp only [r]; abel] at hx₁
    have hr : 2 * R ≤ ‖r‖ := by linarith only [hx₁, hx', hR' _ hpk]
    rw [show x - a = r + (p - a) by dsimp only [r]; abel]
    refine (norm_add_le _ _).trans ?_
    have hpa := (norm_sub_le p a).trans (by linarith only [hR' _ hpk, hR' _ haK] :
      ‖p‖ + ‖a‖ ≤ 2 * R)
    exact (by linarith only [hr, hpa] : ‖r‖ + ‖p - a‖ ≤ 2 * ‖r‖).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- **Proposition 6.3.1** of [facchinei2003finite] on a nonempty product.
Continuity and the uniform P property give the unique solution. Either a
centered field increment bound or compactness and local Lipschitz continuity
then give a global natural residual bound. -/
theorem proposition_6_3_1 {K : ∀ i, Set (E i)} {F : V → V}
    (hne : (feasible K).Nonempty) (hcl : ∀ i, IsClosed (K i)) (hcv : ∀ i, Convex ℝ (K i))
    (hF : Continuous F) (hP : IsUniformlyPOn F univ) :
    ∃ a, IsVariationalInequalitySolution F 0 0 (feasible K) a ∧
      (∀ b, IsVariationalInequalitySolution F 0 0 (feasible K) b → b = a) ∧
      (((∃ L > (0 : ℝ), ∀ x, ‖F x - F a‖ ≤ L * ‖x - a‖) ∨
        IsCompact (feasible K) ∧ LocallyLipschitzOn univ F) →
        ∃ c > (0 : ℝ), ∀ x, ‖x - a‖ ≤ c * ‖variationalInequalityNaturalMap (feasible K) F x‖) := by
  have hPK : IsUniformlyPOn F (feasible K) := by
    obtain ⟨μ, hμ, h⟩ := hP
    exact ⟨μ, hμ, fun x _ y _ => h (mem_univ x) (mem_univ y)⟩
  obtain ⟨a, ha, hu⟩ := hPK.existsUnique_solution hne hcl hcv hF.continuousOn
  refine ⟨a, ha, hu, ?_⟩
  rintro (⟨L, hL, hLA⟩ | ⟨hB, hLoc⟩)
  · exact proposition_6_3_1_a hcl hcv hP ha hL hLA
  · exact proposition_6_3_1_b hcl hcv hP hB hLoc ha

/-- Proposition 6.3.3 of [facchinei2003finite]. On a nonempty compact
convex feasible set, a local natural residual bound is global. -/
theorem proposition_6_3_3 {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hne : K.Nonempty) (hK : IsCompact K) (hcv : Convex ℝ K) (hF : Continuous F)
    (h : HasLocalNaturalErrorBound K F) : HasGlobalNaturalErrorBound K F := by
  obtain ⟨a, ha⟩ :=
    (compact_nonempty_setOf_isVariationalInequalitySolution hne hK hcv hF.continuousOn).1
  exact h.hasGlobalNaturalErrorBound_of_isBounded hK.isClosed hcv hK.isBounded ha

/-- The compact affine consequence of Proposition 6.3.3. -/
theorem proposition_6_3_3_affine {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Polyhedral K) (hB : IsCompact K) (hne : K.Nonempty)
    (q : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) :
    HasGlobalNaturalErrorBound K (equation_1_1_6 q M) :=
  proposition_6_3_3 hne hB hK.convex
    (continuous_const.add M.toEuclideanLin.toContinuousLinearMap.continuous)
    (corollary_6_2_2_polyhedral hK hne q M)

/-- The normal-cone residual in §6.3.1 of [facchinei2003finite],
used at feasible test points. -/
noncomputable def normalConeResidual (K : Set V) (F : V → V) (x : V) : ℝ :=
  infDist (-F x) (normalCone (innerₗ V) K x)

omit [∀ i, FiniteDimensional ℝ (E i)] in
/-- Proposition 6.3.7 of [facchinei2003finite]. A uniformly P field
satisfies the global normal-cone residual bound at feasible points. -/
theorem proposition_6_3_7 {K : ∀ i, Set (E i)} {F : V → V}
    (hP : IsUniformlyPOn F (feasible K))
    {a : V} (ha : IsVariationalInequalitySolution F 0 0 (feasible K) a) :
    ∃ c > 0, ∀ x ∈ feasible K, ‖x - a‖ ≤ c * normalConeResidual (feasible K) F x := by
  obtain ⟨μ, hμ, hP⟩ := hP
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  refine ⟨1 / μ, by positivity, fun x hx => ?_⟩
  let N := normalCone (innerₗ V) (feasible K) x
  have hN : N.Nonempty := ⟨0, mem_normalCone.mpr (by simp)⟩
  have hv (v : V) (hm : v ∈ N) : μ * ‖x - a‖ ≤ dist (-F x) v := by
    obtain ⟨i, hi⟩ := hP hx haK
    have hvx : IsVariationalInequalitySolution (fun _ => -v) 0 0 (feasible K) x := by
      apply isVariationalInequalitySolution_zero_zero_iff_neg_mem_normalCone.mpr
      simpa only [neg_neg] using ⟨hx, hm⟩
    have h₁ := (isVariationalInequalitySolution_zero_zero_pi_iff.mp ha i).2 (x i) (hx i)
    have h₂ := (isVariationalInequalitySolution_zero_zero_pi_iff.mp hvx i).2 (a i) (haK i)
    change 0 ≤ ⟪F a i, x i - a i⟫_ℝ at h₁
    change 0 ≤ ⟪-v i, a i - x i⟫_ℝ at h₂
    rw [inner_neg_left, ← neg_sub, inner_neg_right, neg_neg] at h₂
    have he : ⟪(F x + v) i, (x - a) i⟫_ℝ ≥ μ * ‖x - a‖ ^ 2 := by
      change μ * ‖x - a‖ ^ 2 ≤ ⟪F x i - F a i, x i - a i⟫_ℝ at hi
      change μ * ‖x - a‖ ^ 2 ≤ ⟪F x i + v i, x i - a i⟫_ℝ
      rw [inner_sub_left] at hi
      rw [inner_add_left]
      linarith only [hi, h₁, h₂]
    have hu := (real_inner_le_norm ((F x + v) i) ((x - a) i)).trans
      (mul_le_mul (PiLp.norm_apply_le (F x + v) i) (PiLp.norm_apply_le (x - a) i)
        (norm_nonneg _) (norm_nonneg _))
    rw [dist_eq_norm, show -F x - v = -(F x + v) by abel, norm_neg]
    by_cases heq : x = a
    · simp [heq]
    · have hn := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      apply le_of_mul_le_mul_right _ hn
      nlinarith only [he.trans hu]
  have hdist : μ * ‖x - a‖ ≤ normalConeResidual (feasible K) F x := by
    apply (isGLB_infDist hN).2
    rintro _ ⟨v, hm, rfl⟩
    exact hv v hm
  rw [one_div_mul_eq_div]
  exact (le_div_iff₀ hμ).mpr (by linarith only [hdist])

/-- **Proposition 6.3.7** of [facchinei2003finite] with existence and
uniqueness of the solution on a nonempty product. -/
theorem proposition_6_3_7_existsUnique {K : ∀ i, Set (E i)} {F : V → V}
    (hne : (feasible K).Nonempty) (hcl : ∀ i, IsClosed (K i)) (hcv : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (feasible K)) (hP : IsUniformlyPOn F (feasible K)) :
    ∃ a, IsVariationalInequalitySolution F 0 0 (feasible K) a ∧
      (∀ b, IsVariationalInequalitySolution F 0 0 (feasible K) b → b = a) ∧
      ∃ c > (0 : ℝ), ∀ x ∈ feasible K, ‖x - a‖ ≤ c * normalConeResidual (feasible K) F x := by
  obtain ⟨a, ha, huniq⟩ := hP.existsUnique_solution hne hcl hcv hF
  exact ⟨a, ha, huniq, proposition_6_3_7 hP ha⟩

end FacchineiPang.Chapter06
