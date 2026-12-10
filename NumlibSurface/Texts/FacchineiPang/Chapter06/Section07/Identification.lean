/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Numlib.Analysis.Variational.Inequality.Complementarity.Function
import Numlib.Optimization.Optimality.IdentificationResidual
import Numlib.Analysis.Analytic.CompactSubanalyticComparison
import Numlib.Analysis.Analytic.PolyhedralDistanceComparison
import Numlib.Analysis.Analytic.SubanalyticResidualBound
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section07.AnalyticResidual
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section02.MultiplierErrorBound

/-!
# Identification of KKT active sets

Section 6.7 of [facchinei2003finite] uses a threshold that approaches
zero more slowly than the distance to the reference KKT fiber.
The multiplier threshold is strict in Theorem 6.7.2 so that
zero multipliers are excluded at the exact reference triple.
-/

open Bornology Complementarity Constrained ConvexAnalysis Filter InnerProductSpace
  Metric Optimization RealAnalyticGeometry Set
open scoped NNReal Topology

namespace FacchineiPang.Chapter06

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]

local notation "M" => EuclideanSpace ℝ (ι ⊕ κ)

omit [FiniteDimensional ℝ E] in
private theorem kktResidual_zero_iff {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ}
    {x : E} {p : M} :
    kktResidual_6_2 F h g x p = 0 ↔ p ∈ kktMultiplierSet_6_2 F h g x := by
  let μ := fun i ↦ p (.inl i)
  let lam := fun j ↦ p (.inr j)
  let H : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ h i x)
  let C : EuclideanSpace ℝ κ := WithLp.toLp 2 (fun j ↦ min (lam j) (-g j x))
  change ‖vectorLagrangian F h g x μ lam‖ + ‖H‖ + ‖C‖ = 0 ↔ IsVIKKTPoint F h g x μ lam
  rw [isVIKKTPoint_iff]
  constructor
  · intro hz
    have hL : vectorLagrangian F h g x μ lam = 0 := norm_eq_zero.mp (le_antisymm
      (by linarith only [hz, norm_nonneg H, norm_nonneg C]) (norm_nonneg _))
    have hH : H = 0 := norm_eq_zero.mp (le_antisymm
      (by linarith only [hz, norm_nonneg C, norm_nonneg (vectorLagrangian F h g x μ lam)])
      (norm_nonneg _))
    have hC : C = 0 := norm_eq_zero.mp (le_antisymm
      (by linarith only [hz, norm_nonneg H, norm_nonneg (vectorLagrangian F h g x μ lam)])
      (norm_nonneg _))
    have hhi (i : ι) : h i x = 0 := congrArg (fun z : EuclideanSpace ℝ ι ↦ z i) hH
    have hcj (j : κ) := (isComplementarityFunction_min (lam j) (-g j x)).mp
      (congrArg (fun z : EuclideanSpace ℝ κ ↦ z j) hC)
    exact ⟨mem_feasible.mpr ⟨hhi, fun j ↦ neg_nonneg.mp (hcj j).2.1⟩, hL,
      fun j ↦ (hcj j).1, fun j ↦ by simpa only [mul_neg, neg_eq_zero] using (hcj j).2.2⟩
  · rintro ⟨hx, hL, hlam, hcomp⟩
    have hH : H = 0 := PiLp.ext fun i ↦ (mem_feasible.mp hx).1 i
    have hC : C = 0 := PiLp.ext fun j ↦
      (isComplementarityFunction_min (lam j) (-g j x)).mpr
        ⟨hlam j, neg_nonneg.mpr ((mem_feasible.mp hx).2 j),
          by rw [mul_neg, hcomp j, neg_zero]⟩
    rw [hL, hH, hC, norm_zero, norm_zero, norm_zero, add_zero, add_zero]

omit [FiniteDimensional ℝ E] in
private theorem continuous_kktResidual {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ}
    (hF : Continuous F) (hh : ∀ i, ContDiff ℝ 2 (h i)) (hg : ∀ i, ContDiff ℝ 2 (g i)) :
    Continuous (fun z : E × M ↦ kktResidual_6_2 F h g z.1 z.2) := by
  have hhi (i : ι) : Continuous (gradient (h i)) :=
    (toDual ℝ E).symm.continuous.comp ((hh i).continuous_fderiv (by norm_num))
  have hgi (j : κ) : Continuous (gradient (g j)) :=
    (toDual ℝ E).symm.continuous.comp ((hg j).continuous_fderiv (by norm_num))
  have hp (i : ι ⊕ κ) : Continuous (fun z : E × M ↦ z.2 i) :=
    (PiLp.continuous_apply 2 _ i).comp continuous_snd
  have hL : Continuous (fun z : E × M ↦ vectorLagrangian F h g z.1
      (fun i ↦ z.2 (.inl i)) (fun j ↦ z.2 (.inr j))) := by
    unfold vectorLagrangian
    exact ((hF.comp continuous_fst).add (continuous_finsetSum _ fun i _ ↦
      (hp _).smul ((hhi i).comp continuous_fst))).add
      (continuous_finsetSum _ fun j _ ↦ (hp _).smul ((hgi j).comp continuous_fst))
  have hH : Continuous (fun z : E × M ↦
      (WithLp.toLp 2 (fun i ↦ h i z.1) : EuclideanSpace ℝ ι)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (hh i).continuous.comp continuous_fst)
  have hC : Continuous (fun z : E × M ↦
      (WithLp.toLp 2 (fun j ↦ min (z.2 (.inr j)) (-g j z.1)) : EuclideanSpace ℝ κ)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      (hp _).min ((hg j).continuous.comp continuous_fst).neg)
  exact (hL.norm.add hH.norm).add hC.norm

omit [FiniteDimensional ℝ E] in
private theorem kktFiber_closed {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ} {a : E}
    (hr : Continuous (fun z : E × M ↦ kktResidual_6_2 F h g z.1 z.2)) :
    IsClosed (kktMultiplierSet_6_2 F h g a) := by
  have he : kktMultiplierSet_6_2 F h g a = kktResidual_6_2 F h g a ⁻¹' {0} :=
    Set.ext fun _ ↦ kktResidual_zero_iff.symm
  rw [he]
  exact isClosed_singleton.preimage (hr.comp (continuous_const.prodMk continuous_id))

private theorem kktFiber_compact {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ} {a : E}
    (hq : IsMFCQPoint h g a) (hF : Continuous F)
    (hh : ∀ i, ContDiff ℝ 2 (h i)) (hg : ∀ j, ContDiff ℝ 2 (g j)) :
    IsCompact (kktMultiplierSet_6_2 F h g a) := by
  have hff := hF.continuousAt (x := a)
  have hh₁ (i : ι) : ContDiffAt ℝ 1 (h i) a := (hh i).contDiffAt.of_le (by norm_num)
  have hg₁ (j : κ) : ContDiffAt ℝ 1 (g j) a := (hg j).contDiffAt.of_le (by norm_num)
  obtain ⟨B, hB, hnear⟩ := hq.eventually_mfcq_and_kktMultiplierSet_bounded hh₁ hg₁
    hff.continuousWithinAt
  apply Metric.isCompact_of_isClosed_isBounded (kktFiber_closed (continuous_kktResidual hF hh hg))
  refine isBounded_iff_forall_norm_le.mpr ⟨(Fintype.card (ι ⊕ κ) + 1 : ℝ) * B, fun p hp ↦ ?_⟩
  let mu := fun i : ι ↦ p (.inl i)
  let lam := fun j : κ ↦ p (.inr j)
  have hpB : ‖(mu, lam)‖ ≤ B := hnear.self_of_nhds.2.2 (mu, lam) hp
  have hcoord (i : ι ⊕ κ) : |p i| ≤ B := by
    cases i with
    | inl i =>
      exact (norm_le_pi_norm (f := mu) i).trans ((norm_fst_le (mu, lam)).trans hpB)
    | inr j =>
      exact (norm_le_pi_norm (f := lam) j).trans ((norm_snd_le (mu, lam)).trans hpB)
  have h₁ : ‖p‖ ≤ ∑ i, |p i| := by
    apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun i ↦ |p i|) (fun _ _ ↦ abs_nonneg _)
  exact h₁.trans (by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hcoord i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
    linarith only [hh, hB.le])

/-- **Theorem 6.7.1** of [facchinei2003finite]. Active constraints
are identified uniformly near the MFCQ solution and its multiplier fiber. -/
theorem theorem_6_7_1 {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ} {a : E}
    (hKKT : (kktMultiplierSet_6_2 F h g a).Nonempty)
    (hq : IsMFCQPoint h g a) (hF : Continuous F)
    (hh : ∀ i, ContDiff ℝ 2 (h i)) (hg : ∀ j, ContDiff ℝ 2 (g j))
    {ρ : E × M → ℝ} (hρ : IsIdentificationFunction a (kktMultiplierSet_6_2 F h g a) ρ) :
    ∃ ε > (0 : ℝ), ∀ x p, ‖x - a‖ + infDist p (kktMultiplierSet_6_2 F h g a) ≤ ε →
      identifiedActiveSet g ρ (x, p) = {i | g i a = 0} := by
  have hLip (i : κ) : ∃ L : ℝ≥0, ∃ U ∈ 𝓝 a, LipschitzOnWith L (g i) U :=
    ((hg i).contDiffAt.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  obtain ⟨ε, hε, hb⟩ := hρ.exists_uniform_activeSet (Constrained.mem_feasible.mp hq.1).2
    hLip (kktFiber_compact hq hF hh hg) hKKT
  exact ⟨ε, hε, fun x p hxp ↦
    hb (x, p) (by simpa only [primalMultiplierDistance, dist_eq_norm] using hxp)⟩

omit [FiniteDimensional ℝ E] in
/-- **Theorem 6.7.2** of [facchinei2003finite] with strict multiplier
threshold. Equality at a weakly active constraint must be excluded. -/
theorem theorem_6_7_2_strict {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ}
    {a : E} {p₀ : M} (hs : kktMultiplierSet_6_2 F h g a = {p₀})
    (hg : ∀ j, ContDiffAt ℝ 1 (g j) a) {ρ : E × M → ℝ}
    (hρ : IsIdentificationFunction a (kktMultiplierSet_6_2 F h g a) ρ) :
    ∃ ε > (0 : ℝ), ∀ x p, ‖x - a‖ + ‖p - p₀‖ ≤ ε →
      {i ∈ identifiedActiveSet g ρ (x, p) | ρ (x, p) < p (.inr i)} =
        {i | p₀ (.inr i) ≠ 0} := by
  have hp : p₀ ∈ kktMultiplierSet_6_2 F h g a := hs.symm ▸ mem_singleton p₀
  obtain ⟨ha, _, hn, hc⟩ := isVIKKTPoint_iff.mp hp
  rw [hs] at hρ
  have hlam (i : κ) : LipschitzWith 1 (fun p : M ↦ p (.inr i)) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      exact PiLp.norm_apply_le (u - v) (.inr i)
  obtain ⟨ε, hε, hb⟩ := hρ.exists_uniform_multiplier_support
    (Constrained.mem_feasible.mp ha).2 (fun i ↦ (hg i).exists_lipschitzOnWith) hlam
    hn (fun i hi ↦ (mul_eq_zero.mp (hc i)).resolve_left hi.ne')
  exact ⟨ε, hε, fun x p hxp ↦
    hb (x, p) (by simpa only [primalMultiplierDistance, infDist_singleton, dist_eq_norm] using hxp)⟩

/-- **Proposition 6.7.3(a)** of [facchinei2003finite]. The hypotheses
of the local KKT bound give an isolated primal solution and a
square-root identification function. -/
theorem proposition_6_7_3_a {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ} {a : E}
    (hKKT : (kktMultiplierSet_6_2 F h g a).Nonempty)
    (hq : IsMFCQPoint h g a) (hF : ContDiff ℝ 1 F)
    (hh : ∀ i, ContDiff ℝ 2 (h i)) (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hR : ∀ μ lam, IsVIKKTPoint F h g a μ lam →
      ∀ d, IsVariationalInequalitySolution (fderiv ℝ (fun y ↦ vectorLagrangian F h g y μ lam) a)
        0 0 (criticalConeAt (Constrained.feasible h g) a (-F a)) d → d = 0) :
    (∀ᶠ x in 𝓝 a, (∃ μ lam, IsVIKKTPoint F h g x μ lam) → x = a) ∧
    IsIdentificationFunction a (kktMultiplierSet_6_2 F h g a)
      (fun z ↦ √(kktResidual_6_2 F h g z.1 z.2)) := by
  have hFd := hF.differentiable one_ne_zero a
  have hhA (i : ι) := (hh i).contDiffAt (x := a)
  have hgA (j : κ) := (hg j).contDiffAt (x := a)
  have hcon := continuous_kktResidual hF.continuous hh hg
  obtain ⟨p, hp⟩ := hKKT
  have ha : ∃ μ lam, IsVIKKTPoint F h g a μ lam :=
    ⟨fun i ↦ p (.inl i), fun j ↦ p (.inr j), hp⟩
  obtain ⟨c, hc, ε, hε, hb⟩ := proposition_6_2_7 ha hq hFd hhA hgA hR
  refine ⟨proposition_6_2_7_isolated_kkt hq hFd hhA hgA hR,
    identification_sqrt_of_linear_bound (kktFiber_closed hcon) ⟨p, hp⟩ hcon ?_ ?_ hc hε ?_⟩
  · intro z
    unfold kktResidual_6_2
    positivity
  · intro p hp
    exact kktResidual_zero_iff.mpr hp
  · rintro ⟨x, p⟩ hp
    simpa only [primalMultiplierDistance, dist_eq_norm] using
      hb x p (by simpa only [primalMultiplierDistance, dist_eq_norm] using hp)

omit [FiniteDimensional ℝ E] in
/-- The logarithmic identification in Proposition 6.7.3(b) follows
from the local Hölder residual estimate used by its proof. -/
theorem proposition_6_7_3_b_of_holder_bound {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ}
    {a : E} (hKKT : (kktMultiplierSet_6_2 F h g a).Nonempty)
    (hF : Continuous F) (hh : ∀ i, ContDiff ℝ 2 (h i)) (hg : ∀ j, ContDiff ℝ 2 (g j))
    {c ε γ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hγ : 0 < γ)
    (hb : ∀ z, primalMultiplierDistance a (kktMultiplierSet_6_2 F h g a) z ≤ ε →
      primalMultiplierDistance a (kktMultiplierSet_6_2 F h g a) z ≤
        c * kktResidual_6_2 F h g z.1 z.2 ^ γ) :
    IsIdentificationFunction a (kktMultiplierSet_6_2 F h g a)
      (fun z ↦ logIdentificationScale (kktResidual_6_2 F h g z.1 z.2)) := by
  have hcon := continuous_kktResidual hF hh hg
  refine identification_log_of_holder_bound (kktFiber_closed hcon) hKKT hcon
    (fun z ↦ ?_) (fun p hp ↦ kktResidual_zero_iff.mpr hp) hc hε hγ hb
  unfold kktResidual_6_2
  positivity

private theorem mul_pow_distance_le_sq_residual {u v D r ρ : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) (hρ : 0 < ρ) {N : ℕ}
    (hD : D = u + v) (hpow : ρ * (u ^ 2 + v ^ 2) ^ N ≤ r ^ 2) :
    D ^ N ≤ √((2 : ℝ) ^ N / ρ) * r := by
  have hn : 0 ≤ (2 : ℝ) ^ N / ρ := by positivity
  have hd₀ : 0 ≤ D := by rw [hD]; positivity
  have hd : D ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
    rw [hD]
    nlinarith [sq_nonneg (u - v)]
  have hh : (D ^ N) ^ 2 ≤ (√((2 : ℝ) ^ N / ρ) * r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn, ← pow_mul, Nat.mul_comm N 2, pow_mul]
    calc
      _ ≤ (2 * (u ^ 2 + v ^ 2)) ^ N := pow_le_pow_left₀ (sq_nonneg _) hd _
      _ = ((2 : ℝ) ^ N) * (u ^ 2 + v ^ 2) ^ N := mul_pow _ _ _
      _ ≤ ((2 : ℝ) ^ N) * (r ^ 2 / ρ) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hρ).mpr (by simpa only [mul_comm] using hpow))
          (by positivity)
      _ = _ := by ring
  exact (sq_le_sq₀ (pow_nonneg hd₀ _) (mul_nonneg (Real.sqrt_nonneg _) hr)).mp hh

/-- A compact power comparison for subanalytic functions gives a uniform
local Hölder residual bound near an isolated analytic KKT solution and
its multiplier fiber. -/
private theorem kkt_holder_bound_of_compact_comparison {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ}
    {a : E} (hKKT : (kktMultiplierSet_6_2 F h g a).Nonempty) (hq : IsMFCQPoint h g a)
    (hF : Continuous F) (hh : ∀ i, ContDiff ℝ 2 (h i)) (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hFa : AnalyticAt ℝ F a) (hha : ∀ i, AnalyticAt ℝ (h i) a)
    (hga : ∀ j, AnalyticAt ℝ (g j) a)
    (hIso : ∀ᶠ x in 𝓝 a, (∃ μ lam, IsVIKKTPoint F h g x μ lam) → x = a)
    (hcomparison : ∀ {T : Set (E × M)} {u v : E × M → ℝ},
      IsCompact T → ContinuousOn u T → ContinuousOn v T →
      IsSubanalytic (T.graphOn u) → IsSubanalytic (T.graphOn v) →
      (∀ z ∈ T, u z = 0 → v z = 0) →
      ∃ ρ > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ z ∈ T, ρ * |v z| ^ N ≤ |u z|) :
    ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ z : E × M,
      primalMultiplierDistance a (kktMultiplierSet_6_2 F h g a) z ≤ ε →
      primalMultiplierDistance a (kktMultiplierSet_6_2 F h g a) z ≤
        c * kktResidual_6_2 F h g z.1 z.2 ^ γ := by
  let A := kktMultiplierSet_6_2 F h g a
  have hA : Polyhedral A := polyhedral_kktMultiplierSet_6_2 hq.1
  have hAc : IsCompact A := kktFiber_compact hq hF hh hg
  obtain ⟨B, hB⟩ := hAc.isBounded.exists_norm_le
  obtain ⟨m, hm⟩ := show A.Nonempty from hKKT
  have hB₀ := (norm_nonneg m).trans (hB m hm)
  have hAna : ∀ᶠ x in 𝓝 a, (∀ i, AnalyticAt ℝ (h i) x) ∧ ∀ j, AnalyticAt ℝ (g j) x :=
    (eventually_all.mpr fun i => (hha i).eventually_analyticAt).and
      (eventually_all.mpr fun j => (hga j).eventually_analyticAt)
  obtain ⟨r, hr, hLocal⟩ := Metric.eventually_nhds_iff.mp
    (hFa.eventually_analyticAt.and (hAna.and hIso))
  let T : Set (E × M) := closedBall a (r / 2) ×ˢ closedBall 0 (B + 1)
  have hTc : IsCompact T := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hTs : IsSemianalytic T := (isSemianalytic_closedBall a _).prod
    (isSemianalytic_closedBall 0 _)
  have hTa (z : E × M) (hz : z ∈ T) :=
    hLocal (y := z.1) ((mem_closedBall.mp hz.1).trans_lt (half_lt_self hr))
  have hf : AnalyticOnNhd ℝ F (Prod.fst '' T) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hTa z hz).1
  have hhaT (i : ι) : AnalyticOnNhd ℝ (h i) (Prod.fst '' T) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hTa z hz).2.1.1 i
  have hgaT (j : κ) : AnalyticOnNhd ℝ (g j) (Prod.fst '' T) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hTa z hz).2.1.2 j
  let R := kktResidualSq_6_7 F h g
  let D (z : E × M) := ‖z.1 - a‖ ^ 2 + infDist z.2 A ^ 2
  have hR : IsSubanalytic (T.graphOn R) :=
    (isSemianalytic_kktResidualSq_graphOn hTc.isClosed hTs hf hhaT hgaT
      (fun j => (hg j).continuous)).isSubanalytic
  have hD : IsSubanalytic (T.graphOn D) :=
    isSubanalytic_graphOn_primalDistanceSq_add_infDistSq hTc hTs hA hKKT a
  have hDcon : Continuous D :=
    ((continuous_fst.sub continuous_const).norm.pow 2).add
      (((continuous_infDist_pt A).comp continuous_snd).pow 2)
  have hzero (z : E × M) (hz : z ∈ T) (hz₀ : R z = 0) : D z = 0 := by
    have hres := (kktResidualSq_eq_zero_iff_6_7 F h g z).mp hz₀
    have hzKKT := kktResidual_zero_iff.mp hres
    have hea : z.1 = a := (hTa z hz).2.2 ⟨_, _, hzKKT⟩
    have hzm : z.2 ∈ A := by
      change z.2 ∈ kktMultiplierSet_6_2 F h g a
      rw [← hea]
      exact hzKKT
    simp [D, hea, infDist_zero_of_mem hzm]
  have hRcon := (continuous_kktResidualSq_6_7 hF hh hg).continuousOn (s := T)
  obtain ⟨ρ, hρ, N, hN, hcompare⟩ :=
    hcomparison hTc hRcon hDcon.continuousOn hR hD hzero
  let C := √((2 : ℝ) ^ N / ρ)
  have hC : 0 < C := Real.sqrt_pos_of_pos (div_pos (by positivity) hρ)
  let ε := min (r / 2) (1 / 2)
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨C ^ ((N : ℝ)⁻¹), Real.rpow_pos_of_pos hC _, ε, by dsimp [ε]; positivity,
    (N : ℝ)⁻¹, inv_pos.mpr hNr, fun z hz => ?_⟩
  change dist z.1 a + infDist z.2 A ≤ ε at hz
  have hzT : z ∈ T := by
    have hz₁ : dist z.1 a ≤ r / 2 :=
      ((le_add_of_nonneg_right infDist_nonneg).trans hz).trans (min_le_left _ _)
    have hz₂ : infDist z.2 A < 1 :=
      (((le_add_of_nonneg_left dist_nonneg).trans hz).trans (min_le_right _ _)).trans_lt
        (by norm_num)
    obtain ⟨m, hm, hmd⟩ := (infDist_lt_iff hKKT).mp hz₂
    have hn : ‖z.2‖ ≤ B + 1 := by
      rw [dist_eq_norm] at hmd
      have hh := norm_add_le (z.2 - m) m
      rw [sub_add_cancel] at hh
      linarith [hB m hm]
    exact ⟨mem_closedBall.mpr hz₁, mem_closedBall_zero_iff.mpr hn⟩
  have hr₀ : 0 ≤ kktResidual_6_2 F h g z.1 z.2 := by unfold kktResidual_6_2; positivity
  have hR₀ : 0 ≤ R z := by dsimp only [R, kktResidualSq_6_7]; positivity
  have hD₀ : 0 ≤ D z := by dsimp only [D]; positivity
  have hb := hcompare z hzT
  rw [abs_of_nonneg hR₀, abs_of_nonneg hD₀] at hb
  have hp := mul_pow_distance_le_sq_residual (norm_nonneg (z.1 - a)) infDist_nonneg hr₀ hρ
    (show primalMultiplierDistance a A z = ‖z.1 - a‖ + infDist z.2 A by
      rw [primalMultiplierDistance, dist_eq_norm])
    (hb.trans (kktResidualSq_le_sq_6_7 F h g z))
  rw [← Real.rpow_natCast] at hp
  have hd₀ : 0 ≤ primalMultiplierDistance a A z :=
    add_nonneg dist_nonneg infDist_nonneg
  have hres := (Real.le_rpow_inv_iff_of_pos hd₀ (mul_nonneg hC.le hr₀) hNr).mpr hp
  rw [Real.mul_rpow hC.le hr₀] at hres
  exact hres

/-- An isolated analytic KKT solution has a uniform local Hölder residual
bound near its multiplier fiber. Compactness of the fiber follows from
MFCQ. The remaining analytic geometry inputs are the bounded planar
complementation and analytic curve selection used in Section 6.6. -/
theorem kkt_holder_bound_of_analyticCurveSelection {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ}
    {a : E} (hKKT : (kktMultiplierSet_6_2 F h g a).Nonempty) (hq : IsMFCQPoint h g a)
    (hF : Continuous F) (hh : ∀ i, ContDiff ℝ 2 (h i)) (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hFa : AnalyticAt ℝ F a) (hha : ∀ i, AnalyticAt ℝ (h i) a)
    (hga : ∀ j, AnalyticAt ℝ (g j) a)
    (hIso : ∀ᶠ x in 𝓝 a, (∃ μ lam, IsVIKKTPoint F h g x μ lam) → x = a)
    (hcomp : HasBoundedSubanalyticComplement (ℝ × ℝ))
    (hselect : HasPlanarSubanalyticCurveSelection) :
    ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ z : E × M,
      primalMultiplierDistance a (kktMultiplierSet_6_2 F h g a) z ≤ ε →
      primalMultiplierDistance a (kktMultiplierSet_6_2 F h g a) z ≤
        c * kktResidual_6_2 F h g z.1 z.2 ^ γ :=
  kkt_holder_bound_of_compact_comparison hKKT hq hF hh hg hFa hha hga hIso
    (fun hT hu hv hus hvs hzero ↦
      exists_compact_power_comparison_of_subanalytic_graphOn hT hu hv hus hvs hzero hcomp hselect)

/-- **Proposition 6.7.3(b)** of [facchinei2003finite] from the bounded
planar complementation and analytic curve selection used in Section 6.6.
The global differentiability assumptions and MFCQ come from the setting
of Section 6.7. -/
theorem proposition_6_7_3_b_of_planar_subanalytic_geometry
    {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ} {a : E}
    (hKKT : (kktMultiplierSet_6_2 F h g a).Nonempty) (hq : IsMFCQPoint h g a)
    (hF : ContDiff ℝ 1 F) (hh : ∀ i, ContDiff ℝ 2 (h i)) (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hFa : AnalyticAt ℝ F a) (hha : ∀ i, AnalyticAt ℝ (h i) a)
    (hga : ∀ j, AnalyticAt ℝ (g j) a)
    (hIso : ∀ᶠ x in 𝓝 a, (∃ μ lam, IsVIKKTPoint F h g x μ lam) → x = a)
    (hcomp : HasBoundedSubanalyticComplement (ℝ × ℝ))
    (hselect : HasPlanarSubanalyticCurveSelection) :
    IsIdentificationFunction a (kktMultiplierSet_6_2 F h g a)
      (fun z ↦ logIdentificationScale (kktResidual_6_2 F h g z.1 z.2)) := by
  obtain ⟨c, hc, ε, hε, γ, hγ, hbound⟩ :=
    kkt_holder_bound_of_analyticCurveSelection hKKT hq hF.continuous hh hg hFa hha hga hIso
      hcomp hselect
  exact proposition_6_7_3_b_of_holder_bound hKKT hF.continuous hh hg hc hε hγ hbound

/-- **Proposition 6.7.3(b)** of [facchinei2003finite]. The cutoff
logarithmic threshold identifies the multiplier fiber of an isolated
analytic KKT point in the setting of Section 6.7. -/
theorem proposition_6_7_3_b
    {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ} {a : E}
    (hKKT : (kktMultiplierSet_6_2 F h g a).Nonempty) (hq : IsMFCQPoint h g a)
    (hF : ContDiff ℝ 1 F) (hh : ∀ i, ContDiff ℝ 2 (h i)) (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hFa : AnalyticAt ℝ F a) (hha : ∀ i, AnalyticAt ℝ (h i) a)
    (hga : ∀ j, AnalyticAt ℝ (g j) a)
    (hIso : ∀ᶠ x in 𝓝 a, (∃ μ lam, IsVIKKTPoint F h g x μ lam) → x = a) :
    IsIdentificationFunction a (kktMultiplierSet_6_2 F h g a)
      (fun z ↦ logIdentificationScale (kktResidual_6_2 F h g z.1 z.2)) := by
  obtain ⟨c, hc, ε, hε, γ, hγ, hbound⟩ :=
    kkt_holder_bound_of_compact_comparison hKKT hq hF.continuous hh hg hFa hha hga hIso
      (fun hT hu hv hus hvs hzero ↦
        exists_compact_power_comparison_subanalytic_graphOn hT hu hv hus hvs hzero)
  exact proposition_6_7_3_b_of_holder_bound hKKT hF.continuous hh hg hc hε hγ hbound

end FacchineiPang.Chapter06
