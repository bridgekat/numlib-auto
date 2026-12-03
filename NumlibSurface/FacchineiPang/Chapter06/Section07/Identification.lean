/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Numlib.Analysis.Variational.Inequality.Complementarity.Function
import Numlib.Optimization.Optimality.IdentificationResidual
import NumlibSurface.FacchineiPang.Chapter06.Section02.MultiplierErrorBound

/-!
# Identification of KKT active sets

Section 6.7 of [facchinei2003finite] uses a threshold that approaches
zero more slowly than the distance to the reference KKT fiber.
The multiplier threshold is strict in Theorem 6.7.2 so that
zero multipliers are excluded at the exact reference triple.
-/

open Bornology Complementarity Constrained ConvexAnalysis Filter InnerProductSpace
  Metric Optimization Set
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

end FacchineiPang.Chapter06
