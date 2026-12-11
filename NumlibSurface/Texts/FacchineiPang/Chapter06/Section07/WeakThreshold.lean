/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section07.Identification

/-!
# The weak multiplier threshold at a zero multiplier

The scalar VI on a half-line has an isolated solution whose active
constraint has multiplier zero. The nonstrict threshold from the printed
Theorem 6.7.2 therefore includes this constraint at the reference triple.
-/

open Constrained Filter InnerProductSpace Metric Optimization Set
open scoped Topology

namespace FacchineiPang.Chapter06

local notation "M" => EuclideanSpace ℝ (Empty ⊕ Unit)

private abbrev noEqualities : Empty → ℝ → ℝ := fun i ↦ i.elim
private abbrev halflineInequality : Unit → ℝ → ℝ := fun _ x ↦ x

private theorem halfline_kkt_iff (x : ℝ) (μ : Empty → ℝ) (lam : Unit → ℝ) :
    IsVIKKTPoint id noEqualities halflineInequality x μ lam ↔ x = 0 ∧ lam () = 0 := by
  have hgrad : gradient id x = 1 := by
    have h := inner_gradient_left (f := (id : ℝ → ℝ)) (x := x) (y := (1 : ℝ))
    simpa only [Real.inner_apply, mul_one, fderiv_id, ContinuousLinearMap.id_apply] using h
  have hL : vectorLagrangian id noEqualities halflineInequality x μ lam = x + lam () := by
    have hg : gradient (halflineInequality ()) x = 1 := hgrad
    simp [vectorLagrangian, smul_eq_mul, hg]
  rw [isVIKKTPoint_iff, hL]
  constructor
  · rintro ⟨_, h₁, h₂, h₃⟩
    rcases mul_eq_zero.mp (h₃ ()) with h₀ | h₀
    · exact ⟨by linarith only [h₀, h₁], h₀⟩
    · exact ⟨h₀, by linarith only [h₀, h₁]⟩
  · rintro ⟨rfl, h₀⟩
    refine ⟨mem_feasible.mpr ⟨fun i ↦ i.elim, fun _ ↦ le_rfl⟩,
      by simp [h₀], fun j ↦ ?_, fun j ↦ ?_⟩
    · cases j
      exact h₀.symm ▸ le_rfl
    · cases j
      simp [halflineInequality]

/-- A scalar KKT example refuting the weak multiplier threshold of the
printed Theorem 6.7.2, even for a square-root identification function. -/
theorem counterexample_6_7_2_weak_threshold :
    let A : Set M := kktMultiplierSet_6_2 id noEqualities halflineInequality 0
    A = {0} ∧
    (∀ᶠ x : ℝ in 𝓝 0,
      (∃ μ lam, IsVIKKTPoint id noEqualities halflineInequality x μ lam) → x = 0) ∧
    ∃ ρ : ℝ × M → ℝ, IsIdentificationFunction 0 A ρ ∧
      ¬ ∃ ε > (0 : ℝ), ∀ z : ℝ × M, primalMultiplierDistance 0 A z ≤ ε →
        {i ∈ identifiedActiveSet halflineInequality ρ z | ρ z ≤ z.2 (.inr i)} =
          {i : Unit | (0 : M) (.inr i) ≠ 0} := by
  dsimp only
  let A : Set M := kktMultiplierSet_6_2 id noEqualities halflineInequality 0
  have hA : A = {0} := by
    ext p
    change IsVIKKTPoint id noEqualities halflineInequality 0 (fun i ↦ p (.inl i))
      (fun i ↦ p (.inr i)) ↔ p = 0
    rw [halfline_kkt_iff]
    constructor
    · rintro ⟨_, hp⟩
      apply PiLp.ext
      rintro (i | ⟨⟩)
      · exact i.elim
      · exact hp
    · rintro rfl
      exact ⟨rfl, rfl⟩
  let r := primalMultiplierDistance (0 : ℝ) A
  let ρ (z : ℝ × M) := √(r z)
  have hcont : Continuous r :=
    (continuous_fst.dist continuous_const).add ((continuous_infDist_pt A).comp continuous_snd)
  have hρ : IsIdentificationFunction 0 A ρ :=
    identification_sqrt_of_linear_bound
      (hA.symm ▸ isClosed_singleton) (hA.symm ▸ singleton_nonempty _)
      hcont (fun _ ↦ add_nonneg dist_nonneg infDist_nonneg)
      (fun p hp ↦ by simp [r, primalMultiplierDistance, infDist_zero_of_mem hp])
      zero_lt_one zero_lt_one (fun z _ ↦ by simp [r])
  refine ⟨hA, Eventually.of_forall (fun x ↦ ?_), ρ, hρ, ?_⟩
  · rintro ⟨μ, lam, h⟩
    exact ((halfline_kkt_iff x μ lam).mp h).1
  · rintro ⟨ε, hε, h⟩
    have hz : (0 : M) ∈ A := hA.symm ▸ mem_singleton _
    have hr : primalMultiplierDistance (0 : ℝ) A (0, 0) = 0 := by
      simp [primalMultiplierDistance, infDist_zero_of_mem hz]
    have hρ₀ : ρ (0, 0) = 0 := hρ.2.2.1 0 hz
    have hdist : primalMultiplierDistance (0 : ℝ) A (0, 0) ≤ ε := by
      rw [hr]
      exact hε.le
    have heq := h (0, 0) hdist
    have hmem : () ∈ {i ∈ identifiedActiveSet halflineInequality ρ (0, 0) |
        ρ (0, 0) ≤ (0 : M) (.inr i)} := by
      simp [identifiedActiveSet, hρ₀, halflineInequality]
    rw [heq] at hmem
    exact hmem rfl

end FacchineiPang.Chapter06
