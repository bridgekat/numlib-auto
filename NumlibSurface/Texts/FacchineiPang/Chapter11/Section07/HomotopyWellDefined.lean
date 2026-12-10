/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section07.HomotopyAlgorithm

/-!
# Existence of Fischer–Burmeister homotopy runs
-/

open Set Complementarity Complementarity.InteriorPoint

namespace FacchineiPang.Chapter11

variable {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z]

local notation "V" => EuclideanSpace ℝ ι
local notation "W" => WithLp 2 (V × Z)
local notation "P" => V × V × Z

set_option maxHeartbeats 650000 in
-- Each stage preserves the homotopy sublevel and either stops or chooses the next trial.
/-- A mixed P₀ Jacobian throughout the initial homotopy neighborhood
gives a well-defined finite completed or infinite run of Algorithm
11.7.2 of [facchinei2003finite]. -/
theorem exists_algorithm_11_7_2 (s : HomotopyParameters) (H : P → W) (p₀ : P)
    (h₀ : homotopyInitialData s p₀)
    (hH : ∀ p ∈ homotopyNeighborhood s H p₀, DifferentiableAt ℝ H p)
    (hP : ∀ p ∈ homotopyNeighborhood s H p₀,
      IsMixedPZero (firstBlock (fderiv ℝ H p).toLinearMap)
        (secondBlock (fderiv ℝ H p).toLinearMap) (freeBlock (fderiv ℝ H p).toLinearMap)) :
    ∃ (p : ℕ → P) (μ τ : ℕ → ℝ) (stop : Option ℕ), p 0 = p₀ ∧
      algorithm_11_7_2 s H p μ τ stop := by
  classical
  let State := {x : P × ℝ // x.2 ∈ Ioc (0 : ℝ) s.μ₀ ∧
    ‖smoothedMixedResidual H x.2 x.1‖ ^ 2 ≤ ‖H p₀‖ ^ 2 + s.η * x.2}
  have hp₀ : ‖smoothedMixedResidual H s.μ₀ p₀‖ ^ 2 ≤ ‖H p₀‖ ^ 2 + s.η * s.μ₀ := by
    unfold homotopyInitialData at h₀
    rw [smoothedMixedResidual, WithLp.prod_norm_sq_eq_of_L2]
    change ‖smoothedComplementarityResidual s.μ₀ p₀‖ ^ 2 + ‖H p₀‖ ^ 2 ≤ _
    linarith only [h₀]
  let x₀ : State := ⟨(p₀, s.μ₀), ⟨s.μ₀_pos, le_rfl⟩, hp₀⟩
  have hn (x : State) : ∃ y : State × ℝ,
      ¬ homotopyTermination H x.1.1 →
        homotopyStep s H p₀ x.1.1 y.1.1.1 x.1.2 y.1.1.2 y.2 := by
    by_cases ht : homotopyTermination H x.1.1
    · exact ⟨(x, 0), fun he => (he ht).elim⟩
    have hN : x.1.1 ∈ homotopyNeighborhood s H p₀ := ⟨x.1.2, x.2.1, x.2.2⟩
    obtain ⟨A, hA⟩ := lemma_11_7_3 x.2.1.1 (hH _ hN) (hP _ hN)
    have hdiff := hasFDerivAt_smoothedMixedResidual x.2.1.1 (hH _ hN).hasFDerivAt
    have hder := hdiff.differentiableAt.hasFDerivAt
    rw [hA] at hder
    obtain ⟨q, ν, τ, hq⟩ := exists_homotopyStep x.2.1.1 ht x.2.2 A hder
    have hq' := homotopyStep_residual x.2.1.1 hq
    exact ⟨(⟨(q, ν), ⟨hq'.2.2.1.1, hq'.2.2.1.2.le.trans x.2.1.2⟩, hq'.2.2.2⟩, τ),
      fun _ => hq⟩
  let next (x : State) := Classical.choose (hn x)
  let x : ℕ → State := Nat.rec x₀ (fun _ x => (next x).1)
  let p (k : ℕ) := (x k).1.1
  let μ (k : ℕ) := (x k).1.2
  let τ (k : ℕ) := (next (x k)).2
  have hstep (k : ℕ) (h : ¬ homotopyTermination H (p k)) :
      homotopyStep s H p₀ (p k) (p (k + 1)) (μ k) (μ (k + 1)) (τ k) :=
    Classical.choose_spec (hn (x k)) h
  by_cases hterm : ∃ k, homotopyTermination H (p k)
  · refine ⟨p, μ, τ, some (Nat.find hterm), rfl, h₀, rfl, Nat.find_spec hterm, ?_⟩
    exact fun k hk => hstep k (Nat.find_min hterm hk)
  · exact ⟨p, μ, τ, none, rfl, h₀, rfl, fun k => hstep k (fun hk => hterm ⟨k, hk⟩)⟩

end FacchineiPang.Chapter11
