/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section04.DirectionalProjection

/-!
# Bounded projection multiplier selections under Mangasarian–Fromovitz
-/

open Constrained Filter InnerProductSpace Metric Set
open scoped Topology

namespace FacchineiPang.Chapter04

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]
variable {h : ι → E →ᵃ[ℝ] ℝ} {g : κ → E → ℝ}

local notation "M" => ((ι → ℝ) × (κ → ℝ))
local notation "hh" => (fun i => (h i : E → ℝ))
local notation "K" => feasible hh g
local notation "P" => bestApprox K

/-- Mangasarian–Fromovitz at the projection point yields bounded KKT
multiplier selections for projection inputs converging to the base input. -/
theorem hasProjectionSBCQAt_of_mfcq {z : E} (hne : (K : Set E).Nonempty)
    (hcl : IsClosed K) (hcv : Convex ℝ K) (hq : IsMFCQPoint hh g (P z))
    (h1 : ∀ i, ContDiffAt ℝ 1 (hh i) (P z)) (h2 : ∀ j, ContDiffAt ℝ 1 (g j) (P z)) :
    HasProjectionSBCQAt h g z := by
  intro u hu
  let a := P z
  let y (k : ℕ) := P (u k)
  have hy : Tendsto y atTop (𝓝 a) :=
    (lipschitzWith_bestApprox hne hcl hcv).continuous.continuousAt.tendsto.comp hu
  have hgrad (f : E → ℝ) (hf : ContDiffAt ℝ 1 f a) : ContinuousAt (gradient f) a :=
    (toDual ℝ E).symm.continuous.continuousAt.comp (hf.continuousAt_fderiv one_ne_zero)
  obtain ⟨ε, hε, hbound⟩ := hq.eventually_multiplierGradient_lower_bound
    (fun i => hgrad _ (h1 i)) (fun j => hgrad _ (h2 j))
  have hinactive : ∀ᶠ b in 𝓝 a, ∀ j, j ∉ activeSet g a → g j b < 0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j ∈ activeSet g a
    · exact Eventually.of_forall fun _ hn => (hn hj).elim
    · have hlt := lt_of_le_of_ne ((mem_feasible.mp hq.1).2 j)
        (fun he => hj (mem_activeSet.mpr he))
      have he : ∀ᶠ b in 𝓝 a, g j b < 0 := (h2 j).continuousAt.tendsto (gt_mem_nhds hlt)
      exact he.mono fun _ hk _ => hk
  obtain ⟨_, _, hM⟩ := hq.eventually_mfcq_and_kktMultiplierSet_bounded h1 h2
    (continuousAt_const.continuousWithinAt :
      ContinuousWithinAt (fun _ : E => (0 : E)) K a)
  have hhnear := eventually_all.mpr fun i => (h1 i).eventually (by decide)
  have hgnear := eventually_all.mpr fun j => (h2 j).eventually (by decide)
  let R := (‖a - z‖ + 1) / ε
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hnear := (hy.sub hu).norm.eventually (gt_mem_nhds (lt_add_one ‖a - z‖))
  have he : ∀ᶠ k in atTop, ∃ p : M, ‖p‖ ≤ R ∧
      IsVIKKTPoint (fun w => w - u k) hh g (y k) p.1 p.2 := by
    filter_upwards [hy.eventually hbound, hy.eventually hinactive, hy.eventually hM,
      hy.eventually hhnear, hy.eventually hgnear, hnear] with k hb ha hm hhk hgk hn
    have hVI : IsVariationalInequalitySolution (fun w => w - u k) 0 0 K (y k) := by
      rw [isVariationalInequalitySolution_zero_zero_iff]
      obtain ⟨hyk, hp⟩ := (bestApprox_eq_iff hne hcl hcv).mp (rfl : P (u k) = y k)
      refine ⟨hyk, fun w hw => ?_⟩
      rw [show y k - u k = -(u k - y k) by abel, inner_neg_left, neg_nonneg]
      exact hp w hw
    have hyK := (isVariationalInequalitySolution_zero_zero_iff.mp hVI).1
    obtain ⟨μ, lam, hk⟩ := exists_viKKTPoint_of_isAbadiePoint hVI
      ((hm.1 hyK).isAbadiePoint (fun i => (hhk i).hasStrictFDerivAt_fderiv one_ne_zero)
        (fun j => (hgk j).differentiableAt one_ne_zero))
    have ⟨hs, hval⟩ := (isVIKKTPoint_iff_multiplierGradient (p := (μ, lam)) hk.mem_feasible).mp hk
    have hp : (μ, lam) ∈ multiplierSignCone g a :=
      ⟨hs.1, fun j hj => hs.2 j fun hj' => (ha j hj).ne (mem_activeSet.mp hj')⟩
    have hle := hb (μ, lam) hp
    rw [hval, norm_neg] at hle
    exact ⟨(μ, lam), (le_div_iff₀ hε).mpr (by
      simpa only [mul_comm] using hle.trans hn.le), hk⟩
  classical
  let p (k : ℕ) := if hk : ∃ p : M, ‖p‖ ≤ R ∧
      IsVIKKTPoint (fun w => w - u k) hh g (y k) p.1 p.2 then hk.choose else 0
  refine ⟨p, (isBounded_iff_subset_closedBall (0 : M)).mpr ⟨R, ?_⟩, he.mono ?_⟩
  · rintro _ ⟨k, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    dsimp only [p]
    split
    · rename_i hk
      exact hk.choose_spec.1
    · simpa only [norm_zero] using hR
  · intro k hk
    simpa only [p, dite_eq_left hk] using hk.choose_spec.2

end FacchineiPang.Chapter04
