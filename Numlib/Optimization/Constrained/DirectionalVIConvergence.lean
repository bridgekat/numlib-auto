/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.ParametricAVI

/-!
# Uniform directional convergence for a localized VI solution set
-/

open Bornology Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Constrained

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "E" => EuclideanSpace ℝ κ
local notation "M" => EuclideanSpace ℝ ι

/-- A linear displacement bound and agreement of the unique directional
AVI solutions give uniform convergence of the normalized primal solutions. -/
theorem eventually_norm_inv_smul_sub_lt_of_unique_directional_avi
    {g : ι → E × P → ℝ} {F : E × P → E} {x v : E} {p₀ dp : P} {N : Set E}
    (hsol : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0
      {y | ∀ i, g i (y, p₀) ≤ 0} x)
    (hF : DifferentiableAt ℝ F (x, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hd : ∃ d : E, ∀ i, g i (x, p₀) = 0 → ⟪partialGradient (g i) (x, p₀), d⟫ < 0)
    {c : ℝ} (_hc : 0 < c)
    (hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ N,
      IsVariationalInequalitySolution (fun z => F (z, p₀ + t • dp)) 0 0
        {z | ∀ i, g i (z, p₀ + t • dp) ≤ 0} y → ‖y - x‖ ≤ c * t)
    (huniq :
      let I := {i | g i (x, p₀) = 0}
      let a := fun i => partialGradient (g i) (x, p₀)
      let b := fun i => fderiv ℝ (g i) (x, p₀) (0, dp)
      ∀ ell ∈ directionalCriticalMultipliers I a b (F (x, p₀)), ∀ w,
        IsVariationalInequalitySolution (fun z =>
          fderiv ℝ (fun q => F q + ∑ i, ell i • partialGradient (g i) q) (x, p₀) (z, dp))
          0 0 (directionalCriticalPrimalSet I a b (F (x, p₀))) w → w = v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ N,
      IsVariationalInequalitySolution (fun z => F (z, p₀ + t • dp)) 0 0
        {z | ∀ i, g i (z, p₀ + t • dp) ≤ 0} y → ‖t⁻¹ • (y - x) - v‖ < ε := by
  by_contra! hbad
  let p (t : ℝ) := p₀ + t • dp
  let Sol (t : ℝ) (y : E) := IsVariationalInequalitySolution (fun z => F (z, p t)) 0 0
    {z | ∀ i, g i (z, p t) ≤ 0} y
  have hfreq : ∃ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ ∃ y ∈ N, Sol t y ∧
      ‖y - x‖ ≤ c * t ∧ ε ≤ ‖t⁻¹ • (y - x) - v‖ := by
    refine ((hbad.and_eventually hbound).and_eventually self_mem_nhdsWithin).mono fun t ht => ?_
    obtain ⟨⟨⟨y, hy, hys, hye⟩, hb⟩, hp⟩ := ht
    exact ⟨hp, y, hy, hys, hb y hy hys, hye⟩
  obtain ⟨t, ht, htbad⟩ := exists_seq_forall_of_frequently hfreq
  choose y hy hys hyb hye using fun n => (htbad n).2
  let w (n : ℕ) := (t n)⁻¹ • (y n - x)
  have hw (n : ℕ) : w n ∈ closedBall (0 : E) c := by
    rw [mem_closedBall_zero_iff]
    change ‖(t n)⁻¹ • (y n - x)‖ ≤ c
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (htbad n).1.le)]
    exact (mul_le_mul_of_nonneg_left (hyb n) (inv_nonneg.mpr (htbad n).1.le)).trans_eq (by
      rw [mul_comm c, ← mul_assoc, inv_mul_cancel₀ (htbad n).1.ne', one_mul])
  obtain ⟨u, hu, φ, hφ, hwlim⟩ := (isCompact_closedBall (0 : E) c).tendsto_subseq hw
  have hsub := hφ.tendsto_atTop
  have ht0 : Tendsto t atTop (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  have hyl : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hyb (by simpa using ht0.const_mul c)
  have hpl : Tendsto (fun n => p (t n)) atTop (𝓝 p₀) := by
    simpa only [zero_smul, add_zero, p] using tendsto_const_nhds.add (ht0.smul
      (tendsto_const_nhds (x := dp)))
  let q (n : ℕ) : E × P := (y (φ n), p (t (φ n)))
  let s (n : ℕ) : ℝ := (t (φ n))⁻¹
  have hq : Tendsto q atTop (𝓝 (x, p₀)) := (hyl.comp hsub).prodMk_nhds (hpl.comp hsub)
  have hscaled : Tendsto (fun n => s n • (q n - (x, p₀))) atTop (𝓝 (u, dp)) := by
    have hh := hwlim.prodMk_nhds (tendsto_const_nhds (x := dp))
    apply hh.congr'
    exact Eventually.of_forall fun n => by
      change (w (φ n), dp) = (w (φ n), (t (φ n))⁻¹ • (p (t (φ n)) - p₀))
      simp only [p, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (htbad (φ n)).1.ne', one_smul]
  obtain ⟨ell, hell, hA⟩ := exists_directional_avi_of_tendsto_parametric_solutions hq
    (Eventually.of_forall fun n => inv_nonneg.mpr (htbad (φ n)).1.le) hscaled hsol
    (Eventually.of_forall fun n => hys (φ n)) hF hg hd
  have he := huniq ell hell u hA
  have hle : ε ≤ ‖u - v‖ :=
    ge_of_tendsto (hwlim.sub_const v).norm (Eventually.of_forall fun n => hye (φ n))
  exact hε.not_ge (by simpa only [he, sub_self, norm_zero] using hle)

end Constrained
