/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.PDE.Heat

/-! # An exponential Dirichlet ramp from stationary and shifted lifts -/

open Elliptic Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace Topology

namespace Heat

noncomputable section

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}

local notation "H" => SobolevEuclidean (d + 1) 1 2 Ω
local notation "H₀" => SobolevEuclideanZero (d + 1) 1 2 Ω
local notation "L" => fnL ℝ
  (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin (d + 1)) ℝ)) 1 2 Ω volume
local notation "a" => dirichletForm Ω

set_option maxHeartbeats 3300000 in
-- Time scaling is applied to the physical L² semigroup and its H¹₀ representative.
/-- Suppose a harmonic lift and a shifted lift have the same Dirichlet
data. Subtract the exponentially decaying shifted lift from the harmonic
one, and add the homogeneous heat evolution of their difference. This
constructs the heat solution with an exponential Dirichlet ramp from zero
initial data. Its positive-time rate is a physical L² derivative. -/
theorem exists_exponentialDirichletRamp (φ χ : H) (g : H₀) (hg : (g : H) = χ - φ)
    {ε : ℝ} (hε : 0 < ε) (rate : ℝ)
    (hφ : ∀ v : H₀, a φ v = 0)
    (hχ : ∀ v : H₀, ε * a χ v = rate * ⟪L χ, L (v : H)⟫_ℝ) :
    ∃ θ : ℝ → H, θ 0 = 0 ∧ ContinuousOn (fun t => L (θ t)) (Ici 0) ∧
      ∀ t : ℝ, 0 < t →
        θ t = φ - Real.exp (-rate * t) • χ +
          (sobolevZeroLift Ω (L (g : H)) (ε * t) : H) ∧
        (∃ w : H₀, (w : H) = θ t - (1 - Real.exp (-rate * t)) • φ) ∧
        ∃ b, HasDerivAt (fun r => L (θ r)) b t ∧
          ∀ v : H₀, ⟪b, L (v : H)⟫_ℝ + ε * a (θ t) v = 0 := by
  let g₂ := L (g : H)
  let u := solution Ω g₂
  let W (t : ℝ) := sobolevZeroLift Ω g₂ (ε * t)
  let e (t : ℝ) := Real.exp (-rate * t)
  let θ (t : ℝ) : H := if 0 < t then φ - e t • χ + (W t : H) else 0
  have hu : IsSolution Ω g₂ u := isSolution_solution g₂
  have hW (t : ℝ) (ht : 0 < t) : L (W t : H) = u (ε * t) :=
    hu.fnL_sobolevZeroLift (mul_pos hε ht)
  have hθ (t : ℝ) (ht : 0 < t) : θ t = φ - e t • χ + (W t : H) := ite_eq_left ht
  have hvolume (t : ℝ) (ht : 0 ≤ t) : L (θ t) = L φ - e t • L χ + u (ε * t) := by
    rcases ht.eq_or_lt with ht | ht
    · subst t
      dsimp only [θ, e]
      rw [mul_zero, mul_zero, ite_eq_right (lt_irrefl (0 : ℝ)), map_zero, Real.exp_zero,
        one_smul, hu.apply_zero]
      dsimp only [g₂]
      rw [hg, map_sub]
      abel
    · rw [hθ t ht, map_add, map_sub, map_smul, hW _ ht]
  refine ⟨θ, ite_eq_right (lt_irrefl _), ?_, fun t ht => ⟨hθ t ht, ?_, ?_⟩⟩
  · have he : Continuous e := Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hmap : MapsTo (fun t : ℝ => ε * t) (Ici 0) (Ici 0) :=
      fun _ h => mul_nonneg hε.le h
    have hcont : ContinuousOn (fun t => L φ - e t • L χ + u (ε * t)) (Ici 0) :=
      (continuousOn_const.sub (he.continuousOn.smul continuousOn_const)).add
        (hu.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hmap)
    exact hcont.congr hvolume
  · refine ⟨W t - e t • g, ?_⟩
    change (W t : H) - e t • (g : H) = θ t - (1 - e t) • φ
    rw [hg, hθ t ht]
    module
  · have htime : 0 < ε * t := mul_pos hε ht
    let uA := dirichletLaplacian Ω ⟨u (ε * t), hu.mem_domain htime⟩
    let b := (rate * e t) • L χ - ε • uA
    have hclock : HasDerivAt (fun r : ℝ => ε * r) ε t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul ε
    have he : HasDerivAt e (-rate * e t) t := by
      have hh := ((hasDerivAt_id' t).const_mul (-rate)).exp
      simpa only [e, mul_one, mul_comm] using hh
    have hdu : HasDerivAt (fun r => u (ε * r)) (-ε • uA) t := by
      simpa only [uA, smul_neg, neg_smul, Function.comp_def] using
        (hu.hasDerivAt htime).scomp t hclock
    have hfull : HasDerivAt (fun r => L φ - e r • L χ + u (ε * r)) b t := by
      have hraw := ((hasDerivAt_const t (L φ)).sub (he.smul_const (L χ))).add hdu
      convert hraw using 1
      dsimp only [b]
      rw [zero_sub, neg_mul, neg_smul, neg_neg, sub_eq_add_neg, neg_smul]
    refine ⟨b, hfull.congr_of_eventuallyEq ?_, fun v => ?_⟩
    · filter_upwards [Ioi_mem_nhds ht] with r hr
      exact hvolume r (le_of_lt hr)
    · have hweak : ⟪uA, L (v : H)⟫_ℝ = a (W t : H) v :=
        dirichletLaplacian_inner_eq_dirichletForm
          ⟨u (ε * t), hu.mem_domain htime⟩ (W t).property (hW t ht) v.property
      rw [hθ t ht]
      simp only [b, inner_sub_left, real_inner_smul_left, map_add, map_sub, map_smul,
        add_apply, sub_apply, smul_apply,
        smul_eq_mul, hweak, hφ, zero_sub]
      have hm := congrArg (e t * ·) (hχ v)
      nlinarith only [hm]

end

end Heat
