/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Approximation.Spline
import Numlib.Analysis.Variational.Inequality.CriticalCone
import Numlib.Analysis.Variational.Inequality.Projection
import Numlib.Optimization.Constrained.VariationalInequality

/-!
# Parabolic curvature missed by a flat constraint representation
-/

open Set Filter Metric Constrained ConvexAnalysis InnerProductSpace
open scoped NNReal Topology

namespace FacchineiPang.Chapter06

local notation "E" => WithLp 2 (ℝ × ℝ)
local notation "pt" => WithLp.toLp 2

/-- The example's feasible set is the Euclidean epigraph of the square. -/
def parabolicEpigraph_6_2 : Set E := {x | x.fst ^ 2 ≤ x.snd}

/-- The example's field is constant and vertical. -/
def parabolicField_6_2 : E → E := fun _ => pt (0, 1)

/-- The redundant representation keeps the vertical sign constraint
and expresses the parabola with a flat convex cubic positive part. -/
noncomputable def parabolicConstraint_6_2 (i : Fin 2) (x : E) : ℝ :=
  if i = 0 then -x.snd else (max (x.fst ^ 2 - x.snd) 0) ^ 3

local notation "K" => parabolicEpigraph_6_2
local notation "F" => parabolicField_6_2
local notation "g" => parabolicConstraint_6_2

private theorem inner_parabola (x y : E) :
    inner ℝ x y = x.fst * y.fst + x.snd * y.snd := by
  rw [WithLp.prod_inner_apply, Real.inner_apply, Real.inner_apply]
  rfl

private theorem parabola_closed : IsClosed K :=
  isClosed_le (by fun_prop) (by fun_prop)

private theorem parabola_convex : Convex ℝ K := by
  intro x hx y hy a b ha hb hab
  change (a * x.fst + b * y.fst) ^ 2 ≤ a * x.snd + b * y.snd
  change x.fst ^ 2 ≤ x.snd at hx
  change y.fst ^ 2 ≤ y.snd at hy
  have hid : a * x.fst ^ 2 + b * y.fst ^ 2 - (a * x.fst + b * y.fst) ^ 2 =
      (a * b) * (x.fst - y.fst) ^ 2 := by
    rw [show b = 1 - a by linarith only [hab]]
    ring
  nlinarith only [hid, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.fst - y.fst)),
    mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

private theorem parabola_zero : (0 : E) ∈ K := by
  change (0 : ℝ) ^ 2 ≤ 0
  norm_num

private theorem parabola_solution {x : E} : IsVariationalInequalitySolution F 0 0 K x ↔ x = 0 := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  constructor
  · rintro ⟨hx, hs⟩
    have hi := hs 0 parabola_zero
    rw [inner_parabola] at hi
    change 0 ≤ 0 * (0 - x.fst) + 1 * (0 - x.snd) at hi
    change x.fst ^ 2 ≤ x.snd at hx
    have hy : x.snd = 0 := by nlinarith only [hi, hx, sq_nonneg x.fst]
    have hx₀ : x.fst = 0 := by
      apply sq_eq_zero_iff.mp
      linarith only [hx, hy, sq_nonneg x.fst]
    exact WithLp.ofLp_injective 2 (Prod.ext hx₀ hy)
  · rintro rfl
    refine ⟨parabola_zero, fun y hy => ?_⟩
    rw [sub_zero, inner_parabola]
    change 0 ≤ 0 * y.fst + 1 * y.snd
    change y.fst ^ 2 ≤ y.snd at hy
    linarith only [hy, sq_nonneg y.fst]

/-- The natural residual for the parabolic epigraph and its vertical
field gives a local Lipschitz bound at the isolated solution. -/
theorem parabolicEpigraph_natural_error_bound :
    ∀ᶠ x in 𝓝 (0 : E), ‖x‖ ≤ 3 * ‖variationalInequalityNaturalMap K F x‖ := by
  let f : E := pt (0, 1)
  have hn : Set.Nonempty K := ⟨0, parabola_zero⟩
  have hzero : bestApprox K (-f) = 0 := by
    have h := (isVariationalInequalitySolution_iff_naturalMap_eq_zero hn
      parabola_closed parabola_convex).mp (parabola_solution.mpr (rfl : (0 : E) = 0))
    change 0 - bestApprox K (0 - f) = 0 at h
    simpa only [zero_sub] using (sub_eq_zero.mp h).symm
  filter_upwards [ball_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
  have hx' : ‖x‖ < 1 / 4 := by rwa [mem_ball, dist_zero_right] at hx
  let p := bestApprox K (x - f)
  let r := x - p
  have hpK := bestApprox_mem hn parabola_closed parabola_convex (x - f)
  change p.fst ^ 2 ≤ p.snd at hpK
  have hp : ‖p‖ ≤ ‖x‖ := by
    have he := norm_bestApprox_sub_bestApprox_le hn parabola_closed parabola_convex (x - f) (-f)
    rw [hzero, sub_zero, sub_neg_eq_add, sub_add_cancel] at he
    exact he
  have hr : ‖r‖ ≤ 1 / 2 := by
    have he := norm_sub_le x p
    linarith only [hx', hp, he]
  have hr₁ := WithLp.norm_fst_le (p := 2) ℝ r
  have hr₂ := WithLp.norm_snd_le (p := 2) ℝ r
  have hx₂ := WithLp.norm_snd_le (p := 2) ℝ x
  simp only [Real.norm_eq_abs] at hr₁ hr₂ hx₂
  have hproj (y : E) (hy : y.fst ^ 2 ≤ y.snd) :
      (x.fst - p.fst) * (y.fst - p.fst) +
        (x.snd - 1 - p.snd) * (y.snd - p.snd) ≤ 0 := by
    have h := inner_sub_bestApprox_le_zero hn parabola_closed parabola_convex (x - f) y hy
    rw [inner_parabola] at h
    change ((x.fst - 0) - p.fst) * (y.fst - p.fst) +
      ((x.snd - 1) - p.snd) * (y.snd - p.snd) ≤ 0 at h
    simpa only [sub_zero] using h
  have hv : p.snd = p.fst ^ 2 := by
    have htest := hproj (pt (p.fst, p.fst ^ 2)) le_rfl
    change (x.fst - p.fst) * (p.fst - p.fst) +
      (x.snd - 1 - p.snd) * (p.fst ^ 2 - p.snd) ≤ 0 at htest
    simp only [sub_self, mul_zero, zero_add] at htest
    by_contra hne
    have hlt : p.fst ^ 2 - p.snd < 0 := sub_neg.mpr (hpK.lt_of_ne (Ne.symm hne))
    have hxlt : x.snd - 1 - p.snd < 0 := by
      linarith only [hx₂, hx', le_abs_self x.snd, hpK, sq_nonneg p.fst]
    exact (mul_pos_of_neg_of_neg hxlt hlt).not_ge htest
  let A := r.fst + 2 * p.fst * (r.snd - 1)
  have hA : A = 0 := by
    have ht (u : ℝ) : A * u + (r.snd - 1) * u ^ 2 ≤ 0 := by
      have hl := hproj (pt (p.fst + u, (p.fst + u) ^ 2)) le_rfl
      change (x.fst - p.fst) * (p.fst + u - p.fst) +
        (x.snd - 1 - p.snd) * ((p.fst + u) ^ 2 - p.snd) ≤ 0 at hl
      change (x.fst - p.fst + 2 * p.fst * (x.snd - p.snd - 1)) * u +
        (x.snd - p.snd - 1) * u ^ 2 ≤ 0
      rw [hv] at hl ⊢
      linarith only [hl]
    have hb : 0 < 1 + (r.snd - 1) / 2 := by
      linarith only [neg_le_abs r.snd, hr₂, hr]
    have he := ht (A / 2)
    have he' : A * (A / 2) + (r.snd - 1) * (A / 2) ^ 2 =
        (A ^ 2 / 2) * (1 + (r.snd - 1) / 2) := by ring
    rw [he'] at he
    by_contra hne
    exact (mul_pos (half_pos (sq_pos_of_ne_zero hne)) hb).not_ge he
  have hu : |p.fst| ≤ |r.fst| := by
    have he : r.fst = (2 * (1 - r.snd)) * p.fst := by
      change r.fst + 2 * p.fst * (r.snd - 1) = 0 at hA
      linarith only [hA]
    have hc : 1 ≤ 2 * (1 - r.snd) := by linarith only [le_abs_self r.snd, hr₂, hr]
    rw [he, abs_mul, abs_of_nonneg (zero_le_one.trans hc)]
    exact le_mul_of_one_le_left (abs_nonneg _) hc
  have hp₀ : ‖p‖ ≤ 2 * ‖r‖ := by
    have hP : ‖p‖ ^ 2 = p.fst ^ 2 + p.snd ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hpa : |p.fst| ≤ ‖r‖ := hu.trans hr₁
    have hp₂ : |p.snd| ≤ ‖r‖ := by
      rw [hv, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have hle : |p.fst| ≤ 1 := by linarith only [hpa, hr]
      nlinarith only [mul_le_mul_of_nonneg_right hle (abs_nonneg p.fst), hpa]
    have hx₁ := pow_le_pow_left₀ (abs_nonneg p.fst) hpa 2
    have hx₂ := pow_le_pow_left₀ (abs_nonneg p.snd) hp₂ 2
    rw [sq_abs] at hx₁ hx₂
    exact (sq_le_sq₀ (norm_nonneg p) (by positivity)).mp
      (by nlinarith only [hP, hx₁, hx₂, sq_nonneg ‖r‖])
  change ‖x‖ ≤ 3 * ‖r‖
  rw [show x = r + p from (sub_add_cancel x p).symm]
  exact (norm_add_le _ _).trans (by linarith only [hp₀])

/-- The horizontal direction lies in the critical cone at the parabolic
solution, despite the linear error bound for the actual projection. -/
theorem parabolicEpigraph_nonzero_critical_direction :
    ∃ d : E, d ∈ criticalConeAt K 0 (-F 0) ∧ d ≠ 0 := by
  let d : E := pt (1, 0)
  refine ⟨d, mem_criticalConeAt.mpr ⟨?_, ?_⟩, ?_⟩
  · let q (t : ℝ) : E := pt (t, t ^ 2)
    refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t => Real.toNNReal t⁻¹) q
      ?_ (Eventually.of_forall fun t => ?_) ?_
    · have hq : Continuous q := by fun_prop
      have hqa := (hq.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hq₀ : q 0 = 0 := by
        apply WithLp.ofLp_injective 2
        ext <;> norm_num [q]
      rw [hq₀] at hqa
      exact hqa
    · rw [zero_add]
      change t ^ 2 ≤ t ^ 2
      exact le_rfl
    · have hlim : Tendsto (fun t : ℝ => pt ((1 : ℝ), t)) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
        have hc : Continuous (fun t : ℝ => pt ((1 : ℝ), t)) := by fun_prop
        exact (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      apply hlim.congr'
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      apply WithLp.ofLp_injective 2
      ext
      · change 1 = (Real.toNNReal t⁻¹ : ℝ) * t
        rw [Real.coe_toNNReal _ (inv_nonneg.mpr ht.le), inv_mul_cancel₀ ht.ne']
      · change t = (Real.toNNReal t⁻¹ : ℝ) * t ^ 2
        rw [Real.coe_toNNReal _ (inv_nonneg.mpr ht.le)]
        field_simp
  · rw [inner_parabola]
    change (1 : ℝ) * (-0) + 0 * (-1) = 0
    ring
  · intro h
    have hc := congrArg WithLp.fst h
    norm_num [d] at hc

end FacchineiPang.Chapter06
