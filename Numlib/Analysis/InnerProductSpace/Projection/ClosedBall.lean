/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Numlib.Analysis.Calculus.FDeriv.Bouligand.Operations
import Numlib.Analysis.InnerProductSpace.Projection.Convex

/-!
# Projection onto a variable-radius ball

The radial formula projects onto the ball with radius given by the positive part of the input
radius parameter. The projection is jointly Lipschitz and Bouligand differentiable in the radius
parameter and the input vector.

## Main results

* `radialBallProjection_eq_bestApprox` identifies the radial formula with metric projection.
* `lipschitzWith_radialBallProjection` bounds the dependence on both arguments.
* `bouligandDifferentiableAt_radialBallProjection` gives the directional regularity.
-/

open Filter Metric Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **radial ball projection** of $(r,x)$ is $\min(\max(0,r)/\|x\|,1)x$.
It is zero when $x=0$. -/
noncomputable def radialBallProjection (p : ℝ × E) : E :=
  min (max 0 p.1 / ‖p.2‖) 1 • p.2

/-- The radial ball projection at radius parameter $r$ is the metric projection onto the
ball centered at zero of radius $\max(0,r)$. -/
theorem radialBallProjection_eq_bestApprox (r : ℝ) (x : E) :
    radialBallProjection (r, x) = bestApprox (closedBall 0 (max 0 r)) x := by
  rw [bestApprox_closedBall_eq_radial _ _ (le_max_left _ _)]
  simp only [sub_zero, zero_add]
  by_cases hx : x = 0
  · subst x
    simp [radialBallProjection]
  have hnorm := norm_pos_iff.2 hx
  by_cases hle : ‖x‖ ≤ max 0 r
  · have hd : 1 ≤ max 0 r / ‖x‖ := (le_div_iff₀ hnorm).2 (by rwa [one_mul])
    simp only [radialBallProjection, min_eq_right hd, one_smul, ite_eq_left hle]
  · have hd : max 0 r / ‖x‖ ≤ 1 := (div_le_one hnorm).2 (le_of_not_ge hle)
    simp only [radialBallProjection, min_eq_left hd, ite_eq_right hle]

private theorem radialBallProjection_eq_self {r : ℝ} {x : E} (h : ‖x‖ ≤ max 0 r) :
    radialBallProjection (r, x) = x := by
  rw [radialBallProjection_eq_bestApprox, bestApprox_closedBall_eq_radial _ _ (le_max_left _ _)]
  simp only [sub_zero, ite_eq_left h]

private theorem norm_radialBallProjection_sub_of_radius (r s : ℝ) (x : E) :
    ‖radialBallProjection (r, x) - radialBallProjection (s, x)‖ ≤ |r - s| := by
  by_cases hx : x = 0
  · simp [hx, radialBallProjection]
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hmin := abs_min_sub_min_le_max (max 0 r / ‖x‖) (1 : ℝ) (max 0 s / ‖x‖) 1
  rw [sub_self (1 : ℝ), abs_zero,
    max_eq_left (abs_nonneg (max 0 r / ‖x‖ - max 0 s / ‖x‖))] at hmin
  have hmax := abs_max_sub_max_le_max (0 : ℝ) r 0 s
  rw [sub_self (0 : ℝ), abs_zero, max_eq_right (abs_nonneg (r - s))] at hmax
  simp only [radialBallProjection, ← sub_smul, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right hmin (norm_nonneg _)).trans ?_
  rwa [← sub_div, abs_div, abs_of_nonneg (norm_nonneg x), div_mul_cancel₀ _ hpos.ne']

/-- The radial ball projection on a real Hilbert space is jointly Lipschitz with constant
$2$ for the maximum norm on the product of radius parameters and vectors. -/
theorem lipschitzWith_radialBallProjection [CompleteSpace E] :
    LipschitzWith 2 (radialBallProjection : ℝ × E → E) := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨r, x⟩ ⟨s, y⟩
  change dist (radialBallProjection (r, x)) (radialBallProjection (s, y)) ≤
    (↑(2 : NNReal) : ℝ) * dist ((r, x) : ℝ × E) (s, y)
  have hvec : dist (radialBallProjection (s, x)) (radialBallProjection (s, y)) ≤ dist x y := by
    rw [radialBallProjection_eq_bestApprox, radialBallProjection_eq_bestApprox]
    have hne : (closedBall (0 : E) (max 0 s)).Nonempty :=
      ⟨0, mem_closedBall_self (le_max_left _ _)⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_bestApprox_sub_bestApprox_le hne isClosed_closedBall (convex_closedBall _ _) _ _
  have hrad : dist (radialBallProjection (r, x)) (radialBallProjection (s, x)) ≤ dist r s := by
    rw [dist_eq_norm, Real.dist_eq]
    exact norm_radialBallProjection_sub_of_radius r s x
  calc
    _ ≤ dist (radialBallProjection (r, x)) (radialBallProjection (s, x)) +
        dist (radialBallProjection (s, x)) (radialBallProjection (s, y)) :=
      dist_triangle _ _ _
    _ ≤ dist r s + dist x y := add_le_add hrad hvec
    _ ≤ _ := by
      rw [NNReal.coe_ofNat, two_mul, Prod.dist_eq]
      exact add_le_add (le_max_left ..) (le_max_right ..)

/-- The radial ball projection is positively homogeneous in the radius parameter and the vector
taken together. -/
theorem radialBallProjection_nonneg_smul (t : ℝ) (ht : 0 ≤ t) (p : ℝ × E) :
    radialBallProjection (t • p) = t • radialBallProjection p := by
  obtain rfl | ht := ht.eq_or_lt
  · simp [radialBallProjection]
  change min (max 0 (t * p.1) / ‖t • p.2‖) 1 • (t • p.2) =
    t • (min (max 0 p.1 / ‖p.2‖) 1 • p.2)
  have hmax : max 0 (t * p.1) = t * max 0 p.1 := by
    rw [mul_max_of_nonneg _ _ ht.le, mul_zero]
  rw [hmax, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_div_mul_left _ _ ht.ne']
  exact smul_comm _ _ _

private theorem bouligandDifferentiableAt_radialBallProjection_of_ne_zero
    (p : ℝ × E) (hp : p.2 ≠ 0) :
    BouligandDifferentiableAt radialBallProjection p := by
  let r : ℝ × E → ℝ := fun q ↦ max 0 q.1
  let s : ℝ × E → ℝ := fun q ↦ ‖q.2‖⁻¹
  have hf : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ q.1) p := contDiff_fst.contDiffAt
  have hx : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ q.2) p := contDiff_snd.contDiffAt
  have hr : BouligandDifferentiableAt r p :=
    (bouligandDifferentiableAt_posPart p.1).comp (hf.bouligandDifferentiableAt one_ne_zero)
  have hsmooth : ContDiffAt ℝ 1 s p :=
    (hx.norm ℝ hp).inv (norm_ne_zero_iff.2 hp)
  have hs := hsmooth.bouligandDifferentiableAt one_ne_zero
  let t : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1 * z.2, 1)
  have ht : ContDiff ℝ 1 t := by
    dsimp [t]
    fun_prop
  have hts : BouligandDifferentiableAt (t ∘ (fun q ↦ (r q, s q))) p :=
    ((ht.contDiffAt (x := (r p, s p))).bouligandDifferentiableAt one_ne_zero).comp
      (f := fun q : ℝ × E ↦ (r q, s q)) (hr.prodMk hs)
  have hmin : BouligandDifferentiableAt (fun q ↦ min (r q * s q) 1) p :=
    (bouligandDifferentiableAt_min (t (r p, s p))).comp
      (f := t ∘ (fun q : ℝ × E ↦ (r q, s q))) hts
  have hm : ContDiff ℝ 1 (fun z : ℝ × E ↦ z.1 • z.2) := by fun_prop
  have hmul : BouligandDifferentiableAt (fun q ↦ min (r q * s q) 1 • q.2) p :=
    ((hm.contDiffAt (x := (min (r p * s p) 1, p.2))).bouligandDifferentiableAt one_ne_zero).comp
      (f := fun q : ℝ × E ↦ (min (r q * s q) 1, q.2))
      (hmin.prodMk (hx.bouligandDifferentiableAt one_ne_zero))
  change BouligandDifferentiableAt
    (fun q : ℝ × E ↦ min (max 0 q.1 / ‖q.2‖) 1 • q.2) p
  simpa only [r, s, div_eq_mul_inv] using hmul

/-- The radial ball projection is Bouligand differentiable at every radius parameter and
vector of a real Hilbert space. At the joint zero its derivative is the projection map itself.
-/
theorem bouligandDifferentiableAt_radialBallProjection [CompleteSpace E] (p : ℝ × E) :
    BouligandDifferentiableAt radialBallProjection p := by
  by_cases hp : p.2 ≠ 0
  · exact bouligandDifferentiableAt_radialBallProjection_of_ne_zero p hp
  obtain ⟨r, x⟩ := p
  simp only [ne_eq, not_not] at hp
  subst x
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h0 : ContDiffAt ℝ 1 (fun _ : ℝ × E ↦ (0 : E)) (r, 0) := contDiffAt_const
    have he : radialBallProjection =ᶠ[𝓝 ((r, 0) : ℝ × E)] fun _ ↦ (0 : E) := by
      filter_upwards [continuousAt_fst.eventually_lt continuousAt_const hr] with q hq
      simp only [radialBallProjection, max_eq_left hq.le, zero_div,
        min_eq_left zero_le_one, zero_smul]
    exact (h0.congr_of_eventuallyEq he).bouligandDifferentiableAt one_ne_zero
  · exact ⟨_, lipschitzWith_radialBallProjection.hasBouligandDerivativeAt_zero_of_posHomogeneous
      radialBallProjection_nonneg_smul⟩
  · have hx : ContDiffAt ℝ 1 (Prod.snd : ℝ × E → E) (r, 0) := contDiff_snd.contDiffAt
    have he : radialBallProjection =ᶠ[𝓝 ((r, 0) : ℝ × E)] Prod.snd := by
      have hr' : ‖((r, (0 : E)) : ℝ × E).2‖ < ((r, (0 : E)) : ℝ × E).1 := by
        simpa only [norm_zero] using hr
      filter_upwards [continuousAt_snd.norm.eventually_lt continuousAt_fst hr'] with q hq
      exact radialBallProjection_eq_self (hq.le.trans (le_max_right 0 q.1))
    exact (hx.congr_of_eventuallyEq he).bouligandDifferentiableAt one_ne_zero
