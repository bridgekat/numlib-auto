/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Inverse
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Smooth

/-!
# Section 7.1. The Clarke implicit function theorem
-/

open Metric Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter07

variable {n p : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin p)
local notation "X" => WithLp 2 (E × P)

private theorem dist_l2pair_le (x x' : E) (y y' : P) :
    dist (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (x', y')) ≤ dist x x' + dist y y' := by
  have h₁ : dist (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (x', y)) = dist x x' := by
    rw [WithLp.prod_dist_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact Real.sqrt_sq dist_nonneg
  have h₂ : dist (WithLp.toLp 2 (x', y)) (WithLp.toLp 2 (x', y')) = dist y y' := by
    rw [WithLp.prod_dist_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self, zero_pow (by decide : 2 ≠ 0), zero_add]
    exact Real.sqrt_sq dist_nonneg
  simpa only [h₁, h₂] using dist_triangle (WithLp.toLp 2 (x, y))
    (WithLp.toLp 2 (x', y)) (WithLp.toLp 2 (x', y'))

/-- **Proposition 7.1.18** of [facchinei2003finite]. Invertibility of each
first-coordinate block of the generalized Jacobian gives a unique
Lipschitz implicit solution on a neighborhood of the base parameter. -/
theorem proposition_7_1_18 {G : X → E} {a : E} {b : P} {W : Set X} {K : NNReal}
    (hW : W ∈ 𝓝 (WithLp.toLp 2 (a, b))) (hG : LipschitzOnWith K G W)
    (hzero : G (WithLp.toLp 2 (a, b)) = 0)
    (hInv : ∀ A ∈ clarkeJacobianWithin G univ (WithLp.toLp 2 (a, b)),
      Function.Injective (fun x : E => A (WithLp.toLp 2 (x, 0)))) :
    ∃ (U : Set E) (V : Set P) (hb : b ∈ V) (F : V → E) (L : NNReal),
      IsOpen U ∧ a ∈ U ∧ IsOpen V ∧ F ⟨b, hb⟩ = a ∧ LipschitzWith L F ∧
      ∀ y : V, F y ∈ U ∧ G (WithLp.toLp 2 (F y, y.1)) = 0 ∧
        ∀ x ∈ U, G (WithLp.toLp 2 (x, y.1)) = 0 → x = F y := by
  let P₁ := WithLp.fstL 2 ℝ E P
  let P₂ := WithLp.sndL 2 ℝ E P
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ E P).symm
  let H (z : X) := T (G z, z.snd)
  let z₀ : X := WithLp.toLp 2 (a, b)
  have hH : ∃ J : NNReal, LipschitzOnWith J H W := by
    have hp := hG.prodMk P₂.lipschitzWith.lipschitzOnWith
    exact ⟨_, T.lipschitzWith.comp_lipschitzOnWith hp⟩
  have hHg : ∀ A ∈ clarkeJacobianWithin H univ z₀, Function.Injective A := by
    intro A hA x y heq
    have h₁ : P₁.comp A ∈ clarkeJacobianWithin G univ z₀ :=
      P₁.comp_mem_clarkeJacobianWithin hA
    have h₂ := P₂.comp_mem_clarkeJacobianWithin hA
    change P₂.comp A ∈ clarkeJacobianWithin (P₂ : X → P) univ z₀ at h₂
    have hs : ContDiffAt ℝ 1 (P₂ : X → P) z₀ := P₂.contDiff.contDiffAt
    rw [hs.clarkeJacobianWithin_eq_singleton (mem_univ _),
      P₂.hasFDerivAt.fderiv, mem_singleton_iff] at h₂
    have hy : x.snd = y.snd := by
      have hAt (w : X) : P₂ (A w) = w.snd := congrArg (fun L : X →L[ℝ] P => L w) h₂
      rw [← hAt x, ← hAt y, heq]
    have hx : (WithLp.toLp 2 (x.fst - y.fst, (0 : P)) : X) = x - y := by
      apply WithLp.ofLp_injective
      exact Prod.ext rfl (by change (0 : P) = x.snd - y.snd; rw [hy, sub_self])
    have h0 : (P₁.comp A) (WithLp.toLp 2 (x.fst - y.fst, 0)) =
        (P₁.comp A) (WithLp.toLp 2 (0, 0)) := by
      rw [hx, map_sub, show WithLp.toLp 2 ((0 : E), (0 : P)) = (0 : X) from rfl, map_zero]
      change P₁ (A x) - P₁ (A y) = 0
      rw [heq, sub_self]
    have he : x.fst - y.fst = 0 := hInv _ h₁ h0
    apply WithLp.ofLp_injective
    exact Prod.ext (sub_eq_zero.mp he) hy
  obtain ⟨J, hJ⟩ := hH
  obtain ⟨r, hr, C, hC, _, hdist, hsurj⟩ :=
    exists_lipschitz_inverse_ball_of_clarkeJacobianWithin
      isOpen_univ (mem_univ z₀) hW hJ hHg
  let s := r / 4
  have hs : 0 < s := by dsimp only [s]; positivity
  have hsr : s < r := by dsimp only [s]; linarith
  let t := min s (s / C)
  have ht : 0 < t := lt_min hs (div_pos hs hC)
  let U := ball a s
  let V := ball b t
  have hb : b ∈ V := mem_ball_self ht
  have H₀ : H z₀ = WithLp.toLp 2 ((0 : E), b) := by
    change T (G (WithLp.toLp 2 (a, b)), b) = _
    rw [hzero]
    rfl
  have hsol (y : V) : ∃ x ∈ U, G (WithLp.toLp 2 (x, y.1)) = 0 := by
    have hy : dist (y : P) b < t := y.property
    have hw : WithLp.toLp 2 ((0 : E), y.1) ∈ ball (H z₀) (s / C) := by
      rw [H₀, mem_ball, WithLp.dist_toLp_snd]
      exact hy.trans_le (min_le_right _ _)
    obtain ⟨z, hz, hzH⟩ := hsurj s ⟨hs, hsr⟩ hw
    have hyz : z.snd = (y : P) := congrArg WithLp.snd hzH
    have hxz : z.fst ∈ U := by
      change dist z.fst a < s
      exact (WithLp.dist_fst_le z z₀).trans_lt hz
    have he : WithLp.toLp 2 (z.fst, y.1) = z := by rw [← hyz]; rfl
    exact ⟨z.fst, hxz, he ▸ congrArg WithLp.fst hzH⟩
  have hpair (x : E) (hx : x ∈ U) (y : V) : WithLp.toLp 2 (x, y.1) ∈ ball z₀ r := by
    have hx' : dist x a < s := hx
    have hy : dist (y : P) b < s := (show dist (y : P) b < t from y.property).trans_le
      (min_le_left _ _)
    exact (dist_l2pair_le x a y.1 b).trans_lt (by dsimp only [s] at hx' hy; linarith)
  have huniq (y : V) (x₁ x₂ : E) (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U)
      (h₁ : G (WithLp.toLp 2 (x₁, y.1)) = 0) (h₂ : G (WithLp.toLp 2 (x₂, y.1)) = 0) :
      x₁ = x₂ := by
    have hn := hdist _ (hpair x₁ hx₁ y) _ (hpair x₂ hx₂ y)
    have he : H (WithLp.toLp 2 (x₁, y.1)) = H (WithLp.toLp 2 (x₂, y.1)) := by
      change T (G (WithLp.toLp 2 (x₁, y.1)), y.1) = T (G (WithLp.toLp 2 (x₂, y.1)), y.1)
      rw [h₁, h₂]
    rw [he, dist_self, mul_zero] at hn
    exact congrArg WithLp.fst (dist_eq_zero.mp (le_antisymm hn dist_nonneg))
  choose F hFU hFG using hsol
  refine ⟨U, V, hb, F, ⟨C, hC.le⟩, isOpen_ball, mem_ball_self hs, isOpen_ball,
    huniq ⟨b, hb⟩ _ _ (hFU ⟨b, hb⟩) (mem_ball_self hs) (hFG ⟨b, hb⟩) hzero, ?_,
    fun y => ⟨hFU y, hFG y, fun x hx h => huniq y x (F y) hx (hFU y) h (hFG y)⟩⟩
  apply LipschitzWith.of_dist_le_mul
  intro y z
  have hF (y : V) : H (WithLp.toLp 2 (F y, y.1)) = WithLp.toLp 2 ((0 : E), y.1) := by
    change T (G (WithLp.toLp 2 (F y, y.1)), y.1) = _
    rw [hFG y]
    rfl
  have hd := hdist _ (hpair (F y) (hFU y) y) _ (hpair (F z) (hFU z) z)
  rw [hF y, hF z, WithLp.dist_toLp_snd] at hd
  exact (WithLp.dist_fst_le (WithLp.toLp 2 (F y, y.1)) (WithLp.toLp 2 (F z, z.1))).trans hd

end FacchineiPang.Chapter07
