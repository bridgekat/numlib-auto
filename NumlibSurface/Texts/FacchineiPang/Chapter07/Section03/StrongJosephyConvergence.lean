/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter07.Section03.JosephyConvergence

/-!
# Uniqueness of the local Josephy trajectory
-/

open Filter Metric Set
open scoped NNReal Topology

namespace FacchineiPang.Chapter07

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Strong stability gives localized solvability on arbitrarily small
balls. Extend a perturbation by projecting its error onto the feasible
part of the comparison ball. -/
theorem hasLocalizedVIFieldPerturbationExistence_of_stronglyStable
    {K : Set E} {A : E → E} {a : E} (hK : IsClosed K) (hconv : Convex ℝ K)
    (hA : Continuous A) (hS : IsVIStronglyStableSolution K A a) :
    HasLocalizedVIFieldPerturbationExistence K A a := by
  obtain ⟨ha, c, hc, s, hs, δ, hδ, hExist, hPair⟩ := hS
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  intro R hR
  let r := R / 2
  let τ := min δ (r / c)
  have hr : 0 < r := half_pos hR
  have hτ : 0 < τ := lt_min hδ (div_pos hr hc)
  refine ⟨r, ⟨hr, half_lt_self hR⟩, τ, hτ, fun G hG => ?_⟩
  let W := K ∩ closedBall a r
  let P := bestApprox W
  have hWne : W.Nonempty := ⟨a, haK, mem_closedBall_self hr.le⟩
  have hWc : IsClosed W := hK.inter isClosed_closedBall
  have hWcv : Convex ℝ W := hconv.inter (convex_closedBall _ _)
  have hP := (lipschitzWith_bestApprox hWne hWc hWcv).continuous
  let H (x : E) := A x + (G (P x) - A (P x))
  have hHsmall (x : E) : ‖H x - A x‖ < τ := by
    have hx : P x ∈ W := bestApprox_mem hWne hWc hWcv x
    simpa only [H, add_sub_cancel_left] using hG.2 _ hx
  have hH : VIFieldPerturbationWithin K A a s δ H :=
    ⟨hA.add ((hG.1.comp hP).sub (hA.comp hP)), fun x _ =>
      (hHsmall x).trans_le (min_le_left _ _)⟩
  have hAA : VIFieldPerturbationWithin K A a s δ A :=
    ⟨hA, fun _ _ => by simpa only [sub_self, norm_zero] using hδ⟩
  obtain ⟨y, hy, hyS⟩ := hExist H hH
  have hya := hPair H hH A hAA y hy a (mem_ball_self hs) hyS ha
  have hyr : ‖y - a‖ < r := by
    rw [sub_self, sub_zero] at hya
    exact hya.trans_lt ((lt_div_iff₀' hc).mp ((hHsmall y).trans_le (min_le_right _ _)))
  have hyK := (isVariationalInequalitySolution_zero_zero_iff.mp hyS).1
  have hPy : P y = y := bestApprox_eq_self_of_mem hWcv
    ⟨hyK, mem_closedBall.mpr (by rw [dist_eq_norm]; exact hyr.le)⟩
  have he : H y = G y := by
    dsimp only [H]
    rw [hPy]
    abel
  refine ⟨y, mem_ball.mpr (by rwa [dist_eq_norm]), ?_⟩
  rw [isVariationalInequalitySolution_zero_zero_iff] at hyS ⊢
  rwa [← he]

set_option maxHeartbeats 1000000 in
-- The uniqueness proof combines local radii, contraction, and trajectory induction.
/-- **Theorem 7.3.3** of [facchinei2003finite]. For sufficiently small
step radii, strong stability gives a unique exact Josephy trajectory
from every sufficiently close initial point, with the stated rates. -/
theorem theorem_7_3_3 {K : Set E} {F : E → E} {a : E}
    (hK : IsClosed K) (hconv : Convex ℝ K) (hF : Continuous F)
    (hFD : ContDiffAt ℝ 1 F a) (ha : IsVIStronglyStableSolution K F a) :
    ∃ εbar > (0 : ℝ), ∀ ε > (0 : ℝ), ε ≤ εbar → ∃ δ > (0 : ℝ),
      ∀ x₀ ∈ ball a δ,
        (∃! x, algorithm_7_3_1 K F ε x₀ x) ∧
        (∀ x, algorithm_7_3_1 K F ε x₀ x → ConvergesSuperlinearly x a ∧
          ((∃ U ∈ 𝓝 a, ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ F) U) →
            ConvergesWithOrder x a 2)) := by
  let A := DGap.linearizedField F a
  have hAC : Continuous A :=
    continuous_const.add ((fderiv ℝ F a).continuous.comp (continuous_id.sub continuous_const))
  have hA : IsVIStronglyStableSolution K A a :=
    stronglyStable_linearizedField hK hconv hF hFD ha
  have hExist := hasLocalizedVIFieldPerturbationExistence_of_stronglyStable hK hconv hAC hA
  have hRates := theorem_7_3_5 hK hconv hFD (hA.isVIStableSolution hAC).1 hExist
  obtain ⟨haA, c, hc, R, hR, τ, hτ, _, hPair⟩ := hA
  let εbar := R / 4
  have hεbar : 0 < εbar := by dsimp [εbar]; positivity
  refine ⟨εbar, hεbar, fun ε hε hεle => ?_⟩
  obtain ⟨δ₀, hδ₀, hLocal⟩ := hRates ε hε
  let β := (4 * c)⁻¹
  let γ := (2 * c)⁻¹
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hβeq : c * β = 1 / 4 := by dsimp only [β]; field_simp
  have hγeq : c * γ = 1 / 2 := by dsimp only [γ]; field_simp
  have hDiff : ∀ᶠ u in 𝓝 a, ‖fderiv ℝ F u - fderiv ℝ F a‖ < γ := by
    have hC : ContinuousAt (fun u => ‖fderiv ℝ F u - fderiv ℝ F a‖) a :=
      ((hFD.continuousAt_fderiv one_ne_zero).sub
        (continuousAt_const (y := fderiv ℝ F a))).norm
    exact hC.eventually_lt continuousAt_const (by simpa only [sub_self, norm_zero] using hγ)
  have hPert := Newton.eventually_VIFieldPerturbationWithin_linearizedField
    (K := K) hFD hR hτ
  obtain ⟨s, hs, hBall⟩ := Metric.eventually_nhds_iff_ball.mp
    (hPert.and ((Newton.eventually_norm_linearizedField_anchor_le hFD hβ).and hDiff))
  let δ := min δ₀ (min εbar s)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hεbar hs)
  have hδ₀le : δ ≤ δ₀ := min_le_left _ _
  have hδε : δ ≤ εbar := (min_le_right _ _).trans (min_le_left _ _)
  have hδs : δ ≤ s := (min_le_right _ _).trans (min_le_right _ _)
  have hNear (u : E) (hu : u ∈ ball a δ) := hBall u (ball_subset_ball hδs hu)
  have hInR {u y : E} (hu : u ∈ ball a δ) (hy : y ∈ ball u ε) : y ∈ ball a R := by
    have hδR : δ + ε ≤ R := by dsimp only [εbar] at hδε hεle; linarith
    exact mem_ball.mpr ((dist_triangle y u a).trans_lt
      ((add_lt_add (mem_ball.mp hy) (mem_ball.mp hu)).trans_le (by linarith)))
  have hBase : VIFieldPerturbationWithin K A a R τ A :=
    ⟨hAC, fun _ _ => by simpa only [sub_self, norm_zero] using hτ⟩
  have hStep {u y : E} (hu : u ∈ ball a δ) (hy : y ∈ ball u ε)
      (hyS : IsVariationalInequalitySolution (DGap.linearizedField F u) 0 0 K y) :
      y ∈ ball a δ := by
    obtain ⟨hpert, hanc, hD⟩ := hNear u hu
    have hE := hPair _ hpert A hBase y (hInR hu hy) a (mem_ball_self hR) hyS haA
    rw [sub_self, sub_zero] at hE
    have hN := hE.trans (mul_le_mul_of_nonneg_left
      (Newton.norm_linearizedField_sub_le (F := F) (u := u) (a := a) (y := y)) hc.le)
    have hD' := mul_le_mul_of_nonneg_right hD.le (norm_nonneg (y - a))
    have hSmall : ‖y - a‖ ≤ (1 / 2) * ‖u - a‖ := by
      nlinarith only [hN, mul_le_mul_of_nonneg_left hD' hc.le,
        mul_le_mul_of_nonneg_left hanc hc.le, hβeq, hγeq,
        congrArg (fun t : ℝ => t * ‖u - a‖) hβeq,
        congrArg (fun t : ℝ => t * ‖y - a‖) hγeq]
    have hu' : ‖u - a‖ < δ := by simpa only [mem_ball, dist_eq_norm] using hu
    exact mem_ball.mpr (by rw [dist_eq_norm]; linarith [norm_nonneg (u - a)])
  have hUnique {u y z : E} (hu : u ∈ ball a δ) (hy : y ∈ ball u ε) (hz : z ∈ ball u ε)
      (hyS : IsVariationalInequalitySolution (DGap.linearizedField F u) 0 0 K y)
      (hzS : IsVariationalInequalitySolution (DGap.linearizedField F u) 0 0 K z) : y = z := by
    obtain ⟨hpert, _, hD⟩ := hNear u hu
    have hE := hPair _ hpert _ hpert y (hInR hu hy) z (hInR hu hz) hyS hzS
    have he : (DGap.linearizedField F u y - A y) - (DGap.linearizedField F u z - A z) =
        (fderiv ℝ F u - fderiv ℝ F a) (y - z) := by
      simp only [A, DGap.linearizedField, map_sub, sub_apply]
      abel
    rw [he] at hE
    have hL : ‖y - z‖ ≤ (1 / 2) * ‖y - z‖ :=
      hE.trans (mul_le_mul_of_nonneg_left
        (((fderiv ℝ F u - fderiv ℝ F a).le_opNorm (y - z)).trans
           (mul_le_mul_of_nonneg_right hD.le (norm_nonneg _))) hc.le) |>.trans_eq
        (by rw [← mul_assoc, hγeq])
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  refine ⟨δ, hδ, fun x₀ hx₀ => ?_⟩
  have hx₀' := ball_subset_ball hδ₀le hx₀
  have hStays (x : ℕ → E) (h : algorithm_7_3_1 K F ε x₀ x) : ∀ k, x k ∈ ball a δ := by
    intro k
    induction k with
    | zero => simpa only [h.1] using hx₀
    | succ k hk =>
      rcases h.2 k with ⟨_, he⟩ | ⟨_, hy, hyS⟩
      · simpa only [he] using hk
      · exact hStep hk hy hyS
  obtain ⟨x, hx, _⟩ := (hLocal x₀ hx₀').1
  refine ⟨⟨x, hx, fun y hy => ?_⟩, fun y hy => ?_⟩
  · funext k
    induction k with
    | zero => exact hy.1.trans hx.1.symm
    | succ k hk =>
      have hyk := hy.2 k
      have hxk := hx.2 k
      rw [hk] at hyk
      rcases hyk with ⟨hSy, hey⟩ | ⟨hyN, hyR, hyS⟩
      · rcases hxk with ⟨_, hex⟩ | ⟨hxN, _, _⟩
        · exact hey.trans hex.symm
        · exact (hxN hSy).elim
      · rcases hxk with ⟨hxS, _⟩ | ⟨_, hxR, hxS⟩
        · exact (hyN hxS).elim
        · exact hUnique (hStays x hx k) hyR hxR hyS hxS
  · exact (hLocal x₀ hx₀').2 y hy fun k => ball_subset_ball hδ₀le (hStays y hy k)

end FacchineiPang.Chapter07
