/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.LevenbergMarquardt
import Numlib.Nonlinear.Newton.SemismoothModels
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 7.5. The inexact Levenberg–Marquardt Newton method
-/

open Filter Metric Newton Set Topology

namespace FacchineiPang.Chapter07

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Algorithm 7.5.9** of [facchinei2003finite]. Each step solves the
regularized normal equations to the prescribed relative tolerance. -/
abbrev algorithm_7_5_9 (G : E → E) (U : Set E) (σ η : ℕ → ℝ) (x₀ : E)
    (x : ℕ → E) (H : ℕ → E →L[ℝ] E) (w : ℕ → E) :=
  IsLevenbergMarquardtTrajectory G (clarkeJacobianWithin G U) σ x₀ x H w ∧
    ∀ k, ‖w k‖ ≤ η k * ‖(H k).adjoint (G (x k))‖

/-- **Remark 7.5.10** of [facchinei2003finite]. Zero relative tolerances
give the exact regularized normal-equation trajectory. -/
theorem remark_7_5_10 {G : E → E} {U : Set E} {σ : ℕ → ℝ} {x₀ : E}
    {x : ℕ → E} {H : ℕ → E →L[ℝ] E} {w : ℕ → E} :
    algorithm_7_5_9 G U σ (fun _ => 0) x₀ x H w ↔
      IsLevenbergMarquardtTrajectory G (clarkeJacobianWithin G U) σ x₀ x H w ∧
        ∀ k, w k = 0 := by
  refine and_congr_right fun _ => ⟨fun h k => ?_, fun h k => by rw [h k, norm_zero, zero_mul]⟩
  exact norm_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using h k) (norm_nonneg _))

/-- **Theorem 7.5.11** and **Remark 7.5.12** of [facchinei2003finite].
The ordinary and adjoint-scaled residual tests both lead to local linear
convergence under small damping and solve tolerances. Vanishing parameters
give superlinear convergence. The stated alternative quadratic estimates
apply to the same neighborhood. -/
theorem theorem_7_5_11_and_7_5_12 {G : E → E} {U : Set E} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hG : IsSemismoothAt G a) (hroot : G a = 0)
    (hInv : ∀ A ∈ clarkeJacobianWithin G U a, Function.Injective A) :
    ∃ τ > (0 : ℝ), ∃ δ > (0 : ℝ), ball a δ ⊆ U ∧
      ∀ σ η : ℕ → ℝ, (∀ k, σ k ∈ Icc 0 τ) → (∀ k, η k ∈ Icc 0 τ) →
        ∀ x₀ ∈ ball a δ,
          (∃ x H, algorithm_7_5_9 G U σ η x₀ x H (fun _ => 0)) ∧
          ∀ x H w, IsLevenbergMarquardtTrajectory G (clarkeJacobianWithin G U) σ x₀ x H w →
            (∀ k, ‖w k‖ ≤ η k * max ‖G (x k)‖ ‖(H k).adjoint (G (x k))‖) →
            (∀ k, x k ∈ ball a δ) ∧ Tendsto x atTop (𝓝 a) ∧
            (∀ k, ‖x (k + 1) - a‖ ≤ (1 / 2) * ‖x k - a‖) ∧
            (Tendsto σ atTop (𝓝 0) → Tendsto η atTop (𝓝 0) → ConvergesSuperlinearly x a) ∧
            (IsStronglySemismoothAt G a →
              ((∃ S > (0 : ℝ), ∀ k, σ k ≤ S * ‖G (x k)‖) ∧
                (∃ R > (0 : ℝ), ∀ k, ‖w k‖ ≤ R * ‖G (x k)‖ ^ 2) ∨
              (∃ S > (0 : ℝ), ∀ k, σ k ≤ S * ‖(H k).adjoint (G (x k))‖) ∧
                (∃ R > (0 : ℝ), ∀ k, η k ≤ R * ‖(H k).adjoint (G (x k))‖)) →
              ConvergesWithOrder x a 2) := by
  obtain ⟨hM, hS, _, _, _⟩ := IsSemismoothAt.clarke_model_data hU ha hG hInv
  obtain ⟨L, W, hW, hLip⟩ := hG.1.self_of_nhds.hasBouligandDerivativeAt.1
  obtain ⟨C, hC, hnear⟩ := exists_eventually_uniformly_invertible_linearModels
    (isCompact_clarkeJacobianWithin_of_lipschitzOnWith (U := U) hW hLip)
    (upperHemicontinuousAt_clarkeJacobianWithin_of_lipschitzOnWith hW hLip) hInv
  let V := {x | ∀ A ∈ clarkeJacobianWithin G U x,
    ‖A‖ ≤ C ∧ ∀ v, ‖v‖ ≤ C * ‖A v‖}
  have hV : V ∈ 𝓝 a := by
    filter_upwards [hnear] with x hx
    intro A hA
    obtain ⟨e, he, hAn, hI⟩ := hx A hA
    refine ⟨hAn, fun v => ?_⟩
    rw [← he]
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
      ((e.symm : E →L[ℝ] E).le_opNorm (e v)).trans
        (mul_le_mul_of_nonneg_right hI (norm_nonneg _))
  obtain ⟨τ, hτ, δ, hδ, hsub, hrun⟩ := exists_levenbergMarquardtTrajectory_and_convergence
    hroot (inter_mem (hU.mem_nhds ha) hV) hW hLip hM hC hV
  refine ⟨τ, hτ, δ, hδ, hsub.trans inter_subset_left, ?_⟩
  intro σ η hσ hη x₀ hx₀
  obtain ⟨⟨x₁, H₁, h₁⟩, hr⟩ := hrun σ η hσ hη x₀ hx₀
  refine ⟨⟨x₁, H₁, h₁, fun k => by
    rw [norm_zero]
    exact mul_nonneg (hη k).1 (norm_nonneg _)⟩, ?_⟩
  intro x H w hx hw
  obtain ⟨hball, hlim, hhalf, hsuper, hquad⟩ := hr x H w hx hw
  refine ⟨hball, hlim, hhalf, hsuper, fun hg ht => ?_⟩
  rcases ht with ⟨hσb, hrb⟩ | ⟨⟨S, hSb, hσb⟩, ⟨R, hRb, hηb⟩⟩
  · exact hquad (hS hg) hσb hrb
  have hH (k : ℕ) : ‖(H k).adjoint (G (x k))‖ ≤ C * ‖G (x k)‖ := by
    refine ((H k).adjoint.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right ((hsub (hball k)).2 _ (hx.model k)).1 (norm_nonneg _)
  have hmax (k : ℕ) : max ‖G (x k)‖ ‖(H k).adjoint (G (x k))‖ ≤ (C + 1) * ‖G (x k)‖ :=
    max_le (by nlinarith [mul_nonneg hC.le (norm_nonneg (G (x k)))])
      ((hH k).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
  refine hquad (hS hg) ⟨S * C, mul_pos hSb hC, fun k => ?_⟩
    ⟨R * C * (C + 1), by positivity, fun k => ?_⟩
  · rw [mul_assoc]
    exact (hσb k).trans (mul_le_mul_of_nonneg_left (hH k) hSb.le)
  · calc
      ‖w k‖ ≤ η k * max ‖G (x k)‖ ‖(H k).adjoint (G (x k))‖ := hw k
      _ ≤ (R * (C * ‖G (x k)‖)) * ((C + 1) * ‖G (x k)‖) :=
        mul_le_mul ((hηb k).trans (mul_le_mul_of_nonneg_left (hH k) hRb.le)) (hmax k)
          ((norm_nonneg _).trans (le_max_left _ _)) (by positivity)
      _ = _ := by ring

/-- **Theorem 7.5.11** of [facchinei2003finite]. The inexact
Levenberg–Marquardt iteration converges locally at the linear,
superlinear, and quadratic rates under the respective damping and
residual bounds. -/
theorem theorem_7_5_11 {G : E → E} {U : Set E} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hG : IsSemismoothAt G a) (hroot : G a = 0)
    (hInv : ∀ A ∈ clarkeJacobianWithin G U a, Function.Injective A) :
    ∃ τ > (0 : ℝ), ∃ δ > (0 : ℝ), ball a δ ⊆ U ∧
      ∀ σ η : ℕ → ℝ, (∀ k, σ k ∈ Icc 0 τ) → (∀ k, η k ∈ Icc 0 τ) →
        ∀ x₀ ∈ ball a δ,
          (∃ x H, algorithm_7_5_9 G U σ η x₀ x H (fun _ => 0)) ∧
          ∀ x H w, algorithm_7_5_9 G U σ η x₀ x H w →
            (∀ k, x k ∈ ball a δ) ∧ Tendsto x atTop (𝓝 a) ∧
            (∀ k, ‖x (k + 1) - a‖ ≤ (1 / 2) * ‖x k - a‖) ∧
            (Tendsto σ atTop (𝓝 0) → Tendsto η atTop (𝓝 0) → ConvergesSuperlinearly x a) ∧
            (IsStronglySemismoothAt G a →
              (∃ S > (0 : ℝ), ∀ k, σ k ≤ S * ‖(H k).adjoint (G (x k))‖) →
              (∃ R > (0 : ℝ), ∀ k, η k ≤ R * ‖(H k).adjoint (G (x k))‖) →
              ConvergesWithOrder x a 2) := by
  obtain ⟨τ, hτ, δ, hδ, hsub, hr⟩ := theorem_7_5_11_and_7_5_12 hU ha hG hroot hInv
  refine ⟨τ, hτ, δ, hδ, hsub, ?_⟩
  intro σ η hσ hη x₀ hx₀
  obtain ⟨hex, hr'⟩ := hr σ η hσ hη x₀ hx₀
  refine ⟨hex, fun x H w hx => ?_⟩
  have hw (k : ℕ) : ‖w k‖ ≤ η k * max ‖G (x k)‖ ‖(H k).adjoint (G (x k))‖ :=
    (hx.2 k).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (hη k).1)
  obtain ⟨hball, hlim, hhalf, hsuper, hquad⟩ := hr' x H w hx.1 hw
  exact ⟨hball, hlim, hhalf, hsuper, fun hg hs hη' => hquad hg (Or.inr ⟨hs, hη'⟩)⟩

/-- **Remark 7.5.12** of [facchinei2003finite]. The ordinary relative residual
bound suffices for local linear and superlinear convergence. Damping of
order one and an absolute solve residual of order two suffice for the
quadratic rate under a strong model. -/
theorem remark_7_5_12 {G : E → E} {U : Set E} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hG : IsSemismoothAt G a) (hroot : G a = 0)
    (hInv : ∀ A ∈ clarkeJacobianWithin G U a, Function.Injective A) :
    ∃ τ > (0 : ℝ), ∃ δ > (0 : ℝ), ball a δ ⊆ U ∧
      ∀ σ η : ℕ → ℝ, (∀ k, σ k ∈ Icc 0 τ) → (∀ k, η k ∈ Icc 0 τ) →
        ∀ x₀ ∈ ball a δ, ∀ x H w,
          IsLevenbergMarquardtTrajectory G (clarkeJacobianWithin G U) σ x₀ x H w →
          (∀ k, ‖w k‖ ≤ η k * ‖G (x k)‖) →
          (∀ k, x k ∈ ball a δ) ∧ Tendsto x atTop (𝓝 a) ∧
          (∀ k, ‖x (k + 1) - a‖ ≤ (1 / 2) * ‖x k - a‖) ∧
          (Tendsto σ atTop (𝓝 0) → Tendsto η atTop (𝓝 0) → ConvergesSuperlinearly x a) ∧
          (IsStronglySemismoothAt G a →
            (∃ S > (0 : ℝ), ∀ k, σ k ≤ S * ‖G (x k)‖) →
            (∃ R > (0 : ℝ), ∀ k, ‖w k‖ ≤ R * ‖G (x k)‖ ^ 2) →
            ConvergesWithOrder x a 2) := by
  obtain ⟨τ, hτ, δ, hδ, hsub, hr⟩ := theorem_7_5_11_and_7_5_12 hU ha hG hroot hInv
  refine ⟨τ, hτ, δ, hδ, hsub, ?_⟩
  intro σ η hσ hη x₀ hx₀ x H w hx hw
  have hr' := (hr σ η hσ hη x₀ hx₀).2 x H w hx fun k =>
    (hw k).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (hη k).1)
  obtain ⟨hball, hlim, hhalf, hsuper, hquad⟩ := hr'
  exact ⟨hball, hlim, hhalf, hsuper, fun hg hs hw' => hquad hg (Or.inl ⟨hs, hw'⟩)⟩

end FacchineiPang.Chapter07
