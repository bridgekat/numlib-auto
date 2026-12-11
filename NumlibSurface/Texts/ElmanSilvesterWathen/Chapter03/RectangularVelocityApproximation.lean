/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section05
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section02

/-!
# Elman, Silvester and Wathen, Chapter 3: Fitted rectangular velocity approximation

Apply the scalar interpolation estimates to both velocity components. The full velocity norm
combines the energy and volume errors. This material accompanies Chapter 3 of [elman2014finite].
-/

open MeasureTheory Set SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

open Chapter01

local notation "V" => FlowSpace 2

/-- Componentwise interpolation by the conforming physical rectangular
$Q_1$ nodal functions. -/
def stokesRectangleQ1VelocityInterpolant {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (v : Fin 2 → V → ℝ) : StokesVelocity Ω :=
  WithLp.toLp 2 fun k => M.q1Interp (v k)

/-- The fitted rectangular $Q_1$ Stokes velocity interpolant is first-order
in the full velocity norm for componentwise $H^2$ velocities. On meshes
with a fixed upper bound on $h$, the second-order volume error has the same rate. -/
theorem exists_stokesRectangleQ1VelocityInterpolant_error_le_of_meshSize_le
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (u : Fin 2 → SobolevEuclidean 2 2 2 Ω)
      (v : Fin 2 → V → ℝ),
      (∀ k, fn (u k) =ᵐ[volume.restrict (Ω : Set V)] v k) →
      (∀ k, ContinuousOn (v k) (closure (Ω : Set V))) →
      ∀ β : ℝ, 1 ≤ β → M.meshSize ≤ L → (∀ i, (M.cells i).aspect ≤ β) →
      ‖stokesVelocityOfH2 Ω u - stokesRectangleQ1VelocityInterpolant M v‖ ≤
        C * β * M.meshSize * Real.sqrt (∑ k : Fin 2, poissonHessianSq (u k)) := by
  obtain ⟨A, hA, hgrad⟩ := poissonQ1Interpolation_gradNorm_le
  obtain ⟨B, hB, hvol⟩ := poissonQ1Interpolation_L2_le
  let C := A + B * L + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω I _ _ M u v hur hcont β hβ hmesh haspect
  let h := M.meshSize
  have hh : 0 ≤ h := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)
  let β₀ := zero_le_one.trans hβ
  let e : StokesVelocity Ω := stokesVelocityOfH2 Ω u - stokesRectangleQ1VelocityInterpolant M v
  have he (k : Fin 2) : e k = poissonH2ToH1 (u k) - M.q1Interp (v k) := rfl
  have hcomp (k : Fin 2) : ‖e k‖ ≤ C * β * h * Real.sqrt (poissonHessianSq (u k)) := by
    let g := gradNorm (e k)
    let m := ‖fnL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume (e k)‖
    let H := Real.sqrt (poissonHessianSq (u k))
    have hg : g ≤ A * β * h * H := by
      unfold g
      rw [he]
      exact hgrad M.toPoissonRectanglePartition (u k) (v k) (hur k) (hcont k)
        (M.q1Interp (v k)) (M.fn_q1Interp_on_cell (v k)) β h β₀ hh haspect M.size_le_meshSize
    have hm : m ≤ B * h ^ 2 * H := by
      unfold m
      rw [he]
      exact hvol M.toPoissonRectanglePartition (u k) (v k) (hur k) (hcont k)
        (M.q1Interp (v k)) (M.fn_q1Interp_on_cell (v k)) h M.size_le_meshSize
    have hsq : ‖e k‖ ^ 2 = m ^ 2 + g ^ 2 := definition_1_4 (e k)
    have hmg : ‖e k‖ ≤ m + g := by
      apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (gradNorm_nonneg _))).mp
      rw [hsq]
      nlinarith only [mul_nonneg (show 0 ≤ m from norm_nonneg _)
        (show 0 ≤ g from gradNorm_nonneg _)]
    have hb : B * h ^ 2 * H ≤ B * L * β * h * H := by
      have h₂ : h ^ 2 ≤ L * (β * h) := by
        rw [pow_two]
        exact mul_le_mul hmesh (le_mul_of_one_le_left hh hβ) hh hL
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₂ hB) (Real.sqrt_nonneg _)
    refine (hmg.trans (add_le_add (hm.trans hb) hg)).trans ?_
    calc
      _ = (A + B * L) * β * h * H := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) β₀) hh)
          (Real.sqrt_nonneg _)
  change ‖e‖ ≤ C * β * h * Real.sqrt _
  have hH (k : Fin 2) : 0 ≤ poissonHessianSq (u k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg ‖e k‖)]
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun k _ => hH k), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  simpa only [mul_pow, Real.sq_sqrt (hH k)] using
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hcomp k)

/-- The fitted rectangular $Q_1$ Stokes velocity interpolant is first-order
in the full velocity norm for componentwise $H^2$ velocities. On meshes
with $h\le1$, the separate second-order volume error obeys the same bound. -/
theorem exists_stokesRectangleQ1VelocityInterpolant_error_le :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (u : Fin 2 → SobolevEuclidean 2 2 2 Ω)
      (v : Fin 2 → V → ℝ),
      (∀ k, fn (u k) =ᵐ[volume.restrict (Ω : Set V)] v k) →
      (∀ k, ContinuousOn (v k) (closure (Ω : Set V))) →
      ∀ β : ℝ, 1 ≤ β → M.meshSize ≤ 1 → (∀ i, (M.cells i).aspect ≤ β) →
      ‖stokesVelocityOfH2 Ω u - stokesRectangleQ1VelocityInterpolant M v‖ ≤
        C * β * M.meshSize * Real.sqrt (∑ k : Fin 2, poissonHessianSq (u k)) := by
  exact exists_stokesRectangleQ1VelocityInterpolant_error_le_of_meshSize_le zero_le_one

end
end ElmanSilvesterWathen.Chapter03
