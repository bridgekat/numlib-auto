/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Numlib.Nonlinear.Newton.LinearInverseBounds
import Numlib.Nonlinear.Newton.LinearApproximation
import Numlib.Nonlinear.Newton.UniformModelRemainder
import Numlib.Nonlinear.Order

/-!
# Regularized normal equations for an inexact Newton model
-/

open Filter Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace Newton

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {G : E → E} {T : E → Set (E →L[ℝ] E)} {a : E}

/-- The regularized normal operator of a linear Newton model. -/
noncomputable def regularizedNormal (A : E →L[ℝ] E) (σ : ℝ) : E →L[ℝ] E :=
  A.adjoint.comp A + σ • ContinuousLinearMap.id ℝ E

/-- A lower bound on a linear model gives an inverse estimate for every
nonnegatively regularized normal operator. -/
theorem norm_le_mul_norm_regularizedNormal {A : E →L[ℝ] E} {C σ : ℝ}
    (hσ : 0 ≤ σ) (hA : ∀ v, ‖v‖ ≤ C * ‖A v‖) (v : E) :
    ‖v‖ ≤ C ^ 2 * ‖regularizedNormal A σ v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hA2 : ‖v‖ ^ 2 ≤ C ^ 2 * ‖A v‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hA v) 2
  have hinner : ⟪v, regularizedNormal A σ v⟫ = ‖A v‖ ^ 2 + σ * ‖v‖ ^ 2 := by
    simp only [regularizedNormal, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_add_right, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hb : ‖A v‖ ^ 2 ≤ ‖v‖ * ‖regularizedNormal A σ v‖ := by
    calc
      ‖A v‖ ^ 2 ≤ ⟪v, regularizedNormal A σ v⟫ := by
        rw [hinner]
        exact le_add_of_nonneg_right (mul_nonneg hσ (sq_nonneg _))
      _ ≤ _ := real_inner_le_norm _ _
  have h := hA2.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg C))
  rw [pow_two (‖v‖), mul_left_comm] at h
  exact (mul_le_mul_iff_right₀ hv').mp h

/-- Error estimate for a single regularized Newton step with an absolute
linear solve residual. -/
theorem norm_next_sub_le_of_regularizedNormal_step
    {A : E →L[ℝ] E} {x y w : E} {C σ : ℝ}
    (hroot : G a = 0) (hσ : 0 ≤ σ)
    (hA : ‖A‖ ≤ C) (hInv : ∀ v, ‖v‖ ≤ C * ‖A v‖)
    (hEq : regularizedNormal A σ (y - x) = -A.adjoint (G x) + w) :
    ‖y - a‖ ≤ C ^ 2 * (C * ‖G x + A (a - x) - G a‖ + σ * ‖x - a‖ + ‖w‖) := by
  let B := G x + A (a - x) - G a
  have hsplit : regularizedNormal A σ (y - a) =
      -(A.adjoint B) + σ • (x - a) + w := by
    rw [show y - a = (y - x) + (x - a) by abel, map_add, hEq]
    simp only [B, hroot, sub_zero, regularizedNormal, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_add, map_sub, smul_sub]
    abel
  have hnorm : ‖A.adjoint B‖ ≤ C * ‖B‖ := by
    apply (A.adjoint.le_opNorm B).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  apply (norm_le_mul_norm_regularizedNormal hσ hInv (y - a)).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
  rw [hsplit]
  calc
    _ ≤ ‖-(A.adjoint B) + σ • (x - a)‖ + ‖w‖ := norm_add_le _ _
    _ ≤ ‖-(A.adjoint B)‖ + ‖σ • (x - a)‖ + ‖w‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg hσ]; gcongr

/-- A full regularized least-squares Newton trajectory with its selected
linear models and solve residuals recorded. -/
structure IsLevenbergMarquardtTrajectory (G : E → E) (T : E → Set (E →L[ℝ] E))
    (σ : ℕ → ℝ) (x₀ : E) (x : ℕ → E) (A : ℕ → E →L[ℝ] E) (w : ℕ → E) : Prop where
  initial : x 0 = x₀
  model : ∀ k, A k ∈ T (x k)
  equation : ∀ k, regularizedNormal (A k) (σ k) (x (k + 1) - x k) =
    -(A k).adjoint (G (x k)) + w k

private theorem exists_steps_seq {S V : Type*} {P : ℕ → S → S → V → Prop}
    (h : ∀ k x, ∃ y v, P k x y v) (x₀ : S) :
    ∃ (x : ℕ → S) (v : ℕ → V), x 0 = x₀ ∧ ∀ k, P k (x k) (x (k + 1)) (v k) := by
  classical
  choose f g hfg using h
  let x : ℕ → S := Nat.rec x₀ f
  refine ⟨x, fun k => g k (x k), rfl, fun k => ?_⟩
  change P k (x k) (f k (x k)) (g k (x k))
  exact hfg k (x k)

set_option maxHeartbeats 600000 in
-- The bounded-step construction also gives the three convergence rates.
/-- Small damping and relative solve residuals imply local contraction.
Vanishing damping and residual coefficients give superlinear convergence,
and errors of order two give quadratic convergence. The factor multiplying
the relative residual can be either one or the adjoint norm. -/
theorem exists_levenbergMarquardtTrajectory_and_convergence
    (hroot : G a = 0) {U W : Set E} (hU : U ∈ 𝓝 a) (hW : W ∈ 𝓝 a)
    {L : NNReal} (hLip : LipschitzOnWith L G W)
    (hM : ApproximationAt G (fun x => (fun A : E →L[ℝ] E => (A : E → E)) '' T x) a)
    {C : ℝ} (hC : 0 < C)
    (hreg : ∀ᶠ x in 𝓝 a, ∀ A ∈ T x, ‖A‖ ≤ C ∧ ∀ v, ‖v‖ ≤ C * ‖A v‖) :
    ∃ τ > (0 : ℝ), ∃ δ > (0 : ℝ), ball a δ ⊆ U ∧
      ∀ σ η : ℕ → ℝ, (∀ k, σ k ∈ Icc 0 τ) → (∀ k, η k ∈ Icc 0 τ) →
        ∀ x₀ ∈ ball a δ,
          (∃ x A, IsLevenbergMarquardtTrajectory G T σ x₀ x A (fun _ => 0)) ∧
          ∀ x A w, IsLevenbergMarquardtTrajectory G T σ x₀ x A w →
            (∀ k, ‖w k‖ ≤ η k * max ‖G (x k)‖ ‖(A k).adjoint (G (x k))‖) →
            (∀ k, x k ∈ ball a δ) ∧ Tendsto x atTop (𝓝 a) ∧
            (∀ k, ‖x (k + 1) - a‖ ≤ (1 / 2) * ‖x k - a‖) ∧
            (Tendsto σ atTop (𝓝 0) → Tendsto η atTop (𝓝 0) → ConvergesSuperlinearly x a) ∧
            (StrongApproximationAt G (fun x => (fun A : E →L[ℝ] E => (A : E → E)) '' T x) a →
              (∃ S > (0 : ℝ), ∀ k, σ k ≤ S * ‖G (x k)‖) →
              (∃ R > (0 : ℝ), ∀ k, ‖w k‖ ≤ R * ‖G (x k)‖ ^ 2) →
              ConvergesWithOrder x a 2) := by
  obtain ⟨μ, hμ, hμ0, hμnon, hrem⟩ := hM
  let D := (C + 1) * ((L : ℝ) + 1)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hD' : (C + 1) * (L : ℝ) ≤ D :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  let τ := 1 / (8 * C ^ 2 * (D + 1))
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hτe : C ^ 2 * (τ + τ * D) = 1 / 8 := by
    dsimp only [τ]
    field_simp [hC.ne', show D + 1 ≠ 0 by positivity]
    ring
  have hμlim : Tendsto (fun x : E => μ ‖x - a‖) (𝓝 a) (𝓝 0) := by
    have hc : Tendsto (fun x : E => ‖x - a‖) (𝓝 a) (𝓝 (0 : ℝ)) := by
      have hcont : Continuous (fun x : E => ‖x - a‖) :=
        (continuous_id.sub continuous_const).norm
      simpa only [sub_self, norm_zero] using hcont.tendsto a
    have he := hμ.tendsto.comp hc
    rw [hμ0] at he
    exact he
  have hsmall : ∀ᶠ x in 𝓝 a, C ^ 2 * (C * μ ‖x - a‖) < 1 / 8 := by
    have ht : Tendsto (fun x : E => C ^ 2 * (C * μ ‖x - a‖)) (𝓝 a) (𝓝 0) := by
      simpa only [mul_zero] using (hμlim.const_mul C).const_mul (C ^ 2)
    exact ht.eventually (gt_mem_nhds (by norm_num))
  have hU' : ∀ᶠ x in 𝓝 a, x ∈ U := hU
  have hW' : ∀ᶠ x in 𝓝 a, x ∈ W := hW
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff_ball.mp
    (hU'.and (hW'.and (hrem.and (hreg.and hsmall))))
  refine ⟨τ, hτ, δ, hδ, fun x hx => (hlocal x hx).1, ?_⟩
  intro σ η hσ hη x₀ hx₀
  have hnorm (x : E) (hx : x ∈ ball a δ) : ‖G x‖ ≤ (L : ℝ) * ‖x - a‖ := by
    simpa only [hroot, sub_zero] using hLip.norm_sub_le
      (hlocal x hx).2.1 (mem_of_mem_nhds hW)
  have hrate (k : ℕ) {x y w : E} (hx : x ∈ ball a δ) {A : E →L[ℝ] E}
      (hA : A ∈ T x)
      (heq : regularizedNormal A (σ k) (y - x) = -A.adjoint (G x) + w)
      (hw : ‖w‖ ≤ η k * max ‖G x‖ ‖A.adjoint (G x)‖) :
      ‖y - a‖ ≤ (C ^ 2 * (C * μ ‖x - a‖ + σ k + η k * D)) * ‖x - a‖ := by
    obtain ⟨_, _, hb, hreg', _⟩ := hlocal x hx
    have hm := (hb.2 _ (mem_image_of_mem _ hA)).2
    obtain ⟨hAn, hAi⟩ := hreg' A hA
    have hwt : ‖w‖ ≤ η k * (D * ‖x - a‖) := by
      apply hw.trans
      refine mul_le_mul_of_nonneg_left ?_ (hη k).1
      have hop : ‖A.adjoint (G x)‖ ≤ C * ‖G x‖ := by
        exact (A.adjoint.le_opNorm _).trans (by
          rw [ContinuousLinearMap.adjoint.norm_map]
          exact mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
      calc
        _ ≤ (C + 1) * ‖G x‖ := max_le
          (by nlinarith [mul_nonneg hC.le (norm_nonneg (G x))])
          (hop.trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
        _ ≤ (C + 1) * ((L : ℝ) * ‖x - a‖) :=
          mul_le_mul_of_nonneg_left (hnorm x hx) (by positivity)
        _ = ((C + 1) * (L : ℝ)) * ‖x - a‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hD' (norm_nonneg _)
    refine (norm_next_sub_le_of_regularizedNormal_step hroot (hσ k).1 hAn hAi heq).trans ?_
    calc
      _ ≤ C ^ 2 * (C * (μ ‖x - a‖ * ‖x - a‖) + σ k * ‖x - a‖ +
          η k * (D * ‖x - a‖)) := by gcongr
      _ = _ := by ring
  have hhalf (k : ℕ) {x y w : E} (hx : x ∈ ball a δ) {A : E →L[ℝ] E}
      (hA : A ∈ T x)
      (heq : regularizedNormal A (σ k) (y - x) = -A.adjoint (G x) + w)
      (hw : ‖w‖ ≤ η k * max ‖G x‖ ‖A.adjoint (G x)‖) :
      ‖y - a‖ ≤ (1 / 2) * ‖x - a‖ := by
    apply (hrate k hx hA heq hw).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hb : C ^ 2 * (σ k + η k * D) ≤ 1 / 8 := by
      rw [← hτe]
      gcongr
      · exact (hσ k).2
      · exact (hη k).2
    have hs := (hlocal x hx).2.2.2.2
    rw [add_assoc, mul_add]
    linarith only [hb, hs]
  have hnext (x y : E) (hx : x ∈ ball a δ)
      (hy : ‖y - a‖ ≤ (1 / 2) * ‖x - a‖) : y ∈ ball a δ := by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    exact (hy.trans (mul_le_of_le_one_left (norm_nonneg _) (by norm_num))).trans_lt hx
  constructor
  · classical
    have hstep (k : ℕ) (x : ball a δ) :
        ∃ (y : ball a δ) (A : E →L[ℝ] E), A ∈ T x ∧
          regularizedNormal A (σ k) ((y : E) - x) = -A.adjoint (G x) := by
      obtain ⟨_, _, hB, hreg', _⟩ := hlocal x x.property
      obtain ⟨f, hf⟩ := hB.1
      obtain ⟨A, hA, _⟩ := hf
      obtain ⟨_, hAi⟩ := hreg' A hA
      let N := regularizedNormal A (σ k)
      have hinj : Function.Injective N := LinearMap.ker_eq_bot.mp (by
        rw [LinearMap.ker_eq_bot']
        intro v hv
        exact norm_eq_zero.mp (le_antisymm
          ((norm_le_mul_norm_regularizedNormal (hσ k).1 hAi v).trans_eq
            (by change N v = 0 at hv; rw [hv, norm_zero, mul_zero])) (norm_nonneg _)))
      let e := (LinearEquiv.ofInjectiveEndo N.toLinearMap hinj).toContinuousLinearEquiv
      let y := (x : E) + e.symm (-A.adjoint (G x))
      have hy : N (y - x) = -A.adjoint (G x) := by
        dsimp only [y]
        rw [add_sub_cancel_left]
        exact e.apply_symm_apply _
      have he : N (y - x) = -A.adjoint (G x) + 0 := by rw [add_zero]; exact hy
      have hmax : 0 ≤ max ‖G x‖ ‖A.adjoint (G x)‖ :=
        (norm_nonneg _).trans (le_max_left _ _)
      have hy' := hhalf k x.property hA he
        (by rw [norm_zero]; exact mul_nonneg (hη k).1 hmax)
      exact ⟨⟨y, hnext x y x.property hy'⟩, A, hA, hy⟩
    obtain ⟨X, M, hX0, hXM⟩ := exists_steps_seq hstep ⟨x₀, hx₀⟩
    let x (k : ℕ) : E := (X k).val
    refine ⟨x, M, ?_⟩
    constructor
    · exact congrArg Subtype.val hX0
    · intro k
      exact (hXM k).1
    · intro k
      exact (hXM k).2.trans (add_zero _).symm
  · intro x A w hx hw
    have hball (k : ℕ) : x k ∈ ball a δ := by
      induction k with
      | zero => simpa only [hx.initial] using hx₀
      | succ k ih =>
          exact hnext _ _ ih (hhalf k ih (hx.model k) (hx.equation k) (hw k))
    have hhalf' (k : ℕ) : ‖x (k + 1) - a‖ ≤ (1 / 2) * ‖x k - a‖ :=
      hhalf k (hball k) (hx.model k) (hx.equation k) (hw k)
    have hxlim := tendsto_of_eventually_norm_sub_succ_le (C := 1 / 2) (by norm_num)
      (Eventually.of_forall hhalf')
    refine ⟨hball, hxlim, hhalf', ?_, ?_⟩
    · intro hs hηlim
      refine ⟨fun k => C ^ 2 * (C * μ ‖x k - a‖ + σ k + η k * D), ?_,
        fun k => hrate k (hball k) (hx.model k) (hx.equation k) (hw k)⟩
      simpa only [mul_zero, zero_mul, add_zero, Function.comp_apply] using
        ((((hμlim.comp hxlim).const_mul C).add hs).add (hηlim.mul_const D)).const_mul (C ^ 2)
    · rintro ⟨B, hB, hquad⟩ ⟨S, hS, hsb⟩ ⟨R, hR, hrb⟩
      refine ⟨hxlim, C ^ 2 * (C * B + S * ↑L + R * (↑L) ^ 2), by positivity, ?_⟩
      filter_upwards [hxlim.eventually hquad] with k hk
      obtain ⟨hAn, hAi⟩ := (hlocal _ (hball k)).2.2.2.1 _ (hx.model k)
      have he := norm_next_sub_le_of_regularizedNormal_step hroot (hσ k).1 hAn hAi
        (hx.equation k)
      have hb := (hk.2 _ (mem_image_of_mem _ (hx.model k))).2
      have hs := (hsb k).trans (mul_le_mul_of_nonneg_left (hnorm _ (hball k)) hS.le)
      have hr' := (hrb k).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hnorm _ (hball k)) 2) hR.le)
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      refine he.trans ?_
      calc
        _ ≤ C ^ 2 * (C * (B * ‖x k - a‖ ^ 2) + (S * ((L : ℝ) * ‖x k - a‖)) *
            ‖x k - a‖ + R * ((L : ℝ) * ‖x k - a‖) ^ 2) := by gcongr
        _ = _ := by ring

end Newton
