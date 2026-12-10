/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section04.GapNewtonLineSearch

/-!
# A shortened Newton step on a scalar affine VI
-/

open Constrained ContinuousLinearMap Filter LineSearch Set Topology

namespace FacchineiPang.Chapter10

private def emptyInequalities : Fin 0 → ℝ → ℝ := fun j => j.elim0

private theorem emptyInequalities_feasible : inequalityFeasible emptyInequalities = univ := by
  ext t
  exact iff_of_true (fun j => j.elim0) (mem_univ t)

local notation "I" => ContinuousLinearMap.id ℝ ℝ

private theorem emptyInequalities_projectionNewtonModel (z : ℝ) :
    I ∈ projectionNewtonOperators (g := emptyInequalities)
      (fun j => j.elim0) (fun j => j.elim0) z := by
  let J : Finset (Fin 0) := ∅
  let p := bestApprox (inequalityFeasible emptyInequalities) z
  let l : EuclideanSpace ℝ J := 0
  let G := projectionNewtonMetric emptyInequalities J p l
  let T : EuclideanSpace ℝ J →ₗ[ℝ] ℝ := supportedGradientMap emptyInequalities J p
  have hI : LinearIndependent ℝ (fun j : J => gradient (emptyInequalities j) p) := by
    apply (supportedGradientMap_injective_iff _ _ _).mp
    intro u v _
    ext j
    exact j.1.elim0
  have hl : IsSupportedProjectionMultiplier emptyInequalities J z l := by
    refine ⟨fun j => j.elim0, fun j => j.1.elim0, ?_⟩
    have hp : p = z := by
      dsimp only [p]
      rw [emptyInequalities_feasible, bestApprox_eq_self_of_mem convex_univ (mem_univ z)]
    change T l = z - p
    simp [l, hp]
  let hG : G.IsCoercive := ⟨1, one_pos,
    projectionNewtonMetric_isCoerciveWith_one (fun j => j.elim0) (fun j => j.elim0) J p l hl.2.1⟩
  have hT : Function.Injective T := (supportedGradientMap_injective_iff _ _ _).mpr hI
  let A := schurProjectionOperator G hG T hT
  refine ⟨J, l, hI, hl, ?_⟩
  change I = A
  symm
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w, hw, _⟩ := schurProjectionOperator_exists_multiplier G hG T hT v
  have hGid : G = LinearMap.id := by simp [G, projectionNewtonMetric, l]
  have hw0 : w = 0 := by ext j; exact j.1.elim0
  have hApp : G (A v) = A v := congrArg (fun L : ℝ →ₗ[ℝ] ℝ => L (A v)) hGid
  change G (A v) + T w = v at hw
  rw [hApp, hw0, map_zero, add_zero] at hw
  exact hw

private theorem identity_regularizedValue {c : ℝ} (hc : 0 < c) (t : ℝ) :
    RegularizedGap.value (inequalityFeasible emptyInequalities) (c • LinearMap.id) id t =
      t ^ 2 / (2 * c) := by
  rw [emptyInequalities_feasible]
  have hI := DGap.isSymmetricCoercive_id (E := ℝ)
  rw [RegularizedGap.value_eq_objective_maximizer univ_nonempty isClosed_univ convex_univ
    (RegularizedGap.isCoercive_smul hI.isCoercive hc)
    (RegularizedGap.isSymmetric_smul hI.isSymmetric c)]
  change RegularizedGap.objective (c • LinearMap.id) id t
    (DGap.point univ_nonempty isClosed_univ convex_univ hI.isCoercive hc id t) = _
  rw [DGap.point_eq_bestApprox univ_nonempty isClosed_univ convex_univ hc,
    bestApprox_eq_self_of_mem convex_univ (mem_univ _)]
  simp only [RegularizedGap.objective, id_eq, sub_sub_cancel, smul_eq_mul,
    LinearMap.smul_apply, LinearMap.id_apply, Real.inner_apply]
  field_simp
  ring

private noncomputable def scalarDGap : ℝ → ℝ :=
  DGap.value (inequalityFeasible emptyInequalities) LinearMap.id id 1 2

private theorem scalarDGap_eq : scalarDGap = fun t : ℝ => t ^ 2 / 4 := by
  funext t
  change RegularizedGap.value (inequalityFeasible emptyInequalities)
      ((1 : ℝ) • LinearMap.id) id t -
    RegularizedGap.value (inequalityFeasible emptyInequalities)
      ((2 : ℝ) • LinearMap.id) id t = _
  rw [identity_regularizedValue one_pos, identity_regularizedValue (by norm_num : (0 : ℝ) < 2)]
  ring

private theorem scalarDGap_deriv (t : ℝ) : HasDerivAt scalarDGap (t / 2) t := by
  rw [scalarDGap_eq]
  convert (hasDerivAt_pow 2 t).div_const (4 : ℝ) using 1
  ring

private theorem scalarDGap_model (t : ℝ) :
    ((1 / 2 : ℝ) • I) ∈ DGap.gradientNewtonModels (g := emptyInequalities)
      (fun j => j.elim0) (fun j => j.elim0) id 1 2 t := by
  let D := fderiv ℝ (id : ℝ → ℝ) t
  have hD : D = I := (hasFDerivAt_id t).fderiv
  let A := DGap.regularizedGradientNewtonModel 1 D I
  let B := DGap.regularizedGradientNewtonModel 2 D I
  refine ⟨A, ⟨I, emptyInequalities_projectionNewtonModel _, rfl⟩,
    B, ⟨I, emptyInequalities_projectionNewtonModel _, rfl⟩, ?_⟩
  rw [show A = I by
    dsimp only [A]
    rw [hD, DGap.regularizedGradientNewtonModel, adjoint_id, one_smul, sub_self,
      zero_comp, add_zero]]
  apply ContinuousLinearMap.ext
  intro v
  simp only [B, hD, DGap.regularizedGradientNewtonModel, adjoint_id, add_apply, sub_apply,
    comp_apply, smul_apply, id_apply, smul_eq_mul]
  ring

private noncomputable def linearIterate (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

private theorem linearIterate_pos (k : ℕ) : 0 < linearIterate k := by
  unfold linearIterate
  positivity

private theorem linearIterate_le_one (k : ℕ) : linearIterate k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem linearIterate_next (k : ℕ) : linearIterate (k + 1) = linearIterate k / 2 := by
  simp only [linearIterate, pow_succ, div_eq_mul_inv, one_mul]

private theorem scalarDGap_forcing (t : ℝ) : -fderiv ℝ scalarDGap t (-t) = t ^ 2 / 2 := by
  rw [fderiv_eq_smul_deriv, (scalarDGap_deriv t).deriv, smul_eq_mul]
  ring

private theorem linearDGapRun :
    DGap.NewtonLineSearchRun (g := emptyInequalities) (fun j => j.elim0) (fun j => j.elim0)
      id 1 2 (1 / 4) 3 (3 / 4) linearIterate (fun k => -linearIterate k) (fun _ => 1) := by
  change GuardedNewtonArmijoRun scalarDGap _ _ _ _ _ _ _
  have hg (t : ℝ) : gradient scalarDGap t = t / 2 := by
    rw [gradient_eq_deriv', (scalarDGap_deriv t).deriv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    rw [hg]
    exact div_ne_zero (linearIterate_pos k).ne' (by norm_num)
  · intro k
    refine ⟨(1 / 2 : ℝ) • I, scalarDGap_model _, Or.inr ⟨-linearIterate k, ?_,
      Or.inl ⟨?_, rfl⟩⟩⟩
    · rw [hg, smul_apply, id_apply, smul_eq_mul]
      ring
    · rw [satisfiesNewtonDescent, scalarDGap_forcing, norm_neg, Real.norm_eq_abs,
        abs_of_pos (linearIterate_pos k)]
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      have h := mul_le_mul_of_nonneg_left (linearIterate_le_one k) (sq_nonneg (linearIterate k))
      nlinarith only [h, sq_nonneg (linearIterate k)]
  · intro k
    rw [scalarDGap_forcing]
    refine ⟨?_, ?_⟩
    · change DiniArmijo scalarDGap (3 / 4) (linearIterate k ^ 2 / 2)
        (linearIterate k) (-linearIterate k) (dyadicStep 1)
      rw [DiniArmijo, scalarDGap_eq]
      norm_num [dyadicStep, smul_eq_mul]
      ring_nf
      exact le_rfl
    · intro j hj
      by_contra! h
      have hj0 : j = 0 := by omega
      subst j
      change DiniArmijo scalarDGap (3 / 4) (linearIterate k ^ 2 / 2)
        (linearIterate k) (-linearIterate k) (dyadicStep 0) at hj
      rw [DiniArmijo, scalarDGap_eq] at hj
      norm_num [dyadicStep, smul_eq_mul] at hj
      nlinarith only [hj, sq_pos_of_pos (linearIterate_pos k)]
  · intro k
    rw [linearIterate_next]
    norm_num [dyadicStep, smul_eq_mul]
    ring

private theorem linearIterate_tendsto : Tendsto linearIterate atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)

private theorem linearIterate_not_quadratic :
    ¬ ∃ C > (0 : ℝ), ∀ᶠ k in atTop, ‖linearIterate (k + 1)‖ ≤ C * ‖linearIterate k‖ ^ 2 := by
  rintro ⟨C, hC, h⟩
  have hlim : Tendsto (fun k => C * linearIterate k) atTop (𝓝 0) := by
    simpa only [mul_zero] using linearIterate_tendsto.const_mul C
  have he : ∀ᶠ k in atTop, C * linearIterate k < 1 / 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨k, hk, hlt⟩ := (h.and he).exists
  rw [Real.norm_eq_abs, abs_of_pos (linearIterate_pos (k + 1)), linearIterate_next,
    Real.norm_eq_abs, abs_of_pos (linearIterate_pos k)] at hk
  have hn := mul_lt_mul_of_pos_right hlt (linearIterate_pos k)
  nlinarith only [hk, hn]

/-- The quadratic rate in **Corollary 10.4.10** of [facchinei2003finite]
fails for the allowed Armijo parameter 3/4. With the identity field on the
whole line and weights 1 and 2, the source run halves every iterate. The
spectral bound holds and the limit is the unique VI solution. -/
theorem corollary_10_4_10_counterexample :
    ∃ (g : Fin 0 → ℝ → ℝ) (hg : ∀ j, ContDiff ℝ 2 (g j))
      (hcv : ∀ j, ConvexOn ℝ univ (g j)) (x d : ℕ → ℝ) (i : ℕ → ℕ),
      inequalityFeasible g = univ ∧
      (1 : ℝ) + (2 : ℝ)⁻¹ * ‖I‖ ^ 2 < 2 ∧
      (∀ z, IsVariationalInequalitySolution (id : ℝ → ℝ) 0 0 (inequalityFeasible g) z ↔ z = 0) ∧
      DGap.NewtonLineSearchRun hg hcv id 1 2 (1 / 4) 3 (3 / 4) x d i ∧
      Tendsto x atTop (𝓝 0) ∧
      (∀ k, x (k + 1) = x k / 2) ∧
      ¬ ∃ C > (0 : ℝ), ∀ᶠ k in atTop, ‖x (k + 1)‖ ≤ C * ‖x k‖ ^ 2 := by
  refine ⟨emptyInequalities, fun j => j.elim0, fun j => j.elim0, linearIterate,
    fun k => -linearIterate k, fun _ => 1, emptyInequalities_feasible, ?_, ?_,
    linearDGapRun, linearIterate_tendsto, linearIterate_next, linearIterate_not_quadratic⟩
  · norm_num [ContinuousLinearMap.norm_id]
  · intro z
    rw [emptyInequalities_feasible, isVariationalInequalitySolution_zero_zero_iff]
    constructor
    · intro hz
      have he := hz.2 0 (mem_univ 0)
      simp only [id_eq, zero_sub, inner_neg_right, Real.inner_apply] at he
      apply sq_eq_zero_iff.mp
      nlinarith only [he, sq_nonneg z]
    · rintro rfl
      exact ⟨mem_univ _, fun t _ => by simp⟩

end FacchineiPang.Chapter10
