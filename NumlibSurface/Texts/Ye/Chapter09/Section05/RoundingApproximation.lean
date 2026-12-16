/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import NumlibSurface.Texts.Ye.Chapter09.Section05.ArcsineCovariance
import NumlibSurface.Texts.Ye.Chapter09.Section05.SphericalCorrelation

/-!
# Ye, Section 9.5.2: The spherical rounding approximation

The arcsine formula gives the expected quadratic objective of the rounded
vector. The relaxed extrema bound this expectation and yield the source's
cross-gap and relative-error estimates.

## Deviations from the source

* **Theorem 9.32** (correction). A positive definite feasible matrix need not exist, see
  `Ye.theorem_9_32_posDef_counterexample`; its existence is assumed. See `Ye.theorem_9_32`.
* **Theorem 9.35** (reading). $\hat x$ is generated from a Gram factor of an optimal relaxation
  matrix, and $q < \bar q$ is assumed. See `Ye.theorem_9_35`.
-/

open Filter MeasureTheory Set Metric
open scoped Real InnerProductSpace

namespace Ye

private theorem sign_norm (x : ℝ) : ‖quadraticBoxSign x‖ = 1 := by
  unfold quadraticBoxSign
  split_ifs <;> norm_num

section RoundingCovariance

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private theorem quadraticBoxRoundedMoment (V : Matrix n n ℝ) (i j : n) :
    (∫ x, quadraticBoxRoundedPoint V x.val.ofLp i * quadraticBoxRoundedPoint V x.val.ofLp j
      ∂quadraticBoxSphericalLaw n) =
      quadraticBoxArcsineCovariance (Vᵀ * V) i j := by
  let v (k : n) : EuclideanSpace ℝ n := WithLp.toLp 2 (fun r ↦ V r k)
  let X := Vᵀ * V
  have hinner (k l : n) : ⟪v k, v l⟫_ℝ = X k l := by
    simp [v, X, PiLp.inner_apply, Matrix.mul_apply, transpose_apply, mul_comm]
  have hv (k : n) : ‖v k‖ = Real.sqrt (X k k) := by
    rw [← hinner k k, real_inner_self_eq_norm_mul_norm, Real.sqrt_mul_self (norm_nonneg _)]
  have hproj (k : n) (x : sphere (0 : EuclideanSpace ℝ n) 1) :
      ⟪v k, x.val⟫_ℝ = (Vᵀ *ᵥ x.val.ofLp) k := by
    simp [v, PiLp.inner_apply, Matrix.mulVec, transpose_apply, dotProduct, mul_comm]
  have hpoint (k : n) (x : sphere (0 : EuclideanSpace ℝ n) 1) :
      quadraticBoxRoundedPoint V x.val.ofLp k = ‖v k‖ * quadraticBoxSign ⟪v k, x.val⟫_ℝ := by
    rw [quadraticBoxRoundedPoint, hv, hproj]
  simp_rw [hpoint]
  change _ = quadraticBoxArcsineCovariance X i j
  rw [quadraticBoxArcsineCovariance_apply, ← hv, ← hv]
  by_cases hi : ‖v i‖ = 0
  · simp [hi]
  by_cases hj : ‖v j‖ = 0
  · simp [hj]
  have hcor : quadraticBoxCorrelation X i j = ⟪v i, v j⟫_ℝ / (‖v i‖ * ‖v j‖) := by
    rw [quadraticBoxCorrelation_apply, ← hv, ← hv, hinner, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  simp_rw [show ∀ a b c d : ℝ, (a * b) * (c * d) = (a * c) * (b * d) by
    intro a b c d; ring]
  rw [integral_const_mul, quadraticBoxSphericalLaw_signCorrelation hi hj, hcor]
  ring

/-- **Theorem 9.32** of [ye1997interior], expectation identity. The expected
objective of spherical sign rounding equals the Frobenius pairing with the
arcsine covariance of the Gram matrix. -/
theorem quadraticBoxRoundedObjective_eq_matrixInner_arcsine (Q V : Matrix n n ℝ) :
    quadraticBoxRoundedObjective (quadraticBoxSphericalLaw n) (fun x ↦ x.val.ofLp) Q V =
      matrixInner Q (quadraticBoxArcsineCovariance (Vᵀ * V)) := by
  let Ω := sphere (0 : EuclideanSpace ℝ n) 1
  let μ := quadraticBoxSphericalLaw n
  let R (x : Ω) := quadraticBoxRoundedPoint V x.val.ofLp
  have hu : Measurable (fun x : Ω ↦ x.val.ofLp) := by
    apply Measurable.of_eval
    intro j
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : n ↦ ℝ) j).continuous.measurable.comp
      measurable_subtypeVal
  have hR : Measurable R := (measurable_quadraticBoxRoundedPoint V).comp hu
  have hi (i j : n) : Integrable (fun x ↦ R x i * R x j) μ := by
    have hm : Measurable (fun x ↦ R x i * R x j) :=
      ((measurable_pi_apply i).comp hR).mul ((measurable_pi_apply j).comp hR)
    refine Integrable.of_bound hm.aestronglyMeasurable
      (Real.sqrt ((Vᵀ * V) i i) * Real.sqrt ((Vᵀ * V) j j)) (Filter.Eventually.of_forall ?_)
    intro x
    simp only [R, quadraticBoxRoundedPoint, norm_mul, sign_norm, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), le_refl]
  have hobj (x : n → ℝ) : x ⬝ᵥ (Q *ᵥ x) = ∑ i, ∑ j, Q i j * (x i * x j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hF (Z : Matrix n n ℝ) : matrixInner Q Z = ∑ i, ∑ j, Q i j * Z i j := by
    change (∑ i, ∑ j, Q j i * Z j i) = _
    exact Finset.sum_comm
  change (∫ x, R x ⬝ᵥ (Q *ᵥ R x) ∂μ) = _
  simp_rw [hobj, hF]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hi i j).const_mul (Q i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    exact congrArg (Q i j * ·) (quadraticBoxRoundedMoment V i j)
  · exact fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hi i j).const_mul (Q i j)

end RoundingCovariance

section Approximation

open Matrix
open scoped MatrixOrder Topology

variable {m n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

omit [DecidableEq n] [Nonempty n] in
private theorem quadraticBoxSphericalLaw_direction_measurable :
    Measurable (fun x : sphere (0 : EuclideanSpace ℝ n) 1 ↦ x.val.ofLp) := by
  apply Measurable.of_eval
  intro j
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : n ↦ ℝ) j).continuous.measurable.comp
    measurable_subtypeVal

private theorem quadraticBoxArcsine_covariance_lower {A : Matrix m n ℝ} {b : m → ℝ}
    {X : Matrix n n ℝ} (hX : X ∈ quadraticBoxRelaxation A b) (Q : Matrix n n ℝ) :
    quadraticBoxValue A b Q ≤ matrixInner Q (quadraticBoxArcsineCovariance X) := by
  obtain ⟨V, hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.1.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hV
  rw [hV, ← quadraticBoxRoundedObjective_eq_matrixInner_arcsine]
  exact integral_quadraticBoxRoundedObjective_ge quadraticBoxSphericalLaw_direction_measurable
    (hV ▸ hX)

private theorem quadraticBoxArcsine_covariance_attains {A : Matrix m n ℝ} {b : m → ℝ}
    (hfeas : (quadraticBoxFeasible A b).Nonempty) (Q : Matrix n n ℝ) :
    ∃ X ∈ quadraticBoxRelaxation A b,
      matrixInner Q (quadraticBoxArcsineCovariance X) = quadraticBoxValue A b Q := by
  obtain ⟨V, hV, _, hval⟩ := lemma_9_30 hfeas Q
  exact ⟨Vᵀ * V, hV, quadraticBoxRoundedObjective_eq_matrixInner_arcsine Q V ▸ hval⟩

omit [DecidableEq n] [Nonempty n] in
private theorem quadraticBoxRelaxation_posDef_mix {A : Matrix m n ℝ} {b : m → ℝ}
    {X Y : Matrix n n ℝ} (hX : X ∈ quadraticBoxRelaxation A b)
    (hY : Y ∈ quadraticBoxRelaxation A b) (hYpos : Y.PosDef) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - t) • X + t • Y ∈ {W | W ∈ quadraticBoxRelaxation A b ∧ W.PosDef} := by
  have hp : ((1 - t) • X + t • Y).PosDef :=
    (hYpos.smul ht.1).posSemidef_add (hX.1.smul (sub_nonneg.mpr ht.2.le))
  refine ⟨⟨hp.posSemidef, ?_, ?_⟩, hp⟩
  · intro j
    change (1 - t) * X j j + t * Y j j ≤ 1
    have hx : X j j ≤ 1 := hX.2.1 j
    have hy : Y j j ≤ 1 := hY.2.1 j
    have h := add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2.le))
      (mul_le_mul_of_nonneg_left hy ht.1.le)
    linarith only [h]
  · rw [diag_add, diag_smul, diag_smul, mulVec_add, mulVec_smul, mulVec_smul, hX.2.2, hY.2.2,
      ← add_smul, sub_add_cancel, one_smul]

/-- **Theorem 9.32** of [ye1997interior]. The infimum of the arcsine objective over positive
definite relaxation matrices is the original quadratic minimum.

**Correction.** The source takes the infimum over positive definite feasible matrices without
assuming that one exists. A feasible quadratic problem can have no positive definite relaxation
matrix, see `Ye.theorem_9_32_posDef_counterexample`, and then the infimum is over the empty set
and the printed equality fails. The declaration assumes a positive definite feasible matrix. Under
that hypothesis the positive definite matrices are dense in the relaxed feasible set, and the
arcsine objective is continuous there. -/
theorem theorem_9_32 {A : Matrix m n ℝ} {b : m → ℝ}
    (hfeas : (quadraticBoxFeasible A b).Nonempty)
    (hpd : ∃ Y ∈ quadraticBoxRelaxation A b, Y.PosDef) (Q : Matrix n n ℝ) :
    IsGLB ((fun X ↦ matrixInner Q (quadraticBoxArcsineCovariance X)) ''
      {X | X ∈ quadraticBoxRelaxation A b ∧ X.PosDef}) (quadraticBoxValue A b Q) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact quadraticBoxArcsine_covariance_lower hX.1 Q
  · intro l hl
    obtain ⟨X, hX, hval⟩ := quadraticBoxArcsine_covariance_attains hfeas Q
    obtain ⟨Y, hY, hYpd⟩ := hpd
    let f (t : ℝ) := matrixInner Q (quadraticBoxArcsineCovariance ((1 - t) • X + t • Y))
    have hf : Continuous f := by
      have hpair : Continuous (matrixInner Q) := by
        change Continuous (fun Z : Matrix n n ℝ ↦ ∑ i, ∑ j, Q j i * Z j i)
        fun_prop
      refine (hpair.comp continuous_quadraticBoxArcsineCovariance).comp ?_
      fun_prop
    have hclosed : IsClosed {t : ℝ | l ≤ f t} := isClosed_le continuous_const hf
    have hsub : Ioo (0 : ℝ) 1 ⊆ {t | l ≤ f t} :=
      fun t ht ↦ hl ⟨_, quadraticBoxRelaxation_posDef_mix hX hY hYpd ht, rfl⟩
    have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    have hl0 : l ≤ f 0 := closure_minimal hsub hclosed h0
    simpa [f, hval] using hl0

/-- **Theorem 9.32** of [ye1997interior], infimum value. -/
theorem theorem_9_32_value {A : Matrix m n ℝ} {b : m → ℝ}
    (hfeas : (quadraticBoxFeasible A b).Nonempty)
    (hpd : ∃ Y ∈ quadraticBoxRelaxation A b, Y.PosDef) (Q : Matrix n n ℝ) :
    sInf ((fun X ↦ matrixInner Q (quadraticBoxArcsineCovariance X)) ''
      {X | X ∈ quadraticBoxRelaxation A b ∧ X.PosDef}) = quadraticBoxValue A b Q := by
  obtain ⟨Y, hY, hYpd⟩ := hpd
  exact (theorem_9_32 hfeas ⟨Y, hY, hYpd⟩ Q).csInf_eq
    ((show {X | X ∈ quadraticBoxRelaxation A b ∧ X.PosDef}.Nonempty from
      ⟨Y, hY, hYpd⟩).image _)

/-- Counterexample to **Theorem 9.32** of [ye1997interior] as printed. For $n = m = 1$, $a_{11} = 1$
and $b = 0$, the quadratic problem is feasible (with $x = 0$), but no positive definite matrix is
feasible for the relaxation, because the constraint forces $X_{11} = 0$. -/
theorem theorem_9_32_posDef_counterexample :
    ∃ A : Matrix (Fin 1) (Fin 1) ℝ, (quadraticBoxFeasible A 0).Nonempty ∧
      ¬ ∃ Y ∈ quadraticBoxRelaxation A 0, Y.PosDef := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  refine ⟨A, ⟨0, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i
    norm_num
  · intro i
    norm_num
  · funext i
    simp [mulVec, dotProduct]
  · rintro ⟨Y, hY, hYpd⟩
    have h := congrFun hY.2.2 (0 : Fin 1)
    have hzero : Y 0 0 = 0 := by
      simpa [A, mulVec, dotProduct, Matrix.diag] using h
    exact (hYpd.diag_pos (i := 0)).ne' hzero

omit [DecidableEq n] in
private theorem quadraticBoxValue_upper [Finite m] {A : Matrix m n ℝ} {b : m → ℝ}
    (hfeas : (quadraticBoxFeasible A b).Nonempty) {Q : Matrix n n ℝ} (hQ : Q.IsSymm) :
    quadraticBoxValue A b Q ≤
      (2 / π) * quadraticBoxRelaxationValue A b Q +
        (1 - 2 / π) * (-quadraticBoxRelaxationValue A b (-Q)) := by
  classical
  obtain ⟨x, hx⟩ := hfeas
  obtain ⟨X, hX, _, hp⟩ := quadraticBoxRelaxation_exists_min hQ
    ⟨vecMulVec x x, (quadraticBox_rankOne hx Q).1⟩
  have h₁ := quadraticBoxArcsine_covariance_lower hX Q
  have h₂ := (quadraticBoxArcsineCovariance_objective_bounds hQ hX).2
  exact h₁.trans (hp ▸ h₂)

omit [DecidableEq n] in
/-- **Theorem 9.33** of [ye1997interior]. Both cross-gaps dominate
$(2/π)(\bar p-p)$, and the quadratic range is between
$((4-π)/π)(\bar p-p)$ and $\bar p-p$. -/
theorem theorem_9_33 [Finite m] {A : Matrix m n ℝ} {b : m → ℝ}
    (hfeas : (quadraticBoxFeasible A b).Nonempty) {Q : Matrix n n ℝ} (hQ : Q.IsSymm) :
    let p := quadraticBoxRelaxationValue A b Q
    let pbar := -quadraticBoxRelaxationValue A b (-Q)
    let q := quadraticBoxValue A b Q
    let qbar := -quadraticBoxValue A b (-Q)
    (2 / π) * (pbar - p) ≤ pbar - q ∧
      (2 / π) * (pbar - p) ≤ qbar - p ∧
      ((4 - π) / π) * (pbar - p) ≤ qbar - q ∧ qbar - q ≤ pbar - p := by
  dsimp only
  have hq := quadraticBoxValue_upper hfeas hQ
  have hqneg := quadraticBoxValue_upper hfeas hQ.neg
  rw [neg_neg] at hqneg
  have h₁ : (2 / π) * (-quadraticBoxRelaxationValue A b (-Q) - quadraticBoxRelaxationValue A b Q) ≤
      -quadraticBoxRelaxationValue A b (-Q) - quadraticBoxValue A b Q := by
    linarith only [hq]
  have h₂ : (2 / π) * (-quadraticBoxRelaxationValue A b (-Q) - quadraticBoxRelaxationValue A b Q) ≤
      -quadraticBoxValue A b (-Q) - quadraticBoxRelaxationValue A b Q := by
    linarith only [hqneg]
  obtain ⟨_, _, hpq, _, hpbar⟩ := proposition_9_29 hfeas hQ
  have he : (4 - π) / π = 2 * (2 / π) - 1 := by
    field_simp
    norm_num
  refine ⟨h₁, h₂, ?_, ?_⟩
  · rw [he]
    linarith only [h₁, h₂]
  · linarith only [hpq, hpbar]

/-- **Corollary 9.34** of [ye1997interior]. Along Gram matrices converging
to a relaxation minimizer, the expected rounded objective converges to the
arcsine covariance objective, which is at most $(2/π)p+(1-2/π)\bar p$. -/
theorem corollary_9_34 [Finite m] {A : Matrix m n ℝ} {b : m → ℝ} {Q X : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hX : X ∈ quadraticBoxRelaxation A b)
    (hmin : matrixInner Q X = quadraticBoxRelaxationValue A b Q)
    {ι : Type*} {l : Filter ι} {V : ι → Matrix n n ℝ}
    (hV : Tendsto (fun k ↦ (V k)ᵀ * V k) l (𝓝 X)) :
    Tendsto (fun k ↦ quadraticBoxRoundedObjective (quadraticBoxSphericalLaw n)
      (fun x ↦ x.val.ofLp) Q (V k)) l (𝓝 (matrixInner Q (quadraticBoxArcsineCovariance X))) ∧
    matrixInner Q (quadraticBoxArcsineCovariance X) ≤
      (2 / π) * quadraticBoxRelaxationValue A b Q +
        (1 - 2 / π) * (-quadraticBoxRelaxationValue A b (-Q)) := by
  simp_rw [quadraticBoxRoundedObjective_eq_matrixInner_arcsine]
  exact quadraticBoxArcsineCovariance_limit_upper hQ hX hmin hV

omit [DecidableEq n] in
/-- **Theorem 9.35** of [ye1997interior]. For a positive quadratic objective range, rounding a
relaxation optimizer has relative expected error at most $π/2-1$, which is below $4/7$.

**Reading.** The source generates $\hat x$ from the optimal relaxation matrix $\underline X$ and
divides by $\bar q - q$. The declaration takes a Gram factor $V$ of an optimal relaxation matrix and
assumes $q < \bar q$, so that the ratio is defined. -/
theorem theorem_9_35 [Finite m] {A : Matrix m n ℝ} {b : m → ℝ} {Q V : Matrix n n ℝ}
    (hfeas : (quadraticBoxFeasible A b).Nonempty) (hQ : Q.IsSymm)
    (hV : Vᵀ * V ∈ quadraticBoxRelaxation A b)
    (hopt : matrixInner Q (Vᵀ * V) = quadraticBoxRelaxationValue A b Q)
    (hgap : quadraticBoxValue A b Q < -quadraticBoxValue A b (-Q)) :
    (quadraticBoxRoundedObjective (quadraticBoxSphericalLaw n) (fun x ↦ x.val.ofLp) Q V -
      quadraticBoxValue A b Q) /
        (-quadraticBoxValue A b (-Q) - quadraticBoxValue A b Q) ≤ π / 2 - 1 ∧
      π / 2 - 1 < (4 / 7 : ℝ) := by
  classical
  let θ := 2 / π
  let κ := π / 2 - 1
  let p := quadraticBoxRelaxationValue A b Q
  let pbar := -quadraticBoxRelaxationValue A b (-Q)
  let q := quadraticBoxValue A b Q
  let qbar := -quadraticBoxValue A b (-Q)
  let E := quadraticBoxRoundedObjective (quadraticBoxSphericalLaw n) (fun x ↦ x.val.ofLp) Q V
  have hpi₃ : 3 < π := Real.pi_gt_three
  have hpi₄ : π < 3.1416 := Real.pi_lt_d4
  have hk : 0 ≤ κ := by dsimp [κ]; linarith
  have hk₁ : κ ≤ 1 := by dsimp [κ]; linarith
  have hkθ : κ * θ = 1 - θ := by
    dsimp [κ, θ]
    field_simp
  have hE : E ≤ θ * p + (1 - θ) * pbar := by
    dsimp only [E, θ, p, pbar]
    rw [quadraticBoxRoundedObjective_eq_matrixInner_arcsine]
    simpa only [hopt] using (quadraticBoxArcsineCovariance_objective_bounds hQ hV).2
  have hpq : p ≤ q := (proposition_9_29 hfeas hQ).2.2.1
  have hqbar : θ * (pbar - p) ≤ qbar - p := (theorem_9_33 hfeas hQ).2.1
  change (E - q) / (qbar - q) ≤ κ ∧ κ < 4 / 7
  refine ⟨(div_le_iff₀ (sub_pos.mpr hgap)).mpr ?_, by dsimp [κ]; linarith⟩
  calc
    E - q ≤ (1 - θ) * (pbar - p) - (q - p) := by linarith only [hE]
    _ ≤ κ * (θ * (pbar - p) - (q - p)) := by
      have hm : κ * (θ * (pbar - p) - (q - p)) =
          (1 - θ) * (pbar - p) - κ * (q - p) := by
        rw [mul_sub, show κ * (θ * (pbar - p)) = (κ * θ) * (pbar - p) from (mul_assoc ..).symm, hkθ]
      rw [hm]
      linarith only [mul_le_mul_of_nonneg_right hk₁ (sub_nonneg.mpr hpq)]
    _ ≤ κ * (qbar - q) := mul_le_mul_of_nonneg_left (by linarith only [hqbar]) hk

end Approximation

end Ye
