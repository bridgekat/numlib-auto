/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Probability.BorelCantelli
import NumlibSurface.Texts.Ye.Chapter09.Section05.RoundingApproximation

/-!
# Ye, Section 9.5.1: Success of repeated spherical rounding

A rounded objective whose expectation is strictly below the four-sevenths
threshold has positive probability of meeting it. Independent repetitions
meet that threshold infinitely often almost surely.
-/

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set

namespace Ye

variable {m n : Type*} [Fintype n]

/-- **§9.5.1** of [ye1997interior]. The success set consists of the
directions whose rounded objective error is at most four sevenths of the
quadratic objective range. -/
noncomputable def quadraticBoxRoundingSuccess (A : Matrix m n ℝ) (b : m → ℝ)
    (Q V : Matrix n n ℝ) : Set (sphere (0 : EuclideanSpace ℝ n) 1) :=
  {u | let x := quadraticBoxRoundedPoint V u.val.ofLp
       x ⬝ᵥ (Q *ᵥ x) ≤ quadraticBoxValue A b Q +
         (4 / 7) * (-quadraticBoxValue A b (-Q) - quadraticBoxValue A b Q)}

private theorem continuous_quadratic (Q : Matrix n n ℝ) :
    Continuous (fun x : n → ℝ ↦ x ⬝ᵥ (Q *ᵥ x)) := by
  change Continuous (fun x : n → ℝ ↦ ∑ i, x i * ∑ j, Q i j * x j)
  fun_prop

private theorem measurable_quadraticBox_sphericalObjective (Q V : Matrix n n ℝ) :
    Measurable (fun u : sphere (0 : EuclideanSpace ℝ n) 1 ↦
      quadraticBoxRoundedPoint V u.val.ofLp ⬝ᵥ (Q *ᵥ quadraticBoxRoundedPoint V u.val.ofLp)) := by
  have hu : Measurable (fun u : sphere (0 : EuclideanSpace ℝ n) 1 ↦ u.val.ofLp) := by
    apply Measurable.of_eval
    intro j
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : n ↦ ℝ) j).continuous.measurable.comp
      measurable_subtypeVal
  exact (continuous_quadratic Q).measurable.comp
    ((measurable_quadraticBoxRoundedPoint V).comp hu)

/-- The sphere directions whose rounded values meet the objective cutoff form a measurable set. -/
theorem measurableSet_quadraticBoxRoundingSuccess (A : Matrix m n ℝ) (b : m → ℝ)
    (Q V : Matrix n n ℝ) : MeasurableSet (quadraticBoxRoundingSuccess A b Q V) :=
  measurableSet_le (measurable_quadraticBox_sphericalObjective Q V) measurable_const

/-- **§9.5.1** of [ye1997interior]. Spherical rounding of an optimal
Gram factor succeeds with positive probability whenever the quadratic
objective range is positive. -/
theorem quadraticBoxRoundingSuccess_pos [Nonempty n] [Finite m] {A : Matrix m n ℝ}
    {b : m → ℝ} {Q V : Matrix n n ℝ} (hfeas : (quadraticBoxFeasible A b).Nonempty) (hQ : Q.IsSymm)
    (hV : Vᵀ * V ∈ quadraticBoxRelaxation A b)
    (hopt : matrixInner Q (Vᵀ * V) = quadraticBoxRelaxationValue A b Q)
    (hgap : quadraticBoxValue A b Q < -quadraticBoxValue A b (-Q)) :
    0 < quadraticBoxSphericalLaw n (quadraticBoxRoundingSuccess A b Q V) := by
  let μ := quadraticBoxSphericalLaw n
  let Ω := sphere (0 : EuclideanSpace ℝ n) 1
  let q := quadraticBoxValue A b Q
  let qbar := -quadraticBoxValue A b (-Q)
  let f (u : Ω) := quadraticBoxRoundedPoint V u.val.ofLp ⬝ᵥ
    (Q *ᵥ quadraticBoxRoundedPoint V u.val.ofLp)
  let T := q + (4 / 7) * (qbar - q)
  have hm : Measurable f := measurable_quadraticBox_sphericalObjective Q V
  obtain ⟨x, _, hmax⟩ := (isCompact_quadraticBoxFeasible A b).exists_isMaxOn hfeas
    (continuous_quadratic Q).norm.continuousOn
  have hint : Integrable f μ := Integrable.of_bound hm.aestronglyMeasurable ‖x ⬝ᵥ (Q *ᵥ x)‖
    (Eventually.of_forall fun u ↦ isMaxOn_iff.mp hmax _
      (quadraticBoxRoundedPoint_feasible hV u.val.ofLp))
  obtain ⟨hle, hlt⟩ := theorem_9_35 hfeas hQ hV hopt hgap
  have hstrict : (∫ u, f u ∂μ) < T := by
    have hrange : 0 < qbar - q := sub_pos.mpr hgap
    have h := (div_lt_iff₀ hrange).mp (hle.trans_lt hlt)
    change (∫ u, f u ∂μ) - q < (4 / 7) * (qbar - q) at h
    change (∫ u, f u ∂μ) < q + (4 / 7) * (qbar - q)
    linarith only [h]
  apply pos_iff_ne_zero.mpr
  intro hzero
  have hae : ∀ᵐ u ∂μ, T < f u := by
    rw [ae_iff]
    change μ {u | f u ≤ T} = 0 at hzero
    simpa only [not_lt] using hzero
  have hcontra := integral_mono_ae (integrable_const T) hint (hae.mono fun _ h ↦ h.le)
  have hcontra' : T ≤ ∫ u, f u ∂μ := by simpa using hcontra
  exact (not_lt_of_ge hcontra') hstrict

/-- **§9.5.1** of [ye1997interior]. Independent samples from the spherical
law generate four-sevenths-approximate points infinitely often almost surely. -/
theorem ae_frequently_quadraticBoxRoundingSuccess [Nonempty n] [Finite m]
    {A : Matrix m n ℝ} {b : m → ℝ} {Q V : Matrix n n ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℕ → Ω → sphere (0 : EuclideanSpace ℝ n) 1}
    (hmeas : ∀ k, Measurable (u k)) (hindep : iIndepFun u μ)
    (hlaw : ∀ k, Measure.map (u k) μ = quadraticBoxSphericalLaw n)
    (hfeas : (quadraticBoxFeasible A b).Nonempty) (hQ : Q.IsSymm)
    (hV : Vᵀ * V ∈ quadraticBoxRelaxation A b)
    (hopt : matrixInner Q (Vᵀ * V) = quadraticBoxRelaxationValue A b Q)
    (hgap : quadraticBoxValue A b Q < -quadraticBoxValue A b (-Q)) :
    ∀ᵐ ω ∂μ, ∃ᶠ k in atTop, u k ω ∈ quadraticBoxRoundingSuccess A b Q V := by
  let S := quadraticBoxRoundingSuccess A b Q V
  let T (k : ℕ) := u k ⁻¹' S
  have hS := measurableSet_quadraticBoxRoundingSuccess A b Q V
  have hT (k : ℕ) : MeasurableSet (T k) := hmeas k hS
  have hTI : iIndepSet T μ :=
    (iIndepSet_iff_meas_biInter hT).mpr fun s ↦
      hindep.measure_inter_preimage_eq_mul s (sets := fun _ ↦ S) (fun _ _ ↦ hS)
  have hTm (k : ℕ) : μ (T k) = quadraticBoxSphericalLaw n S := by
    rw [← hlaw k, Measure.map_apply (hmeas k) hS]
  have hsum : (∑' k, μ (T k)) = ⊤ := by
    simp_rw [hTm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero
      (quadraticBoxRoundingSuccess_pos hfeas hQ hV hopt hgap).ne'
  have hL : μ (limsup T atTop) = 1 := measure_limsup_eq_one hT hTI hsum
  have hLm : MeasurableSet (limsup T atTop) := MeasurableSet.measurableSet_limsup hT
  have h := (mem_ae_iff_prob_eq_one hLm).mpr hL
  filter_upwards [h] with ω hω
  exact mem_limsup_iff_frequently_mem.mp hω

/-- **§9.5.1** of [ye1997interior]. Almost surely, some independent sample
returns a feasible point with relative error at most $4/7$. -/
theorem ae_exists_quadraticBoxRounding_fourSevenths [Nonempty n] [Finite m]
    {A : Matrix m n ℝ} {b : m → ℝ} {Q V : Matrix n n ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℕ → Ω → sphere (0 : EuclideanSpace ℝ n) 1}
    (hmeas : ∀ k, Measurable (u k)) (hindep : iIndepFun u μ)
    (hlaw : ∀ k, Measure.map (u k) μ = quadraticBoxSphericalLaw n)
    (hfeas : (quadraticBoxFeasible A b).Nonempty) (hQ : Q.IsSymm)
    (hV : Vᵀ * V ∈ quadraticBoxRelaxation A b)
    (hopt : matrixInner Q (Vᵀ * V) = quadraticBoxRelaxationValue A b Q)
    (hgap : quadraticBoxValue A b Q < -quadraticBoxValue A b (-Q)) :
    ∀ᵐ ω ∂μ, ∃ k : ℕ,
      let x := quadraticBoxRoundedPoint V (u k ω).val.ofLp
      x ∈ quadraticBoxFeasible A b ∧
        (x ⬝ᵥ (Q *ᵥ x) - quadraticBoxValue A b Q) /
          (-quadraticBoxValue A b (-Q) - quadraticBoxValue A b Q) ≤ 4 / 7 := by
  filter_upwards [ae_frequently_quadraticBoxRoundingSuccess hmeas hindep hlaw hfeas hQ hV hopt hgap]
      with ω hω
  obtain ⟨k, hk⟩ := hω.exists
  refine ⟨k, quadraticBoxRoundedPoint_feasible hV _, (div_le_iff₀ (sub_pos.mpr hgap)).mpr ?_⟩
  let x := quadraticBoxRoundedPoint V (u k ω).val.ofLp
  change x ⬝ᵥ (Q *ᵥ x) ≤ quadraticBoxValue A b Q +
    (4 / 7) * (-quadraticBoxValue A b (-Q) - quadraticBoxValue A b Q) at hk
  exact sub_le_iff_le_add'.mpr hk

end Ye
