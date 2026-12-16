/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import NumlibSurface.Texts.Ye.Chapter09.Section05.BoxRelaxation

/-!
# Ye, Sections 9.5.1–9.5.2: Sign rounding for diagonal-constrained quadratic programs

Sign rounding preserves the squares of the rounded coordinates. A rank-one
Gram factor of a quadratic optimizer gives the optimal objective for almost
every sampling direction.
-/

open Matrix Set MeasureTheory Filter

namespace Ye

/-- **Equation (9.50)** of [ye1997interior]. The sign convention sends zero
to one. -/
noncomputable def quadraticBoxSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

/-- The sign $\sigma(t) \in \{-1, 1\}$ satisfies $\sigma(t)^2 = 1$. -/
@[simp]
theorem quadraticBoxSign_sq (t : ℝ) : quadraticBoxSign t ^ 2 = 1 := by
  unfold quadraticBoxSign
  split_ifs <;> norm_num

private theorem measurable_quadraticBoxSign : Measurable quadraticBoxSign := by
  exact measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const

private theorem abs_mul_quadraticBoxSign_mul (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    |a| * quadraticBoxSign (a * b) = quadraticBoxSign b * a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_or_gt_of_ne hb with hb | hb
    · have hab := mul_pos_of_neg_of_neg ha hb
      simp [quadraticBoxSign, abs_of_neg ha, hab.le, hb.not_ge]
    · have hab := mul_neg_of_neg_of_pos ha hb
      simp [quadraticBoxSign, abs_of_neg ha, hab.not_ge, hb.le]
  · simp
  · rcases lt_or_gt_of_ne hb with hb | hb
    · have hab := mul_neg_of_pos_of_neg ha hb
      simp [quadraticBoxSign, abs_of_pos ha, hab.not_ge, hb.not_ge]
    · have hab := mul_pos ha hb
      simp [quadraticBoxSign, abs_of_pos ha, hab.le, hb.le]

variable {m n : Type*} [Fintype n]

/-- **Equation (9.50)** of [ye1997interior]. The rounded coordinate is the
sign of $(V^T u)_j$ times the norm of the $j$-th column of $V$. -/
noncomputable def quadraticBoxRoundedPoint (V : Matrix n n ℝ) (u : n → ℝ) : n → ℝ :=
  fun j ↦ Real.sqrt ((Vᵀ * V) j j) * quadraticBoxSign ((Vᵀ *ᵥ u) j)

/-- Rounding preserves the squared coordinate given by the Gram diagonal. -/
theorem quadraticBoxRoundedPoint_sq (V : Matrix n n ℝ) (u : n → ℝ) (j : n) :
    quadraticBoxRoundedPoint V u j ^ 2 = (Vᵀ * V) j j := by
  have hV : (Vᵀ * V).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self V
  simp [quadraticBoxRoundedPoint, mul_pow, Real.sq_sqrt hV.diag_nonneg]

/-- **§9.5.1** of [ye1997interior]. Rounding a feasible Gram factor preserves
the quadratic equalities and the coordinate bounds for every direction. -/
theorem quadraticBoxRoundedPoint_feasible {A : Matrix m n ℝ} {b : m → ℝ} {V : Matrix n n ℝ}
    (hV : Vᵀ * V ∈ quadraticBoxRelaxation A b) (u : n → ℝ) :
    quadraticBoxRoundedPoint V u ∈ quadraticBoxFeasible A b := by
  have hcoord (j : n) : |quadraticBoxRoundedPoint V u j| ≤ 1 := by
    have h := hV.2.1 j
    change (Vᵀ * V) j j ≤ 1 at h
    rw [← quadraticBoxRoundedPoint_sq V u j] at h
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (show 0 ≤ (1 : ℝ) by norm_num) two_ne_zero).mp
      (by simpa only [sq_abs, one_pow] using h)
  refine ⟨⟨fun j ↦ (abs_le.mp (hcoord j)).1, fun j ↦ (abs_le.mp (hcoord j)).2⟩, ?_⟩
  simp_rw [quadraticBoxRoundedPoint_sq]
  exact hV.2.2

/-- The sign-rounded vector is a measurable function of the sampled direction. -/
theorem measurable_quadraticBoxRoundedPoint (V : Matrix n n ℝ) :
    Measurable (quadraticBoxRoundedPoint V) := by
  apply Measurable.of_eval
  intro i
  apply measurable_const.mul
  apply measurable_quadraticBoxSign.comp
  change Measurable (fun u : n → ℝ ↦ ∑ j, V j i * u j)
  fun_prop

private theorem quadraticBoxRoundedPoint_rankOne [DecidableEq n] (x u : n → ℝ) (i : n)
    (hu : u i ≠ 0) :
    quadraticBoxRoundedPoint (vecMulVec (Pi.single i 1) x) u = quadraticBoxSign (u i) • x := by
  let e : n → ℝ := Pi.single i 1
  have hg : (vecMulVec e x)ᵀ * vecMulVec e x = vecMulVec x x := by
    rw [transpose_vecMulVec, vecMulVec_mul_vecMulVec]
    simp [e]
  have hv : (vecMulVec e x)ᵀ *ᵥ u = u i • x := by
    rw [transpose_vecMulVec, vecMulVec_mulVec]
    simp [e, single_dotProduct]
  change quadraticBoxRoundedPoint (vecMulVec e x) u = _
  funext j
  rw [quadraticBoxRoundedPoint, hg, hv]
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, ← pow_two, Real.sqrt_sq_eq_abs]
  rw [mul_comm (u i) (x j)]
  exact abs_mul_quadraticBoxSign_mul _ hu

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Lemma 9.30** of [ye1997interior]. The expected objective of the
sign-rounded vector under the sampling law of the direction. -/
noncomputable def quadraticBoxRoundedObjective (μ : Measure Ω) (u : Ω → n → ℝ)
    (Q V : Matrix n n ℝ) : ℝ :=
  ∫ ω, quadraticBoxRoundedPoint V (u ω) ⬝ᵥ (Q *ᵥ quadraticBoxRoundedPoint V (u ω)) ∂μ

/-- The expected objective of any feasible Gram factor is at least the quadratic minimum. -/
theorem integral_quadraticBoxRoundedObjective_ge {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : Ω → n → ℝ} (hu : Measurable u) {A : Matrix m n ℝ} {b : m → ℝ} {Q V : Matrix n n ℝ}
    (hV : Vᵀ * V ∈ quadraticBoxRelaxation A b) :
    quadraticBoxValue A b Q ≤ quadraticBoxRoundedObjective μ u Q V := by
  let f := fun x : n → ℝ ↦ x ⬝ᵥ (Q *ᵥ x)
  have hcont : Continuous f := by
    simp only [f, dotProduct, mulVec]
    fun_prop
  have hn : (quadraticBoxFeasible A b).Nonempty := ⟨_, quadraticBoxRoundedPoint_feasible hV 0⟩
  obtain ⟨xmin, _, hmin, hval⟩ := quadraticBox_exists_min hn Q
  obtain ⟨xmax, _, hmax⟩ := (isCompact_quadraticBoxFeasible A b).exists_isMaxOn hn
    hcont.norm.continuousOn
  have hmeas : Measurable (fun ω ↦ f (quadraticBoxRoundedPoint V (u ω))) :=
    hcont.measurable.comp ((measurable_quadraticBoxRoundedPoint V).comp hu)
  have hpoint (ω : Ω) := quadraticBoxRoundedPoint_feasible hV (u ω)
  have hint : Integrable (fun ω ↦ f (quadraticBoxRoundedPoint V (u ω))) μ :=
    Integrable.of_bound hmeas.aestronglyMeasurable ‖f xmax‖
      (Eventually.of_forall fun ω ↦ isMaxOn_iff.mp hmax _ (hpoint ω))
  have hle := integral_mono (integrable_const (f xmin)) hint
    (fun ω ↦ isMinOn_iff.mp hmin _ (hpoint ω))
  have hconst : (∫ _ : Ω, f xmin ∂μ) = quadraticBoxValue A b Q := by
    simp [f, hval]
  rw [hconst] at hle
  exact hle

/-- **Lemma 9.30** of [ye1997interior], for a sampling law with an almost surely
nonzero coordinate. The minimum expected objective over feasible Gram factors
equals the quadratic minimum, and a rank-one lift of a quadratic optimizer
attains it. -/
theorem quadraticBox_roundedMinimum {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : Ω → n → ℝ} (hu : Measurable u) (i : n) (hi : ∀ᵐ ω ∂μ, u ω i ≠ 0)
    {A : Matrix m n ℝ} {b : m → ℝ} (hfeas : (quadraticBoxFeasible A b).Nonempty)
    (Q : Matrix n n ℝ) :
    ∃ V, Vᵀ * V ∈ quadraticBoxRelaxation A b ∧
      IsMinOn (quadraticBoxRoundedObjective μ u Q)
        {W | Wᵀ * W ∈ quadraticBoxRelaxation A b} V ∧
      quadraticBoxRoundedObjective μ u Q V = quadraticBoxValue A b Q := by
  classical
  obtain ⟨x, hx, _, hv⟩ := quadraticBox_exists_min hfeas Q
  let e : n → ℝ := Pi.single i 1
  let V := vecMulVec e x
  have hg : Vᵀ * V = vecMulVec x x := by
    change (vecMulVec e x)ᵀ * vecMulVec e x = vecMulVec x x
    rw [transpose_vecMulVec, vecMulVec_mul_vecMulVec]
    simp [e]
  have hV : Vᵀ * V ∈ quadraticBoxRelaxation A b :=
    hg ▸ (quadraticBox_rankOne hx Q).1
  have hval : quadraticBoxRoundedObjective μ u Q V = quadraticBoxValue A b Q := by
    calc
      _ = ∫ _ : Ω, x ⬝ᵥ (Q *ᵥ x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hi] with ω hω
        rw [quadraticBoxRoundedPoint_rankOne x (u ω) i hω, Matrix.mulVec_smul,
          smul_dotProduct, dotProduct_smul, smul_smul]
        simp only [smul_eq_mul, ← pow_two, quadraticBoxSign_sq, one_mul]
      _ = _ := by simp [hv]
  exact ⟨V, hV, isMinOn_iff.mpr fun W hW ↦ hval ▸ integral_quadraticBoxRoundedObjective_ge hu hW,
    hval⟩

section Sphere

open Metric
open scoped Pointwise

variable (n)

/-- **§9.5.1** of [ye1997interior]. The rounding law is normalized
spherical measure on the Euclidean unit sphere. -/
noncomputable def quadraticBoxSphericalLaw : Measure (sphere (0 : EuclideanSpace ℝ n) 1) :=
  let μ := (volume : Measure (EuclideanSpace ℝ n)).toSphere
  (μ univ)⁻¹ • μ

instance [Nonempty n] : IsProbabilityMeasure (quadraticBoxSphericalLaw n) := by
  let μ := (volume : Measure (EuclideanSpace ℝ n)).toSphere
  have hμ : μ ≠ 0 := Measure.toSphere_ne_zero _
  constructor
  change ((μ univ)⁻¹ • μ) univ = 1
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel
    (Measure.measure_univ_ne_zero.mpr hμ) (measure_lt_top μ univ).ne]

variable {n}

private theorem quadraticBoxSphericalLaw_ae_coord_nonzero (i : n) :
    ∀ᵐ u ∂quadraticBoxSphericalLaw n, u.val i ≠ 0 := by
  classical
  let E := EuclideanSpace ℝ n
  let p : E →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : n ↦ ℝ) i
  let K := LinearMap.ker p.toLinearMap
  let s : Set (sphere (0 : E) 1) := {u | u.val i = 0}
  have hs : MeasurableSet s :=
    measurableSet_eq_fun (p.continuous.measurable.comp measurable_subtypeVal) measurable_const
  have hK : K ≠ ⊤ := by
    intro h
    have hmem : PiLp.single 2 (β := fun _ : n ↦ ℝ) i (1 : ℝ) ∈ K := h ▸ Submodule.mem_top
    change (PiLp.single 2 (β := fun _ : n ↦ ℝ) i (1 : ℝ)) i = 0 at hmem
    simp at hmem
  have hsub : Ioo (0 : ℝ) 1 • ((↑) '' s) ⊆ (K : Set E) := by
    rintro _ ⟨t, _, _, ⟨u, hu, rfl⟩, rfl⟩
    change t * u.val i = 0
    rw [show u.val i = 0 from hu, mul_zero]
  have hzero : (volume : Measure E).toSphere s = 0 := by
    rw [Measure.toSphere_apply' _ hs]
    have h := measure_mono (μ := (volume : Measure E)) hsub
    rw [Measure.addHaar_submodule volume K hK] at h
    rw [nonpos_iff_eq_zero.mp h, mul_zero]
  rw [ae_iff]
  change quadraticBoxSphericalLaw n {u | ¬ u.val i ≠ 0} = 0
  simp only [not_not]
  change quadraticBoxSphericalLaw n s = 0
  rw [quadraticBoxSphericalLaw, Measure.smul_apply, hzero, smul_zero]

/-- **Lemma 9.30** of [ye1997interior]. Under uniform Euclidean sphere
rounding, the minimum expected quadratic objective over relaxed feasible
Gram factors equals the quadratic minimum. -/
theorem lemma_9_30 [Nonempty n] {A : Matrix m n ℝ} {b : m → ℝ}
    (hfeas : (quadraticBoxFeasible A b).Nonempty) (Q : Matrix n n ℝ) :
    ∃ V, Vᵀ * V ∈ quadraticBoxRelaxation A b ∧
      IsMinOn (quadraticBoxRoundedObjective (quadraticBoxSphericalLaw n) (fun u ↦ u.val.ofLp) Q)
        {W | Wᵀ * W ∈ quadraticBoxRelaxation A b} V ∧
      quadraticBoxRoundedObjective (quadraticBoxSphericalLaw n) (fun u ↦ u.val.ofLp) Q V =
        quadraticBoxValue A b Q := by
  let i : n := Classical.choice inferInstance
  apply quadraticBox_roundedMinimum _ i (quadraticBoxSphericalLaw_ae_coord_nonzero i) hfeas Q
  apply Measurable.of_eval
  intro j
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : n ↦ ℝ) j).continuous.measurable.comp
    measurable_subtypeVal

end Sphere

end Ye
