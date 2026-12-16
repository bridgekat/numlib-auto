/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section02

/-!
# Ye, Section 2.2.2: Analytic measure of a polytope

The analytic measure is the supremum of products of feasible slacks. Its
extended nonnegative values include empty and unbounded slack slices.
This is §2.2.2 of [ye1997interior].
-/

namespace Ye

open Matrix Set
open scoped ENNReal

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **§2.2.2** of [ye1997interior]. The analytic measure is the supremal slack
product over feasible points, with zero for an empty feasible set. -/
noncomputable def analyticPolytopeMeasure (A : Matrix m n ℝ) (c : n → ℝ) : ℝ≥0∞ :=
  ⨆ y ∈ analyticPolytope A c, ENNReal.ofReal (slackProduct (polytopeSlack A c y))

/-- A feasible point contributes its slack product to the analytic measure. -/
theorem slackProduct_le_analyticPolytopeMeasure {A : Matrix m n ℝ} {c : n → ℝ}
    {y : m → ℝ} (hy : y ∈ analyticPolytope A c) :
    ENNReal.ofReal (slackProduct (polytopeSlack A c y)) ≤ analyticPolytopeMeasure A c :=
  le_iSup₂ (f := fun z (_ : z ∈ analyticPolytope A c) ↦
    ENNReal.ofReal (slackProduct (polytopeSlack A c z))) y hy

private theorem slackProduct_congr_le {s t : n → ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    slackProduct s ≤ slackProduct t := by
  exact Finset.prod_le_prod₀ (fun j _ ↦ hs j) (fun j _ ↦ hst j)

private theorem slackProduct_eq_zero_of_not_positive {s : n → ℝ} (hs : 0 ≤ s)
    (hn : ¬ ∀ j, 0 < s j) : slackProduct s = 0 := by
  classical
  obtain ⟨j, hj⟩ := not_forall.mp hn
  exact Finset.prod_eq_zero (Finset.mem_univ j) (le_antisymm (le_of_not_gt hj) (hs j))

/-- **§2.2.2** of [ye1997interior]. The analytic measure vanishes exactly
when the feasible region has no point with positive slacks. -/
theorem analyticPolytopeMeasure_eq_zero_iff {A : Matrix m n ℝ} {c : n → ℝ} :
    analyticPolytopeMeasure A c = 0 ↔ strictAnalyticPolytope A c = ∅ := by
  constructor
  · intro h
    apply Set.not_nonempty_iff_eq_empty.mp
    intro ⟨y, hy⟩
    have hpos := mem_strictAnalyticPolytope.mp hy
    have hf := slackProduct_le_analyticPolytopeMeasure
      (mem_analyticPolytope.mpr (fun j ↦ (hpos j).le))
    rw [h] at hf
    exact (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun j _ ↦ hpos j)).not_ge hf
  · intro h
    apply le_antisymm _ bot_le
    refine iSup₂_le fun y hy ↦ ?_
    have hn : ¬ ∀ j, 0 < polytopeSlack A c y j := by
      intro hp
      have hs := mem_strictAnalyticPolytope.mpr hp
      rw [h] at hs
      exact hs
    rw [slackProduct_eq_zero_of_not_positive (mem_analyticPolytope.mp hy) hn, ENNReal.ofReal_zero]
    rfl

/-- **§2.2.2** of [ye1997interior]. A simultaneous slack lower bound $r\ge0$
gives analytic measure at least $r^n$. -/
theorem analyticPolytopeMeasure_pow_le {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ}
    {r : ℝ} (hr : 0 ≤ r) (hy : ∀ j, r ≤ polytopeSlack A c y j) :
    ENNReal.ofReal (r ^ Fintype.card n) ≤ analyticPolytopeMeasure A c := by
  have h := slackProduct_congr_le (s := fun _ : n ↦ r) (fun _ ↦ hr) hy
  have hpow : r ^ Fintype.card n ≤ slackProduct (polytopeSlack A c y) := by
    simpa [slackProduct] using h
  exact (ENNReal.ofReal_le_ofReal hpow).trans (slackProduct_le_analyticPolytopeMeasure
    (mem_analyticPolytope.mpr fun j ↦ hr.trans (hy j)))

/-- **§2.2.2** of [ye1997interior]. Tightening the right-hand side cannot
increase the analytic measure. -/
theorem analyticPolytopeMeasure_mono (A : Matrix m n ℝ) {c c' : n → ℝ} (hc : c ≤ c') :
    analyticPolytopeMeasure A c ≤ analyticPolytopeMeasure A c' := by
  refine iSup₂_le fun y hy ↦ ?_
  have hsl : polytopeSlack A c y ≤ polytopeSlack A c' y :=
    fun j ↦ sub_le_sub_right (hc j) _
  have hn := mem_analyticPolytope.mp hy
  have hyn : y ∈ analyticPolytope A c' := mem_analyticPolytope.mpr fun j ↦ (hn j).trans (hsl j)
  exact (ENNReal.ofReal_le_ofReal (slackProduct_congr_le hn hsl)).trans
    (slackProduct_le_analyticPolytopeMeasure hyn)

/-- **§2.2.2** of [ye1997interior]. These are the vanishing, lower-bound,
and monotonicity properties of the analytic measure. -/
theorem analyticPolytopeMeasure_properties (A : Matrix m n ℝ) (c : n → ℝ) :
    (analyticPolytopeMeasure A c = 0 ↔ strictAnalyticPolytope A c = ∅) ∧
    (∀ (r : ℝ), 0 ≤ r → (∃ y, ∀ j, r ≤ polytopeSlack A c y j) →
      ENNReal.ofReal (r ^ Fintype.card n) ≤ analyticPolytopeMeasure A c) ∧
    ∀ c' ≤ c, analyticPolytopeMeasure A c' ≤ analyticPolytopeMeasure A c :=
  ⟨analyticPolytopeMeasure_eq_zero_iff,
    fun _ hr ⟨_, hy⟩ ↦ analyticPolytopeMeasure_pow_le hr hy,
    fun _ hc ↦ analyticPolytopeMeasure_mono A hc⟩

/-- **§2.2.2** of [ye1997interior]. At an analytic center the measure is
attained and equals the exponential of the maximal logarithmic potential. -/
theorem analyticPolytopeMeasure_eq_of_center {A : Matrix m n ℝ} {c : n → ℝ}
    {y : m → ℝ} (hy : IsDualAnalyticCenter A c y) :
    analyticPolytopeMeasure A c = ENNReal.ofReal (Real.exp (dualAnalyticPotential
      (polytopeSlack A c y))) := by
  rw [exp_dualAnalyticPotential hy.positive_slack]
  apply le_antisymm _ (slackProduct_le_analyticPolytopeMeasure
    (mem_analyticPolytope.mpr fun j ↦ (hy.positive_slack j).le))
  refine iSup₂_le fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
  by_cases hp : ∀ j, 0 < polytopeSlack A c z j
  · rw [← exp_dualAnalyticPotential hp, ← exp_dualAnalyticPotential hy.positive_slack]
    exact Real.exp_le_exp.mpr (hy.potential_le hp)
  · rw [slackProduct_eq_zero_of_not_positive (mem_analyticPolytope.mp hz) hp]
    exact Finset.prod_nonneg fun j _ ↦ (hy.positive_slack j).le

end Ye
