/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section05
import NumlibSurface.Texts.Ye.Chapter04.Section01.Projective

/-!
# Ye, Section 4.1: Objective sections and potential bounds

The analytic center of an objective section corresponds to an LP central pair.
Comparison of central pairs yields the two potential bounds in [ye1997interior].

## Main definitions

* `Ye.lpObjectiveLevelMaxPotential` is the maximum log-slack potential of the section.

## Main results

* `Ye.existsUnique_lpObjectiveLevelCenter` gives attainment and uniqueness for objective
  levels strictly below a feasible dual objective.
* Equation (4.6), `Ye.lpObjectiveLevel_primal_potential_ge`. The max-potential lower bounds
  the primal potential up to the additive constant $(n+1)\log(n+1)$.
* Proposition 4.2, `Ye.proposition_4_2`. The central comparison gives the lower bounds
  (4.4) and (4.5).
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n k : Type*} [Fintype m] [Fintype n]

/-- The closed dual objective section is compact when the initial primal and
dual points are strict and the original rows are independent. -/
theorem isCompact_lpObjectiveLevel [Nonempty k] (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {x₀ : n → ℝ} {ys₀ : (m → ℝ) × (n → ℝ)}
    (hx₀ : x₀ ∈ P.primalInterior) (hy₀ : ys₀ ∈ P.dualInterior) (z : ℝ) :
    IsCompact (analyticPolytope (lpObjectiveLevelMatrix P k) (lpObjectiveLevelCost P k z)) := by
  let A := lpObjectiveLevelMatrix P k
  let c := lpObjectiveLevelCost P k z
  have hinj : Function.Injective P.Aᵀ.mulVec := by
    change Function.Injective (fun y : m → ℝ ↦ P.Aᵀ *ᵥ y)
    simpa only [mulVec_transpose] using Matrix.vecMul_injective_of_linearIndependent hA
  have hb := isBounded_lpGapSublevel hx₀ hy₀ hinj (P.primalObjective x₀ - z)
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
  · change IsClosed {y : m → ℝ | ∀ j, 0 ≤ polytopeSlack A c y j}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_le continuous_const
      ((continuous_apply j).comp (continuous_polytopeSlack A c))
  · refine ((LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).isBounded_image hb).subset ?_
    intro y hy
    obtain ⟨hy, hz⟩ := (mem_analyticPolytope_lpObjectiveLevel P).mp hy
    let ys := (y, polytopeSlack P.A P.c y)
    have hys : ys ∈ P.dualFeasible := by
      refine P.mem_dualFeasible.mpr ⟨?_, fun j ↦ hy j⟩
      change P.Aᵀ *ᵥ y + (P.c - P.Aᵀ *ᵥ y) = P.c
      abel
    have hgap : x₀ ⬝ᵥ ys.2 ≤ P.primalObjective x₀ - z := by
      rw [← P.dualityGap_eq_dotProduct hx₀.1 hys]
      exact sub_le_sub_left hz _
    exact ⟨(x₀, ys), ⟨hx₀.1, hys, hgap⟩, rfl⟩

/-- A threshold strictly below the objective of a feasible dual point
has a strictly feasible objective section. -/
theorem strictAnalyticPolytope_lpObjectiveLevel_nonempty [Nonempty k] (P : LinearProgram m n)
    {x₀ : n → ℝ} {ys₀ ys : (m → ℝ) × (n → ℝ)}
    (hx₀ : x₀ ∈ P.primalInterior) (hy₀ : ys₀ ∈ P.dualInterior)
    (hy : ys ∈ P.dualFeasible) {z : ℝ} (hz : z < P.dualObjective ys) :
    (strictAnalyticPolytope (lpObjectiveLevelMatrix P k)
      (lpObjectiveLevelCost P k z)).Nonempty := by
  let μ := (P.dualObjective ys - z) / (Fintype.card n + 1)
  have hμ : 0 < μ := div_pos (sub_pos.mpr hz) (by positivity)
  obtain ⟨x', ys', hp⟩ := exists_isLPCentralPoint hμ ⟨x₀, hx₀⟩ ⟨ys₀, hy₀⟩
  have hw := P.weak_duality_theorem_1_11 hp.primalFeasible hy
  have he := (P.dualityGap_eq_dotProduct hp.primalFeasible hp.dualFeasible).trans hp.dotProduct_eq
  have hn : μ * (Fintype.card n + 1) = P.dualObjective ys - z :=
    div_mul_cancel₀ _ (by positivity)
  have hz' : z < P.dualObjective ys' := by
    unfold LinearProgram.dualityGap at he
    nlinarith only [hw, he, hn, hμ]
  refine ⟨ys'.1, (mem_strictAnalyticPolytope_lpObjectiveLevel P).mpr ⟨?_, hz'⟩⟩
  obtain ⟨hA, hpos⟩ := P.mem_dualInterior.mp hp.2.1
  change ∀ j, 0 < (P.c - P.Aᵀ *ᵥ ys'.1) j
  rwa [← eq_sub_iff_add_eq'.mpr hA]

/-- An objective section below a feasible dual objective has a unique analytic center
when both interiors are nonempty and the rows of $A$ are independent. -/
theorem existsUnique_lpObjectiveLevelCenter [Fintype k] [Nonempty k] (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {x₀ : n → ℝ} {ys₀ ys : (m → ℝ) × (n → ℝ)}
    (hx₀ : x₀ ∈ P.primalInterior) (hy₀ : ys₀ ∈ P.dualInterior)
    (hy : ys ∈ P.dualFeasible) {z : ℝ} (hz : z < P.dualObjective ys) :
    ∃! y, IsDualAnalyticCenter (lpObjectiveLevelMatrix P k) (lpObjectiveLevelCost P k z) y := by
  apply existsUnique_dualAnalyticCenter (isCompact_lpObjectiveLevel P hA hx₀ hy₀ z)
    (strictAnalyticPolytope_lpObjectiveLevel_nonempty P hx₀ hy₀ hy hz)
  change Function.Injective (fun y : m → ℝ ↦ (lpObjectiveLevelMatrix P k)ᵀ *ᵥ y)
  simp only [mulVec_transpose]
  exact Matrix.vecMul_injective_of_linearIndependent (linearIndependent_lpObjectiveLevelMatrix P hA)

/-- The maximum log-slack potential of $\Omega(z)$ with one copy of the objective inequality. -/
noncomputable def lpObjectiveLevelMaxPotential (P : LinearProgram m n) (z : ℝ) : ℝ :=
  let A := lpObjectiveLevelMatrix P Unit
  let c := lpObjectiveLevelCost P Unit z
  sSup ((fun y ↦ dualAnalyticPotential (polytopeSlack A c y)) '' strictAnalyticPolytope A c)

/-- The analytic center realizes the maximum objective-level potential. -/
theorem lpObjectiveLevelMaxPotential_eq (P : LinearProgram m n) {z : ℝ} {y : m → ℝ}
    (ha : IsDualAnalyticCenter (lpObjectiveLevelMatrix P Unit) (lpObjectiveLevelCost P Unit z) y) :
    lpObjectiveLevelMaxPotential P z =
      dualAnalyticPotential (polytopeSlack (lpObjectiveLevelMatrix P Unit)
        (lpObjectiveLevelCost P Unit z) y) := by
  exact IsGreatest.csSup_eq ⟨⟨y, ha.1, rfl⟩,
    fun _ ⟨w, hw, heq⟩ ↦ heq ▸ ha.potential_le hw⟩

/-- The objective-level analytic center lifts to an LP central point with parameter
$\mu=b^Ty-z$ and with $x_j=\mu/s_j$. -/
theorem lpCentralPoint_of_lpObjectiveLevelCenter (P : LinearProgram m n) {z : ℝ} {y : m → ℝ}
    (ha : IsDualAnalyticCenter (lpObjectiveLevelMatrix P Unit) (lpObjectiveLevelCost P Unit z) y) :
    ∃ x, IsLPCentralPoint P (P.b ⬝ᵥ y - z) x (y, polytopeSlack P.A P.c y) := by
  let s := polytopeSlack P.A P.c y
  let μ := P.b ⬝ᵥ y - z
  let a := polytopeSlack (lpObjectiveLevelMatrix P Unit) (lpObjectiveLevelCost P Unit z) y
  let u := fun j ↦ (a j)⁻¹
  let x := fun j ↦ μ / s j
  have hpos := ha.positive_slack
  have hker : lpObjectiveLevelMatrix P Unit *ᵥ u = 0 :=
    (isDualAnalyticCenter_iff_mulVec_inv_eq_zero hpos).mp ha
  have hu : u = Sum.elim (fun j ↦ (s j)⁻¹) (fun _ ↦ μ⁻¹) := by
    funext j
    cases j <;> simp [u, a, polytopeSlack_lpObjectiveLevel, s, μ]
  have hμ : 0 < μ := by
    simpa only [polytopeSlack_lpObjectiveLevel, Sum.elim_inr] using hpos (.inr ())
  have hs (j : n) : 0 < s j := by
    simpa only [polytopeSlack_lpObjectiveLevel, Sum.elim_inl] using hpos (.inl j)
  have hprimal : x ∈ P.primalInterior := by
    have h := primalInterior_of_lpObjectiveLevel P hker (fun j ↦ inv_pos.mpr (hpos j))
    have he : (fun j ↦ u (.inl j) / ∑ i : Unit, u (.inr i)) = x := by
      funext j
      simp [hu, x, div_eq_mul_inv, mul_comm]
    rwa [he] at h
  have hdual : (y, s) ∈ P.dualInterior := by
    refine P.mem_dualInterior.mpr ⟨?_, hs⟩
    change P.Aᵀ *ᵥ y + (P.c - P.Aᵀ *ᵥ y) = P.c
    abel
  refine ⟨x, hprimal, hdual, hμ, fun j ↦ ?_⟩
  exact div_mul_cancel₀ μ (hs j).ne'

/-- A central point at $\mu$ is the analytic center of the objective section at $b^Ty-\mu$. -/
theorem lpObjectiveLevelCenter_of_lpCentralPoint {P : LinearProgram m n} {μ : ℝ}
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : IsLPCentralPoint P μ x ys) :
    IsDualAnalyticCenter (lpObjectiveLevelMatrix P Unit)
      (lpObjectiveLevelCost P Unit (P.dualObjective ys - μ)) ys.1 := by
  let A := lpObjectiveLevelMatrix P Unit
  let z := P.dualObjective ys - μ
  let s := polytopeSlack A (lpObjectiveLevelCost P Unit z) ys.1
  obtain ⟨hd, hs⟩ := P.mem_dualInterior.mp h.2.1
  have he : s = Sum.elim ys.2 (fun _ ↦ μ) := by
    rw [show s = polytopeSlack A (lpObjectiveLevelCost P Unit z) ys.1 from rfl,
      polytopeSlack_lpObjectiveLevel]
    simp [z, LinearProgram.dualObjective, polytopeSlack, ← eq_sub_iff_add_eq'.mpr hd]
  have hpos : ∀ j, 0 < s j := by
    rw [he]
    rintro (j | ⟨⟩)
    · exact hs j
    · exact h.2.2.1
  apply (isDualAnalyticCenter_iff_mulVec_inv_eq_zero hpos).2
  have hx : (fun j ↦ (s j)⁻¹) = μ⁻¹ • lpKarmarkarLift x := by
    rw [he]
    funext j
    cases j with
    | inl j =>
        change (ys.2 j)⁻¹ = μ⁻¹ * x j
        rw [← h.2.2.2 j]
        have hpx := (P.mem_primalInterior.mp h.1).2 j
        field_simp [(hs j).ne', hpx.ne']
    | inr j => simp [lpKarmarkarLift]
  rw [hx, mulVec_smul, lpObjectiveLevelMatrix_mulVec_lpKarmarkarLift, h.1.1.1, sub_self, smul_zero]

/-- On a feasible primal lift, the augmented slack pairing equals the objective gap. -/
theorem lpObjectiveLevel_lift_gap (P : LinearProgram m n) {x : n → ℝ}
    (hx : x ∈ P.primalFeasible) (z : ℝ) (y : m → ℝ) :
    lpKarmarkarLift x ⬝ᵥ
      polytopeSlack (lpObjectiveLevelMatrix P Unit) (lpObjectiveLevelCost P Unit z) y =
        P.primalObjective x - z := by
  rw [polytopeSlack, dotProduct_sub, dotProduct_transpose_mulVec,
    lpObjectiveLevelMatrix_mulVec_lpKarmarkarLift, hx.1, sub_self, dotProduct_zero, sub_zero,
    dotProduct_comm, lpObjectiveLevelCost_dotProduct_lpKarmarkarLift]

/-- The difference between the primal potential and a strict dual logarithmic potential
is the primal–dual analytic potential of the augmented pair. -/
theorem lpObjectiveLevel_potential_eq (P : LinearProgram m n)
    {x : n → ℝ} {z : ℝ} {y : m → ℝ} (hx : x ∈ P.primalInterior)
    (hs : y ∈ strictAnalyticPolytope (lpObjectiveLevelMatrix P Unit)
      (lpObjectiveLevelCost P Unit z)) :
    let s := polytopeSlack (lpObjectiveLevelMatrix P Unit) (lpObjectiveLevelCost P Unit z) y
    lpPrimalPotential P 1 z x - dualAnalyticPotential s =
      analyticPrimalDualPotential (lpKarmarkarLift x) s := by
  intro s
  have hu := lpKarmarkarLift_pos (P.mem_primalInterior.mp hx).2
  have hs' : ∀ j, 0 < s j := hs
  have hlog (j : n ⊕ Unit) : Real.log (lpKarmarkarLift x j * s j) =
    Real.log (lpKarmarkarLift x j) + Real.log (s j) :=
      Real.log_mul (hu j).ne' (hs' j).ne'
  rw [analyticPrimalDualPotential, lpObjectiveLevel_lift_gap P hx.1 z y]
  simp only [lpPrimalPotential, dualAnalyticPotential, hlog, Finset.sum_add_distrib,
    Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one]
  rw [Fintype.sum_sum_type]
  simp [lpKarmarkarLift]
  ring

/-- **Equation (4.6)** of [ye1997interior]. The primal potential exceeds the maximum
dual log-slack potential by at least $(n+1)\log(n+1)$. -/
theorem lpObjectiveLevel_primal_potential_ge (P : LinearProgram m n) {x : n → ℝ} {z : ℝ}
    {y : m → ℝ} (hx : x ∈ P.primalInterior)
    (ha : IsDualAnalyticCenter (lpObjectiveLevelMatrix P Unit) (lpObjectiveLevelCost P Unit z) y) :
    lpObjectiveLevelMaxPotential P z +
      (Fintype.card n + 1) * Real.log (Fintype.card n + 1) ≤ lpPrimalPotential P 1 z x := by
  rw [lpObjectiveLevelMaxPotential_eq P ha]
  have h := (analyticPrimalDualPotential_min
    (lpKarmarkarLift_pos (P.mem_primalInterior.mp hx).2) ha.positive_slack).1
  rw [← lpObjectiveLevel_potential_eq P hx ha.1] at h
  simp only [Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one] at h
  linarith only [h]

/-- At a central pair of the objective section, the primal and dual potentials
differ by exactly $(n+1)\log(n+1)$. -/
theorem lpObjectiveLevel_potential_eq_of_central {P : LinearProgram m n} {μ : ℝ}
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : IsLPCentralPoint P μ x ys) :
    let z := P.dualObjective ys - μ
    lpObjectiveLevelMaxPotential P z = lpPrimalPotential P 1 z x -
      (Fintype.card n + 1) * Real.log (Fintype.card n + 1) := by
  intro z
  let s := polytopeSlack (lpObjectiveLevelMatrix P Unit) (lpObjectiveLevelCost P Unit z) ys.1
  have ha := lpObjectiveLevelCenter_of_lpCentralPoint h
  have hs := ha.positive_slack
  have hu := lpKarmarkarLift_pos (P.mem_primalInterior.mp h.1).2
  have he (j : n ⊕ Unit) : lpKarmarkarLift x j * s j = μ := by
    obtain ⟨hd, _⟩ := P.mem_dualInterior.mp h.2.1
    dsimp only [s]
    rw [polytopeSlack_lpObjectiveLevel]
    cases j with
    | inl j =>
      change x j * (P.c - P.Aᵀ *ᵥ ys.1) j = μ
      rw [← eq_sub_iff_add_eq'.mpr hd]
      exact h.2.2.2 j
    | inr j => simp [lpKarmarkarLift, z, LinearProgram.dualObjective]
  have hdot : lpKarmarkarLift x ⬝ᵥ s = Fintype.card (n ⊕ Unit) * μ := by
    simp only [dotProduct, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (n ⊕ Unit) : ℝ) ≠ 0 := by positivity
  have hmean : (lpKarmarkarLift x ⬝ᵥ s) / Fintype.card (n ⊕ Unit) = μ := by
    rw [hdot, mul_div_cancel_left₀ _ hcard]
  have ht := (analyticPrimalDualPotential_min hu hs).2.mpr (fun j ↦ (he j).trans hmean.symm)
  rw [← lpObjectiveLevel_potential_eq P h.1 ha.1] at ht
  rw [lpObjectiveLevelMaxPotential_eq P ha]
  simp only [Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one] at ht
  linarith only [ht]

/-- **Equation (4.8)** of [ye1997interior] in logarithmic form. Along two
central pairs with $\mu\leq\mu_0$, the primal sum of logarithms increases
by at most $n\log 2$. -/
theorem lpCentralPoint_log_ratio_le {P : LinearProgram m n} {μ μ₀ : ℝ} {x x₀ : n → ℝ}
    {ys ys₀ : (m → ℝ) × (n → ℝ)} (h : IsLPCentralPoint P μ x ys)
    (h₀ : IsLPCentralPoint P μ₀ x₀ ys₀) (hμ : μ ≤ μ₀) :
    dualAnalyticPotential x - dualAnalyticPotential x₀ ≤
      Fintype.card n * Real.log 2 := by
  have hx := (P.mem_primalInterior.mp h.1).2
  have hx₀ := (P.mem_primalInterior.mp h₀.1).2
  have hs := (P.mem_dualInterior.mp h.2.1).2
  have hcross : x ⬝ᵥ ys₀.2 + x₀ ⬝ᵥ ys.2 = x ⬝ᵥ ys.2 + x₀ ⬝ᵥ ys₀.2 := by
    rw [← P.dualityGap_eq_dotProduct h.primalFeasible h₀.dualFeasible,
      ← P.dualityGap_eq_dotProduct h₀.primalFeasible h.dualFeasible,
      ← P.dualityGap_eq_dotProduct h.primalFeasible h.dualFeasible,
      ← P.dualityGap_eq_dotProduct h₀.primalFeasible h₀.dualFeasible]
    unfold LinearProgram.dualityGap
    ring
  have hnn : 0 ≤ x₀ ⬝ᵥ ys.2 :=
    dotProduct_nonneg_of_nonneg (fun j ↦ (hx₀ j).le) (fun j ↦ (hs j).le)
  rw [h.dotProduct_eq, h₀.dotProduct_eq] at hcross
  have hbound : x ⬝ᵥ ys₀.2 ≤ 2 * Fintype.card n * μ₀ := by
    have hm := mul_le_mul_of_nonneg_left hμ (by positivity : (0 : ℝ) ≤ Fintype.card n)
    linarith only [hcross, hnn, hm]
  have hsum : (∑ j, (x j / (2 * x₀ j) - 1)) ≤ 0 := by
    have he (j : n) : x j / (2 * x₀ j) = x j * ys₀.2 j / (2 * μ₀) := by
      rw [← h₀.2.2.2 j]
      have hp := (P.mem_dualInterior.mp h₀.2.1).2 j
      field_simp [(hx₀ j).ne', hp.ne']
    rw [Finset.sum_sub_distrib, Finset.sum_congr rfl (fun j _ ↦ he j), ← Finset.sum_div]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change (x ⬝ᵥ ys₀.2) / (2 * μ₀) - Fintype.card n ≤ 0
    have hdiv := (div_le_iff₀ (mul_pos two_pos h₀.2.2.1)).2
      (show x ⬝ᵥ ys₀.2 ≤ (Fintype.card n : ℝ) * (2 * μ₀) by linarith only [hbound])
    linarith only [hdiv]
  have hl := (Real.sum_log_sub_sum_log_le_sum_div_sub_one
    (fun j ↦ mul_pos two_pos (hx₀ j)) hx).trans hsum
  simp_rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (hx₀ _).ne'] at hl
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hl
  unfold dualAnalyticPotential
  linarith only [hl]

/-- **Proposition 4.2** of [ye1997interior]. From a central start with
$z_0=b^Ty_0-\mu_0$, a threshold $z\geq z_0$ below a feasible dual objective has
a central primal point for which both lower bounds (4.4) and (4.5) hold. -/
theorem proposition_4_2 (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    {μ₀ : ℝ} {x₀ : n → ℝ} {ys₀ ysStar : (m → ℝ) × (n → ℝ)}
    (h₀ : IsLPCentralPoint P μ₀ x₀ ys₀) (hStar : ysStar ∈ P.dualFeasible)
    {z : ℝ} (hz : P.dualObjective ys₀ - μ₀ ≤ z) (hzStar : z < P.dualObjective ysStar) :
    let z₀ := P.dualObjective ys₀ - μ₀
    ∃ x ys, IsLPCentralPoint P (P.dualObjective ys - z) x ys ∧
      let L := (Fintype.card n + 1) * Real.log ((P.primalObjective x - z) /
        (P.primalObjective x₀ - z₀)) - Fintype.card n * Real.log 2
      lpObjectiveLevelMaxPotential P z₀ + L ≤ lpObjectiveLevelMaxPotential P z ∧
        ∀ v ∈ P.primalInterior,
          lpPrimalPotential P 1 z₀ x₀ + L ≤ lpPrimalPotential P 1 z v := by
  intro z₀
  obtain ⟨y, ha, _⟩ :=
    existsUnique_lpObjectiveLevelCenter (k := Unit) P hA h₀.1 h₀.2.1 hStar hzStar
  obtain ⟨x, hx⟩ := lpCentralPoint_of_lpObjectiveLevelCenter P ha
  let ys := (y, polytopeSlack P.A P.c y)
  let μ := P.dualObjective ys - z
  have h : IsLPCentralPoint P μ x ys := hx
  have hμ : μ ≤ μ₀ := by
    by_contra! hgt
    have hmono := (theorem_2_17_ii h₀ h hgt).2
    change P.dualObjective ys₀ - μ₀ ≤ z at hz
    dsimp only [μ] at hgt
    linarith only [hmono, hz, hgt]
  have hlog := lpCentralPoint_log_ratio_le h h₀ hμ
  have hz_eq : P.dualObjective ys - μ = z := sub_sub_cancel _ _
  have hpot := lpObjectiveLevel_potential_eq_of_central h
  dsimp only at hpot
  rw [hz_eq] at hpot
  have hpot₀ := lpObjectiveLevel_potential_eq_of_central h₀
  change lpObjectiveLevelMaxPotential P z₀ = _ at hpot₀
  have hgap : 0 < P.primalObjective x - z :=
    sub_pos.mpr ((sub_pos.mp h.2.2.1).trans_le
      (P.weak_duality_theorem_1_11 h.primalFeasible h.dualFeasible))
  have hgap₀ : 0 < P.primalObjective x₀ - z₀ :=
    sub_pos.mpr ((sub_lt_self _ h₀.2.2.1).trans_le
      (P.weak_duality_theorem_1_11 h₀.primalFeasible h₀.dualFeasible))
  have hratio := Real.log_div hgap.ne' hgap₀.ne'
  refine ⟨x, ys, h, ?_, fun v hv ↦ ?_⟩
  · rw [hratio]
    simp only [lpPrimalPotential] at hpot hpot₀
    linarith only [hpot, hpot₀, hlog]
  · rw [hratio]
    have hl := lpObjectiveLevel_primal_potential_ge P hv ha
    simp only [lpPrimalPotential] at hpot hl ⊢
    linarith only [hl, hpot, hlog]

end Ye
