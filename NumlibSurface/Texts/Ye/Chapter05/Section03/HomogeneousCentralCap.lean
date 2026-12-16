/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousSplitStandard

/-!
# Ye, Section 5.3.2: Theorem 5.10 through a central cap

A proof of the operation count of Theorem 5.10 of [ye1997interior] with the rank-one updates of
Section 5.1: the split standard form of (HSDP) with one cap row starts at its exact center, the
finite selective algorithm runs on it, and one face projection returns a strictly self-complementary
solution of (HSDP).

## Main definitions

* `Ye.homogeneousCappedStandard`: the capped split form of (HSDP).
* `Ye.homogeneousCappedStart`: its central start.

## Main results

* Theorem 5.10, `Ye.theorem_5_10_homogeneous_cap_selective`: the condition-based operation count
  through the cap.
-/

open Matrix Set
open scoped Matrix BigOperators

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

local notation "R" => (m ⊕ Unit) ⊕ (n ⊕ Unit)
local notation "V" => (m ⊕ Unit) ⊕ ((m ⊕ Unit) ⊕ ((n ⊕ Unit) ⊕ (n ⊕ Unit)))

/-- A radius for the split free multipliers, computed from any right
inverse of the original constraint matrix. -/
noncomputable def homogeneousSplitCapRadius (P : LinearProgram m n)
    (J : Matrix n m ℝ) : ℝ :=
  1 + ((Fintype.card n : ℝ) + 1) * ∑ i, ∑ j, |J j i| * (|P.c j| + 1)

/-- The radius for the strictly positive split start is positive. -/
theorem homogeneousSplitCapRadius_pos (P : LinearProgram m n) (J : Matrix n m ℝ) :
    0 < homogeneousSplitCapRadius P J := by
  unfold homogeneousSplitCapRadius
  positivity

/-- A right inverse of the original matrix bounds all optimal HSD
multipliers in the one-norm. -/
theorem homogeneousSplitCapRadius_bounds (P : LinearProgram m n) [DecidableEq m]
    (J : Matrix n m ℝ) (hJ : P.A * J = 1)
    {q : HomogeneousSelfDualPoint m n} (hq : IsHomogeneousTerminationSolution P q) :
    (∑ i, |q.y i|) ≤ homogeneousSplitCapRadius P J := by
  let N := (Fintype.card n : ℝ) + 1
  have hN : 0 ≤ N := by unfold N; positivity
  have hbounds := homogeneousSelfDual_zero_coordinate_bounds
    (x₀ := (1 : n → ℝ)) (s₀ := (1 : n → ℝ)) (by simp) (by simp) hq.1 hq.2.1
  rw [homogeneousSelfDualOffsets_unitStart] at hbounds
  have ht : q.tau ≤ N := hbounds.1
  have hs (j : n) : q.s j ≤ N := by simpa [N] using hbounds.2.2.2 j
  have hS := hq.1.1.2.1
  rw [hq.2.1, zero_smul, sub_zero] at hS
  have he : P.Aᵀ *ᵥ q.y = q.tau • P.c - q.s := by rw [← hS]; abel
  have hY : q.y = Jᵀ *ᵥ (q.tau • P.c - q.s) := by
    rw [← he, mulVec_mulVec, ← transpose_mul, hJ, transpose_one, one_mulVec]
  have hb (j : n) : |q.tau * P.c j - q.s j| ≤ N * (|P.c j| + 1) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hq.1.2.2.1, abs_of_nonneg (hq.1.2.2.2.1 j), mul_add, mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_right ht (abs_nonneg _)) (hs j)
  calc
    _ ≤ ∑ i : m, ∑ j, N * (|J j i| * (|P.c j| + 1)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hY]
      change |∑ j, J j i * (q.tau * P.c j - q.s j)| ≤ _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
      simp only [← Finset.mul_sum, homogeneousSplitCapRadius, N]
      exact le_add_of_nonneg_left zero_le_one

/-- The HSD cap mean is four times the initial homogeneous gap. -/
def homogeneousCentralCapMean (n : Type*) [Fintype n] : ℝ := 4 * ((Fintype.card n : ℝ) + 1)

/-- The extra cap makes the positive split start central while retaining a
strictly self-complementary original optimum at a sufficient radius. -/
noncomputable def homogeneousCappedStandard (P : LinearProgram m n) (r : ℝ) :
    LinearProgram (R ⊕ Unit) (V ⊕ Unit) :=
  let Q := homogeneousSplitStandard P
  let u := homogeneousSplitStart (m := m) (n := n) r
  let w := lpCentralCapWeights Q u (homogeneousCentralCapMean n)
  lpOneRowCap Q w (w ⬝ᵥ u + 1)

/-- The explicit central primal-dual start for the homogeneous cap. -/
noncomputable def homogeneousCappedStart (P : LinearProgram m n) {r : ℝ} (hr : 0 < r) :
    PrimalDualPotentialState (homogeneousCappedStandard P r) :=
  lpCentralCapStart _ (homogeneousSplitStart_mem_primalInterior P hr) (by
    unfold homogeneousCentralCapMean
    positivity)

/-- Every Euclidean central neighborhood contains the constructed start. -/
theorem homogeneousCappedStart_mem_centralNeighborhoodTwo (P : LinearProgram m n)
    {r : ℝ} (hr : 0 < r) {η : ℝ} (hη : 0 ≤ η) :
    homogeneousCappedStart P hr ∈ centralNeighborhoodTwo (homogeneousCappedStandard P r) η :=
  lpCentralCapStart_mem_centralNeighborhoodTwo _ _ _ hη

private theorem max_add_max_neg (u : ℝ) : max u 0 + max (-u) 0 = |u| := by
  rcases le_total 0 u with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

/-- A strict HSD solution within the multiplier radius lifts to an
optimal point of the capped standard form. -/
theorem homogeneousSplitLift_fits_centralCap (P : LinearProgram m n)
    {r : ℝ} (hr : 0 < r) {q : HomogeneousSelfDualPoint m n}
    (hq : IsHomogeneousTerminationSolution P q) (hqr : (∑ i, |q.y i|) ≤ r) :
    let Q := homogeneousSplitStandard P
    let u := homogeneousSplitStart (m := m) (n := n) r
    let w := lpCentralCapWeights Q u (homogeneousCentralCapMean n)
    w ⬝ᵥ homogeneousSplitLift q ≤ w ⬝ᵥ u + 1 := by
  classical
  intro Q u w
  let N := (Fintype.card n : ℝ) + 1
  have hN : 0 < N := by unfold N; positivity
  have hθ := hq.2.1
  have hqsum := hq.augmented_properties.1
  have hn : (∑ j, q.x j) + q.tau + ((∑ j, q.s j) + q.kappa) = N := by
    simp only [homogeneousTerminationPrimal, homogeneousSelfDualSkewSlack,
      Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_add_distrib] at hqsum
    change _ = (Fintype.card n : ℝ) + 1
    linarith only [hqsum]
  have hs (j : V) : 0 < u j := (homogeneousSplitStart_mem_primalInterior P hr).2 j
  have hobj : Q.primalObjective (homogeneousSplitLift q) = 0 := by
    unfold Q
    rw [homogeneousSplitStandard_primalObjective, homogeneousSplitPoint_lift]
    simp [homogeneousSelfDualObjective, hθ]
  have hobj₀ : Q.primalObjective u = N := by
    unfold Q u
    rw [homogeneousSplitStandard_primalObjective, homogeneousSplitPoint_start,
      homogeneousSelfDualObjective, homogeneousSelfDualOffsets_unitStart, mul_one]
  have hrel : (∑ i, homogeneousSplitLift q i / u i) = (∑ i, |q.y i|) / r + N := by
    simp only [u, Fintype.sum_sum_type, Fintype.sum_unique, homogeneousSplitLift,
      homogeneousSplitStart, homogeneousSelfDualSkewPrimal, homogeneousSelfDualSkewSlack,
      Sum.elim_inl, Sum.elim_inr, div_one, hθ, max_self, neg_zero, zero_div, add_zero]
    rw [← Finset.sum_div, ← Finset.sum_div]
    have hsum : (∑ i, max (q.y i) 0) + (∑ i, max (-q.y i) 0) = ∑ i, |q.y i| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ max_add_max_neg (q.y i)
    rw [← add_assoc, ← add_div, hsum, hn]
  have hcount : (Fintype.card V : ℝ) = 2 * (Fintype.card m : ℝ) + 2 * N + 2 := by
    simp [Fintype.card_sum, N]
    ring
  change lpCentralCapWeights Q u _ ⬝ᵥ homogeneousSplitLift q ≤
    lpCentralCapWeights Q u _ ⬝ᵥ u + 1
  rw [lpCentralCapWeights_dotProduct, lpCentralCapWeights_dotProduct, hrel, hobj, hobj₀]
  have hone : (∑ i : V, u i / u i) = (Fintype.card V : ℝ) := by
    calc
      _ = ∑ _i : V, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ div_self (hs i).ne'
      _ = _ := by simp
  rw [zero_div, sub_zero, hone, hcount]
  have hrel₁ : (∑ i, |q.y i|) / r ≤ 1 :=
    (div_le_iff₀ hr).mpr (by rwa [one_mul])
  have hmean : N / homogeneousCentralCapMean n = 1 / 4 := by
    change N / (4 * N) = _
    field_simp [hN.ne']
  rw [hmean]
  have hm : 0 ≤ (Fintype.card m : ℝ) := Nat.cast_nonneg _
  linarith only [hrel₁, hN.le, hm]

/-- A strictly complementary optimum of the capped LP decodes to a
strictly self-complementary HSD optimum whenever the cap retains a
strictly self-complementary HSD point. -/
theorem homogeneousCappedStandard_decode {P : LinearProgram m n} {r : ℝ} (hr : 0 < r)
    {q : HomogeneousSelfDualPoint m n} (hq : IsHomogeneousTerminationSolution P q)
    (hqr : (∑ i, |q.y i|) ≤ r) {x : V ⊕ Unit → ℝ}
    {ys : ((R ⊕ Unit) → ℝ) × ((V ⊕ Unit) → ℝ)}
    (hx : (homogeneousCappedStandard P r).strictlyComplementary x ys) :
    IsHomogeneousTerminationSolution P (homogeneousSplitPoint (x ∘ Sum.inl)) := by
  let Q := homogeneousSplitStandard P
  let u := homogeneousSplitStart (m := m) (n := n) r
  let w := lpCentralCapWeights Q u (homogeneousCentralCapMean n)
  let b := w ⬝ᵥ u + 1
  let Cap := lpOneRowCap Q w b
  let s := homogeneousSplitPoint (x ∘ Sum.inl)
  have hopt := homogeneousSplitLift_optimal P hq.1 hq.2.1
  have hbound : w ⬝ᵥ homogeneousSplitLift q ≤ b :=
    homogeneousSplitLift_fits_centralCap P hr hq hqr
  let v := Sum.elim (homogeneousSplitLift q) (fun _ : Unit ↦ b - w ⬝ᵥ homogeneousSplitLift q)
  have hv : v ∈ Cap.primalOptimal := lpOneRowCap_lift_optimal Q w hopt hbound
  have hX : x ∈ Cap.primalOptimal := by
    have he := (Cap.objective_eq_iff_complementary hx.1 hx.2.1).mpr hx.2.2.1
    exact (Cap.strong_duality_theorem_1_12 x).mpr ⟨hx.1, ys, hx.2.1, he⟩
  have hsOpt : x ∘ Sum.inl ∈ Q.primalOptimal := lpOneRowCap_project_optimal Q w hopt hbound hX
  have hs : s ∈ homogeneousSelfDualLP P (homogeneousSelfDualOffsets P 1 0 1) :=
    homogeneousSplitPoint_mem_LP P hsOpt.1
  have hθ : s.theta = 0 := by
    have he := hsOpt.2 hopt.1
    change Q.primalObjective (x ∘ Sum.inl) ≤ Q.primalObjective (homogeneousSplitLift q) at he
    unfold Q at he
    rw [homogeneousSplitStandard_primalObjective, homogeneousSplitStandard_primalObjective,
      homogeneousSplitPoint_lift, homogeneousSelfDualObjective, homogeneousSelfDualObjective,
      hq.2.1, mul_zero] at he
    have hN : 0 < (homogeneousSelfDualOffsets P 1 0 1).gap := by
      rw [homogeneousSelfDualOffsets_unitStart]
      positivity
    have hn := homogeneousSelfDualObjective_nonneg hs
    change 0 ≤ (homogeneousSelfDualOffsets P 1 0 1).gap * s.theta at hn
    exact (nonpos_of_mul_nonpos_right he hN).antisymm (nonneg_of_mul_nonneg_right hn hN)
  refine ⟨hs, hθ, fun j ↦ ?_⟩
  rcases lt_or_ge 0 (homogeneousTerminationPrimal q j) with hp | hp
  · have he : 0 < v (.inl (.inr (.inr (.inl j)))) := hp
    have hh := primalOptimal_support_subset_strictlyComplementary hx hv he
    have hhpos : 0 < homogeneousTerminationPrimal s j := by cases j <;> exact hh
    have hs₀ : 0 ≤ homogeneousSelfDualSkewSlack s j := by
      rcases j with (j | ⟨⟩)
      · exact hs.2.2.2.1 j
      · exact hs.2.2.2.2
    linarith only [hhpos, hs₀]
  · have hqj := hq.2.2 j
    have he : 0 < v (.inl (.inr (.inr (.inr j)))) := by
      change 0 < homogeneousSelfDualSkewSlack q j
      linarith only [hqj, hp]
    have hh := primalOptimal_support_subset_strictlyComplementary hx hv he
    have hhpos : 0 < homogeneousSelfDualSkewSlack s j := by cases j <;> exact hh
    have hs₀ : 0 ≤ homogeneousTerminationPrimal s j := by
      rcases j with (j | ⟨⟩)
      · exact hs.2.1 j
      · exact hs.2.2.1
    linarith only [hhpos, hs₀]


/-- The cap preserves full row rank of the split homogeneous system. -/
theorem homogeneousCappedStandard_linearIndependent (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (r : ℝ) :
    LinearIndependent ℝ (homogeneousCappedStandard P r).A :=
  lpOneRowCap_linearIndependent _ (homogeneousSplitStandard_linearIndependent P hA) _ _

open scoped Classical in
/-- **Theorem 5.10** of [ye1997interior], condition-based accelerated arithmetic through the
cap reduction. The capped LP starts at its exact center, and the finite
selective run with one compatible face solve returns a strict HSD optimum.
The operation count starts with the explicitly given split cap, with a
right inverse of the original constraints used to choose its radius. -/
theorem theorem_5_10_homogeneous_cap_selective (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (J : Matrix n m ℝ) (hJ : P.A * J = 1) :
    let r := homogeneousSplitCapRadius P J
    let _Q := homogeneousCappedStandard P r
    let q₀ := homogeneousCappedStart P (homogeneousSplitCapRadius_pos P J)
    let hQ := homogeneousCappedStandard_linearIndependent P hA r
    let N := (Fintype.card (V ⊕ Unit) : ℝ)
    ∃ ε > 0,
      let B := rankOnePotentialIterationBudget q₀ ε / (9 / 250 : ℝ)
      let run := finiteSelectiveRun hQ ε q₀
      ∃ k ≤ ⌈B⌉₊,
        let updates := ∑ i ∈ Finset.range k, ((selectivePotentialResetIndices
          (run i).1 (run (i + 1)).1.point).card : ℝ)
        rankOnePotentialArithmeticCharge (Fintype.card (R ⊕ Unit))
          (Fintype.card (V ⊕ Unit)) k updates 0 +
          (lpDenseCompatibleTryExactTermination (run k).2).2 ≤
            396 * N ^ 3 * (max (B / Real.sqrt N) 0 + 1) ∧
        ∃ p, (lpDenseCompatibleTryExactTermination (run k).2).1 = some p ∧
          IsHomogeneousTerminationSolution P (homogeneousSplitPoint (p.1 ∘ Sum.inl)) := by
  classical
  intro r Q q₀ hQ N
  have hr : 0 < r := homogeneousSplitCapRadius_pos P J
  have hqc : q₀ ∈ centralNeighborhoodTwo Q (1 / 4) :=
    homogeneousCappedStart_mem_centralNeighborhoodTwo P hr (by norm_num)
  have hdim : Fintype.card (R ⊕ Unit) ≤ Fintype.card (V ⊕ Unit) := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have hzero : Q.b ≠ 0 := by
    intro h
    have he := congrFun h (Sum.inl (Sum.inl (Sum.inr ())))
    change -(homogeneousSelfDualOffsets P 1 0 1).gap = 0 at he
    rw [homogeneousSelfDualOffsets_unitStart] at he
    have hn : (0 : ℝ) < Fintype.card n + 1 := by positivity
    exact (neg_ne_zero.mpr hn.ne') he
  have hinj : Function.Injective Q.Aᵀ.mulVec := by
    change Function.Injective (fun v : R ⊕ Unit → ℝ ↦ Q.Aᵀ *ᵥ v)
    simpa only [mulVec_transpose] using vecMul_injective_of_linearIndependent hQ
  have hN : 0 < N := by unfold N; positivity
  have hbal (i : V ⊕ Unit) :
      selectiveTrialBalance (V ⊕ Unit) * q₀.gap ≤ q₀.x i * q₀.ys.2 i := by
    have hβ : selectiveTrialBalance (V ⊕ Unit) ≤ 3 / (4 * N) := by
      change 1 / (2 * N) ≤ 3 / (4 * N)
      field_simp [hN.ne']
      linarith only [hN]
    exact (mul_le_mul_of_nonneg_right hβ q₀.gap_pos.le).trans
      (lpSupportBalance_of_centralNeighborhoodTwo hqc i)
  obtain ⟨x, ys, hcomp⟩ := (Q.strict_complementarity_theorem_1_14
    ⟨q₀.x, q₀.primalInterior.1⟩ ⟨q₀.ys, q₀.dualInterior.1⟩).1
  let I := Finset.univ.filter fun i ↦ 0 < x i
  have hI : (↑I : Set (V ⊕ Unit)) = {i | 0 < x i} := by
    ext i
    simp [I]
  let smin := Finset.univ.inf' Finset.univ_nonempty q₀.ys.2
  have hsmin : 0 < smin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ q₀.dualInterior.2 i
  have hs (i : V ⊕ Unit) : smin ≤ q₀.ys.2 i := Finset.inf'_le _ (Finset.mem_univ i)
  let ε := finiteSelectiveProjectionTolerance I q₀ smin
  have hε : 0 < ε := by
    have hβ : 0 < selectiveTrialBalance (V ⊕ Unit) := by
      unfold selectiveTrialBalance
      positivity
    have hξ := (strictComplementaritySize_spec q₀ hinj hcomp).1
    have htol := lpProjectionTolerance_pos q₀ hinj hcomp I hβ
    have hcap : 0 < finiteSelectiveCoordinateCap q₀ smin :=
      div_pos (add_pos (Real.exp_pos _) q₀.gap_pos) hsmin
    exact div_pos (mul_pos (mul_pos hβ hξ) htol) hcap
  obtain ⟨k, hk, _, _, hwork, p, hp, _, _, _⟩ :=
    theorem_5_4_finite_selective_compatible_arithmetic Q hQ hdim hzero q₀ hbal
      hsmin hs hcomp I hI hε le_rfl
  obtain ⟨q, hqLP, hqθ, hqx, hqτ⟩ :=
    exists_homogeneousSelfDual_strictlySelfComplementary P 1 0 1 (by simp) (by simp)
  have hq : IsHomogeneousTerminationSolution P q :=
    ⟨hqLP, hqθ, by rintro (j | ⟨⟩); exacts [hqx j, hqτ]⟩
  have hpcomp : Q.strictlyComplementary p.1 p.2 := by
    let saved := (finiteSelectiveRun hQ ε q₀ k).2
    let I' := lpDominantPrimalSupport saved.x saved.ys.2
    change (lpDenseCompatibleFaceProjection saved I').1.bind _ = some p at hp
    cases ho : (lpDenseCompatibleFaceProjection saved I').1 with
    | none => simp [ho] at hp
    | some d =>
      simp only [ho, Option.bind_some] at hp
      split at hp
      next hc =>
        obtain rfl := Option.some.inj hp
        exact hc
      next => simp at hp
  exact ⟨ε, hε, k, hk, hwork, p, hp,
    homogeneousCappedStandard_decode hr hq (homogeneousSplitCapRadius_bounds P J hJ hq) hpcomp⟩

end Ye
