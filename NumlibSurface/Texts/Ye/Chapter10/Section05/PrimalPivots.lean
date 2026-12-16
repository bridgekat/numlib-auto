/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter10.Section05.BasisPerturbation

/-!
# Ye, Section 10.5.1: Primal ratio-test steps for basis identification

This module formalizes Algorithm 10.2 of [ye1997interior], the primal phase of the optimal-basis
identifier. A move decreases one positive nonbasic variable of the prescribed support. It either
reaches zero or pivots into the basis when a basic variable reaches zero first. The number of
positive nonbasic variables strictly decreases, so the phase terminates.

## Main definitions

* Algorithm 10.2, `Ye.algorithm_10_2`: one primal ratio-test move.

## Main results

* `Ye.algorithm_10_2_terminates`: the primal phase reaches a state with no eligible positive
  nonbasic variable.
-/

namespace Ye

open Matrix Set LinearProgram

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A feasible primal point with an invertible basis and possibly positive
nonbasic coordinates. -/
def IsSuperBasicPrimal (P : LinearProgram m n) (B : Set n) (x : n → ℝ) : Prop :=
  P.IsColumnBasis B ∧ x ∈ P.primalFeasible

/-- The primal direction changes the chosen nonbasic coordinate by minus
one and compensates using the basic columns. -/
def primalBasisDirection (P : LinearProgram m n) (B : Set n) (j : n) (d : n → ℝ) : Prop :=
  P.A *ᵥ d = 0 ∧ d j = -1 ∧ ∀ i ∉ insert j B, d i = 0

/-- Feasible step lengths for the primal ratio test, capped at the value
that makes the entering variable zero. -/
def primalBasisRatioDomain (x d : n → ℝ) (j : n) : Set ℝ :=
  {t | t ∈ Icc 0 (x j) ∧ ∀ i, 0 ≤ x i + t * d i}

/-- **Algorithm 10.2** of [ye1997interior] as a single move. The chosen
nonbasic variable must belong to the prescribed positive support. A pivot
replaces a blocking basic variable with the entering variable. -/
def algorithm_10_2 (P : LinearProgram m n) (I B : Set n) (x : n → ℝ)
    (B' : Set n) (x' : n → ℝ) : Prop :=
  P.IsColumnBasis B' ∧ ∃ j ∈ I \ B, 0 < x j ∧
    ∃ d, primalBasisDirection P B j d ∧ ∃ t, IsGreatest (primalBasisRatioDomain x d j) t ∧
      x' = x + t • d ∧ ((t = x j ∧ B' = B) ∨
        (t < x j ∧ ∃ i ∈ B, x' i = 0 ∧ d i < 0 ∧ B' = insert j (B \ {i})))

omit [Fintype n] in
/-- The primal ratio-test interval has a greatest member at any feasible
starting point. -/
theorem primalBasisRatioDomain_exists_isGreatest {x d : n → ℝ} (hx : ∀ i, 0 ≤ x i) (j : n) :
    ∃ t, IsGreatest (primalBasisRatioDomain x d j) t := by
  let S : Set ℝ := ⋂ i, {t | 0 ≤ x i + t * d i}
  have hS : IsClosed S := isClosed_iInter fun i ↦ isClosed_le continuous_const (by fun_prop)
  have he : primalBasisRatioDomain x d j = Icc 0 (x j) ∩ S := by
    ext t
    simp only [primalBasisRatioDomain, mem_ofPred_eq, mem_inter_iff, S, mem_iInter]
  have hK : IsCompact (primalBasisRatioDomain x d j) := by
    rw [he]
    exact isCompact_Icc.inter_right hS
  have h₀ : (0 : ℝ) ∈ primalBasisRatioDomain x d j :=
    ⟨⟨le_rfl, hx j⟩, fun i ↦ by simpa only [zero_mul, add_zero] using hx i⟩
  exact hK.exists_isGreatest ⟨0, h₀⟩

omit [Fintype m] in
/-- Every primal move preserves feasibility and supplies another
super-basic primal point. -/
theorem algorithm_10_2_preserves_superBasic {P : LinearProgram m n} {I B B' : Set n}
    {x x' : n → ℝ} (hx : IsSuperBasicPrimal P B x) (h : algorithm_10_2 P I B x B' x') :
    IsSuperBasicPrimal P B' x' := by
  obtain ⟨hB, j, _, _, d, hd, t, ht, rfl, _⟩ := h
  refine ⟨hB, P.mem_primalFeasible.mpr ⟨?_, ht.1.2⟩⟩
  rw [mulVec_add, mulVec_smul, hd.1, smul_zero, add_zero]
  exact (P.mem_primalFeasible.mp hx.2).1

/-- The nonbasic coordinates still requiring a move. -/
def positiveNonbasic (B : Set n) (x : n → ℝ) : Set n :=
  {i | i ∉ B ∧ 0 < x i}

omit [Fintype m] in
/-- The modification never creates a positive nonbasic coordinate and
removes the entering coordinate from the set requiring a move. -/
theorem algorithm_10_2_positiveNonbasic_ssubset {P : LinearProgram m n} {I B B' : Set n}
    {x x' : n → ℝ} (h : algorithm_10_2 P I B x B' x') :
    positiveNonbasic B' x' ⊂ positiveNonbasic B x := by
  obtain ⟨_, j, hj, hxj, d, hd, t, _, hx', hcase⟩ := h
  have hJ : j ∈ positiveNonbasic B x := ⟨hj.2, hxj⟩
  have hsame (i : n) (hij : i ≠ j) (hiB : i ∉ B) : x' i = x i := by
    have hz := hd.2.2 i (by simp [hij, hiB])
    rw [hx']
    simp [hz]
  rcases hcase with ⟨rfl, rfl⟩ | ⟨_, i, hiB, hi', _, rfl⟩
  · have hzj : x' j = 0 := by
      rw [hx']
      simp [hd.2.1]
    refine ssubset_iff_subset_ne.mpr ⟨?_, fun hEq ↦ ?_⟩
    · intro i hi
      have hij : i ≠ j := fun he ↦ hi.2.ne' (he ▸ hzj)
      exact ⟨hi.1, (hsame i hij hi.1) ▸ hi.2⟩
    · have hj' : j ∈ positiveNonbasic B' x' := hEq.symm ▸ hJ
      have hp := hj'.2
      rw [hzj] at hp
      exact lt_irrefl _ hp
  · refine ssubset_iff_subset_ne.mpr ⟨?_, fun hEq ↦ ?_⟩
    · intro k hk
      have hkj : k ≠ j := fun he ↦ hk.1 (by simp [he])
      have hki : k ≠ i := fun he ↦ hk.2.ne' (he ▸ hi')
      have hkB : k ∉ B := fun hb ↦ hk.1 (by simp [hb, hki])
      exact ⟨hkB, (hsame k hkj hkB) ▸ hk.2⟩
    · have hj' : j ∈ positiveNonbasic (insert j (B \ {i})) x' := hEq.symm ▸ hJ
      exact hj'.1 (by simp)

omit [Fintype m] in
/-- Strict decrease of the number of positive nonbasic coordinates bounds
the number of completed moves in the primal phase. -/
theorem algorithm_10_2_primal_move_bound {P : LinearProgram m n} {I : Set n}
    {B : ℕ → Set n} {x : ℕ → n → ℝ} {T : ℕ}
    (h : ∀ k < T, algorithm_10_2 P I (B k) (x k) (B (k + 1)) (x (k + 1))) :
    T ≤ (positiveNonbasic (B 0) (x 0)).ncard := by
  have hc (k : ℕ) (hk : k ≤ T) :
      k + (positiveNonbasic (B k) (x k)).ncard ≤ (positiveNonbasic (B 0) (x 0)).ncard := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hp := algorithm_10_2_positiveNonbasic_ssubset (h k (Nat.lt_of_succ_le hk))
      have hs := Set.ncard_lt_ncard hp
      have h₀ := ih (Nat.le_of_succ_le hk)
      omega
  exact (Nat.le_add_right _ _).trans (hc T le_rfl)

omit [Fintype m] in
/-- Every entering column admits a primal direction, and any basic column
with a nonzero direction coefficient can be exchanged for it. -/
theorem exists_primalBasisDirection_exchange {P : LinearProgram m n} {B : Set n}
    (hB : P.IsColumnBasis B) {j : n} (hj : j ∉ B) :
    ∃ d, primalBasisDirection P B j d ∧
      ∀ i ∈ B, d i ≠ 0 → P.IsColumnBasis (insert j (B \ {i})) := by
  classical
  let v (k : n) : m → ℝ := P.Aᵀ k
  have hvspan : Submodule.span ℝ (v '' B) = ⊤ := hB.2
  have hvind : LinearIndepOn ℝ v B := hB.1
  have hjspan : v j ∈ Submodule.span ℝ (v '' B) := by rw [hvspan]; exact Submodule.mem_top
  obtain ⟨z, hz, hzsum⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp hjspan
  have hz₀ : ∀ i ∉ B, z i = 0 := (Finsupp.mem_supported' ℝ z).mp hz
  let d : n → ℝ := (z : n → ℝ) - Pi.single j 1
  have hzmul : P.A *ᵥ (z : n → ℝ) = P.Aᵀ j := by
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_fintype z (fun k (a : ℝ) ↦ a • v k)
        (fun k ↦ zero_smul ℝ (v k))] at hzsum
    have he : (∑ k, z k • v k) = P.A *ᵥ (z : n → ℝ) := by
      ext i
      simp [v, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    exact he.symm.trans hzsum
  refine ⟨d, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [show d = (z : n → ℝ) - Pi.single j 1 from rfl, mulVec_sub, hzmul, mulVec_single_one]
    exact sub_self _
  · simp [d, hz₀ j hj]
  · intro i hi
    have hij : i ≠ j := fun he ↦ hi (he ▸ mem_insert j B)
    have hiB : i ∉ B := fun hb ↦ hi (mem_insert_of_mem j hb)
    simp [d, hz₀ i hiB, Pi.single_eq_of_ne hij]
  · intro i hi hdi
    have hij : i ≠ j := fun he ↦ hj (he ▸ hi)
    have hzi : z i ≠ 0 := by simpa [d, Pi.single_eq_of_ne hij] using hdi
    let E : Set n := B \ {i}
    have hnot : v j ∉ Submodule.span ℝ (v '' E) := by
      intro hm
      obtain ⟨w, hw, hwsum⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp hm
      have hwB : w ∈ Finsupp.supported ℝ ℝ B := Finsupp.supported_mono (sdiff_subset) hw
      have he := (linearIndepOn_iffₛ.mp hvind) z hz w hwB (hzsum.trans hwsum.symm)
      exact hzi (he ▸ (Finsupp.mem_supported' ℝ w).mp hw i (by simp [E]))
    have hBE : B = insert i E := by
      simp [E, hi]
    have hi' : v i ∈ Submodule.span ℝ (v '' insert j E) := by
      rw [Set.image_insert_eq]
      apply mem_span_insert_exchange ?_ hnot
      simpa only [← Set.image_insert_eq, ← hBE] using hjspan
    refine ⟨((hvind.mono sdiff_subset : LinearIndepOn ℝ v E).insert hnot), ?_⟩
    change Submodule.span ℝ (v '' insert j E) = ⊤
    apply top_unique
    rw [← hvspan]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, hk, rfl⟩
    by_cases hki : k = i
    · subst k
      exact hi'
    · exact Submodule.subset_span (mem_image_of_mem _ (mem_insert_of_mem _ ⟨hk, hki⟩))

omit [Fintype n] in
/-- A capped ratio test which stops before its cap has an active zero
coordinate with negative directional change. -/
theorem primalBasisRatio_active [Finite n] {j : n} {x d : n → ℝ} (hx : ∀ i, 0 ≤ x i)
    {t : ℝ} (ht : IsGreatest (primalBasisRatioDomain x d j) t) (hlt : t < x j) :
    ∃ i, x i + t * d i = 0 ∧ d i < 0 := by
  by_contra! h
  let S : Set ℝ := ⋂ i : {i : n // d i < 0}, {u | 0 < x i + u * d i}
  have hS : IsOpen S :=
    isOpen_iInter_of_finite (fun i ↦ isOpen_lt continuous_const (by fun_prop))
  have htS : t ∈ S := mem_iInter.mpr fun i ↦
    lt_of_le_of_ne (ht.1.2 i) (fun he ↦ (not_lt_of_ge (h i he.symm)) i.2)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS t htS
  let s := min (ε / 2) ((x j - t) / 2)
  have hs : 0 < s := lt_min (by positivity) (div_pos (sub_pos.mpr hlt) (by norm_num))
  have hq : t + s ∈ S := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hs]
    exact (min_le_left _ _).trans_lt (by linarith only [hε])
  have hul : t + s ≤ x j := by
    have hb : s ≤ (x j - t) / 2 := min_le_right _ _
    linarith only [hb, hlt]
  have hu : t + s ∈ primalBasisRatioDomain x d j := by
    refine ⟨⟨add_nonneg ht.1.1.1 hs.le, hul⟩, fun i ↦ ?_⟩
    by_cases hi : d i < 0
    · exact (mem_iInter.mp hq ⟨i, hi⟩).le
    · exact add_nonneg (hx i) (mul_nonneg (add_nonneg ht.1.1.1 hs.le) (le_of_not_gt hi))
  exact (not_le.mpr (lt_add_of_pos_right _ hs)) (ht.2 hu)

omit [Fintype m] in
/-- If the largest ratio-test step ends before the entering variable is
zero, some old basic variable with a negative direction coefficient blocks it. -/
theorem primalBasisRatio_blocker {P : LinearProgram m n} {B : Set n} {j : n}
    {x d : n → ℝ} (hx : ∀ i, 0 ≤ x i) (hd : primalBasisDirection P B j d) {t : ℝ}
    (ht : IsGreatest (primalBasisRatioDomain x d j) t) (hlt : t < x j) :
    ∃ i ∈ B, (x + t • d) i = 0 ∧ d i < 0 := by
  obtain ⟨i, hi, hdi⟩ := primalBasisRatio_active hx ht hlt
  have hij : i ≠ j := by
    rintro rfl
    rw [hd.2.1] at hi
    linarith only [hi, hlt]
  have hiB : i ∈ B := by
    by_contra hn
    have hz := hd.2.2 i (by simp [hij, hn])
    rw [hz] at hdi
    exact lt_irrefl _ hdi
  exact ⟨i, hiB, hi, hdi⟩

omit [Fintype m] in
/-- A valid primal move exists whenever a positive nonbasic coordinate in
the prescribed support is still present. -/
theorem algorithm_10_2_step_exists {P : LinearProgram m n} {I B : Set n}
    {x : n → ℝ} (hx : IsSuperBasicPrimal P B x) {j : n} (hj : j ∈ I \ B) (hxj : 0 < x j) :
    ∃ B' x', algorithm_10_2 P I B x B' x' := by
  obtain ⟨d, hd, hex⟩ := exists_primalBasisDirection_exchange hx.1 hj.2
  have hx₀ := (P.mem_primalFeasible.mp hx.2).2
  obtain ⟨t, ht⟩ := primalBasisRatioDomain_exists_isGreatest hx₀ j
  let x' := x + t • d
  rcases lt_or_eq_of_le ht.1.1.2 with hlt | heq
  · obtain ⟨i, hi, hxi, hdi⟩ := primalBasisRatio_blocker hx₀ hd ht hlt
    exact ⟨insert j (B \ {i}), x', hex i hi hdi.ne, j, hj, hxj,
      d, hd, t, ht, rfl, Or.inr ⟨hlt, i, hi, hxi, hdi, rfl⟩⟩
  · exact ⟨B, x', hx.1, j, hj, hxj, d, hd, t, ht, rfl, Or.inl ⟨heq, rfl⟩⟩

omit [Fintype m] in
/-- The primal ratio tests reach a feasible state with no positive nonbasic
coordinate remaining among the eligible indices. -/
theorem algorithm_10_2_terminates {P : LinearProgram m n} {I B : Set n}
    {x : n → ℝ} (hx : IsSuperBasicPrimal P B x) :
    ∃ B' x', Relation.ReflTransGen
        (fun a b : Set n × (n → ℝ) ↦ algorithm_10_2 P I a.1 a.2 b.1 b.2) (B, x) (B', x') ∧
      IsSuperBasicPrimal P B' x' ∧ ∀ j ∈ I \ B', x' j = 0 := by
  let R (a b : Set n × (n → ℝ)) := algorithm_10_2 P I a.1 a.2 b.1 b.2
  suffices h : ∀ (k : ℕ) (s : Set n × (n → ℝ)), IsSuperBasicPrimal P s.1 s.2 →
      (positiveNonbasic s.1 s.2).ncard = k →
        ∃ s', Relation.ReflTransGen R s s' ∧ IsSuperBasicPrimal P s'.1 s'.2 ∧
          ∀ j ∈ I \ s'.1, s'.2 j = 0 by
    obtain ⟨s, hs, hf, ht⟩ := h _ (B, x) hx rfl
    exact ⟨s.1, s.2, hs, hf, ht⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro s hs hk
    by_cases hd : ∃ j ∈ I \ s.1, 0 < s.2 j
    · obtain ⟨j, hj, hj'⟩ := hd
      obtain ⟨B', x', hstep⟩ := algorithm_10_2_step_exists hs hj hj'
      have hs' := algorithm_10_2_preserves_superBasic hs hstep
      have hcard := Set.ncard_lt_ncard (algorithm_10_2_positiveNonbasic_ssubset hstep)
      rw [hk] at hcard
      obtain ⟨w, hw, hfw, htw⟩ := ih _ hcard (B', x') hs' rfl
      exact ⟨w, hw.head hstep, hfw, htw⟩
    · refine ⟨s, Relation.ReflTransGen.refl, hs, fun j hj ↦ ?_⟩
      exact le_antisymm (le_of_not_gt (fun hp ↦ hd ⟨j, hj, hp⟩))
        ((P.mem_primalFeasible.mp hs.2).2 j)

end Ye
