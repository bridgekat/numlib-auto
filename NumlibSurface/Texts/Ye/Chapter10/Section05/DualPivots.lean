/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter10.Section05.PrimalPivots

/-!
# Ye, Section 10.5.1: Dual ratio-test steps for basis identification

This module formalizes Algorithm 10.3 of [ye1997interior], the dual phase of the optimal-basis
identifier. A dual move decreases a nonzero basic slack in $Z^*$; it either makes that slack zero
or exchanges its column for a blocking nonbasic column. A primal basic point whose entering basic
coordinate is zero stays fixed under the exchange.

## Main definitions

* Algorithm 10.3, `Ye.algorithm_10_3`: one dual ratio-test move.
-/

namespace Ye

open Matrix Set LinearProgram

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A dual direction changes the chosen basic slack at rate minus one and
holds the other basic slacks fixed. -/
def dualBasisDirection (P : LinearProgram m n) (B : Set n) (j : n)
    (dy : m → ℝ) (ds : n → ℝ) : Prop :=
  P.Aᵀ *ᵥ dy + ds = 0 ∧ ds j = -1 ∧ ∀ i ∈ B, i ≠ j → ds i = 0

/-- **Algorithm 10.3** of [ye1997interior] as one dual ratio-test move.
A nonbasic blocking coordinate enters the basis in the pivot case. -/
def algorithm_10_3 (P : LinearProgram m n) (I B : Set n)
    (ys : (m → ℝ) × (n → ℝ)) (B' : Set n) (ys' : (m → ℝ) × (n → ℝ)) : Prop :=
  P.IsColumnBasis B' ∧ ∃ j ∈ I ∩ B, 0 < ys.2 j ∧
    ∃ dy ds, dualBasisDirection P B j dy ds ∧
      ∃ t, IsGreatest (primalBasisRatioDomain ys.2 ds j) t ∧
        ys' = (ys.1 + t • dy, ys.2 + t • ds) ∧ ((t = ys.2 j ∧ B' = B) ∨
          (t < ys.2 j ∧ ∃ i ∉ B, ys'.2 i = 0 ∧ ds i < 0 ∧ B' = insert i (B \ {j})))

omit [Fintype n] in
/-- A dual move retains dual feasibility. -/
theorem algorithm_10_3_preserves_dualFeasible {P : LinearProgram m n} {I B B' : Set n}
    {ys ys' : (m → ℝ) × (n → ℝ)} (hy : ys ∈ P.dualFeasible)
    (h : algorithm_10_3 P I B ys B' ys') : ys' ∈ P.dualFeasible := by
  obtain ⟨hB, j, _, _, dy, ds, hd, t, ht, rfl, _⟩ := h
  refine P.mem_dualFeasible.mpr ⟨?_, ht.1.2⟩
  change P.Aᵀ *ᵥ (ys.1 + t • dy) + (ys.2 + t • ds) = P.c
  rw [mulVec_add, mulVec_smul, add_add_add_comm, ← smul_add, hd.1, smul_zero, add_zero]
  exact (P.mem_dualFeasible.mp hy).1

/-- A fixed primal basic point remains basic and feasible throughout a
move for which the selected indices have zero primal value. -/
theorem algorithm_10_3_preserves_basicFeasible {P : LinearProgram m n} {I B B' : Set n}
    {x : n → ℝ} {ys ys' : (m → ℝ) × (n → ℝ)} (hx : P.IsBasicFeasible B x)
    (hI : ∀ j ∈ I, x j = 0) (h : algorithm_10_3 P I B ys B' ys') :
    P.IsBasicFeasible B' x := by
  obtain ⟨hB, j, hj, _, _, _, _, _, _, _, hbranch⟩ := h
  refine ⟨hB, hx.2.1, fun k hk ↦ ?_⟩
  rcases hbranch with ⟨_, rfl⟩ | ⟨_, i, _, _, _, rfl⟩
  · exact hx.2.2 k hk
  · by_cases hkj : k = j
    · exact hkj ▸ hI j hj.1
    · exact hx.2.2 k (fun hkB ↦ hk (mem_insert_of_mem _ ⟨hkB, hkj⟩))

/-- Complementarity with the fixed primal basic point, and therefore dual
optimality, is preserved by dual moves on its zero primal coordinates. -/
theorem algorithm_10_3_preserves_complementarity {P : LinearProgram m n} {I B B' : Set n}
    {x : n → ℝ} {ys ys' : (m → ℝ) × (n → ℝ)} (hx : P.IsBasicFeasible B x)
    (hI : ∀ j ∈ I, x j = 0) (hc : ∀ i, x i * ys.2 i = 0)
    (h : algorithm_10_3 P I B ys B' ys') : ∀ i, x i * ys'.2 i = 0 := by
  obtain ⟨_, j, hj, _, dy, ds, hd, t, _, rfl, _⟩ := h
  intro i
  by_cases hi : i ∈ B
  · by_cases hij : i = j
    · subst i
      rw [hI j hj.1, zero_mul]
    · change x i * (ys.2 i + t * ds i) = 0
      rw [hd.2.2 i hi hij, mul_zero, add_zero, hc]
  · rw [hx.2.2 i hi, zero_mul]

/-- The positive basic slacks still subject to the dual ratio test. -/
def positiveBasicSlack (B : Set n) (s : n → ℝ) : Set n :=
  {i | i ∈ B ∧ 0 < s i}

omit [Fintype n] in
/-- Each completed dual move removes a positive basic slack and creates none. -/
theorem algorithm_10_3_positiveBasicSlack_ssubset {P : LinearProgram m n} {I B B' : Set n}
    {ys ys' : (m → ℝ) × (n → ℝ)} (h : algorithm_10_3 P I B ys B' ys') :
    positiveBasicSlack B' ys'.2 ⊂ positiveBasicSlack B ys.2 := by
  obtain ⟨_, j, hj, hs, dy, ds, hd, t, _, heq, hbranch⟩ := h
  have hj' : j ∈ positiveBasicSlack B ys.2 := ⟨hj.2, hs⟩
  have hsame (i : n) (hi : i ∈ B) (hij : i ≠ j) : ys'.2 i = ys.2 i := by
    rw [heq]
    simp [hd.2.2 i hi hij]
  rcases hbranch with ⟨rfl, rfl⟩ | ⟨_, k, hk, hk', _, rfl⟩
  · have hz : ys'.2 j = 0 := by rw [heq]; simp [hd.2.1]
    refine ssubset_iff_subset_ne.mpr ⟨?_, fun hEq ↦ ?_⟩
    · intro i hi
      have hij : i ≠ j := fun he ↦ hi.2.ne' (he ▸ hz)
      exact ⟨hi.1, (hsame i hi.1 hij) ▸ hi.2⟩
    · have ht : j ∈ positiveBasicSlack B' ys'.2 := hEq.symm ▸ hj'
      exact ht.2.ne' hz
  · refine ssubset_iff_subset_ne.mpr ⟨?_, fun hEq ↦ ?_⟩
    · intro i hi
      have hik : i ≠ k := fun he ↦ hi.2.ne' (he ▸ hk')
      have hmem : i ∈ B \ {j} := (mem_insert_iff.mp hi.1).resolve_left hik
      have hij : i ≠ j := by simpa only [mem_singleton_iff] using hmem.2
      exact ⟨hmem.1, (hsame i hmem.1 hij) ▸ hi.2⟩
    · have ht : j ∈ positiveBasicSlack (insert k (B \ {j})) ys'.2 := hEq.symm ▸ hj'
      have hjk : j ≠ k := fun he ↦ hk (he ▸ hj.2)
      exact (by simpa [hjk] using ht.1 : False)

omit [Fintype n] in
/-- The number of dual moves is bounded by the number of initially positive
basic slacks. -/
theorem algorithm_10_3_dual_move_bound [Finite n] {P : LinearProgram m n} {I : Set n}
    {B : ℕ → Set n} {ys : ℕ → (m → ℝ) × (n → ℝ)} {T : ℕ}
    (h : ∀ k < T, algorithm_10_3 P I (B k) (ys k) (B (k + 1)) (ys (k + 1))) :
    T ≤ (positiveBasicSlack (B 0) (ys 0).2).ncard := by
  have hc (k : ℕ) (hk : k ≤ T) :
      k + (positiveBasicSlack (B k) (ys k).2).ncard ≤
        (positiveBasicSlack (B 0) (ys 0).2).ncard := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hp := algorithm_10_3_positiveBasicSlack_ssubset (h k (Nat.lt_of_succ_le hk))
      have hs := Set.ncard_lt_ncard hp
      have h₀ := ih (Nat.le_of_succ_le hk)
      omega
  exact (Nat.le_add_right _ _).trans (hc T le_rfl)

omit [Fintype n] in
/-- A basic column admits a dual direction. Any nonbasic column whose
slack changes can replace the selected basic column. -/
theorem exists_dualBasisDirection_exchange {P : LinearProgram m n} {B : Set n}
    (hB : P.IsColumnBasis B) {j : n} (hj : j ∈ B) :
    ∃ dy ds, dualBasisDirection P B j dy ds ∧
      ∀ k ∉ B, ds k ≠ 0 → P.IsColumnBasis (insert k (B \ {j})) := by
  classical
  let v (k : n) : m → ℝ := P.Aᵀ k
  have hrange : Set.range (fun i : B ↦ v i) = v '' B := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have hvspan : Submodule.span ℝ (v '' B) = ⊤ := hB.2
  have hvind : LinearIndepOn ℝ v B := hB.1
  have hbInd : LinearIndependent ℝ (fun i : B ↦ v i) := hvind
  have hbSpan : ⊤ ≤ Submodule.span ℝ (Set.range (fun i : B ↦ v i)) := by
    rw [hrange, hvspan]
  let b := Module.Basis.mk hbInd hbSpan
  let a (i : B) : ℝ := if (i : n) = j then 1 else 0
  let F : (m → ℝ) →ₗ[ℝ] ℝ := b.constr ℝ a
  let dy (r : m) := F (Pi.single r 1)
  let ds := -(P.Aᵀ *ᵥ dy)
  have hsum (z : m → ℝ) : (∑ r, z r • Pi.single r (1 : ℝ)) = z := by
    funext r
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have hdy (i : n) : (P.Aᵀ *ᵥ dy) i = F (v i) := by
    have he := congrArg F (hsum (v i))
    rw [map_sum] at he
    simp only [map_smul, smul_eq_mul] at he
    exact he
  have hvalue (i : n) (hi : i ∈ B) : F (v i) = if i = j then 1 else 0 := by
    have hf := Module.Basis.constr_basis b ℝ a ⟨i, hi⟩
    have he : b ⟨i, hi⟩ = v i := Module.Basis.mk_apply _ _ _
    rw [he] at hf
    exact hf
  refine ⟨dy, ds, ⟨add_neg_cancel _, ?_, ?_⟩, ?_⟩
  · change -(P.Aᵀ *ᵥ dy) j = -1
    rw [hdy, hvalue j hj, ite_eq_left (show j = j from rfl)]
  · intro i hi hij
    change (-(P.Aᵀ *ᵥ dy)) i = 0
    rw [Pi.neg_apply, hdy, hvalue i hi, ite_eq_right hij, neg_zero]
  · intro k hk hds
    let E : Set n := B \ {j}
    have hds' : F (v k) ≠ 0 := by
      simpa only [ds, Pi.neg_apply, hdy, neg_ne_zero] using hds
    have hker : Submodule.span ℝ (v '' E) ≤ LinearMap.ker F := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      change F (v i) = 0
      have hij : i ≠ j := by simpa only [mem_singleton_iff] using hi.2
      rw [hvalue i hi.1, ite_eq_right hij]
    have hnot : v k ∉ Submodule.span ℝ (v '' E) := fun h ↦ hds' (hker h)
    have hBE : B = insert j E := by simp [E, hj]
    have hj' : v j ∈ Submodule.span ℝ (v '' insert k E) := by
      rw [Set.image_insert_eq]
      apply mem_span_insert_exchange ?_ hnot
      rw [← Set.image_insert_eq, ← hBE, hvspan]
      exact Submodule.mem_top
    refine ⟨((hvind.mono sdiff_subset : LinearIndepOn ℝ v E).insert hnot), ?_⟩
    change Submodule.span ℝ (v '' insert k E) = ⊤
    apply top_unique
    rw [← hvspan]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    by_cases hij : i = j
    · subst i
      exact hj'
    · exact Submodule.subset_span (mem_image_of_mem _ (mem_insert_of_mem _ ⟨hi, hij⟩))

omit [Fintype n] in
/-- An eligible positive basic slack admits a dual move. -/
theorem algorithm_10_3_step_exists [Finite n] {P : LinearProgram m n} {I B : Set n}
    {ys : (m → ℝ) × (n → ℝ)} (hB : P.IsColumnBasis B) (hys : ys ∈ P.dualFeasible)
    {j : n} (hj : j ∈ I ∩ B) (hsj : 0 < ys.2 j) :
    ∃ B' ys', algorithm_10_3 P I B ys B' ys' := by
  obtain ⟨dy, ds, hd, hex⟩ := exists_dualBasisDirection_exchange hB hj.2
  have hs₀ := (P.mem_dualFeasible.mp hys).2
  obtain ⟨t, ht⟩ := primalBasisRatioDomain_exists_isGreatest (d := ds) hs₀ j
  let p := (ys.1 + t • dy, ys.2 + t • ds)
  rcases lt_or_eq_of_le ht.1.1.2 with hlt | heq
  · obtain ⟨i, hi, hdi⟩ := primalBasisRatio_active hs₀ ht hlt
    have hij : i ≠ j := by
      rintro rfl
      rw [hd.2.1] at hi
      linarith only [hi, hlt]
    have hiB : i ∉ B := fun hb ↦ hdi.ne (hd.2.2 i hb hij)
    exact ⟨insert i (B \ {j}), p, hex i hiB hdi.ne, j, hj, hsj,
      dy, ds, hd, t, ht, rfl, Or.inr ⟨hlt, i, hiB, hi, hdi, rfl⟩⟩
  · exact ⟨B, p, hB, j, hj, hsj, dy, ds, hd, t, ht, rfl, Or.inl ⟨heq, rfl⟩⟩

omit [Fintype n] in
/-- The dual ratio tests terminate with no positive eligible basic slack. -/
theorem algorithm_10_3_terminates [Finite n] {P : LinearProgram m n} {I B : Set n}
    {ys : (m → ℝ) × (n → ℝ)} (hB : P.IsColumnBasis B) (hy : ys ∈ P.dualFeasible) :
    ∃ B' ys', Relation.ReflTransGen
        (fun a b : Set n × ((m → ℝ) × (n → ℝ)) ↦ algorithm_10_3 P I a.1 a.2 b.1 b.2)
        (B, ys) (B', ys') ∧ P.IsColumnBasis B' ∧ ys' ∈ P.dualFeasible ∧
      ∀ j ∈ I ∩ B', ys'.2 j = 0 := by
  let R (a b : Set n × ((m → ℝ) × (n → ℝ))) := algorithm_10_3 P I a.1 a.2 b.1 b.2
  suffices h : ∀ (k : ℕ) (s : Set n × ((m → ℝ) × (n → ℝ))),
      P.IsColumnBasis s.1 → s.2 ∈ P.dualFeasible →
      (positiveBasicSlack s.1 s.2.2).ncard = k →
        ∃ s', Relation.ReflTransGen R s s' ∧
          P.IsColumnBasis s'.1 ∧ s'.2 ∈ P.dualFeasible ∧
          ∀ j ∈ I ∩ s'.1, s'.2.2 j = 0 by
    obtain ⟨s, hs, hbas, hf, hz⟩ := h _ (B, ys) hB hy rfl
    exact ⟨s.1, s.2, hs, hbas, hf, hz⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro s hb hs hk
    by_cases hd : ∃ j ∈ I ∩ s.1, 0 < s.2.2 j
    · obtain ⟨j, hj, hj'⟩ := hd
      obtain ⟨B', p, hstep⟩ := algorithm_10_3_step_exists hb hs hj hj'
      have hp := algorithm_10_3_preserves_dualFeasible hs hstep
      have hcard := Set.ncard_lt_ncard (algorithm_10_3_positiveBasicSlack_ssubset hstep)
      rw [hk] at hcard
      obtain ⟨w, hw, hb', hfw, htw⟩ := ih _ hcard (B', p) hstep.1 hp rfl
      exact ⟨w, hw.head hstep, hb', hfw, htw⟩
    · refine ⟨s, Relation.ReflTransGen.refl, hb, hs, fun i hi ↦ ?_⟩
      exact le_antisymm (le_of_not_gt (fun hp ↦ hd ⟨i, hi, hp⟩))
        ((P.mem_dualFeasible.mp hs).2 i)

/-- The two phase counts add to at most the number of variables when the
starting primal and dual slack vectors are strictly complementary. -/
theorem basisIdentifierPivotBound {P : LinearProgram m n} {I J : Set n}
    {B C : ℕ → Set n} {x : ℕ → n → ℝ}
    {ys : ℕ → (m → ℝ) × (n → ℝ)} {T U : ℕ}
    (hstrict : P.strictlyComplementary (x 0) (ys 0))
    (hp : ∀ k < T, algorithm_10_2 P I (B k) (x k) (B (k + 1)) (x (k + 1)))
    (hd : ∀ k < U, algorithm_10_3 P J (C k) (ys k) (C (k + 1)) (ys (k + 1))) :
    T + U ≤ Fintype.card n := by
  let p := (complementarityPartition (x 0) (ys 0).2).1
  let z := (complementarityPartition (x 0) (ys 0).2).2
  have hpr : T ≤ p.ncard := (algorithm_10_2_primal_move_bound hp).trans
    (Set.ncard_le_ncard fun _ h ↦ h.2)
  have hdu : U ≤ z.ncard := (algorithm_10_3_dual_move_bound hd).trans
    (Set.ncard_le_ncard fun _ h ↦ h.2)
  have hP := strictlyComplementary_partition hstrict
  have hu : (p ∪ z).ncard = p.ncard + z.ncard := Set.ncard_union_eq hP.1
  have hwhole : p ∪ z = univ := hP.2
  calc
    _ ≤ p.ncard + z.ncard := Nat.add_le_add hpr hdu
    _ = (p ∪ z).ncard := hu.symm
    _ = _ := by rw [hwhole, Set.ncard_univ, Nat.card_eq_fintype_card]

end Ye
