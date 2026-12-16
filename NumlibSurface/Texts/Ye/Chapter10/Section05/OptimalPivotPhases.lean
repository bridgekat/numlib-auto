/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter10.Section05.DualPivots

/-!
# Ye, Section 10.5.1: Certified optimal basis output

This module combines Algorithms 10.2 and 10.3 of [ye1997interior]. A basis is support-compatible
when its columns in the optimal primal support $P^*$ span all columns of $P^*$; such a basis exists.
From a strictly complementary pair and a support-compatible initial basis, the primal phase stays on
the optimal face, the dual phase then preserves the optimal primal basic point, and the final basis
is optimal.

## Main definitions

* `Ye.IsSupportCompatibleColumnBasis`: the support-compatibility condition on the initial basis.

## Main results

* `Ye.basisIdentifier_optimal_run`: the two phases return an optimal basis.

## Deviations from the source

* **Algorithm 10.2** (correction). The initial basis is support-compatible; from an arbitrary basis
  a primal move can leave the optimal face. See `Ye.algorithm_10_2_arbitraryBasis_counterexample`.
-/

namespace Ye

open Matrix Set LinearProgram

variable {m n : Type*} [Fintype m] [Fintype n]

/-- From a primal basic point supported in the optimal primal face, the
dual ratio tests terminate at an optimal basis for the fixed primal point. -/
theorem algorithm_10_3_reaches_optimalBasic {P : LinearProgram m n} {B : Set n}
    {x x₀ : n → ℝ} {ys₀ : (m → ℝ) × (n → ℝ)} (hx : P.IsBasicFeasible B x)
    (hstrict : P.strictlyComplementary x₀ ys₀)
    (hZ : ∀ i, 0 < ys₀.2 i → x i = 0) :
    ∃ B' ys', Relation.ReflTransGen
        (fun a b : Set n × ((m → ℝ) × (n → ℝ)) ↦
          algorithm_10_3 P (complementarityPartition x₀ ys₀.2).2 a.1 a.2 b.1 b.2)
        (B, ys₀) (B', ys') ∧ P.IsOptimalBasic B' x := by
  let I := (complementarityPartition x₀ ys₀.2).2
  let R (a b : Set n × ((m → ℝ) × (n → ℝ))) := algorithm_10_3 P I a.1 a.2 b.1 b.2
  have hy₀ := hstrict.2.1
  have hs₀ := (P.mem_dualFeasible.mp hy₀).2
  have hc₀ (i : n) : x i * ys₀.2 i = 0 := by
    by_cases hi : i ∈ I
    · rw [hZ i hi, zero_mul]
    · have hz : ys₀.2 i = 0 := le_antisymm (le_of_not_gt hi) (hs₀ i)
      rw [hz, mul_zero]
  obtain ⟨B', ys', hrun, _, hy', hterms⟩ := algorithm_10_3_terminates (I := I) hx.1 hy₀
  have hinvariant (a : Set n × ((m → ℝ) × (n → ℝ)))
      (ha : Relation.ReflTransGen R (B, ys₀) a) :
      P.IsBasicFeasible a.1 x ∧ ∀ i, x i * a.2.2 i = 0 := by
    induction ha with
    | refl => exact ⟨hx, hc₀⟩
    | tail _ hs ih =>
      exact ⟨algorithm_10_3_preserves_basicFeasible ih.1 hZ hs,
        algorithm_10_3_preserves_complementarity ih.1 hZ ih.2 hs⟩
  obtain ⟨hxf, hcp⟩ := hinvariant (B', ys') hrun
  have he₀ := (objective_eq_iff_complementary hx.2.1 hy₀).mpr hc₀
  have he' := (objective_eq_iff_complementary hxf.2.1 hy').mpr hcp
  have hopt₀ := (objective_eq_iff_complementary hstrict.1 hy₀).mpr hstrict.2.2.1
  have hopt' : P.primalObjective x₀ = P.dualObjective ys' := hopt₀.trans (he₀.symm.trans he')
  have hscp := (objective_eq_iff_complementary hstrict.1 hy').mp hopt'
  refine ⟨B', ys', hrun, hxf, ys', hy', fun i hi ↦ ?_⟩
  by_cases hI : i ∈ I
  · exact hterms i ⟨hI, hi⟩
  · have hzero : ys₀.2 i = 0 := le_antisymm (le_of_not_gt hI) (hs₀ i)
    have hpos : 0 < x₀ i := by simpa only [hzero, add_zero] using hstrict.2.2.2 i
    exact (mul_eq_zero.mp (hscp i)).resolve_left hpos.ne'

/-- A support-compatible basis spans every eligible column using only its
basis columns in the eligible support. -/
def IsSupportCompatibleColumnBasis (P : LinearProgram m n) (I B : Set n) : Prop :=
  P.IsColumnBasis B ∧ ∀ j ∈ I, P.Aᵀ j ∈ Submodule.span ℝ (P.Aᵀ '' (B ∩ I))

omit [Fintype m] in
private theorem linearCombination_columns (A : Matrix m n ℝ) (w : n →₀ ℝ) :
    Finsupp.linearCombination ℝ (fun j ↦ Aᵀ j) w = A *ᵥ (w : n → ℝ) := by
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_fintype w (fun j (a : ℝ) ↦ a • Aᵀ j) (fun j ↦ zero_smul ℝ (Aᵀ j))]
  ext i
  simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

omit [Fintype m] in
/-- A maximal independent subset of the eligible support extends to a
support-compatible basis of the full constraint matrix. -/
theorem exists_supportCompatibleColumnBasis (P : LinearProgram m n)
    (hA : Function.Surjective P.A.mulVecLin) (I : Set n) :
    ∃ B, IsSupportCompatibleColumnBasis P I B := by
  let v (j : n) : m → ℝ := P.Aᵀ j
  have hzero : LinearIndepOn ℝ v (∅ : Set n) := linearIndepOn_empty ℝ v
  let C := hzero.extend (empty_subset I)
  have hCI : C ⊆ I := hzero.extend_subset (empty_subset I)
  have hCind : LinearIndepOn ℝ v C := hzero.linearIndepOn_extend (empty_subset I)
  have hCspan : Submodule.span ℝ (v '' C) = Submodule.span ℝ (v '' I) :=
    hzero.span_image_extend_eq_span_image (empty_subset I)
  let B := hCind.extend (subset_univ C)
  have hCB : C ⊆ B := hCind.subset_extend (subset_univ C)
  have hBind : LinearIndepOn ℝ v B := hCind.linearIndepOn_extend (subset_univ C)
  have hBspan : Submodule.span ℝ (v '' B) = Submodule.span ℝ (v '' univ) :=
    hCind.span_image_extend_eq_span_image (subset_univ C)
  have hspan : Submodule.span ℝ (v '' univ) = ⊤ := by
    apply top_unique
    intro u _
    obtain ⟨w, hw⟩ := hA u
    let z := Finsupp.equivFunOnFinite.symm w
    have hz : (z : n → ℝ) = w := Finsupp.equivFunOnFinite.apply_symm_apply w
    apply (Finsupp.mem_span_image_iff_linearCombination ℝ).mpr
    refine ⟨z, (Finsupp.mem_supported' ℝ z).mpr (by simp), ?_⟩
    change Finsupp.linearCombination ℝ (fun j ↦ P.Aᵀ j) z = u
    rw [linearCombination_columns, hz]
    exact hw
  refine ⟨B, ⟨hBind, hBspan.trans hspan⟩, fun j hj ↦ ?_⟩
  apply Submodule.span_mono (image_mono (show C ⊆ B ∩ I from fun k hk ↦ ⟨hCB hk, hCI hk⟩))
  rw [hCspan]
  exact Submodule.subset_span (mem_image_of_mem _ hj)

omit [Fintype m] in
private theorem primalDirection_supported_representation [DecidableEq n]
    {P : LinearProgram m n} {I B : Set n}
    (hB : IsSupportCompatibleColumnBasis P I B) {j : n} (hj : j ∈ I \ B)
    {d : n → ℝ} (hd : primalBasisDirection P B j d) :
    ∃ z : n →₀ ℝ, z ∈ Finsupp.supported ℝ ℝ (B ∩ I) ∧
      Finsupp.linearCombination ℝ (fun k ↦ P.Aᵀ k) z = P.Aᵀ j ∧
      (z : n → ℝ) = d + Pi.single j 1 := by
  classical
  let v (k : n) : m → ℝ := P.Aᵀ k
  have hspan : v j ∈ Submodule.span ℝ (v '' (B ∩ I)) := hB.2 j hj.1
  obtain ⟨z, hz, hzs⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp hspan
  let w := Finsupp.equivFunOnFinite.symm (d + Pi.single j 1)
  have hw : (w : n → ℝ) = d + Pi.single j 1 := Finsupp.equivFunOnFinite.apply_symm_apply _
  have hwB : w ∈ Finsupp.supported ℝ ℝ B := by
    apply (Finsupp.mem_supported' ℝ w).mpr
    intro i hi
    change (w : n → ℝ) i = 0
    rw [hw]
    by_cases hij : i = j
    · subst i
      simp [hd.2.1]
    · have hzero := hd.2.2 i (by simp [hij, hi])
      simp [hzero, Pi.single_eq_of_ne hij]
  have hwSum : Finsupp.linearCombination ℝ v w = v j := by
    change Finsupp.linearCombination ℝ (fun k ↦ P.Aᵀ k) w = P.Aᵀ j
    rw [linearCombination_columns, hw, mulVec_add, mulVec_single_one, hd.1, zero_add]
    rfl
  have hvind : LinearIndepOn ℝ v B := hB.1.1
  have hEq := (linearIndepOn_iffₛ.mp hvind) z
    (Finsupp.supported_mono inter_subset_left hz) w hwB (hzs.trans hwSum.symm)
  exact ⟨z, hz, hzs, hEq ▸ hw⟩

omit [Fintype m] in
/-- With support-compatible initialization, each primal ratio test stays
within the prescribed support and retains a support-compatible basis. -/
theorem algorithm_10_2_preserves_supportCompatible {P : LinearProgram m n} {I B B' : Set n}
    {x x' : n → ℝ} (hB : IsSupportCompatibleColumnBasis P I B)
    (hx : ∀ i ∉ I, x i = 0) (h : algorithm_10_2 P I B x B' x') :
    IsSupportCompatibleColumnBasis P I B' ∧ ∀ i ∉ I, x' i = 0 := by
  classical
  let v (k : n) : m → ℝ := P.Aᵀ k
  obtain ⟨hB', j, hj, _, d, hd, t, _, hxe, hcase⟩ := h
  obtain ⟨z, hz, hzs, hze⟩ := primalDirection_supported_representation hB hj hd
  have hds (i : n) (hi : i ∉ I) : d i = 0 := by
    have hij : i ≠ j := fun he ↦ hi (he ▸ hj.1)
    have hz₀ := (Finsupp.mem_supported' ℝ z).mp hz i (fun hb ↦ hi hb.2)
    have he := congrFun hze i
    simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero] at he
    exact he.symm.trans hz₀
  refine ⟨⟨hB', ?_⟩, fun i hi ↦ ?_⟩
  · rcases hcase with ⟨_, rfl⟩ | ⟨_, i, hi, _, hdi, rfl⟩
    · exact hB.2
    · have hiI : i ∈ I := by_contra fun hn ↦ hdi.ne (hds i hn)
      have hij : i ≠ j := fun he ↦ hj.2 (he ▸ hi)
      have hzi : z i ≠ 0 := by
        have he := congrFun hze i
        simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero] at he
        exact he ▸ hdi.ne
      let E := (B ∩ I) \ {i}
      have hnot : v j ∉ Submodule.span ℝ (v '' E) := by
        intro hzj
        obtain ⟨w, hw, hws⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp hzj
        have hiw := (Finsupp.mem_supported' ℝ w).mp hw i (by simp [E])
        have hvind : LinearIndepOn ℝ v B := hB.1.1
        have he := (linearIndepOn_iffₛ.mp hvind) z (Finsupp.supported_mono inter_subset_left hz)
          w (Finsupp.supported_mono (sdiff_subset.trans inter_subset_left) hw) (hzs.trans hws.symm)
        exact hzi (he ▸ hiw)
      have hBE : B ∩ I = insert i E := by simp [E, hi, hiI]
      have heNew : insert j (B \ {i}) ∩ I = insert j E := by
        ext k
        by_cases hkj : k = j <;> simp [hkj, hj.1, E, and_left_comm, and_comm]
      have hi' : v i ∈ Submodule.span ℝ (v '' insert j E) := by
        rw [Set.image_insert_eq]
        apply mem_span_insert_exchange ?_ hnot
        rw [← Set.image_insert_eq, ← hBE]
        exact hB.2 j hj.1
      have hmono : Submodule.span ℝ (v '' (B ∩ I)) ≤
          Submodule.span ℝ (v '' insert j E) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨k, hk, rfl⟩
        by_cases hki : k = i
        · subst k
          exact hi'
        · exact Submodule.subset_span (mem_image_of_mem _ (mem_insert_of_mem _ ⟨hk, hki⟩))
      intro k hk
      change v k ∈ Submodule.span ℝ (v '' (insert j (B \ {i}) ∩ I))
      rw [heNew]
      exact hmono (hB.2 k hk)
  · rw [hxe]
    simp [hx i hi, hds i hi]

/-- **§10.5.1** of [ye1997interior], correctness of Algorithms 10.2 and 10.3. Let $A$ have full row
rank and let $x_0$, $(y_0, s_0)$ be a strictly complementary pair with partition $(P^*, Z^*)$. There
are a support-compatible initial basis $B_0$, a run of the primal moves of Algorithm 10.2 from
$(B_0, x_0)$ to $(B_1, x_1)$, and a run of the dual moves of Algorithm 10.3 from $(B_1, y_0, s_0)$
to a basis $B_2$, such that $x_1$ is an optimal basic solution for $B_2$.

**Correction.** The source allows any initial basis in Algorithm 10.2 and states that the resulting
basis is primal optimal. From an arbitrary basis a primal ratio step can increase the objective:
see `Ye.algorithm_10_2_arbitraryBasis_counterexample`. The initial basis is chosen
support-compatible. -/
theorem basisIdentifier_optimal_run {P : LinearProgram m n}
    (hA : Function.Surjective P.A.mulVecLin) {x₀ : n → ℝ}
    {ys₀ : (m → ℝ) × (n → ℝ)} (hstrict : P.strictlyComplementary x₀ ys₀) :
    ∃ (B₀ B₁ B₂ : Set n) (x₁ : n → ℝ) (ys₂ : (m → ℝ) × (n → ℝ)),
      IsSupportCompatibleColumnBasis P (complementarityPartition x₀ ys₀.2).1 B₀ ∧
      Relation.ReflTransGen
        (fun a b : Set n × (n → ℝ) ↦
          algorithm_10_2 P (complementarityPartition x₀ ys₀.2).1 a.1 a.2 b.1 b.2)
        (B₀, x₀) (B₁, x₁) ∧
      Relation.ReflTransGen
        (fun a b : Set n × ((m → ℝ) × (n → ℝ)) ↦
          algorithm_10_3 P (complementarityPartition x₀ ys₀.2).2 a.1 a.2 b.1 b.2)
        (B₁, ys₀) (B₂, ys₂) ∧ P.IsOptimalBasic B₂ x₁ := by
  let I := (complementarityPartition x₀ ys₀.2).1
  let R (a b : Set n × (n → ℝ)) := algorithm_10_2 P I a.1 a.2 b.1 b.2
  obtain ⟨B₀, hB₀⟩ := exists_supportCompatibleColumnBasis P hA I
  have hx₀ (i : n) (hi : i ∉ I) : x₀ i = 0 :=
    le_antisymm (le_of_not_gt hi) ((P.mem_primalFeasible.mp hstrict.1).2 i)
  obtain ⟨B₁, x₁, hrun, hx₁, hzero⟩ :=
    algorithm_10_2_terminates (I := I) ⟨hB₀.1, hstrict.1⟩
  have hI (a : Set n × (n → ℝ)) (ha : Relation.ReflTransGen R (B₀, x₀) a) :
      IsSupportCompatibleColumnBasis P I a.1 ∧ ∀ i ∉ I, a.2 i = 0 := by
    induction ha with
    | refl => exact ⟨hB₀, hx₀⟩
    | tail _ hstep ih => exact algorithm_10_2_preserves_supportCompatible ih.1 ih.2 hstep
  have hsup := (hI (B₁, x₁) hrun).2
  have hbasic : P.IsBasicFeasible B₁ x₁ := by
    refine ⟨hx₁.1, hx₁.2, fun i hi ↦ ?_⟩
    by_cases hiI : i ∈ I
    · exact hzero i ⟨hiI, hi⟩
    · exact hsup i hiI
  have hZ (i : n) (hi : 0 < ys₀.2 i) : x₁ i = 0 := by
    apply hsup i
    intro hpos
    exact (mul_pos (show 0 < x₀ i from hpos) hi).ne' (hstrict.2.2.1 i)
  obtain ⟨B₂, ys₂, hdual, hopt⟩ := algorithm_10_3_reaches_optimalBasic hbasic hstrict hZ
  exact ⟨B₀, B₁, B₂, x₁, ys₂, hB₀, hrun, hdual, hopt⟩

end Ye
