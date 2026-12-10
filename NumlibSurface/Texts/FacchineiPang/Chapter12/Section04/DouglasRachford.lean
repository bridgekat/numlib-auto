/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.DouglasRachfordConvergence
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section03.MaximalMonotonicity

/-!
# Douglas–Rachford splitting
-/

open ConvexAnalysis Filter Set
open scoped InnerProductSpace Topology

namespace FacchineiPang.Chapter12

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 12.4.1(a)** of [facchinei2003finite]. The auxiliary
relation of two maximal monotone maps is maximal monotone. -/
theorem proposition_12_4_1_a {A B : SetRel E E}
    (hA : definition_12_3_2 A) (hB : definition_12_3_2 B) {c : ℝ} (hc : 0 < c) :
    definition_12_3_2 (douglasRachfordRel A B c) :=
  isMaximalMonotoneRel_douglasRachfordRel hA hB hc

/-- **Proposition 12.4.1(b)** of [facchinei2003finite]. Auxiliary zeros
are the affine shifts of compatible graph values at zeros of the sum. -/
theorem proposition_12_4_1_b (A B : SetRel E E) {c : ℝ} (hc : 0 < c) :
    {x | (x, 0) ∈ douglasRachfordRel A B c} =
      {x | ∃ u b, (u, b) ∈ B ∧ (u, -b) ∈ A ∧ x = u + c • b} ∧
    {x | (x, 0) ∈ douglasRachfordRel A B c} ⊆
      {x | ∃ u b, (u, 0) ∈ pointwiseSumRel A B ∧ (u, b) ∈ B ∧ x = u + c • b} := by
  refine ⟨Set.ext (zero_mem_douglasRachfordRel_iff hc), fun x hx ↦ ?_⟩
  obtain ⟨u, b, hu, ha, hx⟩ := (zero_mem_douglasRachfordRel_iff hc x).mp hx
  exact ⟨u, b, (zero_mem_pointwiseSumRel_iff u).mpr ⟨b, ha, hu⟩, hu, hx⟩

/-- **Proposition 12.4.1(c)** of [facchinei2003finite]. An exact splitting
update is a unit-step proximal update on the auxiliary graph. -/
theorem proposition_12_4_1_c {A B : SetRel E E}
    (hA : definition_12_3_2 A) (hB : definition_12_3_2 B) {c : ℝ} (hc : 0 < c) (x : E) :
    let hM := proposition_12_4_1_a hA hB hc
    hM.resolvent zero_lt_one x =
      douglasRachfordStep (hA.resolvent hc) (hB.resolvent hc) x := by
  exact ((proposition_12_4_1_a hA hB hc).mem_resolventRel_iff zero_lt_one _ _).mp
    ((mem_resolventRel_douglasRachfordRel_iff hA hB hc _ _).mpr rfl)

/-- **Algorithm 12.4.2** of [facchinei2003finite]. The exact method stops
when its second resolvent value solves the sum inclusion. The state remains
constant after a stop. -/
def algorithm_12_4_2 {A B : SetRel E E}
    (hA : definition_12_3_2 A) (hB : definition_12_3_2 B) {c : ℝ} (hc : 0 < c)
    (x u : ℕ → E) : Prop :=
  ∀ k, u k = hB.resolvent hc (x k) ∧
    ((u k, 0) ∈ pointwiseSumRel A B → x (k + 1) = x k) ∧
    ((u k, 0) ∉ pointwiseSumRel A B →
      x (k + 1) = douglasRachfordStep (hA.resolvent hc) (hB.resolvent hc) (x k))

/-- **Theorem 12.4.3** of [facchinei2003finite], for the exact recurrence.
The state converges to an auxiliary zero and the resolvent values converge
to a zero of the original sum. -/
theorem theorem_12_4_3_recurrence {A B : SetRel E E}
    (hA : definition_12_3_2 A) (hB : definition_12_3_2 B) {c : ℝ} (hc : 0 < c)
    {x u : ℕ → E} (hu : ∀ k, u k = hB.resolvent hc (x k))
    (hx : ∀ k, x (k + 1) = douglasRachfordStep (hA.resolvent hc) (hB.resolvent hc) (x k))
    (hne : ∃ a : E, (a, 0) ∈ pointwiseSumRel A B) :
    ∃ a : E, (a, 0) ∈ douglasRachfordRel A B c ∧ Tendsto x atTop (𝓝 a) ∧
      (hB.resolvent hc a, 0) ∈ pointwiseSumRel A B ∧
      Tendsto u atTop (𝓝 (hB.resolvent hc a)) := by
  let v (k : ℕ) := hA.resolvent hc ((2 : ℝ) • u k - x k)
  apply tendsto_douglasRachford_of_inexact hA hB hc (v := v)
    (ρ := fun _ ↦ 1) (e₁ := fun _ ↦ 0) (e₂ := fun _ ↦ 0)
    (rm := 1) (rM := 1) zero_lt_one (by norm_num)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) summable_zero summable_zero
    (fun k ↦ by rw [hu k, sub_self, norm_zero]) (fun k ↦ by simp [v]) ?_ hne
  intro k
  simpa only [douglasRachfordStep, sub_self, zero_smul, one_smul, zero_add, v, hu k] using hx k

/-- **Theorem 12.4.3** of [facchinei2003finite], with the stopping test
of Algorithm 12.4.2. A finite run returns a zero of the sum. An infinite
run converges in the state and the resolvent values. -/
theorem theorem_12_4_3 {A B : SetRel E E}
    (hA : definition_12_3_2 A) (hB : definition_12_3_2 B) {c : ℝ} (hc : 0 < c)
    {x u : ℕ → E} (h : algorithm_12_4_2 hA hB hc x u)
    (hne : ∃ a : E, (a, 0) ∈ pointwiseSumRel A B) :
    (∃ k, (u k, 0) ∈ pointwiseSumRel A B) ∨
      ∃ a : E, (a, 0) ∈ douglasRachfordRel A B c ∧ Tendsto x atTop (𝓝 a) ∧
        (hB.resolvent hc a, 0) ∈ pointwiseSumRel A B ∧
        Tendsto u atTop (𝓝 (hB.resolvent hc a)) := by
  by_cases hs : ∃ k, (u k, 0) ∈ pointwiseSumRel A B
  · exact Or.inl hs
  · exact Or.inr (theorem_12_4_3_recurrence hA hB hc (fun k ↦ (h k).1)
      (fun k ↦ (h k).2.2 (fun hk ↦ hs ⟨k, hk⟩)) hne)

/-- **Algorithm 12.4.4** of [facchinei2003finite]. On an uncompleted step
both resolvents may be inexact and the update is relaxed. After a stop,
the state and returned sum zero remain constant. -/
def algorithm_12_4_4 {A B : SetRel E E}
    (hA : definition_12_3_2 A) (hB : definition_12_3_2 B) {c : ℝ} (hc : 0 < c)
    (ρ e₁ e₂ : ℕ → ℝ) (x u v : ℕ → E) : Prop :=
  ∀ k, ‖u k - hB.resolvent hc (x k)‖ ≤ e₁ k ∧
    ((u k, 0) ∈ pointwiseSumRel A B → x (k + 1) = x k ∧ u (k + 1) = u k) ∧
    ((u k, 0) ∉ pointwiseSumRel A B →
      ‖v k - hA.resolvent hc ((2 : ℝ) • u k - x k)‖ ≤ e₂ k ∧
      x (k + 1) = (1 - ρ k) • x k + ρ k • (v k + x k - u k))

/-- **Theorem 12.4.5** of [facchinei2003finite], with the stopping test
of Algorithm 12.4.4. A finite run returns a sum zero. An infinite run
converges under the stated summability and relaxation conditions. -/
theorem theorem_12_4_5 {A B : SetRel E E}
    (hA : definition_12_3_2 A) (hB : definition_12_3_2 B) {c : ℝ} (hc : 0 < c)
    {x u v : ℕ → E} {ρ e₁ e₂ : ℕ → ℝ}
    {rm rM : ℝ} (hrm : 0 < rm) (hrM : rM < 2) (hρ : ∀ k, ρ k ∈ Icc rm rM)
    (he₁ : Summable e₁) (he₂ : Summable e₂)
    (h : algorithm_12_4_4 hA hB hc ρ e₁ e₂ x u v)
    (hne : ∃ a : E, (a, 0) ∈ pointwiseSumRel A B) :
    (∃ k, (u k, 0) ∈ pointwiseSumRel A B) ∨
      ∃ a : E, (a, 0) ∈ douglasRachfordRel A B c ∧ Tendsto x atTop (𝓝 a) ∧
        (hB.resolvent hc a, 0) ∈ pointwiseSumRel A B ∧
        Tendsto u atTop (𝓝 (hB.resolvent hc a)) := by
  by_cases hs : ∃ k, (u k, 0) ∈ pointwiseSumRel A B
  · exact Or.inl hs
  · have hgo (k : ℕ) := (h k).2.2 (fun hk ↦ hs ⟨k, hk⟩)
    exact Or.inr (tendsto_douglasRachford_of_inexact hA hB hc hrm hrM hρ he₁ he₂
      (fun k ↦ (h k).1) (fun k ↦ (hgo k).1) (fun k ↦ (hgo k).2) hne)

end FacchineiPang.Chapter12
