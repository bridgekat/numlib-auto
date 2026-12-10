/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.Minty
import Numlib.Analysis.Variational.Inequality.MonotoneNormalRelation

/-!
# Maximal monotonicity and resolvents
-/

open Set ConvexAnalysis
open scoped InnerProductSpace

namespace FacchineiPang.Chapter12

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 12.3.1** of [facchinei2003finite]. Monotonicity is equivalent
to nonexpansiveness of the resolvent at every positive step and to firm
nonexpansiveness at each fixed positive step. In the scalar-product
display of part (c), the two differences must point in the same direction. -/
theorem proposition_12_3_1 (T : SetRel E E) :
    (IsMonotoneRel (innerₗ E) T ↔ ∀ c > (0 : ℝ),
      IsNonexpansiveRel (resolventRel T c)) ∧
    (∀ c > (0 : ℝ), IsMonotoneRel (innerₗ E) T ↔
      IsFirmlyNonexpansiveRel (resolventRel T c)) :=
  ⟨isMonotoneRel_iff_forall_isNonexpansiveRel_resolventRel,
    fun _ hc ↦ isMonotoneRel_iff_isFirmlyNonexpansiveRel_resolventRel hc⟩

/-- The pairing with opposite differences in the printed 12.3.1(c)
already fails for the zero operator on the real line. -/
theorem proposition_12_3_1_c_printed_sign_counterexample :
    ∃ T : SetRel ℝ ℝ, IsMonotoneRel (innerₗ ℝ) T ∧
      ∃ p ∈ T, ∃ q ∈ T, ⟪p.1 - q.1 + (1 : ℝ) • (p.2 - q.2), q.1 - p.1⟫_ℝ <
        ‖q.1 - p.1‖ ^ 2 := by
  refine ⟨{p | p.2 = 0}, ?_, (1, 0), rfl, (0, 0), rfl, ?_⟩
  · intro p hp q hq
    change p.2 = 0 at hp
    change q.2 = 0 at hq
    simp [hp, hq]
  · norm_num [Real.inner_apply]

/-- **Definition 12.3.2** of [facchinei2003finite]. A maximal monotone graph
admits no proper monotone extension. -/
abbrev definition_12_3_2 (T : SetRel E E) : Prop :=
  IsMaximalMonotoneRel (innerₗ E) T

/-- The compatibility formulation accompanying **Definition 12.3.2**
of [facchinei2003finite]. -/
theorem definition_12_3_2_mem_iff (T : SetRel E E) (hT : definition_12_3_2 T)
    (p : E × E) : p ∈ T ↔ ∀ q ∈ T, 0 ≤ ⟪p.1 - q.1, p.2 - q.2⟫_ℝ :=
  hT.mem_iff_forall_inner_nonneg

private theorem surjOn_iff_full_resolvent_domain (T : SetRel E E) (c : ℝ) :
    Set.SurjOn (fun p : E × E ↦ p.1 + c • p.2) T Set.univ ↔
      ∀ z, ∃ x, (z, x) ∈ resolventRel T c := by
  constructor
  · intro h z
    obtain ⟨p, hp, he⟩ := h (mem_univ z)
    exact ⟨p.1, p.2, hp, he.symm⟩
  · intro h z _
    obtain ⟨x, u, hu, he⟩ := h z
    exact ⟨(x, u), hu, he.symm⟩

/-- **Theorem 12.3.3** of [facchinei2003finite]. Minty's theorem characterizes
maximality by full affine range at unit step or by full-domain nonexpansive
or firmly nonexpansive resolvents at every positive step. -/
theorem theorem_12_3_3 (T : SetRel E E) :
    (definition_12_3_2 T ↔ IsMonotoneRel (innerₗ E) T ∧
      Set.SurjOn (fun p : E × E ↦ p.1 + p.2) T Set.univ) ∧
    (definition_12_3_2 T ↔ ∀ c > (0 : ℝ),
      IsNonexpansiveRel (resolventRel T c) ∧ ∀ z, ∃ x, (z, x) ∈ resolventRel T c) ∧
    (definition_12_3_2 T ↔ ∀ c > (0 : ℝ),
      IsFirmlyNonexpansiveRel (resolventRel T c) ∧
        ∀ z, ∃ x, (z, x) ∈ resolventRel T c) := by
  have hunit : definition_12_3_2 T ↔ IsMonotoneRel (innerₗ E) T ∧
      Set.SurjOn (fun p : E × E ↦ p.1 + p.2) T Set.univ := by
    refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hm, hs⟩ ↦ ?_⟩
    · simpa only [one_smul] using h.surjOn_add_smul (c := 1) zero_lt_one
    · exact hm.isMaximalMonotoneRel_of_surjOn (c := 1) zero_lt_one (by simpa using hs)
  have hfirm : definition_12_3_2 T ↔ ∀ c > (0 : ℝ),
      IsFirmlyNonexpansiveRel (resolventRel T c) ∧ ∀ z, ∃ x, (z, x) ∈ resolventRel T c := by
    refine ⟨fun h c hc ↦ ⟨?_, ?_⟩, fun h ↦ ?_⟩
    · exact (isMonotoneRel_iff_isFirmlyNonexpansiveRel_resolventRel hc).mp h.1
    · exact (surjOn_iff_full_resolvent_domain T c).mp (h.surjOn_add_smul hc)
    · obtain ⟨hm, hs⟩ := h 1 zero_lt_one
      exact ((isMonotoneRel_iff_isFirmlyNonexpansiveRel_resolventRel zero_lt_one).mpr hm)
        |>.isMaximalMonotoneRel_of_surjOn zero_lt_one
        ((surjOn_iff_full_resolvent_domain T 1).mpr hs)
  refine ⟨hunit, ⟨fun h c hc ↦ ?_, fun h ↦ ?_⟩, hfirm⟩
  · obtain ⟨hm, hs⟩ := hfirm.mp h c hc
    exact ⟨hm.isNonexpansiveRel, hs⟩
  · have hm : IsMonotoneRel (innerₗ E) T :=
      isMonotoneRel_iff_forall_isNonexpansiveRel_resolventRel.mpr fun c hc ↦ (h c hc).1
    exact hm.isMaximalMonotoneRel_of_surjOn (c := 1) zero_lt_one
      ((surjOn_iff_full_resolvent_domain T 1).mpr (h 1 zero_lt_one).2)

/-- **Proposition 12.3.4** of [facchinei2003finite]. An affine decomposition
is unique on a monotone graph and exists at every target when the graph is maximal. -/
theorem proposition_12_3_4 (T : SetRel E E) (hT : IsMonotoneRel (innerₗ E) T)
    {c : ℝ} (hc : 0 < c) :
    Set.InjOn (fun p : E × E ↦ p.1 + c • p.2) T ∧
      (definition_12_3_2 T → ∀ z, ∃! p : E × E, p ∈ T ∧ p.1 + c • p.2 = z) :=
  ⟨hT.injOn_add_smul hc, fun hm ↦ hm.existsUnique_add_smul hc⟩

/-- **Proposition 12.3.5** of [facchinei2003finite]. A zero of a maximal
monotone relation is a fixed point of its resolvent at every positive step. -/
theorem proposition_12_3_5 (T : SetRel E E) (hT : definition_12_3_2 T)
    {c : ℝ} (hc : 0 < c) (x : E) :
    (x, 0) ∈ T ↔ hT.resolvent hc x = x :=
  (hT.resolvent_eq_self_iff hc x).symm

/-- **Proposition 12.3.6(a)** of [facchinei2003finite]. The resolvent value
set of the field plus the normal cone equals the solution set of the shifted VI. -/
theorem proposition_12_3_6_a (K : Set E) (F : E → E) {c : ℝ} (hc : 0 < c) (x : E) :
    {y | (x, y) ∈ resolventRel (normalFieldRel K F) c} =
      {y | IsVariationalInequalitySolution (fun z ↦ z - x + c • F z) 0 0 K y} :=
  Set.ext fun _ ↦ mem_resolventRel_normalFieldRel_iff hc

/-- **Proposition 12.3.6(b)** of [facchinei2003finite]. The normal-cone graph
of a nonempty closed convex feasible set is maximal monotone. -/
theorem proposition_12_3_6_b {K : Set E} (hne : K.Nonempty)
    (hcl : IsClosed K) (hK : Convex ℝ K) :
    definition_12_3_2 (normalConeRel K) :=
  isMaximalMonotoneRel_normalConeRel hne hcl hK

/-- **Proposition 12.3.6(c)** of [facchinei2003finite]. Adding a continuous
monotone field on the feasible set to its normal cone preserves maximal monotonicity. -/
theorem proposition_12_3_6_c {K : Set E} {F : E → E} (hne : K.Nonempty)
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hmono : IsMonotoneOperatorOn F K) : definition_12_3_2 (normalFieldRel K F) :=
  isMaximalMonotoneRel_normalFieldRel hne hcl hK hF hmono

end FacchineiPang.Chapter12
