/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Bounds
import Numlib.Analysis.Variational.Inequality.Monotonicity

/-!
# Boundedness and range of nonlinear complementarity graphs
-/

open Set Filter Bornology
open scoped Topology RealInnerProductSpace

namespace Complementarity.InteriorPoint

variable {ι W : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "K" => nonnegOrthant ι
local notation "K₊" => interior (nonnegOrthant ι)

/-- A strongly S function strictly dominates every target vector at some
point of the nonnegative orthant. -/
def IsStronglyS (F : V → V) : Prop :=
  ∀ q : V, ∃ x ∈ K, ∀ i, q i < F x i

/-- The range of the graph equation on the nonnegative pairs. -/
def nonnegativeGraphRange (F : V → V) : Set V :=
  (fun p : V × V => p.2 - F p.1) '' nonnegPairs ι

/-- The range of the graph equation on the strictly positive pairs. -/
def positiveGraphRange (F : V → V) : Set V :=
  (fun p : V × V => p.2 - F p.1) '' positivePairs ι

private theorem convex_orthant : Convex ℝ K := by
  intro x hx y hy a b ha hb _ i
  change 0 ≤ a * x i + b * y i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

private theorem nonempty_interior_orthant : K₊.Nonempty :=
  ⟨WithLp.toLp 2 (fun _ => 1), mem_interior_nonnegOrthant_iff.mpr fun _ => one_pos⟩

/-- An open condition on a field value attained at a nonnegative point
is attained at a strictly positive point by continuity on the orthant. -/
theorem exists_positive_of_open_value [TopologicalSpace W] {F : V → W}
    (hF : ContinuousOn F K) {x : V} (hx : x ∈ K) {U : Set W}
    (hU : IsOpen U) (hFx : F x ∈ U) : ∃ y ∈ K₊, F y ∈ U := by
  have hxcl : x ∈ closure K₊ :=
    ((convex_orthant (ι := ι)).closure_interior_eq_closure_of_nonempty_interior
      (nonempty_interior_orthant (ι := ι))).symm ▸
      subset_closure hx
  let := mem_closure_iff_nhdsWithin_neBot.mp hxcl
  have hc := ((hF x hx).mono interior_subset).preimage_mem_nhdsWithin (hU.mem_nhds hFx)
  exact (eventually_mem_nhdsWithin.and hc).exists

/-- Continuity allows the comparison point in the strongly S property
to be taken strictly positive. -/
theorem IsStronglyS.exists_positive_dominating {F : V → V} (h : IsStronglyS F)
    (hF : ContinuousOn F K) (q : V) : ∃ x ∈ K₊, ∀ i, q i < F x i := by
  obtain ⟨x, hx, hq⟩ := h q
  let U := (fun y : V => y - q) ⁻¹' K₊
  have hU : IsOpen U := isOpen_interior.preimage (continuous_id.sub continuous_const)
  have hmem : F x ∈ U := mem_interior_nonnegOrthant_iff.mpr fun i => sub_pos.mpr (hq i)
  obtain ⟨y, hy, hFy⟩ := exists_positive_of_open_value hF hx hU hmem
  exact ⟨y, hy, fun i => sub_pos.mp (mem_interior_nonnegOrthant_iff.mp hFy i)⟩

/-- For a continuous strongly S field monotone on the positive orthant,
bounded graph residuals and coordinate products give a bounded set of
strictly positive complementary pairs. -/
theorem isBounded_of_isStronglyS_of_monotoneOn {F : V → V} (hF : ContinuousOn F K)
    (hS : IsStronglyS F) (hm : IsMonotoneOperatorOn F K₊)
    (η : ℝ) :
    IsBounded {p ∈ positivePairs ι | ‖p.2 - F p.1‖ ≤ η ∧ ∀ i, p.1 i * p.2 i ≤ η} := by
  let q : V := WithLp.toLp 2 (fun _ => η)
  obtain ⟨a, ha, hFη⟩ := hS.exists_positive_dominating hF q
  obtain ⟨δ, hδ, hlow⟩ := exists_pos_le_coordinates (a := F a - q) (b := a)
    (fun i => sub_pos.mpr (hFη i)) (mem_interior_nonnegOrthant_iff.mp ha)
  let R := (Fintype.card ι : ℝ) * η + ‖a‖ * (‖F a‖ + η)
  refine isBounded_iff_forall_norm_le.mpr
    ⟨‖(WithLp.toLp 2 (fun _ : ι => R / δ) : V)‖, fun p hp => ?_⟩
  let e := p.2 - F p.1
  let b := F a + e
  have hbe : p.2 - b = F p.1 - F a := by dsimp [b, e]; abel
  have hmono : 0 ≤ ⟪p.1 - a, p.2 - b⟫ := by
    rw [hbe, real_inner_comm]
    exact (isMonotoneOperatorOn_iff.mp hm) hp.1.1 ha
  have hcross : ⟪p.1, b⟫ + ⟪p.2, a⟫ ≤ R := by
    rw [real_inner_comm a p.2]
    have hprod := inner_le_card_mul_of_coordProduct_le hp.2.2
    have hin := (real_inner_le_norm a b).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_right hp.2.1 _))
        (norm_nonneg a))
    simp only [inner_sub_left, inner_sub_right] at hmono
    dsimp [R]
    linarith only [hprod, hin, hmono]
  have hδb (i : ι) : δ ≤ b i := by
    have he : -(η) ≤ e i := (abs_le.mp ((PiLp.norm_apply_le e i).trans hp.2.1)).1
    change δ ≤ F a i + e i
    have hlo : δ ≤ F a i - η := (hlow i).1
    linarith only [he, hlo]
  exact norm_pair_le_of_nonneg_cross_bound (interior_subset hp.1.1) (interior_subset hp.1.2)
    hδ hδb (fun i => (hlow i).2) hcross

/-- Feasibility makes every positive residual attainable by a strictly
positive graph pair. -/
theorem positiveOrthant_subset_positiveGraphRange {F : V → V} (hF : ContinuousOn F K)
    (h : 0 ∈ nonnegativeGraphRange F) : K₊ ⊆ positiveGraphRange F := by
  rintro q hq
  obtain ⟨p, hp, he⟩ := h
  have hf : F p.1 = p.2 := (sub_eq_zero.mp he).symm
  let U := (fun y : V => q + y) ⁻¹' K₊
  have hU : IsOpen U := isOpen_interior.preimage (continuous_const.add continuous_id)
  have hFmem : F p.1 ∈ U := by
    refine mem_interior_nonnegOrthant_iff.mpr fun i => ?_
    simp only [PiLp.add_apply, hf]
    exact add_pos_of_pos_of_nonneg (mem_interior_nonnegOrthant_iff.mp hq i) (hp.2 i)
  obtain ⟨x, hx, hy⟩ := exists_positive_of_open_value hF hp.1 hU hFmem
  exact ⟨(x, q + F x), ⟨hx, hy⟩, add_sub_cancel_right _ _⟩

/-- Strict feasibility makes every nonnegative residual attainable by a
strictly positive graph pair. -/
theorem nonnegOrthant_subset_positiveGraphRange {F : V → V}
    (h : 0 ∈ positiveGraphRange F) : K ⊆ positiveGraphRange F := by
  rintro q hq
  obtain ⟨p, hp, he⟩ := h
  have hf : F p.1 = p.2 := (sub_eq_zero.mp he).symm
  refine ⟨(p.1, q + F p.1), ⟨hp.1, mem_interior_nonnegOrthant_iff.mpr ?_⟩,
    add_sub_cancel_right _ _⟩
  intro i
  simp only [PiLp.add_apply, hf]
  exact add_pos_of_nonneg_of_pos (hq i) (mem_interior_nonnegOrthant_iff.mp hp.2 i)

end Complementarity.InteriorPoint
