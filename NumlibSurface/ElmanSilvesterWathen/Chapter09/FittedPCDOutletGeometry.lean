/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularOutletSubinterval

/-! # The physical arclength of a fixed rectangular pressure outlet -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 EuclideanSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R

private def axisPoint (k : Fin 2) (c t : ℝ) : V :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = k then c else t)

private theorem axisPoint_normal (k : Fin 2) (c t : ℝ) : axisPoint k c t k = c := by
  simp [axisPoint]

private theorem axisPoint_tangent (k : Fin 2) (c t : ℝ) : axisPoint k c t (k + 1) = t := by
  have h : ∀ j : Fin 2, j + 1 ≠ j := by decide
  simp [axisPoint, h k]

private theorem axisPoint_unique (k : Fin 2) (x : V) :
    axisPoint k (x k) (x (k + 1)) = x := by
  have hi : ∀ (i j : Fin 2), j = i ∨ j = i + 1 := by decide
  ext i
  rcases hi k i with rfl | rfl
  · exact axisPoint_normal _ _ _
  · exact axisPoint_tangent _ _ _

private theorem rectangleBoundary_singleton (R : PoissonRectangle) (x : V) :
    (B[R]).σ {x} = 0 := by
  have hσ : (B[R]).σ = (μHE[1] : Measure V).restrict (frontier (R.cell : Set V)) :=
    R.isLipschitzDomain_cell.boundaryData_σ_eq_restrict_euclideanHausdorffMeasure (B[R]).isBounded
  rw [hσ]
  apply le_antisymm _ bot_le
  refine (Measure.restrict_le_self _).trans_eq ?_
  change (μHE[1] : Measure V) {x} = 0
  have hz : (μH[1] : Measure V) {x} = 0 :=
    (congrArg (μH[1] : Measure V) (segment_same ℝ x).symm).trans
      ((hausdorffMeasure_segment x x).trans (edist_self x))
  simp [Measure.euclideanHausdorffMeasure, hz]

private theorem rectangleFrontier_normal_at_side (R : PoissonRectangle) (k : Fin 2)
    {x : V} (hx : x ∈ frontier (R.cell : Set V))
    (ht : x (k + 1) ∈ Ioo (R.coordLower (k + 1)) (R.coordUpper (k + 1))) :
    x k = R.coordLower k ∨ x k = R.coordUpper k := by
  have hx' := R.cell.isOpen.frontier_eq ▸ hx
  have hn := R.coords_of_mem_closure k hx'.1
  by_contra! h
  have hi : ∀ (i j : Fin 2), j = i ∨ j = i + 1 := by decide
  apply hx'.2
  apply (R.mem_cell_iff_coords x).2
  intro j
  rcases hi k j with rfl | rfl
  · exact ⟨lt_of_le_of_ne hn.1 (Ne.symm h.1), lt_of_le_of_ne hn.2 h.2⟩
  · exact ht

set_option maxHeartbeats 4500000 in
-- The two endpoint exceptions have zero physical arclength.
/-- The fixed open outlet is a positive-measure piece of the physical
frontier, and adjoining its endpoints changes no arclength class. -/
theorem stokesRectangleOutletSubinterval_surfaceFitting (R : PoissonRectangle)
    (k : Fin 2) (upper : Bool) {a b : ℝ} (ha : R.coordLower (k + 1) ≤ a) (hab : a < b)
    (hb : b ≤ R.coordUpper (k + 1)) :
    let Γ := stokesRectangleOutletSubinterval R k upper a b
    Γ ⊆ frontier (R.cell : Set V) ∧ 0 < (B[R]).σ Γ ∧ closure Γ =ᵐ[(B[R]).σ] Γ := by
  let Γ := stokesRectangleOutletSubinterval R k upper a b
  let c := if upper then R.coordUpper k else R.coordLower k
  let d := if upper then R.coordLower k else R.coordUpper k
  have hc : c ∈ Icc (R.coordLower k) (R.coordUpper k) := by
    cases upper
    · exact ⟨le_rfl, (R.coordLower_lt_upper k).le⟩
    · exact ⟨(R.coordLower_lt_upper k).le, le_rfl⟩
  have hcd : c ≠ d := by
    cases upper
    · exact (R.coordLower_lt_upper k).ne
    · exact (R.coordLower_lt_upper k).ne'
  have htan : Ioo a b ⊆ Ioo (R.coordLower (k + 1)) (R.coordUpper (k + 1)) :=
    Ioo_subset_Ioo ha hb
  have hΓeq : Γ = {x : V | x k = c ∧ x (k + 1) ∈ Ioo a b} := by
    ext x
    change ((x k = c ∧ x (k + 1) ∈ _) ∧ x (k + 1) ∈ Ioo a b) ↔ _
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, htan h.2⟩, h.2⟩⟩
  have hΓF : Γ ⊆ frontier (R.cell : Set V) := by
    rw [hΓeq, R.cell.isOpen.frontier_eq]
    rintro x ⟨hx, ht⟩
    have hi : ∀ (i j : Fin 2), j = i ∨ j = i + 1 := by decide
    refine ⟨(R.mem_closure_cell_iff_coords x).2 fun j => ?_, fun h => ?_⟩
    · rcases hi k j with rfl | rfl
      · exact hx.symm ▸ hc
      · exact Ioo_subset_Icc_self (htan ht)
    · have hk := (R.mem_cell_iff_coords x).1 h k
      rw [hx] at hk
      cases upper
      · exact (lt_irrefl _ hk.1).elim
      · exact (lt_irrefl _ hk.2).elim
  have hpos : 0 < (B[R]).σ Γ := by
    let U := {x : V | x k ≠ d} ∩ {x | x (k + 1) ∈ Ioo a b}
    have hU : IsOpen U := (isClosed_eq (EuclideanSpace.proj k).continuous
      continuous_const).isOpen_compl.inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (k + 1)).continuous)
    let x := axisPoint k c ((a + b) / 2)
    have hxt : x (k + 1) ∈ Ioo a b := by
      rw [axisPoint_tangent]
      exact ⟨by linarith, by linarith⟩
    have hxk : x k = c := axisPoint_normal _ _ _
    have hxF : x ∈ frontier (R.cell : Set V) := hΓF (hΓeq ▸ ⟨hxk, hxt⟩)
    have hxU : x ∈ U := ⟨fun h => hcd (hxk.symm.trans h), hxt⟩
    refine (R.isLipschitzDomain_cell.boundaryData_σ_pos_of_isOpen
      (B[R]).isBounded hU ⟨x, hxU, hxF⟩).trans_le (measure_mono_ae ?_)
    filter_upwards [(B[R]).ae_mem_frontier] with y hyF hyU
    obtain ⟨hy, ht⟩ := hyU
    have hn := rectangleFrontier_normal_at_side R k hyF (htan ht)
    have hnc : y k = c := by
      cases upper
      · exact hn.resolve_right hy
      · exact hn.resolve_left hy
    exact hΓeq ▸ ⟨hnc, ht⟩
  refine ⟨hΓF, hpos, ?_⟩
  have hcl : closure Γ ⊆ {x : V | x k = c ∧ x (k + 1) ∈ Icc a b} :=
    closure_minimal (fun x hx => by
      rw [hΓeq] at hx
      exact ⟨hx.1, Ioo_subset_Icc_self hx.2⟩)
      ((isClosed_eq (EuclideanSpace.proj k).continuous continuous_const).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (k + 1)).continuous))
  have hne (t : ℝ) : ∀ᵐ x ∂(B[R]).σ, x ≠ axisPoint k c t := by
    rw [ae_iff]
    simpa only [ne_eq, not_not, Set.ofPred_eq_eq_singleton] using
      rectangleBoundary_singleton R (axisPoint k c t)
  filter_upwards [hne a, hne b] with x hxA hxB
  change (x ∈ closure Γ) = (x ∈ Γ)
  apply propext
  refine ⟨fun hx => ?_, fun hx => subset_closure hx⟩
  have hx' : x k = c ∧ x (k + 1) ∈ Icc a b := hcl hx
  have h₁ : a ≠ x (k + 1) := fun he => hxA (by
    rw [he, ← hx'.1]
    exact (axisPoint_unique k x).symm)
  have h₂ : x (k + 1) ≠ b := fun he => hxB (by
    rw [← he, ← hx'.1]
    exact (axisPoint_unique k x).symm)
  exact hΓeq ▸ ⟨hx'.1, lt_of_le_of_ne hx'.2.1 h₁, lt_of_le_of_ne hx'.2.2 h₂⟩

end
end ElmanSilvesterWathen.Chapter09
