/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.LocalFixedSelection

/-!
# Supported projection blocks spanning the nearby active gradients
-/

open Filter Set Topology

namespace Constrained

variable {ι κ : Type*} [Finite ι] [Fintype κ]
local notation "E" => EuclideanSpace ℝ κ

/-- An independent supported projection block can be enlarged to a basis
of all active gradients, with zero multipliers on the added rows. -/
theorem exists_supportedProjectionBlock_spanning_active
    {g : ι → E → ℝ} {z : E} {J : Finset ι} (hJ : J ∈ supportedProjectionBlocks g z) :
    let p := bestApprox (inequalityFeasible g) z
    ∃ B : Finset ι, J ⊆ B ∧ B ∈ supportedProjectionBlocks g z ∧
      Submodule.span ℝ ((fun i => gradient (g i) p) '' (B : Set ι)) =
        Submodule.span ℝ ((fun i => gradient (g i) p) '' activeSet g p) := by
  classical
  let p := bestApprox (inequalityFeasible g) z
  let a (i : ι) := gradient (g i) p
  obtain ⟨hind, l, hactive, hpos, hsum⟩ := hJ
  have hI : LinearIndepOn ℝ a (J : Set ι) := hind
  let B := (Set.toFinite (hI.extend hactive)).toFinset
  have hB : (B : Set ι) = hI.extend hactive := Set.Finite.coe_toFinset _
  have hJB : J ⊆ B := by
    change (J : Set ι) ⊆ (B : Set ι)
    rw [hB]
    exact hI.subset_extend hactive
  have hBA : (B : Set ι) ⊆ activeSet g p := hB ▸ hI.extend_subset hactive
  have hBind : LinearIndependent ℝ (fun i : B => a i) := by
    change LinearIndepOn ℝ a (B : Set ι)
    rw [hB]
    exact hI.linearIndepOn_extend hactive
  let w (i : ι) := if hi : i ∈ J then l ⟨i, hi⟩ else 0
  let l' : EuclideanSpace ℝ B := WithLp.toLp 2 fun i => w i
  have hw (i : J) : w i = l i := dite_eq_left i.2
  have hsum' : supportedGradientMap g B p l' = supportedGradientMap g J p l := by
    rw [supportedGradientMap_apply, supportedGradientMap_apply]
    change (∑ i : B, w i • a i) = ∑ i : J, l i • a i
    rw [Finset.sum_coe_sort B (fun i : ι => w i • a i), ← Finset.sum_subset hJB
      (f := fun i => w i • a i) (fun i _ hi => by simp [w, hi]),
      ← Finset.sum_coe_sort J (fun i : ι => w i • a i)]
    exact Finset.sum_congr rfl fun i _ => by rw [hw]
  refine ⟨B, hJB, ⟨hBind, l', hBA, ?_, hsum'.trans hsum⟩, ?_⟩
  · intro i
    change 0 ≤ w i
    dsimp [w]
    split_ifs with hi
    · exact hpos ⟨i, hi⟩
    · exact le_rfl
  · change Submodule.span ℝ (a '' (B : Set ι)) = Submodule.span ℝ (a '' activeSet g p)
    rw [hB]
    exact hI.span_image_extend_eq_span_image hactive

/-- Relative CRCQ transfers both independence and the span of a nearby
active-set basis to the same index set at the base point. -/
theorem IsInequalityCRCQPoint.eventually_active_basis
    {g : ι → E → ℝ} {x : E} (hC : IsInequalityCRCQPoint g x)
    (hcont : ∀ i, ContinuousAt (g i) x) :
    ∀ᶠ y in 𝓝[inequalityFeasible g] x, ∀ B : Finset ι,
      (B : Set ι) ⊆ activeSet g y →
      LinearIndependent ℝ (fun i : B => gradient (g i) y) →
      Submodule.span ℝ ((fun i => gradient (g i) y) '' (B : Set ι)) =
        Submodule.span ℝ ((fun i => gradient (g i) y) '' activeSet g y) →
      activeSet g y ⊆ activeSet g x ∧
      LinearIndependent ℝ (fun i : B => gradient (g i) x) ∧
      Submodule.span ℝ ((fun i => gradient (g i) x) '' (B : Set ι)) =
        Submodule.span ℝ ((fun i => gradient (g i) x) '' activeSet g y) := by
  classical
  have ha : ∀ᶠ y in 𝓝[inequalityFeasible g] x, activeSet g y ⊆ activeSet g x := by
    refine Filter.eventually_all.mpr fun i => ?_
    by_cases hi : i ∈ activeSet g x
    · exact Eventually.of_forall fun _ _ => hi
    · have hn : g i x ≠ 0 := fun he => hi (mem_activeSet.mpr he)
      exact ((hcont i).eventually_ne hn).filter_mono nhdsWithin_le_nhds |>.mono
        fun _ hy hyi => (hy (mem_activeSet.mp hyi)).elim
  filter_upwards [ha, hC.2] with y hy hR B hB hInd hspan
  let T := (Set.toFinite (activeSet g y)).toFinset
  have hT : (T : Set ι) = activeSet g y := Set.Finite.coe_toFinset _
  have himage (f : ι → E) (U : Finset ι) :
      Set.range (fun j : U => f j) = f '' (U : Set ι) := by
    ext v
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩⟩
  have hRB := hR B (hB.trans hy)
  have hRT := hR T (hT.symm ▸ hy)
  have hIndx : LinearIndependent ℝ (fun i : B => gradient (g i) x) := by
    rw [linearIndependent_iff_card_eq_finrank_span] at hInd ⊢
    exact hInd.trans hRB
  rw [himage (fun i => gradient (g i) y) B, himage (fun i => gradient (g i) x) B] at hRB
  rw [himage (fun i => gradient (g i) y) T, himage (fun i => gradient (g i) x) T] at hRT
  rw [hT] at hRT
  refine ⟨hy, hIndx, Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (image_mono hB)) ?_⟩
  rw [← hRB, ← hRT, hspan]

end Constrained
