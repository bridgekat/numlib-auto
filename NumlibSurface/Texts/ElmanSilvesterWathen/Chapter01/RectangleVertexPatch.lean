/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section06

/-!
# Elman, Silvester and Wathen, Chapter 1: Overlap of rectangular vertex patches

Each rectangle belongs to at most sixteen patches obtained by collecting the cells sharing a vertex.
This gives the corresponding bound for sums of nonnegative local energies. This material accompanies
Chapter 1 of [elman2014finite].
-/

open MeasureTheory Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

/-- The patch of a rectangular cell consists of the fitted cells sharing
one of its physical vertices. -/
def poissonRectangleVertexPatch (i : I) : Finset I := by
  classical
  exact Finset.univ.filter fun j => ∃ a b : Fin 4, (M.cells i).vertex a = (M.cells j).vertex b

open scoped Classical in
/-- Each cell belongs to at most sixteen vertex patches, counting one
group of at most four incident cells for each of its four vertices. -/
theorem poissonRectangle_vertexPatch_overlap_le (j : I) :
    (∑ i, if j ∈ poissonRectangleVertexPatch M i then (1 : ℝ) else 0) ≤ 16 := by
  classical
  let c (i : I) (a b : Fin 4) : ℝ :=
    if poissonQ1MassNode M i a = poissonQ1MassNode M j b then 1 else 0
  have hc (i : I) (a b : Fin 4) : 0 ≤ c i a b := by
    by_cases h : poissonQ1MassNode M i a = poissonQ1MassNode M j b <;> simp [c, h]
  calc
    _ ≤ ∑ i, ∑ b : Fin 4, ∑ a : Fin 4, c i a b := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : j ∈ poissonRectangleVertexPatch M i
      · rw [ite_eq_left h]
        obtain ⟨a, b, hab⟩ := (Finset.mem_filter.mp h).2
        have he : poissonQ1MassNode M i a = poissonQ1MassNode M j b := Subtype.ext hab
        have h₁ : (1 : ℝ) ≤ ∑ x : Fin 4, c i x b := by
          simpa only [c, ite_eq_left he] using
            (Finset.single_le_sum (s := Finset.univ) (f := fun x => c i x b)
              (fun x _ => hc i x b) (Finset.mem_univ a))
        exact h₁.trans (Finset.single_le_sum
          (fun x _ => Finset.sum_nonneg fun a _ => hc i a x) (Finset.mem_univ b))
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => hc i a b
    _ = ∑ b : Fin 4, poissonNodeIncidence (poissonQ1MassNode M) (poissonQ1MassNode M j b) := by
      rw [Finset.sum_comm]
      rfl
    _ ≤ ∑ _ : Fin 4, (4 : ℝ) :=
      Finset.sum_le_sum fun b _ => poissonQ1NodeIncidence_le_four M (poissonQ1MassNode M j b)
    _ = _ := by norm_num

/-- Local nonnegative energies summed on all vertex patches cost at
most sixteen times their original sum. -/
theorem poissonRectangle_vertexPatch_energy_sum_le (g : I → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, ∑ j ∈ poissonRectangleVertexPatch M i, g j) ≤ 16 * ∑ j, g j := by
  classical
  have hEq (i : I) : (∑ j ∈ poissonRectangleVertexPatch M i, g j) =
      ∑ j, if j ∈ poissonRectangleVertexPatch M i then g j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  simp_rw [hEq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have he : (∑ i, if j ∈ poissonRectangleVertexPatch M i then g j else 0) =
      (∑ i, if j ∈ poissonRectangleVertexPatch M i then (1 : ℝ) else 0) * g j := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [he]
  exact mul_le_mul_of_nonneg_right (poissonRectangle_vertexPatch_overlap_le M j) (hg j)

end
end ElmanSilvesterWathen.Chapter01
