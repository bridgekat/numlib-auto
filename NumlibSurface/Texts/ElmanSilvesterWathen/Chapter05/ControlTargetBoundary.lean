/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter05.Section01

/-!
# Elman, Silvester and Wathen, Chapter 5: Boundary values of the indicator control target

The target in Example 5.1.2 tends to one along the interior approach to the lower-left outer sides,
where the prescribed state value is zero. This material accompanies Chapter 5 of [elman2014finite].
-/

open Filter Set TopologicalSpace
open scoped Topology

namespace ElmanSilvesterWathen.Chapter05

local notation "V" => EuclideanSpace ℝ (Fin 2)

private theorem squareControlDomain_closure_contains {x : V}
    (hx : ∀ i : Fin 2, x i ∈ Icc (-1 : ℝ) 1) :
    x ∈ closure (squareControlDomain : Set V) := by
  let E := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  let S := (Set.univ : Set (Fin 2)).pi (fun _ => Ioo (-1 : ℝ) 1)
  have he : (squareControlDomain : Set V) = E ⁻¹' S := by
    ext y
    change (y 0 ∈ Ioo (-1 : ℝ) 1 ∧ y 1 ∈ Ioo (-1 : ℝ) 1) ↔ y.ofLp ∈ S
    change _ ↔ ∀ i ∈ (Set.univ : Set (Fin 2)), y i ∈ Ioo (-1 : ℝ) 1
    simp only [mem_univ, forall_true_left, Fin.forall_fin_two]
  rw [he, ← E.preimage_closure]
  refine mem_closure_pi.mpr (fun i _ => ?_)
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  exact hx i

/-- **Example 5.1.2** of [elman2014finite]. On the two open lower-left
outer edges the target tends to one when approached from the square.
The prescribed Dirichlet lift is zero. -/
theorem example_5_1_2_target_boundary_mismatch {x : V}
    (h₀ : -1 ≤ x 0 ∧ x 0 < 0) (h₁ : -1 ≤ x 1 ∧ x 1 < 0)
    (hside : x 0 = -1 ∨ x 1 = -1) :
    x ∈ frontier (squareControlDomain : Set V) ∧
      Tendsto discontinuousTarget (𝓝[(squareControlDomain : Set V)] x) (𝓝 (1 : ℝ)) ∧
      example_5_1_2.lift = 0 := by
  have hx : x ∈ closure (squareControlDomain : Set V) := by
    apply squareControlDomain_closure_contains
    intro i
    fin_cases i
    · exact ⟨h₀.1, h₀.2.le.trans zero_le_one⟩
    · exact ⟨h₁.1, h₁.2.le.trans zero_le_one⟩
  have hfront : x ∈ frontier (squareControlDomain : Set V) := by
    rw [frontier, squareControlDomain.isOpen.interior_eq]
    refine ⟨hx, ?_⟩
    intro hx'
    change x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1 at hx'
    rcases hside with h | h
    · exact (lt_irrefl (-1 : ℝ)) (h ▸ hx'.1.1)
    · exact (lt_irrefl (-1 : ℝ)) (h ▸ hx'.2.1)
  refine ⟨hfront, ?_, rfl⟩
  have H (i : Fin 2) (hi : x i < 0) : ∀ᶠ y : V in 𝓝 x, y i < 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.eventually_lt
      continuousAt_const hi)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, (H 0 h₀.2).filter_mono nhdsWithin_le_nhds,
    (H 1 h₁.2).filter_mono nhdsWithin_le_nhds] with y hy hy₀ hy₁
  change y 0 ∈ Ioo (-1 : ℝ) 1 ∧ y 1 ∈ Ioo (-1 : ℝ) 1 at hy
  have hyq : y ∈ lowerLeftQuadrant := by
    change ∀ i ∈ (Set.univ : Set (Fin 2)), y i ∈ Icc (![(-1 : ℝ), -1] i) (![0, 0] i)
    intro i _
    fin_cases i
    · exact ⟨hy.1.1.le, hy₀.le⟩
    · exact ⟨hy.2.1.le, hy₁.le⟩
  exact (indicator_of_mem hyq (fun _ : V => (1 : ℝ))).symm

end ElmanSilvesterWathen.Chapter05
