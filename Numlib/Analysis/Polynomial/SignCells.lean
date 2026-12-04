/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Sign
import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ordered cells of finite families of real polynomial signs
-/

open SignType Set

namespace Polynomial

private theorem ordConnected_root_positions {D : Finset ℝ} (s : D → SignType) :
    OrdConnected {x : ℝ | ∀ r : D, sign (x - (r : ℝ)) = s r} := by
  refine ⟨fun x hx y hy z hz r => ?_⟩
  change (∀ r : D, sign (x - (r : ℝ)) = s r) at hx
  change (∀ r : D, sign (y - (r : ℝ)) = s r) at hy
  cases he : s r with
  | zero =>
    have hx' : x = r := sub_eq_zero.mp (sign_eq_zero_iff.mp ((hx r).trans he))
    have hy' : y = r := sub_eq_zero.mp (sign_eq_zero_iff.mp ((hy r).trans he))
    have hz' : z = r := le_antisymm (hz.2.trans_eq hy') (hx'.symm.le.trans hz.1)
    simp [hz']
  | neg =>
    have hy' : y < r := sub_neg.mp (sign_eq_neg_one_iff.mp ((hy r).trans he))
    exact sign_eq_neg_one_iff.mpr (sub_neg.mpr (hz.2.trans_lt hy'))
  | pos =>
    have hx' : (r : ℝ) < x := sub_pos.mp (sign_eq_one_iff.mp ((hx r).trans he))
    exact sign_eq_one_iff.mpr (sub_pos.mpr (hx'.trans_le hz.1))

private theorem sign_eval_eq_on_root_positions {D : Finset ℝ} (s : D → SignType)
    (p : ℝ[X]) (hroots : ∀ r : ℝ, p ≠ 0 → p.eval r = 0 → r ∈ D)
    {x y : ℝ} (hx : ∀ r : D, sign (x - (r : ℝ)) = s r)
    (hy : ∀ r : D, sign (y - (r : ℝ)) = s r) :
    sign (p.eval x) = sign (p.eval y) := by
  by_cases hp : p = 0
  · simp [hp]
  let C := {t : ℝ | ∀ r : D, sign (t - (r : ℝ)) = s r}
  have hc : IsPreconnected C := (ordConnected_root_positions s).isPreconnected
  by_cases hroot : (0 : ℝ) ∈ p.eval '' C
  · obtain ⟨z, hz, he⟩ := hroot
    let r : D := ⟨z, hroots z hp he⟩
    have hzr : s r = 0 := (hz r).symm.trans (by simp [r])
    have hxz : x = z := sub_eq_zero.mp (sign_eq_zero_iff.mp ((hx r).trans hzr))
    have hyz : y = z := sub_eq_zero.mp (sign_eq_zero_iff.mp ((hy r).trans hzr))
    rw [hxz, hyz]
  · exact hc.sign_eq_of_continuousOn p.continuousOn
      (fun t ht he => hroot ⟨t, ht, he⟩) hx hy

/-- A finite real polynomial family cuts the real line into finitely many
ordered cells. Any Boolean predicate of the signs is a union of such
cells, each of which is an interval or a singleton. -/
theorem exists_finset_ordConnected_cover_signs {ι : Type*} [Finite ι]
    (q : ι → ℝ[X]) (P : (ι → SignType) → Prop) :
    ∃ cells : Finset (Set ℝ), (∀ C ∈ cells, OrdConnected C) ∧
      {x : ℝ | P (fun i => sign ((q i).eval x))} = ⋃ C ∈ cells, C := by
  classical
  let _ := Fintype.ofFinite ι
  let D := Finset.univ.biUnion (fun i => (q i).roots.toFinset)
  let S := {x : ℝ | P (fun i => sign ((q i).eval x))}
  let profile (x : ℝ) (r : D) := sign (x - (r : ℝ))
  let Profiles := profile '' S
  let Cell (s : Profiles) := {x : ℝ | ∀ r : D, profile x r = s.val r}
  let cells := (Set.toFinite (range Cell)).toFinset
  have hmem (C : Set ℝ) : C ∈ cells ↔ ∃ s : Profiles, Cell s = C := by
    change C ∈ (Set.toFinite (range Cell)).toFinset ↔ _
    rw [Set.Finite.mem_toFinset]
    rfl
  refine ⟨cells, fun C hC => ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := (hmem C).mp hC
    exact ordConnected_root_positions s.val
  · ext x
    change x ∈ S ↔ x ∈ ⋃ C ∈ cells, C
    constructor
    · intro hx
      let s : Profiles := ⟨profile x, mem_image_of_mem _ hx⟩
      exact mem_iUnion₂.mpr ⟨Cell s, (hmem _).mpr ⟨s, rfl⟩, fun _ => rfl⟩
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx
      obtain ⟨s, rfl⟩ := (hmem C).mp hC
      obtain ⟨y, hy, he⟩ := s.property
      have hyC : y ∈ Cell s := fun r => congrFun he r
      have hEq : (fun i => sign ((q i).eval x)) = fun i => sign ((q i).eval y) := by
        funext i
        apply sign_eval_eq_on_root_positions s.val (q i) _ hxC hyC
        intro z hqi hz
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Multiset.mem_toFinset.mpr
          ((mem_roots hqi).mpr hz)⟩
      change P (fun i => sign ((q i).eval x))
      rw [hEq]
      exact hy

end Polynomial
